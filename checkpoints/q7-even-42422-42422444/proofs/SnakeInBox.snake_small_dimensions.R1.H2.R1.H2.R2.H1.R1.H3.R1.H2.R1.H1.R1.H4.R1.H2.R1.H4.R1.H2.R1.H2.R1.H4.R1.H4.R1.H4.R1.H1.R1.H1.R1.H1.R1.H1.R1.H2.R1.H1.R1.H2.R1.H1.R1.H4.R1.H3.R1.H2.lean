import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27612 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035922479140667403) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 94565114216492) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 6272523563778688778248) (lf 14027448519) (lf 14027448519)) (node (lf 1007675) (lf 1044936279760633894) (lf 1007675) (lf 1007675))) (node (node (lf 81000834017453136398098442) (lf 112155823800331) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 401455) (lf 1117015860944044084) (lf 401455) (lf 401455)) (node (lf 999920078253867162) (lf 7969930263337716285448) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326235)) (node (node (lf 10000416900) (lf 126450951569419) (lf 10000416900) (lf 10000416900)) (node (lf 4228341791) (lf 1008918473831350348) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616103) (lf 855774099086491684) (lf 61029942616103) (lf 61029942616103)) (lf 3473749)) (node (node (lf 1564831) (lf 119853881704472) (lf 1564831) (lf 1564831)) (node (lf 15637995657) (lf 1103496267042521096) (lf 15637995657) (lf 15637995657)) (node (lf 7449747505) (lf 7305766419586253045782) (lf 7449747505) (lf 7449747505)) (lf 3391869))) (node (node (node (lf 1597587) (lf 5771788299) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 7305586267904576503816) (lf 14027432081) (lf 14027432081)) (node (lf 17248936159) (lf 882806693846089776) (lf 17248936159) (lf 17248936159))) (node (node (lf 81605370723245044590002182) (lf 123154362794068) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1035930175722405946) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 972858892768444428) (lf 123710025195727) (lf 123710025195727)) (lf 3506477)) (node (node (lf 1269787) (lf 1035922479140667416) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 1026943867054456916) (lf 12953575601) (lf 12953575601)) (node (lf 8781695141208057757862) (lf 101166479474730) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342687)) (node (node (lf 123158188507292) (lf 85769020932124) (lf 123158188507292) (lf 123158188507292)) (node (lf 1044953874766004360) (lf 101165137092630) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1007667) (lf 1044936278955327514) (lf 1007667) (lf 1007667)) (lf 9060384792))) (node (node (node (lf 11074183301) (lf 9329000500) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1035933474257109044) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 8191093033839028895752) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 1044939579503476798) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 125353654517846) (lf 1187857) (lf 1187857)) (node (lf 1396180759831953430) (lf 1008911876090396736) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 15101321425) (lf 6493992581253686394892) (lf 15101321425) (lf 15101321425)) (lf 3522875)) (node (node (lf 6862900449933387776138) (lf 981886979388424216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 1035951066443415638) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 936856484565352516) (lf 16712016103) (lf 16712016103)) (lf 3424615)) (node (node (lf 1351717) (lf 864785690750517292) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 101166210834470) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 7010555471708161441828) (lf 2007157) (lf 2007157)) (lf 7113736203))) (node (node (node (lf 1138699) (lf 1116994970222805003) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 7114227764) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 7010555456314998652936) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7969930297422576746566) (lf 3211535) (lf 3211535))) (node (node (lf 14027202705) (lf 1026943869403299936) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 1116998268758081600) (lf 105015911211163) (lf 105015911211163)) (node (lf 55531981545509) (lf 7969930265536739541004) (lf 55531981545509) (lf 55531981545509)) (lf 3342663)) (node (node (lf 121506572230797) (lf 1117004865827602456) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 8486529217773582450784) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 892973) (lf 7969741119849947774998) (lf 892973) (lf 892973)) (lf 3506545)) (node (node (lf 126455515504774) (lf 864785692227010604) (lf 126455515504774) (lf 126455515504774)) (node (lf 8117504253868195217548) (lf 134704671424600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023655) (lf 828755801064947750) (lf 2023655) (lf 2023655)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1026915279752052780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 675621317093015560) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 7969930279830390702118) (lf 2105581) (lf 2105581))) (node (node (lf 95118293049477) (lf 1026932871938015243) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477585) (lf 126450951569460) (lf 4362477585) (lf 4362477585)) (node (lf 15101305051) (lf 675621317361451020) (lf 15101305051) (lf 15101305051)) (lf 3490077)) (node (node (lf 5838675991) (lf 136348502524010) (lf 5838675991) (lf 5838675991)) (node (lf 12819325103) (lf 1035940071595622476) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 999889287162609700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215)) (node (node (lf 12819095703) (lf 123152416636952) (lf 12819095703) (lf 12819095703)) (node (lf 15638143173) (lf 693631316683603980) (lf 15638143173) (lf 15638143173)) (node (lf 13577299093589848621104) (lf 6272631660065350516762) (lf 13577299093589848621104) (lf 13577299093589848621104)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 119856096297012) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 981886979388424244) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 6125012661583527231496) (lf 1728595) (lf 1728595)) (node (lf 140753999085790) (lf 1044936280431722544) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1433745) (lf 126452897726548) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 981886980462428218) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 6051207673089068548108) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 105557411659800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248559281) (lf 1035953265466703956) (lf 17248559281) (lf 17248559281)) (node (lf 1908841) (lf 972874286468104240) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 3422855203) (lf 9150449837458353291292) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 909811794976522266) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111830139851395718072385586) (lf 7010510435711887654948) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119855827861528))) (node (node (node (lf 73735) (lf 918836587893719098) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 112155958018100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 828753600028393480) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 999907981276201030) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 7114244107) (lf 3288473609) (lf 3288473609)) (node (lf 2031801) (lf 1116998268757901376) (lf 2031801) (lf 2031801)) (node (lf 17248821457) (lf 828753600296828940) (lf 17248821457) (lf 17248821457)) (lf 3440961)) (node (node (lf 1286173) (lf 1116994970222805016) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 125351439925334) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 936859783100235850) (lf 58830516477995) (lf 58830516477995)) (lf 3441003)) (node (node (lf 55528894341157) (lf 981879282806980652) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 855780694075883568) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958517) (lf 8191147092427720228900) (lf 958517) (lf 958517)) (lf 136347495104523))) (node (node (node (lf 614411) (lf 105562176667712) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 125351037157428) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 8781442887394336833544) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 10403094675) (lf 123154362876000) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 1035940071327039564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076771388835266596) (lf 765694409957523478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437)) (node (node (lf 12684861581) (lf 125351037141016) (lf 12684861581) (lf 12684861581)) (node (lf 13893165251) (lf 9150621011627589025888) (lf 13893165251) (lf 13893165251)) (node (lf 15906676941) (lf 828759098526138390) (lf 15906676941) (lf 15906676941)) (lf 3473779)) (node (node (lf 7046750245) (lf 918828887621337132) (lf 7046750245) (lf 7046750245)) (node (lf 8707854109071898083468) (lf 1103512763743715396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583256) (lf 7453277330577507614758) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94567060111404)))) (node (node (node (node (lf 1138823) (lf 105562176487476) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 8265123224305089069100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 101165002981384) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 7010555475006696325162) (lf 2007261) (lf 2007261))) (node (node (lf 6346382602072256233604) (lf 112159515033676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 918836584202731578) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 765693309909024780) (lf 15101304989) (lf 15101304989)) (lf 3522857)) (node (node (lf 86871553228934) (lf 85769020735512) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 125351037157460) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 101166211039270) (lf 135805726957799) (lf 135805726957799)) (lf 3391835)) (node (node (lf 15100797085) (lf 1117018059967332376) (lf 15100797085) (lf 15100797085)) (node (lf 14564335753) (lf 134701181468708) (lf 14564335753) (lf 14564335753)) (node (lf 958547) (lf 7969741122048971030554) (lf 958547) (lf 958547)) (lf 85763786211339))) (node (node (node (lf 4630814725) (lf 125353386082356) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 102261695397940) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 135255903944894) (lf 7969930285327948841008) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1695883) (lf 136348502523988) (lf 1695883) (lf 1695883)) (node (lf 169332575739940) (lf 1116994970223198266) (lf 169332575739940) (lf 169332575739940)) (node (lf 53332690018385) (lf 7231799293808627335180) (lf 53332690018385) (lf 53332690018385)) (lf 3359031)) (node (node (lf 102815008792731) (lf 119852807651352) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 1117019159478976596) (lf 5033746499) (lf 5033746499)) (node (lf 860263) (lf 111063023648842) (lf 860263) (lf 860263)) (lf 3375461)) (node (node (lf 12013838499) (lf 1116978477548601372) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1103478676735262756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 7969741127546529169444) (lf 2007219) (lf 2007219)) (lf 123151744958475))) (node (node (node (lf 1237127) (lf 981886979388424203) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1035940071326974004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348821) (lf 7969741112153366380552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 1044946176573243466) (lf 3227913) (lf 3227913))) (node (node (lf 1187981) (lf 136348770959446) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 105560230510656) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 7453250294686092181516) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 156132597514252) (lf 981890277923356696) (lf 156132597514252) (lf 156132597514252)) (node (lf 15369543875) (lf 136347495776342) (lf 15369543875) (lf 15369543875)) (node (lf 109412288167125515646877738) (lf 6125057705276382412822) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391)) (node (node (lf 125355869642914) (lf 94565113954348) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301387) (lf 909823889604427824) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 936849888569327652) (lf 8121147495) (lf 8121147495)) (lf 837755301926486044))) (node (node (node (lf 1663115) (lf 1026926274868150283) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1008926169741606964) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844703002650) (lf 936849886690279432) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277079)) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 1026932871938097228) (lf 12685107357) (lf 12685107357)) (node (lf 130307497435301) (lf 891795199524126742) (lf 130307497435301) (lf 130307497435301)) (lf 3539277)) (node (node (lf 2080595991) (lf 119852807929880) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 1117019159479009382) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 855785094336987158) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 3288637449) (lf 8412634126500250615852) (lf 3288637449) (lf 3288637449)) (node (lf 6376005711) (lf 936859781019861066) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185273) (lf 8781442903887011250214) (lf 141303956185273) (lf 141303956185273)) (lf 918828887084204043)))) (node (node (node (node (lf 1204363) (lf 9060384820) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 8412724198492798189612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448525) (lf 6124994647185017716744) (lf 14027448525) (lf 14027448525)) (node (lf 1810621) (lf 909828291207708714) (lf 1810621) (lf 1810621))) (node (node (lf 7527046286980775231620) (lf 9060401236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995960976) (lf 102261695610938) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034775) (lf 882786900220870668) (lf 53332690034775) (lf 53332690034775)) (lf 3375405)) (node (node (lf 153933305790472) (lf 94563771711512) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115691421873) (lf 1008926169741606996) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726941383) (lf 936839991890935846) (lf 135805726941383) (lf 135805726941383)) (lf 3539291)) (node (node (lf 15101075613) (lf 774704904928591900) (lf 15101075613) (lf 15101075613)) (node (lf 972891882010476680) (lf 12349243515) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 974931) (lf 7453250302382673575962) (lf 974931) (lf 974931)) (lf 9328558104))) (node (node (node (lf 13221568645) (lf 126450682724363) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 105558888153140) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 7010501413119470108680) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018081) (lf 891817192172601406) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433759) (lf 119856096297046) (lf 1433759) (lf 1433759)) (node (lf 1396149972701069334) (lf 918839884214009920) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 193520556769360) (lf 6272586616372495335436) (lf 193520556769360) (lf 193520556769360)) (lf 3359035)) (node (node (lf 120409073885339) (lf 7113965592) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 1035947767908483158) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 127555698065512) (lf 8121032805) (lf 8121032805)) (lf 3506533)) (node (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1103512761596231716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 7010528450110397169700) (lf 1859795) (lf 1859795)) (lf 126452897726488))) (node (node (node (lf 1677860873) (lf 1035930175722176523) (lf 1677860873) (lf 1677860873)) (node (lf 4228259887) (lf 119852807913524) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 828755799051681800) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 1044957171689521246) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 1035947767908483083) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559979) (lf 8486484164185122619456) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789603) (lf 936849886958714892) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 12684861595) (lf 1008918473160097816) (lf 12684861595) (lf 12684861595)) (node (lf 15369543813) (lf 1026940568922259546) (lf 15369543813) (lf 15369543813)) (node (lf 7315742797) (lf 7969732112650693017622) (lf 7315742797) (lf 7315742797)) (lf 3408241)) (node (node (lf 843815) (lf 837764095804915756) (lf 843815) (lf 843815)) (node (lf 130305886871693) (lf 1103512762401538096) (lf 130305886871693) (lf 130305886871693)) (node (lf 974951) (lf 7969930278730879074340) (lf 974951) (lf 974951)) (lf 85767678558219))) (node (node (node (lf 42334217805837) (lf 1116998269764829248) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 7305766411889671651336) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 125353386131556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787617948) (lf 981896876067078220) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 747687708029403172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342673)) (node (node (lf 6375596055) (lf 7114244120) (lf 6375596055) (lf 6375596055)) (node (lf 15638077639) (lf 1103478674856214536) (lf 15638077639) (lf 15638077639)) (node (lf 16040911023) (lf 936849887629803542) (lf 16040911023) (lf 16040911023)) (lf 3539321)) (node (node (lf 1333122667527847972) (lf 981879282807242796) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6375989319) (lf 1103512766159634536) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812229816) (lf 909828290939273254) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 548883) (lf 94565113888779) (lf 548883) (lf 548883)) (node (lf 58827831861283) (lf 1116987273641623596) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 6493884492663606050824) (lf 14966989007) (lf 14966989007)) (node (lf 1007725) (lf 1071957877524906022) (lf 1007725) (lf 1007725))) (node (node (lf 95118293082253) (lf 112159246434380) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 1035953265466703924) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253801626) (lf 8560226073697495678984) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375389)) (node (node (lf 85771907383428) (lf 126453166194790) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575611) (lf 9150593979034708475980) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 891802896105521188) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 1826975) (lf 1117012562409111576) (lf 1826975) (lf 1826975)) (node (lf 14564335813) (lf 1103509461182251016) (lf 14564335813) (lf 14564335813)) (node (lf 7047094321) (lf 7674728322658879438870) (lf 7047094321) (lf 7047094321)) (lf 3416479))) (node (node (node (lf 1597603) (lf 9328836660) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 9150611975841031946284) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085556881) (lf 7674521149379438624776) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248805055) (lf 891813893100847152) (lf 17248805055) (lf 17248805055))) (node (node (lf 1187979) (lf 123154631229524) (lf 1187979) (lf 1187979)) (node (lf 3557187603) (lf 102261695627322) (lf 3557187603) (lf 3557187603)) (node (lf 15101321435) (lf 999880490532716556) (lf 15101321435) (lf 15101321435)) (lf 3522861)) (node (node (lf 32437673631771) (lf 94565113888792) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559225) (lf 1035951066443415636) (lf 12953559225) (lf 12953559225)) (node (lf 9076843046387410583718) (lf 909820593149919274) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375457)) (node (node (lf 123158188507280) (lf 1116978477548339228) (lf 123158188507280) (lf 123158188507280)) (node (lf 1663051) (lf 765696606900404250) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 6272640672762163413028) (lf 811091) (lf 811091)) (lf 5637341195))) (node (node (node (lf 13221666949) (lf 136347495333899) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 105560230330420) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775720983) (lf 8560027915313891016712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 126452897726550) (lf 1140957193) (lf 1140957193)) (node (lf 1573049) (lf 1026926274868314176) (lf 1573049) (lf 1573049)) (node (lf 15101305041) (lf 828752500785184780) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 1008908577555300376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 123152416637014) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 972885281584382020) (lf 16712016101) (lf 16712016101)) (lf 3457383)) (node (node (lf 3557138469) (lf 918828887084269612) (lf 3557138469) (lf 3557138469)) (node (lf 59928820162629) (lf 101166479269930) (lf 59928820162629) (lf 59928820162629)) (node (lf 991349) (lf 7305703376888051138596) (lf 991349) (lf 991349)) (lf 9329000472))) (node (node (node (lf 106507) (lf 1116994971498381370) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 136347495596084) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 7305703361494888349704) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 8191291228506517274698) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 1026943867054456843) (lf 1204243) (lf 1204243)) (node (lf 855787295844221098) (lf 112155958083660) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731139018789) (lf 693636815919464470) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 10537312397) (lf 5772050456) (lf 10537312397) (lf 10537312397)) (node (lf 12027736546106338197510) (lf 1026943867457142880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693645) (lf 8560036930209727168534) (lf 7315693645) (lf 7315693645)) (lf 3359091)) (node (node (lf 1035923583015338118) (lf 8412580083304722071596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 118759604838488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929)) (lf 85769020735499)))) (node (node (node (node (lf 1204357) (lf 102263641554996) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 1035922479141011500) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 738671711876317192) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 8560226090190170095654) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093893) (lf 1026932874555457612) (lf 112710479093893) (lf 112710479093893)) (node (lf 532529) (lf 1117019159478976564) (lf 532529) (lf 532529)) (node (lf 14832853197) (lf 693635715870965772) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 5838725143) (lf 136347495776267) (lf 5838725143) (lf 5838725143)) (node (lf 12819325087) (lf 1117004865827848268) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118569510) (lf 1044925283436396580) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424599)) (node (node (lf 14966579351) (lf 1117015860944044056) (lf 14966579351) (lf 14966579351)) (node (lf 14564237449) (lf 1103478675124649996) (lf 14564237449) (lf 14564237449)) (node (lf 1657385143260282928) (lf 6493992588950267789338) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 123154362794036) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 1008908577555300404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 828747002958528520) (lf 5839167571) (lf 5839167571)) (node (lf 140753999085758) (lf 7453340386469849055280) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1695889) (lf 126450682986507) (lf 1695889) (lf 1695889)) (node (lf 102266595197074) (lf 9150593969139103825978) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070879) (lf 6272568601973985820684) (lf 14967070879) (lf 14967070879)) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 112155286732824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 125351439925332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274597) (lf 1044931880506163248) (lf 7047274597) (lf 7047274597)) (lf 3490145)) (node (node (lf 2886000675) (lf 918820093004709916) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 909811795379175450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 7305658340891777351716) (lf 2023669) (lf 2023669)) (lf 119852807421963))) (node (node (node (lf 188423) (lf 102260219002891) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 981896874993221684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 7010510420318724866056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 1044943977549987910) (lf 3514795) (lf 3514795))) (node (node (lf 5435957257) (lf 9329000534) (lf 5435957257) (lf 5435957257)) (node (lf 16644571321) (lf 981890277923536960) (lf 16644571321) (lf 16644571321)) (node (lf 9445746397716005191888) (lf 7010510422517748121612) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473729)) (node (node (lf 156132597514252) (lf 918839882200645656) (lf 156132597514252) (lf 156132597514252)) (node (lf 11953868503918561476612) (lf 1117018059967332438) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 109412288176133265261609034) (lf 1044949472692207696) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)) (node (node (lf 125905692565667) (lf 1008900880973856812) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 1103486374122078256) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040053) (lf 8560081973902582349860) (lf 2040053) (lf 2040053)) (lf 85765396856843))) (node (node (node (lf 1155211) (lf 981890280943468608) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 126450683002932) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 882806691161735176) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 12013707411) (lf 123152416636939) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 112157300260940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304034852) (lf 792716007721795606) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440973)) (node (node (lf 14832345229) (lf 126450682986520) (lf 14832345229) (lf 14832345229)) (node (lf 15503843527) (lf 1117015860944126048) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 7010555464011580047382) (lf 15906676909) (lf 15906676909)) (lf 3252619)) (node (node (lf 3288653833) (lf 918828887755554860) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 1103496271203270726) (lf 1695823) (lf 1695823)) (node (lf 1693419988130267224) (lf 7674638259462424887334) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 94561490010123)))) (node (node (node (node (lf 1204359) (lf 105557411659787) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 8412697176895033917484) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 855765302188163080) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7453277332776530870314) (lf 2007229) (lf 2007229))) (node (node (lf 7526974222789667537028) (lf 1117004866834595916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995961004) (lf 8412634134196832010298) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832738461) (lf 792714907673296908) (lf 14832738461) (lf 14832738461)) (lf 3195179)) (node (node (lf 10134634630) (lf 1116978477548142616) (lf 10134634630) (lf 10134634630)) (node (lf 21475369022) (lf 126450683002964) (lf 21475369022) (lf 21475369022)) (node (lf 131407277777063) (lf 882796796362391590) (lf 131407277777063) (lf 131407277777063)) (lf 3440987)) (node (node (lf 15101075615) (lf 126450951569432) (lf 15101075615) (lf 15101075615)) (node (lf 15638077577) (lf 134701315686438) (lf 15638077577) (lf 15638077577)) (node (lf 958515) (lf 8560036932408750424090) (lf 958515) (lf 958515)) (lf 85771235328024))) (node (node (node (lf 9463472261) (lf 125351036878859) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 1116994970222805044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 8560226095687728234544) (lf 2105593) (lf 2105593))) (node (node (lf 1302663) (lf 136347495596043) (lf 1302663) (lf 1302663)) (node (lf 4228276247) (lf 918839882737614912) (lf 4228276247) (lf 4228276247)) (node (lf 1585320401457315920) (lf 7674521151578461880332) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408183)) (node (node (lf 120407194837147) (lf 123151745187864) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 136347495776340) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 114361558532176) (lf 8121032807) (lf 8121032807)) (lf 3391845)) (node (node (lf 15235063971) (lf 1026906483659030556) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 134702523777060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 8191102056431446442020) (lf 2023651) (lf 2023651)) (lf 123154631229464))) (node (node (node (lf 1368199) (lf 1008908580441292858) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 112157300195380) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 8191102041038283653128) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 999913478834339920) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 1116998268757917760) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181492323) (lf 7969759128750899150860) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 19059154956) (lf 1035933474257109016) (lf 19059154956) (lf 19059154956)) (node (lf 125907840311491) (lf 8412724223781565628506) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941613) (lf 6272631657866327261206) (lf 1941613) (lf 1941613)) (lf 3309935)) (node (node (lf 125355399856260) (lf 1116987273641361452) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323595) (lf 1103496269726875696) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147479) (lf 1044936279626416164) (lf 8121147479) (lf 8121147479)) (lf 864776894657298443))) (node (node (node (lf 1155085) (lf 1035933476472012864) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1026940568519524404) (lf 16040452267) (lf 16040452267)) (node (lf 12765696389844702937114) (lf 999900281473581064) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3408153)) (node (node (lf 14161207443) (lf 1117015862219309152) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1035940071327055948) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229124) (lf 972859992816943126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178833)) (node (node (lf 4228112411) (lf 123151745466392) (lf 4228112411) (lf 4228112411)) (node (lf 15637995717) (lf 1103472077786349576) (lf 15637995717) (lf 15637995717)) (node (lf 7449960551) (lf 882806692101259286) (lf 7449960551) (lf 7449960551)) (lf 3449251)) (node (node (lf 7046832165) (lf 918828889097732140) (lf 7046832165) (lf 7046832165)) (node (lf 7449747535) (lf 972891876976427088) (lf 7449747535) (lf 7449747535)) (node (lf 136904835801273) (lf 855785095410728998) (lf 136904835801273) (lf 136904835801273)) (lf 94567328825388)))) (node (node (node (node (lf 1335435) (lf 5637570571) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1008900881645305900) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 6493929528659879837704) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153055660864929980) (lf 936849888971980842) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 647185) (lf 5772050443) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 1116994970223018042) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690001951) (lf 891794099475628044) (lf 53332690001951) (lf 53332690001951)) (lf 3391789)) (node (node (lf 153937533673494) (lf 981879282806915096) (lf 153937533673494) (lf 153937533673494)) (node (lf 12953575613) (lf 1026940568519524436) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 972868788909965350) (lf 131407143297191) (lf 131407143297191)) (lf 3244383)) (node (node (lf 15101075601) (lf 9150359765465805717532) (lf 15101075601) (lf 15101075601)) (node (lf 1044949476048404616) (lf 127553281941608) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 974899) (lf 7010555466210603302938) (lf 974899) (lf 974899)) (lf 102263909990424))) (node (node (node (lf 10000375941) (lf 126453166161972) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 981890277923356724) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650886656082) (lf 7305649318299359805448) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17249018049) (lf 909831590682116158) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695903) (lf 123154362794070) (lf 1695903) (lf 1695903)) (node (lf 1396180759832051750) (lf 9150503900445091135552) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 123710025212113) (lf 7305604284502109274124) (lf 123710025212113) (lf 123710025212113)) (lf 3440955)) (node (node (lf 102815008776339) (lf 136347495333912) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 119853881704534) (lf 13624729795) (lf 13624729795)) (node (lf 991337) (lf 130854232948846) (lf 991337) (lf 991337)) (lf 3539301)) (node (node (lf 12013887651) (lf 9150620974244193681436) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7453250307880231714852) (lf 1859763) (lf 1859763)) (lf 126450682494987))) (node (node (node (lf 9739988966106397196292) (lf 1035930178205564986) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 123151745450036) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882073) (lf 7010528434717234380808) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 1071984267011932264) (lf 3260685) (lf 3260685))) (node (node (lf 14026940553) (lf 119853881704459) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559963) (lf 981890278997311552) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 1044936278015803404) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 86322065875085) (lf 1026932871938015256) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1035947768177016922) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742765) (lf 8560027923010472411158) (lf 7315742765) (lf 7315742765)) (lf 3441009)) (node (node (lf 95668720124038) (lf 9150422824656682041388) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724033677) (lf 134703329247300) (lf 114912724033677) (lf 114912724033677)) (node (lf 974935) (lf 8560226089090658467876) (lf 974935) (lf 974935)) (lf 981870486713761803))) (node (node (node (lf 80999653353768227677749252) (lf 1116998268757737483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 7453340364479616499720) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 85771907383428) (lf 125351439925259) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 9150566957436944203852) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 765702106538917924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445)) (node (node (lf 6375858207) (lf 136347495612440) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 134702523547656) (lf 14027382921) (lf 14027382921)) (node (lf 131407076245678) (lf 972878684648833046) (lf 131407076245678) (lf 131407076245678)) (lf 3187075)) (node (node (lf 1333122666856742920) (lf 1008900880974118956) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449731143) (lf 666609719791681544) (lf 7449731143) (lf 7449731143)) (node (lf 9187586568371679461560) (lf 936849888703545382) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 981879282807259180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 828739306377019400) (lf 16040730831) (lf 16040730831)) (node (lf 208915397509228) (lf 7674728331454972461094) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 112710479126669) (lf 981896874993221643) (lf 112710479126669) (lf 112710479126669)) (node (lf 401453) (lf 125351439925300) (lf 401453) (lf 401453)) (node (lf 990912328639266970) (lf 8191327221019652587528) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440925)) (node (node (lf 10470203524) (lf 1117019159478976523) (lf 10470203524) (lf 10470203524)) (node (lf 12953575599) (lf 1026932872340865100) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 909817294615035940) (lf 61029808365639) (lf 61029808365639)) (lf 3539285)) (node (node (lf 12819095707) (lf 1026943867054456856) (lf 12819095707) (lf 12819095707)) (node (lf 15638077637) (lf 1103512759717183496) (lf 15638077637) (lf 15638077637)) (node (lf 1657385143260479568) (lf 7969930271034297679894) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 119855827861556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1116987273641803820) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 7969669054559328321544) (lf 15101206673) (lf 15101206673)) (node (lf 16577716415) (lf 909828291610361904) (lf 16577716415) (lf 16577716415))) (node (node (lf 1187975) (lf 125353386082388) (lf 1187975) (lf 1187975)) (node (lf 483379) (lf 1116994970223034426) (lf 483379) (lf 483379)) (node (lf 15101321423) (lf 1044916486806503436) (lf 15101321423) (lf 15101321423)) (lf 3375413)) (node (node (lf 32437539397651) (lf 1116987273641295896) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559217) (lf 123152416637012) (lf 12953559217) (lf 12953559217)) (node (lf 9076870068535266164902) (lf 101166882127920) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 123158188490896) (lf 9150422815860589019164) (lf 123158188490896) (lf 123158188490896)) (node (lf 58829979623499) (lf 765696607303057434) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 6494001601647080685604) (lf 811059) (lf 811059)) (lf 9328820248))) (node (node (node (lf 13221798021) (lf 136348770959412) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1116998268757737524) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 8781388844198808289288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 1044942878038360132) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 126450683002891) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 1035933474257272896) (lf 16644571321) (lf 16644571321)) (node (lf 15101272273) (lf 7453223273088327909388) (lf 15101272273) (lf 15101272273)) (lf 3375425)) (node (node (lf 8043618172539944263818) (lf 1026922976333217816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8338874188302428700867) (lf 1117015860944044118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093924) (lf 972886381096009798) (lf 136355080093924) (lf 136355080093924)) (lf 3359083)) (node (node (lf 6778363941) (lf 94563637559340) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 134702523875376) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 7453277329477995986980) (lf 958565) (lf 958565)) (lf 136347495104519))) (node (node (node (lf 221195) (lf 918839882200645643) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 119852807929908) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 7969786148149640167432) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221082) (lf 1008918473160163404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076773038304280644) (lf 738672812193251350) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211)) (node (node (lf 12684861589) (lf 119852807913496) (lf 12684861589) (lf 12684861589)) (node (lf 12027736550504854511622) (lf 9150612004428334268512) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315693613) (lf 6494019608349008805910) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 3288653861) (lf 864785693569187884) (lf 3288653861) (lf 3288653861)) (node (lf 8707854109071898132620) (lf 134705745166440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13872496543863466164312) (lf 7010555472807673069606) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1116978477548142603)))) (node (node (node (node (lf 1335429) (lf 102258474123275) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 94565114232876) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 747678911131074568) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 8191327237512327004198) (lf 2105533) (lf 2105533))) (node (node (lf 112711552835717) (lf 1035940071326973963) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 136347495776308) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 738671712144752652) (lf 14832853149) (lf 14832853149)) (lf 3408169)) (node (node (lf 84023517438318590189256710) (lf 136348770959466) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144299262110) (lf 119852807929940) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777123) (lf 765703206050545702) (lf 131407277777123) (lf 131407277777123)) (lf 3490135)) (node (node (lf 14966841503) (lf 1035953265466703896) (lf 14966841503) (lf 14966841503)) (node (lf 15637979273) (lf 134702523580428) (lf 15637979273) (lf 15637979273)) (node (lf 1657384043480219696) (lf 828753601236353050) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 123151745187851) (lf 2483134469) (lf 2483134469)) (node (lf 90673421184014633310388236) (lf 1026922976333217844) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107603027) (lf 7010456377123196321800) (lf 6107603027) (lf 6107603027)) (node (lf 140753998954686) (lf 8191246178216592326704) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1302667) (lf 7114227723) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703204) (lf 8486529196882861523002) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 6493929530858903093260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506485)) (node (node (lf 85232590957989897410068490) (lf 5637570584) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1117018059967332436) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 107764488765508) (lf 7047274597) (lf 7047274597)) (lf 3514795)) (node (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1103500666297057306) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 7453232293481722200100) (lf 2007267) (lf 2007267)) (lf 119856096296984))) (node (node (node (lf 581639) (lf 102263910203450) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1008918473160097844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 1071965575314260038) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 136348502523990) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 1008911876090413120) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 7453232280287582666764) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 19059154970) (lf 105558753935384) (lf 19059154970) (lf 19059154970)) (node (lf 11953940561512599404548) (lf 126450951569494) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 109412288176133265261609002) (lf 1044953870738718808) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506539)) (node (node (lf 125905692565637) (lf 1026915279751774252) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124497688531337228) (lf 1103489672657010736) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007269) (lf 8781442902787499622436) (lf 2007269) (lf 2007269)) (lf 85771235524636))) (node (node (node (lf 1269899) (lf 1008911878707740736) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 7114244148) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 891813890416492552) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 14161191059) (lf 123154631311456) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 1117004865827668044) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132901) (lf 101165137297430) (lf 130307766132901) (lf 130307766132901)) (lf 3457357)) (node (node (lf 8117414155484147122316) (lf 7114227736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 7453277321781414592534) (lf 15906480301) (lf 15906480301)) (lf 3375481)) (node (node (lf 7046832167) (lf 8043699245025388494892) (lf 7046832167) (lf 7046832167)) (node (lf 5436465227) (lf 1103509465343000646) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456441) (lf 7969786164642314584102) (lf 136905775456441) (lf 136905775456441)) (lf 94567328546860)))) (node (node (node (node (lf 1335431) (lf 112155286732811) (lf 1335431) (lf 1335431)) (node (lf 837765199746654346) (lf 981879283881033772) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6510223437) (lf 1044916486538067976) (lf 6510223437) (lf 6510223437)) (node (lf 1941725) (lf 7674638261661448142890) (lf 1941725) (lf 1941725))) (node (node (lf 7527046280383705464964) (lf 1117004865827602443) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 9150503897146556252218) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008927827197264028) (lf 101165003014156) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3260715)) (node (node (lf 10604437638) (lf 94561490010136) (lf 10604437638) (lf 10604437638)) (node (lf 175926223028272) (lf 7114244180) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608413863) (lf 891803995617148966) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 12953297041) (lf 1117019159478976536) (lf 12953297041) (lf 12953297041)) (node (lf 15638143113) (lf 134701986775088) (lf 15638143113) (lf 15638143113)) (node (lf 1007735) (lf 6494019610548032061466) (lf 1007735) (lf 1007735)) (lf 94567328481304))) (node (node (node (lf 10000343173) (lf 125353654517812) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 918839882200645684) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 8191327243009885143088) (lf 2105569) (lf 2105569))) (node (node (lf 1433735) (lf 136348770959444) (lf 1433735) (lf 1433735)) (node (lf 3422871575) (lf 8043699256020504772672) (lf 3422871575) (lf 3422871575)) (node (lf 193520556818520) (lf 6051225687487578062860) (lf 193520556818520) (lf 193520556818520)) (lf 3424567)) (node (node (lf 102814874558611) (lf 125351036878872) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 1008926169741606998) (lf 13624713411) (lf 13624713411)) (node (lf 8121032805) (lf 118759605043288) (lf 8121032805) (lf 8121032805)) (lf 3424613)) (node (node (lf 11476983971) (lf 1035913683047989276) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 1103496268921569316) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 125353386082328))) (node (node (node (lf 1630343) (lf 1026922976333217803) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1117004865827602484) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 8560036922513145774088) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 1044949475108126800) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 1008926172627337306) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 8265123235300205346880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 828759097855049740) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 10537361557) (lf 1116998268757737496) (lf 10537361557) (lf 10537361557)) (node (lf 15369609413) (lf 1008926170412744794) (lf 15369609413) (lf 15369609413)) (node (lf 893035) (lf 6493992586751244533782) (lf 893035) (lf 893035)) (lf 3342703)) (node (node (lf 1026915284114751620) (lf 837764094328520748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 936845487771353136) (lf 114912724082829) (lf 114912724082829)) (node (lf 991351) (lf 7969849213937586257956) (lf 991351) (lf 991351)) (lf 85767544340491))) (node (node (node (lf 24740957921293) (lf 1035933474257109003) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 1035947767908483124) (lf 12819226791) (lf 12819226791)) (node (lf 12765696388194831515674) (lf 1044936277747367944) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3490073)) (node (node (lf 12013756563) (lf 1035953267681312868) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 112157300277324) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229092) (lf 1044917586855002134) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601)) (node (node (lf 6375596059) (lf 125351037157400) (lf 6375596059) (lf 6375596059)) (node (lf 13356277897) (lf 747672312786239496) (lf 13356277897) (lf 13356277897)) (node (lf 13503516619794991923246) (lf 891813891356016662) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473785)) (node (node (lf 7046733833) (lf 9150503889449974857772) (lf 7046733833) (lf 7046733833)) (node (lf 5302214727) (lf 1103509466014089296) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360920) (lf 882806693175001126) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 981879282806915083)))) (node (node (node (node (lf 1597579) (lf 9328820276) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 828744803935240200) (lf 15101206735) (lf 15101206735)) (node (lf 17249001695) (lf 1044936280029069354) (lf 17249001695) (lf 17249001695))) (node (node (lf 385035) (lf 9328836692) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 981886979388653626) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 909808497985142796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440941)) (node (node (lf 1261056275853262856) (lf 1008900880973791256) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691389105) (lf 119853881704532) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394310) (lf 1044926382948024358) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151)) (node (node (lf 105563720745104) (lf 85767678754844) (lf 105563720745104) (lf 105563720745104)) (node (lf 1044953874094915720) (lf 1103478675795738646) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1007715) (lf 855785094605422618) (lf 1007715) (lf 1007715)) (lf 112159246352408))) (node (node (node (lf 11074117765) (lf 9060565044) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 1008911876090232884) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531287650685304900) (lf 7674584199774221926408) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248821441) (lf 936853188446388286) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695919) (lf 123151745466379) (lf 1695919) (lf 1695919)) (node (lf 1396180759832051734) (lf 105558888316992) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 15101321437) (lf 7453178237092054122508) (lf 15101321437) (lf 15101321437)) (lf 3473723)) (node (node (lf 120409073901723) (lf 102260219002904) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 1117012562409111638) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 972881983049498686) (lf 136904835916005) (lf 136904835916005)) (lf 3359079)) (node (node (lf 15235113123) (lf 1116978477548781596) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 101166210785318) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 7969759141945038684196) (lf 1728691) (lf 1728691)) (lf 126453166161944))) (node (node (node (lf 9731907717) (lf 102261695397899) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 125351037141044) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 7305676339897124077576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 8560226103384309628990) (lf 3326221) (lf 3326221))) (node (node (lf 1450129) (lf 1117012562409111563) (lf 1450129) (lf 1450129)) (node (lf 105015911276715) (lf 1008911876761583680) (lf 105015911276715) (lf 105015911276715)) (node (lf 1035953273856082082) (lf 7453376395475658784780) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227975)) (node (node (lf 103914386186389) (lf 1035940071326973976) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 9150621008329054142554) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893029) (lf 6494001593950499291158) (lf 893029) (lf 893029)) (lf 3457393)) (node (node (lf 1035923583015338118) (lf 7527136367765052981292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 134703463465030) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040055) (lf 8781695104366632828964) (lf 2040055) (lf 2040055)) (lf 1008892084880637963))) (node (node (node (lf 81000833945388945089052676) (lf 1116998270033264704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 1035951066443415604) (lf 3288719405) (lf 3288719405)) (node (lf 120410684874907) (lf 7969849198544423469064) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 85771907383428) (lf 1117018059967332363) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592315) (lf 8412724216084984234060) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 792723704303190052) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 1302683) (lf 1008926169741606936) (lf 1302683) (lf 1302683)) (node (lf 15638143175) (lf 101164197568520) (lf 15638143175) (lf 15638143175)) (node (lf 7449944145) (lf 999900282413105174) (lf 7449944145) (lf 7449944145)) (lf 3219847)) (node (node (lf 1400875) (lf 1026915279752036396) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 972878685722574886) (lf 1007723) (lf 1007723)) (lf 1026915282100977708))))) (node (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1008900880974135340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7010393326728413020168) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 8560181054193896308774) (lf 2105589) (lf 2105589))) (node (node (lf 112711552868493) (lf 1008918476045942860) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 1117018059967332404) (lf 4362477613) (lf 4362477613)) (node (lf 999919527894007962) (lf 8781695088973470040072) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473693)) (node (node (lf 2080579607) (lf 1117019160754192486) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 9150611993433217990732) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 972867689398337572) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 14966579355) (lf 1035951066443415576) (lf 14966579355) (lf 14966579355)) (node (lf 14027366537) (lf 134700107661324) (lf 14027366537) (lf 14027366537)) (node (lf 1657385143260479536) (lf 8560226081394077073430) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3473789))) (node (node (node (lf 872488965) (lf 119852807651339) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 102260353220660) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322190992) (lf 8559964864919107715080) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040845503) (lf 936849889374634032) (lf 16040845503) (lf 16040845503))) (node (node (lf 1302673) (lf 125351037141003) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 8486484160886587736122) (lf 12550824099) (lf 12550824099)) (node (lf 15101321375) (lf 1071938084570775564) (lf 15101321375) (lf 15101321375)) (lf 3391797)) (node (node (lf 50031738724379) (lf 102258474123288) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526449) (lf 1117015860944044116) (lf 12953526449) (lf 12953526449)) (node (lf 9076870067985174806694) (lf 909823891684802608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 2617548835) (lf 864776897476165660) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 101165405528090) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987)) (lf 9060401176))) (node (node (node (lf 1105927) (lf 918836583665713163) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 112155823800372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 47834326425623) (lf 6494001586253917896712) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251))) (node (node (lf 5435957261) (lf 126453166162006) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 105560230494272) (lf 16644571321) (lf 16644571321)) (node (lf 17248821465) (lf 7969732107153134878732) (lf 17248821465) (lf 17248821465)) (lf 3408193)) (node (node (lf 8043618172539877081226) (lf 102261695397912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 1035953265466703958) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1044943975134068806) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 6778429477) (lf 94563771777068) (lf 6778429477) (lf 6778429477)) (node (lf 12249124497688531386436) (lf 101166881923120) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958549) (lf 7969786163542802956324) (lf 958549) (lf 958549)) (lf 136348502523928))) (node (node (node (lf 352267) (lf 105562176651328) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 123151745466420) (lf 11879702699) (lf 11879702699)) (node (lf 16644833497) (lf 8560081958509419560968) (lf 16644833497) (lf 16644833497)) (lf 3293455)) (node (node (lf 10134659219) (lf 1035951066443415563) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844155546) (lf 1026932871938080844) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304280612) (lf 747680011448008726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342667)) (node (node (lf 14832345237) (lf 123151745450008) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 1035951066711900256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 828755799991205910) (lf 7315497005) (lf 7315497005)) (lf 3424627)) (node (node (lf 2617548809) (lf 9150449846254446313516) (lf 2617548809) (lf 2617548809)) (node (lf 8707854107422429315212) (lf 134706147819630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583272) (lf 7305703377987562766374) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597573) (lf 102263909990452) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 1116987273641639980) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714439) (lf 792714907404861448) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 8560262118987189125158) (lf 2007277) (lf 2007277))) (node (node (lf 112711552966797) (lf 112157300195339) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 9150449853951027707962) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305037) (lf 747678911399510028) (lf 15101305037) (lf 15101305037)) (lf 3457321)) (node (node (lf 86871553228934) (lf 85765396856856) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 123151745466452) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 792724803814817830) (lf 128108608643271) (lf 128108608643271)) (lf 3359067)) (node (node (lf 12953313437) (lf 125351439925272) (lf 12953313437) (lf 12953313437)) (node (lf 15638143185) (lf 1103512759985618956) (lf 15638143185) (lf 15638143185)) (node (lf 958563) (lf 7010510430214329516058) (lf 958563) (lf 958563)) (lf 136348770959367))) (node (node (node (lf 4630618117) (lf 123154631229492) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 1035930175722176564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933443) (lf 7305604282303086018568) (lf 5704933443) (lf 5704933443)) (node (lf 140753462083774) (lf 8781541988576371720240) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1433739) (lf 9329000532) (lf 1433739) (lf 1433739)) (node (lf 169332575739954) (lf 1026922976736215098) (lf 169332575739954) (lf 169332575739954)) (node (lf 1843297) (lf 828744804203675660) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 87421711769747) (lf 5771788312) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 126450951569492) (lf 5033730115) (lf 5033730115)) (node (lf 8121032807) (lf 108864000393286) (lf 8121032807) (lf 8121032807)) (lf 3539297)) (node (node (lf 11476967587) (lf 85769021194268) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1103473179177041956) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 7674593222366639472676) (lf 2007251) (lf 2007251)) (lf 123154362794008))) (node (node (node (lf 1122439) (lf 102263910219834) (lf 1122439) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1026932871938015284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 7674593206973476683784) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 936859785516154954) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 136347495612427) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 1035933474257289280) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 156132597514252) (lf 105558888153112) (lf 156132597514252) (lf 156132597514252)) (node (lf 13758931139) (lf 1117019159478976598) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133265261412394) (lf 1044957169273602142) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539307)) (node (node (lf 94569074278532) (lf 1035922479140732972) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 1103490772168654896) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 909828290805055524) (lf 2023543) (lf 2023543)) (lf 837755296490422283))) (node (node (node (lf 1400971) (lf 1026926277217255488) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 136347495612468) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002698) (lf 909828288926007304) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227927)) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 981896874993303628) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 855766402505097238) (lf 128108474179749) (lf 128108474179749)) (lf 3490125)) (node (node (lf 1302559) (lf 136347495596056) (lf 1302559) (lf 1302559)) (node (lf 14027382981) (lf 1117018059967381604) (lf 14027382981) (lf 14027382981)) (node (lf 130307430383788) (lf 8191147084731138834454) (lf 130307430383788) (lf 130307430383788)) (lf 3408249)) (node (node (lf 7046750217) (lf 8265060173910305767468) (lf 7046750217) (lf 7046750217)) (node (lf 5436465223) (lf 1103512763877933126) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 8560081975002093977638) (lf 136905775325369) (lf 136905775325369)) (lf 837764098019508268)))) (node (node (node (node (lf 1597575) (lf 112159514787892) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 9150566939844758159404) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632502292496) (lf 6051207670890045292552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941693) (lf 7969786166841337839658) (lf 1941693) (lf 1941693))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 1035930175722389562) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 855765302456598540) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 48929945346057) (lf 94563637493784) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 136347495612500) (lf 21475369008) (lf 21475369008)) (node (lf 131407143526599) (lf 909818394126663718) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 15100780689) (lf 136347495776280) (lf 15100780689) (lf 15100780689)) (node (lf 1044953874766020804) (lf 16443179156) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974947) (lf 828755800259641370) (lf 974947) (lf 974947)) (lf 9060122648))) (node (node (node (lf 11074084997) (lf 126452897726516) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 105558753935412) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860928987282) (lf 828752500516749320) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105537) (lf 8781695110963702595632) (lf 2105537) (lf 2105537))) (node (node (lf 1695879) (lf 119852807929867) (lf 1695879) (lf 1695879)) (node (lf 4228177943) (lf 8412634137495366893632) (lf 4228177943) (lf 4228177943)) (node (lf 193520556818512) (lf 6125012663782550487052) (lf 193520556818512) (lf 193520556818512)) (lf 3473719)) (node (node (lf 120407060603027) (lf 126450682724376) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 1026940568519524438) (lf 14161584323) (lf 14161584323)) (node (lf 860261) (lf 122058139926622) (lf 860261) (lf 860261)) (lf 3457381)) (node (node (lf 12013854883) (lf 1116978477548617756) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 1103509463061299236) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 828755800930730020) (lf 2023603) (lf 2023603)) (lf 125353654517784))) (node (node (node (lf 1122313) (lf 1026922978950807610) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 5772050484) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 6494019600652427411464) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 999917876880851032) (lf 3195149) (lf 3195149))) (node (node (lf 1187977) (lf 1026940568519524363) (lf 1187977) (lf 1187977)) (node (lf 11585104749883086422042) (lf 8412697187890150195264) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 7969786150348663422988) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 10537361549) (lf 112155823800344) (lf 10537361549) (lf 10537361549)) (node (lf 13758931077) (lf 9150593986731289870426) (lf 13758931077) (lf 13758931077)) (node (lf 7315742821) (lf 828752501456273430) (lf 7315742821) (lf 7315742821)) (lf 3375473)) (node (node (lf 125355869642884) (lf 8412553061706957799468) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871749) (lf 1103509463866605616) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 8560181053094384680996) (lf 7986798679) (lf 7986798679)) (lf 85771235786780))) (node (node (node (lf 42333143932933) (lf 105560230330379) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 119853881704500) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 1071957875511640072) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 14161240211) (lf 1035953265466703883) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 1117004865827684428) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 747682210471264282) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369)) (node (node (lf 4228112407) (lf 126450683002904) (lf 4228112407) (lf 4228112407)) (node (lf 14564335815) (lf 1103473177297993736) (lf 14564335815) (lf 14564335815)) (node (lf 16040911055) (lf 909828289865531414) (lf 16040911055) (lf 16040911055)) (lf 3506553)) (node (node (lf 7046832137) (lf 94563772039212) (lf 7046832137) (lf 7046832137)) (node (lf 6375989323) (lf 1103509466550960216) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360888) (lf 891813892429758502) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981879286095626284)))) (node (node (node (node (lf 1335443) (lf 9060401204) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8486529189186280128556) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 7010438362724686807048) (lf 15101206733) (lf 15101206733)) (node (lf 17249001663) (lf 855785096081817648) (lf 17249001663) (lf 17249001663))) (node (node (lf 385031) (lf 119852807913483) (lf 385031) (lf 385031)) (node (lf 434227) (lf 1008908577555529786) (lf 434227) (lf 434227)) (node (lf 12913148743045081579550) (lf 936830095749414924) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457325)) (node (node (lf 153937533673480) (lf 1026915279751708696) (lf 153937533673480) (lf 153937533673480)) (node (lf 12953575609) (lf 1117012562409111636) (lf 12953575609) (lf 12953575609)) (node (lf 9076870068535266394278) (lf 792727002838073386) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 123155906789520) (lf 1008892084880834588) (lf 123155906789520) (lf 123155906789520)) (node (lf 1044953874766020744) (lf 134702523662358) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1007699) (lf 909828290133966874) (lf 1007699) (lf 1007699)) (lf 112159514787864))) (node (node (node (lf 13221601413) (lf 7113965579) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1026926274868150324) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650886656068) (lf 7969732104954111623176) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3162371) (lf 972881985465417790) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 125353386082390) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396180759026647062) (lf 981890277923520576) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 15101321433) (lf 8781343810401557757964) (lf 15101321433) (lf 15101321433)) (lf 3506491)) (node (node (lf 120409073868947) (lf 102260353220632) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 1026943867054456918) (lf 15235342531) (lf 15235342531)) (node (lf 15638257893) (lf 909834886801080388) (lf 15638257893) (lf 15638257893)) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 837764092583641132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 134702523793446) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 828759099465662500) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 9060565016))) (node (node (node (lf 79174032212100) (lf 102263910383674) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 126450682986548) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 828759097586614280) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 7969930296323065118788) (lf 3162383) (lf 3162383))) (node (node (lf 1712273) (lf 1117012563684425818) (lf 1712273) (lf 1712273)) (node (lf 105015911276699) (lf 9150593972437638709312) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 8781559983183671934988) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 103914386186381) (lf 112157300195352) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1117012562409242714) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 828753600967917590) (lf 893005) (lf 893005)) (lf 3482023)) (node (node (lf 126455045701766) (lf 864785692092792876) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 134704134553680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130791) (lf 6494019617145101828134) (lf 16712130791) (lf 16712130791)) (lf 1026906483658555403))) (node (node (node (lf 81000834017446539126980612) (lf 112159246417996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 123152416636980) (lf 4362477615) (lf 4362477615)) (node (lf 999920078253867210) (lf 7674737322161552801800) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083)) (node (node (lf 10470203538) (lf 1117018061242564708) (lf 10470203538) (lf 10470203538)) (node (lf 4228341807) (lf 8486511192379956658252) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 101166076821540) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 1302679) (lf 1026940568519524376) (lf 1302679) (lf 1302679)) (node (lf 14564253833) (lf 891787500862357512) (lf 14564253833) (lf 14564253833)) (node (lf 7449944113) (lf 1044936278686892054) (lf 7449944113) (lf 7449944113)) (lf 3375485)) (node (node (lf 58827831877675) (lf 1035922479140995116) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 6124949611188743929864) (lf 14027448523) (lf 14027448523)) (node (lf 1007707) (lf 999900283486847014) (lf 1007707) (lf 1007707)) (lf 1026915279751708683))))))
set_option maxRecDepth 524288 in
private def p27612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d2a79cc5c91e713d7e2ff8f5e9dc301bc7704edb80de3b6a76ec06f1db93b562e58ed4876301c41d8409980d6026204ac06b012913d62e684f4876701c41d943b780e20eda0efc05303bd077602981dc843301bc10c421180de0842109c06f0425085603782149d0301bc740421780de085a2fac5cb0be9024e0358092812301ac048409780d6025a088c051022113ce2e684f289f7173427d44f78b9a13da27cc5cd09f117de2e585f68bf3172c2fc414380da050a0a0c06d0281078e02981e29f5318d430d4fa78ad2186a78ac0511e293e96355869f8ebe1a7a7d1c56d05e609227d0c17f02293e7e2b682489e1b01440bf8f0c9adb37a415b8d6c841301941044f9d807603ea34ac1630076041233fc183097e067a1b6c05506d9082609682090d2a19fa305c60b0c320caa7cdce2503d631ba6bbcdf9056e35da373c6c30dcd3b3e01b8ece8cf31dec33c407b80c60314112802d00f5076e029801f03b53e6612780d305313e5e0e38e7c9e23014c7884f6580a63d927cac1ad04ee3c7a741c1ad03a519960378e8288db11b474240a18cca028278bc033009e3c5a7c9c0371d513e462188e889f1f10ac7424f8d880602fa7c5cf2d00fd3c36088800b1e193e2613682989f0f1b643264645809201a43228f709f0b1b4436783169f0719ec36d43ab86620eaa7c0c6db0dcb1df43724f7f80de099c05f43b580e20ed27bec0dd033d3c8e0508f2302190ee603883b89ef7014c13480be9ef302ac05e82949eef176c74241e180a607827bac02700fd3dce05582989ee30fb4024833106c519a633480a09edf029c7b6c0b905290eae2a383aa8cbf197c05047658f061d942d44f6b809200ac02d4f6981720a627b3c21b05213c66337867c8c8300140508f190c811a5e38f86968daf1dac36b411380a2044a7b2c17f02211b8636186e09ec7039c0804f2d9e5a0282330c66101413c6e16880a11e3604a27b0c049018601ec02d86518ca219627afc431093211c27a0c0531e813d6e05c8f5a840b019c1024f5d85060c5a34ac7510d293d6e05382989eb317cc1664f5781ba0a627aac6f90d8619727a9c04102013d4606e8f4f84d20a62797c06b01a608fc7974f4d8ee21b227a5c26903b53d262f38f478c0a1dbc3c187809e8b1aac347c75f0d1d3d0e02880e70225192e32587029e8309a47884f3f9dae12d2388c7830e213cf614583108ee31dcc3b846678cce028237ec7830df93cee2e482a1055d3ce615082ac9e6f10b47424f33880a02fa795c0cf1e5506262e48f32821f01440c4810e9e670a847994f3583120452328c76b0ca1045602881149e670ab477d82d48d731e3435c4f3181be13140d146578efa195a742c5a90c0a3a143b14f138b523c4c3984f2f807a0242349c77d0d253cb632f877b0ca93cae035803301213ca6019803502d9191637080a10c8a19a2331c66301413c9e05083630cc61b763b586dc86cf0cc4224836680bf00d402f4f2587fe02fa337c76b0cdd3c8e337876b0cc519ae3bd866a9e4309d478fc05303b53c763a8867e8cf71df433d46d98ef61b6278dc67b1e331df4330414580da051278bc0cf00bd3c56073810e9e271e343b141d780de075a3a3c7830e8d075e138821483a3074400681d69e2306b40ed475d8b0e1926324875c9e1f003c01181ce8eff1dfc3024f0d81ae017a785c41307bd051e03681469df73bec35c4f09836e06e42df464b8c961dda783c08507d13c16093814c9e071dbc353c7830d4d191e3b886470d920c42780ceb500493bfe15e86c58d8a1ac63c686b09dfb0a2c74b4efb8f1a1a9275bc2af0d53181475b86a88bd3170c2f44ef98916186a77bc10905791d9e3b385a89deb1a1437fc7730dfd3bce2ee862a9de3042408d46758c9619d2777c7170e5a1afa776c6fb0e1f1e343874eeb8df61c1e3c687069dd30b9417382a704253b9e3428ee58ee61aa2771c01f00421372770c1bd04e6084a76fc5db08b204242264e8d8b5a3a3276ec27104213b6e13782129db312cc76bc7710ee61c9a76ac6330bed3b4e17282e900de06bc13882129da30c0c1724ecf809e036402f4e9d86763a72766c071080e0cec1dc4ecb81f6007c0e94ec985de0ba2763c0a7015612b22fdc5dd0bf53b1631b8ec385e6186a760c0ab0176067a338c7510ce13afe05880b700493af62ae8ebb8b8a13ac75cc6050e6a3ade3b987849d6b06c40d985be9d6701542fa85df06d93ac607684369d5f123c1f24ead830612b2755c02102053aa606b8ea7809e017a752c0e701f9069624783e88343069405381a09d47172c2ee85f89d43037419382989d3f105c36c877b0de53a7603884070761132626484c30c353a6e0c1819d033e18f425e861a9d3301c419a83cf07fe0ec274bc60506221e043c186c69d2b175423185e89d2715b42d78e9189260bdc30d4e8f8b5e3a3617a8e8b8926186a744c5ff074a15642378e878c0a1c3c742c78d0efd3a0e13982149d0306d41084e7f8bfe15641d2854e9cfb170c2f384e71cf71dbc399c7830e6539e61158e778c0a1a7c3af87869ceb16bc2b68e73891e186a738c5ff074a11d2212c41d084a02fa737c5c30ba6116c2f44e6d8b8617542f44e6b8ac20a1c2c641e3836a09bc0f14e698bfe1264218846e878f157c1e34e67850e15841154e6583b207e22f2c5c30bc9) (q (ReplayFast.packedGroup 6 0x11944828e6f0f753fe63f0888d1156170447384a30abe01a403389011ff215c4205854f0af61d2413c87710c5a173c2ee88c5120a114c2f44ff98bfa157c2e386290b9e17744628905175b114c80447e19156170447384a3175a3fe4240900f0c5216ac2e785dd118a24142298ffd0fc1403e2e088e709463fe423f8901075a12045d6806900ce15c42bd854f04f21d3c31686c10b5617743f089049ff3170447384a30b6a18b431482791ff20eb42bd4ff98b82239c25185b50c5a18a413c857108522eb4455806900ce24042bd854f080a1d243a584cb0dfe113c21c8347201e0f7a5d6c55512011f862e185c111ce128c48085fd0fc221663a587688fc301a4033854f0aa2401c2b885a511ee18bc2b4861b1ff20b6c42c474d80ca01a4812468780ca01a42448bac8b831a1c2e090190fc2124c3a650198d0e1704032806920061a0c387855f111a122c5d6d02511b120e617d83128e9b157c44646878d0e21645d687e100ca019c41c82a120060b5c35c86828d0f17043a6901911ee173430d82ef0d0d40662ae85c0975b17045d6855d11ed2eb62e0874d0b9a186c17b86878ac220022e0c74d095e019480d901f11b2406442c86870c3617042e588ab120a117481490030fc204e42338baca0531a143458771200318142ca85e88d0f018c033900105de1a1c40088390d3e070c1185019a032180403280671072408e3bf82a10d720b5a80fd0230fc217fc03280692052407c23a50298b22409e302868b2005408e2ff901b0e9a01940349023204b3fcc455502380ca019c38c870f0d821dfc2c985c105ae186c1788858a03b17043c2501ba03640743f0501b80ca01a480186870d061a2c376870f203623642ff84750b221812810c77d2009407e38b90190f0940760328069091a124c45588d9111a3fcc80286ed0e29406e802848b111940662e388aaa02f0bb480ac8591072404e15082d6a02306bc109474d8aa61d348089005111a15a4480900711ed40160348063200940462a9806900ce1bb448085fd0aa2163c3b4500780d2019c7fb474d8aa601a4031874d0e961bbc803900f8aa615a448088f70bfa40362e28768a0171dc43a450099e8e17a2803c88d200b10541e446258c4a0b92801c06500c6053a800c06500c60bc40a787e09ff73d7c7fd87129fff1dbc37e843a9ffb1aec7fdc7710bd13fe6032806705ad3fde26885509feb102c2bd4ff3885a11d20a5c14b07923fc637686869fdf01ac06880be9fdb002c0e74feb8c2e18641ef4fe9891612122d4c5090e8616a27f3c03f01253f961da83b9066a06927f1c3bf1ee21d4c7f0c6570db53e360c180df1f19337e2e681d299bb337c2838cdc9fbf03bc0894fdd8ada0f9a7edc0e902fa05540a04fd9818e00bc1e2807e9faf05040a280f708fd146623484ac8a2f145c28c85be9fab13742df4fd3817204427b4c26b052d3c6e7b4819c867f1194166433d867e0cf42df4e3b80ce097478d4d779aee38ea7e8c0e105313f3e26081a28ea3010408187509f9b009c1e28fcb80b63f26328807c9f8f01047524fc5804e016a7cec0e71f391b1636283109f8709b41484fc1817206727dfc3211f7b09ac7ab4fbb863a09ac14c4fb9865a0d827dbc40d06d93ed600f81009f670a841694fb1878a01f27d7c0a9014e0c32122c2ad0d4e1b1c1884243848a090c30d4fad854a0b547c5c6b90efd3dd636a83bb06993c660868f1902553ace759830c86670ccc1b64f61859e0c32765c6430d493ace13c86289d570cb41b1424b88020db2123c24b0c2e091a746c3550ad23a342794767804e1d9a081c01f02050ce63678312866f0ce419b85be8f1b05d432f478b8c663a8a3c4c0d70f0f00d475347838f0a1e0639584b28efb1bbc3c2477b801e3aaa3b9c0631f1519161fa86448ed7032c20b43ab80d20eaa1b3c3f706cd1d9e0318f608ebf172c75945fb8b9617ea3aac0411d951d4e0318f74831318040c447518082073a02dc04900b5153e2fe854e8aa317f42a8454d8bfa15322a5c5fd0a9511ce2ff847288df17fc23744e98b8a13a2094c065025101fe031807e840f019c103412b80ca04aa096c06502590d8e0268362875301a41d44361809a0d821b2c04d06c90436025810c874f01a41d3407d80c601f2040c06301010f1e20a83c6855f172415742b18b920ac221fc5c7087d10f62e3843c8877171c21d42ad8b920ab22f3c5c30bcd0b4e30082d288eb17fc23a44718bfe11c216bc60105ad0b5630082d48bd7170c2f544398b8e10e2275c5c509d513962e284e489cf1714273405f80a2017a3a0c7730ecd1cd63b987408e171dcc38546b58ee61ad2396c7730e691b8e3c187808d371e0c34d40058ed6001232fc77b0cbd18fe3bd863e8da31dec37146cf8da21b3a360c6d10d811abe36886ae8d471b4435146918da21a42345c6d10d1519de36886768e571cb439547178e5a1c5a386c72d0e191c0e39687028ddf1cb437746898e5a1a223a5c75f0e951d0e3af87428ddb1d7c37647378ebe1cda321c78d0c851d163c687448e7b1e3439e46c38d861d52390c6c30e411be636186f88e3f1c7c3a9471d8ea21c7236ac77d0da918163c586048f0b1e2430247818f0218123b4c7870c091d8e3c286048b531da42d446438ec616a2002c643000918fe31f80049f57010407d4f4b80a6) (ReplayFast.packedGroup 6 0x115c46582a503fe42246cb8d67199e386418082ff00ea42141f683f7096d1e5685387948f33122441447958fda1e541528019001201bc0368101055e1a9435887990fe532d615786af0ef217a261cc06b00de0934123856b21412e8e29a85d51cf922e639b86aa91470a7c157489d8ab6217a448d0390c09214e3548f38909b0424465483583fe2e8a08cc1190591208e2ea8822905f1344273482980e201b425184829047170c7a388178a76179a3fbc5c30f4a228c7a38e948f27156c4484119a14e02bc051807100d60024037801b0b9618ec7538f1f0f260bd4193831f033204644078823039e1fb43fb81c5106a21040ff882f0c36124c246881710520e9466882251c2520be41780b1014601bc2b48817084e10541428e148fef01bc3fb4823864e0bd403788232095046617a831f03320c9c08c48238012006c854856b03a520761d2854a8fef32d43fb82d11b5230e40f58dc08fef36e46a982b71b451e6e29b84e6823301ac00c800900de006c036810102da1854249848d049a073c08c87f70386339467c82b71a01046614f81190f36213442987fb855e362440e4119814600247538f3b0d5a208c33a87030f66228c3fd842d0386046421d811719c9213e1d2846e90471ab4381807100d6208c3d2879f0f2a10b40e1843d1a0a0f0464648238d5a1c0c35286b100de01b43cc889d103b117c3e8c42d08751e6615287988f271e4c00c800901f6429c037806d0f4a213440e82a5055e1a94358889d0f33176c0848ce305791e4e057801b1e3e429c3cc87d1054a1f3415786ad0cea1e4c00c800901f6028c75380ad00de01b418f819f023211944278ce88f33006400480fb015e006c78f80a31d4e429c3cc879b101e0a7c15786ad0cea1c0c4118327063e0464232884f19ce07ac675484f9172045c15b8d1a8233046460982b71819208e4299045109d1e6600c800901f602bc00d8f1f214e42c4411879899d3338c67748b99826045c69e4823854a01bc0368823055e1a9477b8ce302120adc45c812719ed338e67482d119c5208e03688291046049c0848ce29def0a9435886b905aa049c45c87ad8bb63bda3ccc2a500da1e643d682af024e1a946718cf70d720adc16a50b180e201b48588483094642ce05680a3033d42c605680a30912067a857c42b08aa10ea856c5db021211542268eeb087542ae21d8d8b855e36263578704996b01ac037806d196a362410f8d8aa15301ac0378327048d429e05680190221143628685be9b3b049c6ce4f8b8ed219242c24ba38c0201bc03682d717463e2a66fccdf049d42962ad81ff05ae15343a586bc8ebb1d743b450a3815e028c14c50a18012006c0e9503f8a7e40fa84fc8590a9942763b486490b15426e30086e2900b15542b08804a113180484450998abe1e1284bc7771cd942561508eb68ca3009c02d86510ea5424e05780a3052942463248768918b23143b1508fa05e10e2846c5c30bca1dbc39986e30b3a139a845c5c90d4e1b8c11482b0a113156c0ff877f0d720b4a0ddc1bb037a16fa306c60d0c0e0a9c2df81bd05d1421e0708426a10b0394791508383ee3802840c0dd20ff060405f507d891e0f5c30d507b81ba41e60c180be842306bc1085077830209ac190830ca0eb15748235073885a11c2838c4d109d141be82c80bf00da0ba2836c3bf077a3262835cf471cd941a61438e96a0cf161c832c6490ee9418e650811719110b0616185f885730ae42cd82c0a0c3009c1df807ca0bf146c0ee412982e20394094505d885a3a2282dc72b0f0941660378271017d415e07a81469e47012c7915055808a13bc0e950538c6a18a2828c3fb09fe0d8a14dc18505c209c41864293853602a4149504f9dca1b22826c1670c35412e124824d02d6090a824c5310b0d411e26784e6a08b10ac228843aa0871cf439850418c76186a07fc105001603fa81fc35509e540f62ae877ea077171c3b450398d16054281bc72d0e9140d63b486490b1940ce2fa85b309e940c614f86af055940be3818784a05b155c803502b8dfa1ccc27285a3087140a603180670e9940962af8762a03f157c802501d8ab61dfc3a2854ea03718f426550198ed21d2c2a850178e8a1a6235dc6bb1dca3cea80ac6ff0d75403e24689009ff31a243c249058e4a12ca480c139090123de14e82ae91cf136401248d980ca01a47f9842d0e26231637f843a91571b5437a488d8ede17a243ac4150abe0f22400c4d909ae0092343c45d0875170648085c10aaa17f431989050b8618d4473806900ce1dfc37187450ede15442cb85e9118a114445545c18b82239c34387150e321c5c34f86c110022364244888d120217f443a488d92021a1c38a874b0aa61704473880111b21224251806900ce153c2b88ff90c5216d423f4801911a1a1c38c86c10e2a1d2c34f87171202155480388f7202a15ac8078800a02b17fc43a488d8bfe1a1c38b85c111ce123c44688ab0abe171c3c2487590ea15842ae880111ee40542e6861a90eb01940318067203a186c80a8801045e0a1c80b8874a02b019403382ef2029403e34387150d3e018c0338285045d3ff6177861a8fc33d3418947bb832e064405f474d850e08ba343c5c111ce1a1c03480670e9a236425187e1111a157c7fc847f0b6a2314316862904f215c4480857b0a9e10143a484cb0ee2))) (q (q (ReplayFast.packedGroup 6 0x2d40528298906318cc2ee80b7016635f418e84ad0c591ff661182c30026001c08086330bba172c05b80b3014a013c0038015064e0c7c191819f0c5a12b4246861b084e3a342b681d31b0e20c43fe87e89b0f33f468581f718151ff60e181c70ff9320e246861a98ff34ac60781ef1a1d30f66c48f3a984702d4052805300a2013c61e8c231906382c6c381eb1c660a6418e82b71cb9308e2ee8db900aa014c028804f1b8231fc6118c4f0a06230c08487b89b8317746dc8633016e02d4052805303ee07bc6f582990af635da61ecd9700a6013c6e08ddb1b5e07bc61e4ddb80a6013c0f481f5189d3706029804f1906382c0f38dda863318cc2ee85cb016e02d405980a500a6013c76a838f1b82394c6fd8c71095a07ac0f38e271ba20a5418c82410c3612340cf431980a637ec0288d7906320adc71e4ddf80a6013c6248de303e2369a6e7c1eb03ce36fa6e0c04f18e2014c6fd80b5014a0a640f58e269b7301540298db789aa148a6d4c055009e31b40f58e229b2f001c00a81d28e471c1c3914d83885641147758ede9afb18ec2e580b7016a029414a908705e615b477c4d779de6177418e8ed499bf184c66f4d679d4e003478f46538ca61b7c1b0800100b506fe2dc85bd037d34f617782e49a0702ec05581a299ef0cd41d84cef88f2051a674cf091e3d338e1788e8a999f11ac0964cc3868616fa659c04109f132c6205834307652f0e3b4874b0a95240e3a58714918f1d143524831838a070c41848c19a06341c2228ce4913b0bb430d488b8bc218a242fc5d10bc9213631e8ec284970e7412583a08fdf169415647ed89a213922ccc5990b3642aa3dec18120b11ede2ae81c7055a1aac35687370e06139c2d1843a879b17141e68ebb0dc608943ac858c8efb135467443cd8ed21bb41e643c78efa0f1a3d2c57309a6152a3cfc2f70ada023c126435986a20d64012468f807e02622c4c5c910a5016603890a70232028c004868f1d4e1ef4057801b1e3e1fbc2c4863b10be01d410d80b100d600741b688c7021232bc60e8d7f1aea01647f18d790bba0e3c2fc468f82321624347879f0a86203a347c11900ea217c2c480af00363c7c853868f0f3f17742c4468f816202bc2bd81d90c7601c4037880f0bf20e241c78465072a1a3c2b687b70f3e1fbc6f08d5f1c06151c426479f8f3e1ecc3d2841506923812347c1d905e601c4035806f049a093c1f1827b03821edc83a868f0e751ede038806b0f6e222c46087ed0fdd1a3e34881f88b13217c057858900ea0bcc08c80b100d601bc44e85450ad615ec126824f04f60704057801b1e3e1a3c483890d03b220ee2b98e028d1f17542f3876f0eea1a9c3478f391cca20ea44ec85f023202c4057807100de227470e8e510af6240c2a38e5a913b217c08c80af00363c7c44e4ba78e5a1d6a44ec1d91c01217e08c852910be2274407853b174314c4483489d8a76217c29885dd120d217e2f0853b023214a440785890c0201d4179806b00de0a9429b88ff0ad6243412788450aaa07042e487c290af177c407c63b0bed1fbe6fc8d7706423e6a2c4c07505e60464038806b00de203c3f78247049e09ec2a9856d0ad6212442f88570a6e13440e384e71b9e330c6db8733077e151c3ac85888fdf217c2fe85550fde208c43147ef82321fbc42b863b0a86216e2ee85f68fdf002400d84df03a51f0e3b18ee505590826371859f087501d603a87c310c604642ea90a710b60bec40b85d50b861fbc44e806f00da1dbc3b686b10dc617fc2d085fd17862e845d382bb04b606ac0b880e50411216e03a81190fde429c05780a300360a1478f82951ad2378c15b8e1e906b387466d821f1c511f0e03a81190c761f0c2ee85f70a82216c3f780b1015e028c038806f052a0a140ec8de91bbe217c2bd85471be120a637d870708991f3624c87cc8faf18ec75140758fae01d408c863d08ca3a8a3f6c1090fd901d63eb819900ea046440487e71962123c41a882911bd20d6404856103321f9c1528127106a2432658c89700f232c40ff890c996301ac0378cce8faf01d43eb8809054a180445a85c7196232cc2b087690e9624340ff908905f618dc67189070bc218ac2b8854d099a134447f8569207d33a629f84f299c717642698e84996701c40368429085a3fa446f4cb18162028c213811900ea1f5c40488f3112e01bc20a890d03fe386a46ac5c70601232e2e388c4910f1c0c21d480583b216a23fbc4cf0b8a3a123f9c07100da123424147ed8fda32cc1de8cb08fdb0efc1e08d828faf42cc08c863b016202b42ee85f70fae12b431480b1015e15042bd47d785ea01ac00c800900da123411147cd821235f23e1c0af0f2b006c78f4793882a1e0a180d05b096901d63ca807502320c043c981ff0032002403780fd1a411e4e45786010baa170c40286e30ede17a423087c286030664038806f0602124c246888711aa23b40ff83a51c310fde381843886030bd4114c06b003200240368223820205b203ac79500ea088c25786010602117411443018fee156c45742298b861804038806b212e1cac25c84131cda1dbc37185530ace1e4c24983e4844704642ea85c30c0201ac03787d708ba1f342f4876f0d4e1b8c79c82290446333a03ac7950232429c2ea85c30c0201c4035806100de01b42b087850dc61cac3b78e950bd2) (ReplayFast.packedGroup 6 0x1cb42a9822d0fd615ac2b68833102a134429b8d9509c908b634d88430aa6018c0338cef045a1e740e2853d1065432e34d88430aa601a43d290070b8220cc29e856b0f3a33bc3f54d958692206a34dc83f0d361d243b888170ba6208234dc55300d2018c03390070aa220cc2cb856b102e1a6c3f54cef8aa601a4031806719de210c117869d0d321dc43a288170b2e154234dc76f0d3608ba6bbc3030c5533be10d855300c6019c1618cef0e9e1a8c1174cef8c1e18242a9806500d2019c2a787a5200e15442b885c11066133429e85df111635dc315851f031a0c0c18288ab1e3e3c246ca801f19dd432629681c50aca411a863c26903c11a3629681c50aca07ee0fd90470e661a32862c01f0016074a861c2e505d60bbc77050c1835a077a805d00b0bd142fe2dd8522a17b163483285eaa177035404b50b9881609cc2bd50b78c6a18b285ac34920e142ce2aa855f0aba2c12858c561140142a606c8298a12f0ba411a8ed2a11b15742758ba7974e161a842c0f719dd3b6e2df833709b60092633c45d211922ae0da8eda906320c40f58c668def1bdc560845315bd1bde228845715911b561e2802f018e0fbc19688ab1f721b6c36e86d50dee0d2c22f841691570f1401780c708aa11641a588ab082d416e22a845908b62c9a825c19f109a067245dc56309c9228645d88a108ae226245dc45d08a622ea81fc29f1d0940e60f28c169fd3055c0494fe3885a10e27cdc6fd0e4a12e2781d05b09713be623d81429def073c27c4eeb8b9a213276ac179089204320b4c1690c353b0e112807e9d7713542794ea38eea17aa71ec1eb192538ce0f581f119f138c60f38cfc9c33192c2f54df18ba617a26f5c5e71e060aba6d7c4491175319e0f38dc298ab07946314c278bca190c3b64c2589a2155c2734c1389aa13d2604cc6718a9149635382b08a4314942d98520915315b404783e890b70c7c0d1483b86620e9a3ebc76f0f7f1a9c15647af81661eba18cc0b306321ebe05281a28f3b177476a43198fae113c18c841300aa013c45487bf0be61ebc3cb829f07361e9c3d08347085610e438286af107610543ce483b8f2e0d543da81c705591efe31d87bf10b5016e015805b069a1b5432747bf915202dc05a80530a821ee460487bf0af620ea604c7fd1153302460985411b0e22a46c18de898271f5c60485f300a6004c00381011a21302631d87d700a60144009800710b617bc0808c091826309c0fb8c251ac5309e02983271a1d304e029804f0026001c0808c0c98131f5c31d885b0bde36bc61381ed0026001c080804f1812303c18e82b71825377e2b58ec49813004c003810100a2013c6044c2780a2013c6128c269b5f004c003810100a207bc67a8c258026001c0808c2500a63472612c013000e04040278015184a36e40e98c1503ce342a612c1091b0d219e2b5861a8faf31f431d8e130a8631f4612886700a6001c00a87d703a638cc0f381eb064e371a63ec2c30f15309643380b5014a014c0278007002a31443c585dd0c6617d461285431b5d3096029804f18a201446128007002a150c0e98c3f03ca319418e82b718f9376e21584389b5f074c61f81e51c7923d62a0839e90cf219c18c841300aa013c47a839f0bda1f5a47ac63b0bea37c470c48678632104c02a804f000e0054433839f0a8623d2122c29f0489313e1458316914b11146a8486d9022071c43748678632104c05a80a500aa013c0038015073e150c0e982990586377a418cdab03e2379a18cc3190bba20c431985f51c62376c43685dd0c6617d42a18007002a074c05a80a500a60a644338819114a0a2c0e38da4917f014c0278c4f1b5e07c46f5486d8bba18cc2fa8ddb0a8602d40528299117e0a2c436845110d122fe003801503a6015402980511bce35746d28445103e071c45f4e959d960ab26edc543000e005447ac1d3016a029402a8051053223d40f381eb1b8635542228dda91eb029405a8299009e001c00a81d311ea30d42a081d9051621ca47ac5411ca6071c0ec88f49ca7076441b4e318bba0c6431985f5106202d4052804f000e00542a1829903a6394c7188e8b83ca079c6324e5da0ea1e0645c82ac8ec31e043b04e53800e00540e98e51814a02d414c8053009e387e6288e1f1b6138c60278c3f1bb207ac7284c81990238240f58e309ca302d400380151fa2150c0e98dc69c7b0a646324dc183d633f2418c5dd1b820c64029804f000e005431d85f510623864628854303a638ce6d883271c3f07c46f64e1d8f2e014c003801503a61ed40e38db09c37014c0288ce700a6013c08b8c0c9c0b014c028804f1c09386602a805300a2001c00a854303a6386470d87970f6a071c6a884451b55386e003801503a6014c02884591056238408481c71aa13866003801503a6014c028804f0f4e207c45f81c71c0b30c408b8d50906318ec18c85dd0bea20c46f8c5411be2361a454c1d9115120c66e0863b0632013c00380151c0a32042ee88310bea31940f28c3f1c2b150c0e94e059b820c6470281eb064e38c2702cdc1063218ec7028e138bba17d2702c007002a150c0e9883103d6079c6e34df18ffa11646f4c1d911c9376e2a08d869b830c643c54d8783b2230a3ebc0b3014a1f5c0d14d7d8026001c0804c6783ca319a391c7231dbd1ff60ec87b886330c642f987fc9847)) (q (ReplayFast.packedGroup 6 0xe7a3fac7f50c59448e2fe84d10aae3ae42734bc38bfa13442ab8bc29deb3bd4822512189320c0288fc3b907fe0fa288ec2f32081446e2e185c5150d446631990069de7174c77949058e222412875c55d21d5445e0109115801e0402889c42b0e81444621080bea21f172c31c861a9fef155c7fb510d88a22d2a885c2cd176544263a28756a20f17542f3510586860ee2343c76f0dfa1a1a881c635111544062098584a1ff18dc31450fb8bc213542934fb39df63eca84ac6010b92425280cc7030e711fe6205827321f5163e3fc858f0b22154448184748ff31dfc80c870f0ff143f62f08526837b06f40d784f4a1f7086401183b8a017174480587a4a1f3117487bc453168543d61aa877ca1e7117480450f18bd21dbc802c6a70dfa4012855c44f215543be0e0834709f13bb67769044a1db178478f85268faf1f5c2f5501d86064072875c5351e8d43a629e84d521c93fe67fc81529d7714f475d50e7a05e10f2872c5df0a39438e77282b0a1c3134c80c50df9cd22c52292c5250edd43762168ff31dda10e286dc8a3209e0c5a7cbc5391f2d436618b8f4d9e9a179a86bc00f03a543562d5861aa1a714d473e501d8c6e4072820c5cb20813b5e76b85eaa1a306bc27c50cf88a23e6e7cd9044a19b02d401250cb883e119426550c386aa13e285ac7050d5e228a856c60520321abc2d282aea10b3b9415750818b86171c531507582fa02fa838cee51145417e1ad83e8a093070415850198bfa4062814c5950dc5409e13382989f9b17147e65023836a09bc10c501d8c5e18b42f090b8a02702a40538219003e0502803c5dd0c59258e22b89629f9b17f42ab8fcca00b10ec2d382ae9fe318048114fcd89a24062448c5c711213ec62ae8b6e9e8f3d1c2f548f98aaa157447c4ef98c0217f45184ef388ae4022768c45d08be24ea761c55d0aaa2a1272ec52b1cb938ee0b98e3a99bf183c66f46538196194a322c0cb0c891a6e2ae869a9d4316ec8614e818aae42d2016c02d1d85359e1348d66999f05d46674e77818e3ec2737c26b2101384e21590ac99df031c7e643ab87ea0eaa1b3c04d06cd1f0624687c0836f06dc0ef4ba5830e3be2454c49311512e261368ea09203155c83847a58aaa1e92471c52b20e9232613b905e8ea7030c3a9488985da3b4243bc187210921c63198e1290bb18cc779485984de3a02239c473107e025210bc3b50766008c1a08901042d20fe006800f1007084c05e83b28c13185430486290c5e16d417084808ff3168c23a47c18272120a350c6170c2a192e09c84e5890216f417444b780ca019c8094473815202ac109802307650f2e2088273017d08be77382ae829708b40a586a10dda08bc0328069092e0f2c325847311b61fe4394849709ca105425b479b882a12ca350c22f00ca01a424b83cb0c9611cc46d84e50aa62162325c22f09ca154c03280630e2a1c64376868b200a23ac0cc87c087970f2c11784e50aa61f8c32585ff11b6128c438464b8b92154c81343cb845e13942e4855300d2018c325879b0d421da437683cb069222b2350c06500c6019c2ff860111b6217409c8ba504762e22325c64b045e13942a9880320521a8434f86ef107e216680287f9894623aa325c22f10ed052e116814b10b208bc27286150c12154c03480630ff240141e488eb0826192c26547f98dda1fe20a5c22f09ca154c3f1814b10e323ac8028ff12005052e27286150c12154c032806900c6192c26584130295216627283bb0c2a182442c81390902120c2da843307662196205862890b308bc2e4855300ca01a446d85ff0f0a1c5c7f988ac907f172446d882d8bfe1da23ffc5c90c021da23fcc5c90aa61da4300885c8feb16dc17147c1829e1f8a325c22f115a119448587c1119242bc3258e6e8f3715ac47d454f8a5e179a117c55309ca08bc2e4860900d2019c3cd90070a9e1e942a885710b82168c44587f5092e17f43b48e890dda235c80284a311c51fd6304888b092e17f42a9856b0ed23a2437687f5200a128c3fc47f18a7a17d428f851d04ea0dc478884f68f37154c2fe86e98b922162117c5fd0b9201a4033901d00d2018c0338e77045e16043b486ed079113962e486090aa601a403180670dd215ac2b4888f0fe217f442c854f0f4a15442b885c10b4a178431584e51cee08ba272c2fb050e219484484e48dd31ba42e486090aa6018c03388890ada1ffc47d85fd0f3608bc143887110b217f4032806900ce153c3d285510ae217042d2877f0bc21ae431582d7060621523cdc5fd1ced1ba62a9882d0f3615b4374888e905b154c0338063039208c434e8ee50d46172415685a10c091e6e2a988030dd3401c26887490e5a1a6e0e3879a89cb0c0c423422d845a139440a856d2091139634d90cb1066154c034806307921ba43a284e48d37432c419855300d2018c41f8815082a20b434d86ed19dd20fe11685810b8a01a4033856d0fd620fc6cac5fd20391a6e3ba822d0b06104c34d86150c123652865c22d0ad6412614287ea9b2b128c265844f08ca210c41085d30bc933be6ca83ca8d37209c40d855300ca01a47f987150e961a6c03280691fe61c543a586ed045a154c03180670792160473f883e8d3720542b4883309cb401c41f422d907e432c3a786a309ca08b42e044e5a1961d1c3ac85530ae64122116d0cb0e92) (ReplayFast.packedGroup 6 0x29ba8e0ca77093229b28dfd1bf1266116c53351bf88c6115c49751bd85e246640b6800d032a02528dbc2f1223e06041724f478b863d1a8d7c56714a546ae17282e700de44b28d0c497224d467e87c919d853e3ada8bdc06d00de0b9a8b3c0a3015a068a8a9c2f1225a009489ec135233144b615382a90049433617382e500de16dc8664eb78b923ada893d12d21b5447e0b680d1034543ee1438a24a1f317fc2fe8b5ea1eb126474450f38bfe17f456d50018ef24002878d11f07cd43b60c38998a1bf17fc74b50cd8c6e0c0c77482e70c1b09cc31543af82720bc434383af0c3a188c30690cd1dd13b861718ee10b7d436e31b83030c59436619a83b2a19f173415384d90b7d42f624c89051cd142c62fe91aa9feb15542b08a149f0b15548db4bd597aa15642ad89f497ab28942b38b0a96b715548d749ab89e6454c27d49a783860ab24ccc0b9031a3ba2455c56921e91a1e2e6856919c5088e11180be8793072487141bd87461a1c19a81bd203a22ac1aa83b30792102c8a19133134e2b82455c3470b922c9450d85610c8f44a445141bd8d0e0cd41a385c900e20bc480e8355224a46bc1db83b30272192c30480bd08163ba44558213037a450c17d90fb0a52191c89490f9144a23de0e182b08c8f28045638b33050e45ec32347398bfe459a375c6c7062d1a1e1d18687203a23dc5ea91af079226644d387390dd61bfc8228ad0934f436c4f98415219e28324ccd01d11ee2f541d183c9235e26644d3828713562d6c4de49ab9356105422e853b21791bc68cf8152879346bc5008aeb135e2b1c1e482871f0a1bc25ead01d0ad23fd45ea90b10ac244cc5124bd597aa43645128ae121b70a1c86d50d988ba46a2814c5710b0d2f562b48a01158e2ccc14390290a5e436247bd01d164a286c56e8561050e23dc8788b6b16b718cc803914305f60c242058cb1048a15ec0e0853d09ed23de2e485691fea2dac87a8b670a5e17442f3876f0d4e4674371473993ca2ae41e4c41500f20f22343c2f10d0e123409c84810b7216f476984f90ad21822343d01d0b920e8c76688f70d0e0ed41db91af017a02ac1ff840b00460d0c14b90ed22862be43bf870f0e7217245ad917b21e52be62ff8a1515b62be4143841517a92d6e5008b1d158e2bac59785ff050e105429790348d0f23dc80e82f10ad23fd434390b10ac2285451289e508ba2d6c1dc834309e613e429481c1053e1f5a5adc0bd1cda0a2c89e46878ad23fd447b85c907461a1c8d08b5e8d0f15a486f845d23762d6c2ca859f0d0e17a25add1270ba21df45ad51bb88ba17242ff91b9885a231286fc5c907462c742ff877f0e1e437a47bd01d0b920e8c5928b5514362b742ff8561050e1dfc3878ff3024240742e487631dca2b741788e9705f623dc1724473891a192c23985690f7946de2b08a24a1b343d45974edb8bc23b6a814c5c9062e436481486c6a36b089415851b38d4e1c228d8c7130e163b7a8d7c55f0ac227ca7facebb1fe945863858712a28718cc8a14ff58c661774803862906123fd280ec2ed203a18dc8b051ad8ac2157451051ab8ba6449a5accadb142a2d6414381c9048946a684285950b4232d23dfce7d0ede16943df51a78b361e028d2c5630f0946862ff91a0a347072489d51a18efe1c3c39c519f8b921a143458ee50c0a46762d082aea33744e450b519985d20b941388212a10b170c8425197853e32d28cac5c32011464e6fd81eb18e1464617d82e6a31f3cfc2f4422f853e08bc0a8518d838a448a842d1270ec6166c842518b88ae2c528c4c5c92275461e2e48b291ace27fa868d0d1042546162db8522a30710c44fb46478c8e179a8c0c431162d45fe7348a56a2fb1cdc864517b8ba2174c5a65179838e091239ccb6b16a239a45af43f78fda0fdc39c5177885a45d62158b3c9e0f124c78351738b8e1b8a8b8ceb90fd9434626c90d0a27b01c41d1876f0ef21c443678ff30622048489e516f8692423a8b6cf1f0a4545ae2ad8784a2d304840fe82e8a2cf10b48475165853e1d944465163801e3a9a6b3c1c922451a8606c8d668c1318543508217081618227fbc1fd1fed458618187f4a2bf362c21f515d8856190a09ec13d061612042da862ca2b71cf43b65159853e176432151578aae156c4e648e789f613d41ad88e6a2ab22e415847bd85e2122c09f83ad0272192c24085b90b7a3b4c17284f904e20d6c1098223002a1ef28a9c5bb1da545463678f5ca16b42d4822514f88fa16fa847c5c7211d452e2e3914b0f0945360e485258a4a39b289fc2f1027244fa111c0850445452e38190aea293362c85751478e0a19dc08f514582121c1433b811aa28717743145141807a0262325c48d05e2192a661c341198527c62ab89f09007156c2ac89c288e7200c41f847305e204e4111513f890216bc30d513d85f63ba289dd0310c0944e60e482b0a26f102c05f4b05960a15942b189f2960b28842b38b0493e3156c2ac89f0a26b16d42404803803e0084401513388ba1662898c03d0125231e39c873b0d5e1c0c46382aca1f343e42cc50f1a1ee16662cc90f0a25f114457b48c78b4e10f22a8c8c70aa104fe21a813f0901411e0e39046a25b16dc444512b80e60942894c6ad0d5e1c0c302859f0879449e2e49008a1c31564870510da21a2d92892c33b080e0eca1cbc3970072)))) (q (q (ReplayFast.packedGroup 6 0x7c8e94209885620a20dec1bd0412296c104861f037a083c178848d027232cc2e68cb50c6628dc52b86870c36176c5f884971386291c20a89c5050e29842fe855b1e0612cc2c887270e521c2c324844b1cd6162c1af852909fe15c48728a5e8413083c4e18209037a29fc4e585c714ce10ac401c88717a10826107916b037a200c4e882f10c3e123410785610b8e17345298633082a29b430d845104122fc2401c20f100645ae31986869007083c30f81bd1006270e227903490070bc424685cd0c66186c5f884971006270c4e38415085612cc393870b217b3b7c48a4803900617f42e38bd11e061c0c8228415149140d62a1887097e3123409c860909052f462fe916a8c3f187c5e846cb8c921b2a5e8c1bd05e22d6c10791c717a229fc5388a4d14b610b42e390ed139618cc51e828723fd2f4687691c716b62f4452989d114c2290c20a82870b8e1b8c81a8fb50e4a14a42b888712286113c8ea4bd1a39a471c85e8a59146e27145238287074a10548bf8bf117a2421c07080bd052d42f631985dd238e2d6c2e390bd1496272451d84151f6a15c42b9885d14ea1fc626a87f0a17b171c8e38b5b217a28d48a889c2a17b10b42e383a5082a4824903854310e242f44e352098a8621c451c90bd889e42f2903cfb51d1248162b89203892e450a900c411095947f624b91fca3ff1b8c74486c7092e0c448fec2fb200d47ee07981129573171c22f8f0293e727cc8a88ab88e471c8c2594f0b8bc218aa4a7c57105f62172237c5ff074a105423790bd092e253c8a185711f692ad68b08e6893db0e8c785490593da454455a446f920a11ba8a8d1510c0947e61428586a37b0a1c3ae4fb5850e4272239c70f08e106f617881bd23f218ec34391fb0272123423991fd233246f40068fb4a3fb123409c82f10b7a0aa424284090766003c8e9c10123a547ee0de91f905e243b23abc139091a0bc43ab51f9841e47de2a191eea3eb125c8f9c2fb223147c618b828713f1362e58e829f1676362c82251ef85861e728f6cae323d2255a01fc03f02d947ae58a896d23d310c424c8edea3cf172430286af11ee27b2870c3a50b9217f43bf87450f0a1c5c30286af09a643842a585712286217424b82fb08de3a5c2d3821d05593b661ac84f28f7b003400f87bc9c330d1c8474b01803e008c21b49ef996a04e487649ab892e446241fc5c923b91d5e2de8435233200343de44e58e7a1d5a1adc2830b0d085e0e08232841f0d6c5ad81bd2102083c52a8a6315022a3420a85fd1da23c0a107c9ef06b606f48408b5b1602433422e820f092e085c2fe906a842f3b64529420f85e204e4246848109ca1fcc24184290866085c304883f016e26ac1078529068e3862866ca6114ae17f47794ed9882a175476c4b0186b606f453f85fd14b642045ad8b00996b0c0c86641bd86b632d45ea8f0706b627bc09c8cb517aa479c24685c923d247ac20a8b5108a206f4104c497041106f60de8482a3d72f547838b0aa3d32f547838b32841312cc39286fd0411479e65a835b17aa3c1c5b551bb88120eca65ac35b196a470c22e91baa3872d6c8dd84571e0e2c528ddcb5b235132d61ad8b5b196a46a42298b431e0f17f48ce4cb58baa2c3c14f8cb520b6259a239c139091a11cc24149ef86b627bc84088031e0e29e48d7ca59238e478c5324f0793de3c1c531835b14aa2a04840842d151a470c7444f0786b627bc84091af238e3c1c8dd917ea3ab125c25951bb88ba200c8e3906aa2ff200c52383a50f0a1c5c8bf4f079006471c7838a60a35f296c40191c71603478c53349ab960226ac15382a906b127be1ad89ef21f22f548ce49ef86b627bc5ad91af237611748ea8b5b0b92285414f90010d5e269a8ddcb5b0b9247448ee89f8a35f2d5458c85c923c62cd24f7c35b13de46ba31fc63f0da60d324f7d1bb13dd47960e084f6a3b7135427b49ef93de476a8f1c5d31759478624b862ca3bf17fc84251dd8ec63b9447b51afa35e476e2ff919ca34311bc8d08474a3b3125c23751d58bfa42128ddc45d0bfe46ec2a985d523a9475e24b90daa3ab10b42e4829f0bd21dbc35386fd0eca0ab47f184cd21dd3b6676c85e8a35f46bc2b38559140146be575855b13d1200e40191af13a1474e0b680d101293b4e2168e7096ab17fc2fe8b54960332cc76984f48b37400435782ad0b42166c80449ef960215642ad89ee96032c042b38a1aa3a317fc2fe8b1ca0bf124c2b4808b20bd46de142822a9c33386421c4cb38b7613648cc47bd820246da1d7cb57085a2c9a1adc687092615a4178861f02721ef431182e505ce16f42dd82a900de12141d7808b06b632cc0b64999815a26628a9c3ad07bd1ef62b487bd0f81187e1aa861ea1e310ac84750d1a25a0b8a867c06d00364662783c45d20d53bde06f8f068c3f1a1c24985690c6e3bdc878861f010a02cc0d1461f8d0e124c2b482f121e2433c035808b0b6e187c10782e2a19f124c2b490f123a201ac04590cf22a5083e86880b5041e454a8e8c2f10b7216f421b84f9026a3b4a77bc023001e135c77b50ed8bba0c0c86d885d082212b405690eca383126485e84b3074a1c9c38591c0a39f3d7c24c8904a39b0ed48e5c4090816450a8e0ca6d127247042188edea34304848d051c989a615cc2a651c78bfe17f453b51c581720c2c77451c38932) (q (ReplayFast.packedGroup 6 0x29fc0e488ed053e091472e82fb16ce21742bc8ee9105304c43de420f9052021418a8add010a0c5450d82f1050e04e453f81c90446083c8c882448e3b028438e849c8467155c2fe85c504662f0a58ec5570a6e0a2c5d3882e86231cec39986cf0eb20c444a785868eaf072414f8e94862b0bc43ab90ed06292c1637e90ae95f317f48c44adb85e2007c89e4a118c861cc441747bd8c66401c51a84ac862b02142e285fd0aae13443ab87bd062a272c5088a07085a2b363a08762862b021418a8abf8a5247ba18ac5570bfa17146b3831514791ef62e28b1914b62c3c3de84310bb60a7c76547bda27227ea3abc13905e232d43ab84d10bfa1714042848d02720bc43de829d041e0b9c17d82af0d4a1a9c363831315822b342ed915c8eaf123409c84d10bfa17140428a5b0eae299c3de8933201e176c084842b08aa0a7424b876513e71c2422649ef8a8221c23a0c29f0bb61d024a6c29f0bb6444a3dbc5370f6d240620a8f02854f0a2c29b858684670e8c14385c50c0a1a8c11980731cce1da439b89010a8e0d1c1538fb492370a7415649058b8a1b8a46ac4d10a991f360e387cc917315548d648258bfa45c2042c2f113de02123e6c2b1117220ba3c0c5ff0bfa2852365c29f0d1b072430fc781105d0c5614390690dc60bec3ac902910b90b7636583148567076434642a788260f82107c2a705ba187a042c085041e18cc2e58ce30aa606f463e844f056617fc2fe882502721f344c08b59167647f46c14825856616842cf844f05e2459c24981bd0f7a25342de900f092e12ac0d184b501521c9477486fd05f610ec41242b3889e17242a981bd11aa253409089f3120a1e143b186050cea1c0c77286cf0fa20acc4bf82b10392246a159c31302360acc15749058b9246e448249f393e617243c286050e561b3c18b91f1050e39aa4f9ccb3157d2536178916709261ef41548b0491ab17242a98757201e125c1804825904a0c4c82782ae904b2b0c4ef8abd0392253415886738d4e19ca042c085037a2a142e2820f0c66172c6718a4313a20a1c2a9893914da298418b842b0d8e1b24371870b238e3b7c3ab8497201d1f3658a91d116562b6c58e43699d0e3d7a1afc4d30bb215cc1a2c1d90a11021646a8131027201b4107863306be021416f834506d10d7e31980bd1d01021646a81390c66172c41281bd041e338c2a985fd18fa113c57c85c7026a044c0908085146a0bec161879d0a5215041af81e1085a27cc52087cd03b215cc2088e028f9b28e43e68928946b18cc42e8411200d27ce2fe89f320d2271a4f9c4991ebe1c4c38b870b17a242f2412c319104a126440f4085826204e451a813500da18cc2e584ad1cd2401c042834f06ae10dc76d4085826201b424982f113e602148374e8186120da62569006868b0aa415391cb068a0d3c1ab8ebe868b106405b85bb0b7a124c1f0808b225a0da41a24e69895a15ec8a142238926362c17890cf23320ba4172800d002a007c138830b0445362e25483ad090523562fe86330b96083c671849305e2459c63e844f0f7a0aa446a8b05a38a124c88f81a31e6204040b180ab001e0d5c1dc83e095f3297452c8a5715b7171489048d585e2124c3de829d0b7a459c2a9900f092e12ac0d180a91dd20bec46a892d14ae28dc08483130bb63bfa3dec2f10f7a466251ac5dd0b9628d255cd16108992536778894c810b02141f04a35946a450c55bc409095928d62058cc3077127ce20c911093e33fcc481854a93d710f480c87ec93bb07243e14829837a18cc2e582f1091a20a2482ca3b21e64672443c3a506923f8c86e870102421d2c7fb82e8841f0bc44f7820e8897071c1e6c29f1cb90d7e539918d1391083e1af844b079a17f41078b1c905315bc30d43cd88960d7c0de863305e223142e5856f0c3612341e6444b86be18cc0de85dd05e2112c438844f041e20a46c58a769053171c46285fd10521e148f38703110e25fc8a58b36910f0d2421f482994e6299452585f9869243c2107c2f1027212343ab820f201e12148cc84a909560aa41d99115223d112e2e388c50b9615bc16182930c3617e4246838f0712112c56d8a1515f24542225c5c70bfa221c4828349082a390a1afc1bd118a17fc1af844b10e220a459591eb0b8a1c1c3bf48299052113c2ff88c5074a27742e4877f0dc61d8c38787251dca39a473591391621277652e8a570b8a10c487a4829948e2bac4f491ed0b921c345e8444b8bfe18cc46285dd0a52150416185f9089e112c4ee85c910522b1c8a88a00905317242ff8829230e1b8c87087251cd527762348a57082a4702414cac3146e277c2e28d6686bf23141af882910e123164f88b049053113c216846f8b8e17fc462435f8c66177429490b3058617e422789dd06be177431982c30bf2113c21685c7105211bc2ff8415157127762e385ff13e627742e385ff224227aa4eecab713ba359c51a4e6b93ee126425a4cb3929a2af42188cb2910f171c4434ab3a3320ba400f8ab293d7171c8a889ea996712648d88f5e97e30cf41b64ab3804610dc0dd4a138b8a448a1afc4150bfe0d7c2ff8ab889d7406427549c38bfa171c75c8e80910f284c8a88ad690530d241fb446f88de247a30fc85d04e6084a1e6cb1b13f20f3455f444b956627a457383cd8b8a45421afc98f12460d241e6420f801a) (ReplayFast.packedGroup 6 0x8c4090847108ea125c1d1862d0c520c242b882330c1e107c248815707c908ce0988491129a16fc26684e9068e108c484823310f108c630480850c6a0bc486782e523320ba40cb8ab306120c2c00a81fd20b2183c20d8231094a01cc314840b1d5d200e17880850b9622e48678adb0c122acc4a685bf099a200c47a842d230523d609085ff0c6a1714248877f0e1e11c424b90ca900717fc2e281c90ed21cdc55f84e68b370fdc30485c5100606f487c859a90071824042863515b60bc486785c50b963fd4559894d13ca16fc17d84cd16b217f440189f9140a0a7c2ed8f8e900717146b385290fd3119443843f7810a27242ff87e903320fda3f4c5dd0bc22a344e989df15150fde4e485c507ee298c54689d3141a200a1fbc609010a18d456d82f1219e172c55988b9024204c44a689e50b7e0c2426688f513a227143f4842d142a273c295857307ee2b1c4f848f585e2021431a85cb219e2b6c3048ab3129a279418482fb0b7e17fc47a8abc958f0d1c1d1842291eb005400b804f00aa23d426e4abd85e222e486785c5142a41a452189df148128560428a15142f12943dd4a158c6a18a42bb87ba941b10b48c048f588ca107c47a49c98c12021431a8adb05e2433c53c8a7722ae471c2e585dd1566253450689c90b8a454451d4a0d86062796770862a93c317742f090f916be285c5ae89df8a5615cc1b4494d826218d417885b5086e005c19b834108461836184860d05c5108e248841b02ae0f8220dc423083602fa304c0850c6a0bc486784910272128c1729199027a1f0489f8309002a18240cb8d8b017d240e4818e70911b170c779482f8aae39923c0d14d14291dc62e290010d5e0ab40e4878121091d5e8d384e6875f0ebc273422388ae11744fb41bd8aca155c5124085844606f43ab8a19010a2c845b1855b0bfa170c8f18b3e8eaf021411181bd0eae1dc451085fd0b8620bc5044771810a06f4111875708ba1dc2417c8b923c51dc63b88a8516921f5e2e991968ee3170c2fe855b20d51d5e52e85c3165617f44fe855b23b9021611181bd010a2a1c5118b6f0e2317f42ad919c8def3d5420b459b8d52466a292d13914a90ebe39b8ea286d315942e286e30efe448c3ac87450b0e087446a42238a4a0bc41118cb502720da45aa85c5075e17542cd8b4314ce2cd42ab84d1053e3cda2cdc22306d20bc465a81390a4a0ebc229842b0b362d542e2871109a2286c2b290848b37149411182f1196a04e41b483af08a6175453f89cb0aae071441743af96aa171404281bd16d62d1454083af11722af2292c2f1044632d409c836916aa17140428b25164e27ec5878b1909a21754218875714b50da611182f1196a04e4292836908ba1bdc2cd8771141a2cec2b291de8ee317f42ab90848e2317548b2459b88ba0bc465a81390242174c7fd859b0aca155c50a459b8b8a42c450a81c90b351bde22e82f1196a04e409083030c6e17148e385d50dee271c5368a650aca1344216888d0e221d1c3b28471053a125c171862f03fa15c42a646f788ba25321b4c52504460bc465a81390242171404281bd21f21bdc45c83692346283a1b4c42b21f2171456684d106d22d7a37bca6f14f23bb47af452584460bc465a8139024217143eb85250dee47443eb85c51de617148d189f68def296452b84571ebe1c4c3b88e6c8a4b0bc465a813923a202145638b168447088c04286f713be278429285fd0aae2792292ca1b16860724229852493cb17143b191e31dca44e450349e18446021437b89df0b8a29fc53385fd0aae478a4efc5c5010a2dac50e8a810a6e359a37bcb25164e27ec52d8b0f0fae39a2111c1bd11721bdc111845d235211747328a6d129b39b43b784e18dfa4112111c6f70b8a021411190f9129a1d8c77284e108a244e450744e18b8a021487c894d0ec63b948cd89df0e72138415849df8b8a43e43b18ee5233610b415887410392283a4a6c5c513a629bc5468bd10e064112111c9e10dee0214178813904462534122ca2521f60a7c0e4824513be0ab24a6c0850dee088c2e285fd09a21d8c77282b10392253450742238b8a29bc7688a8d0bb610ac2fe84d1211e3a141a4829d044629524f0c1bd11721bdc569845d0b8a399c63389e113ca174c21585fd09a20a7c29a8c2698cf072429a85d518cd399e5218e658baa17f47324ad38dee17140428ad315c2291421585fd0aae2af62688acc8faf15942ab8a008def021437b8abd0fae399a734c1c909a214d42e98e7c9ccf47442e28add08ae295c58a89f70a6a359a56ec5c521d51f5e0de88b9010a1bdc55e85c5219a470c111829d15ba14d487587d70bfa072450042238272088a55ec5c505e22c5c5018b3314c615942fe81c9158e0a1c55e4ac7824204e41b48b1e957b091415889df85f61aac173869f03fa08aa37bcac9157a28dc4ef8ac70dee174c0e48565105f14d42f28e7b105d39962e29008996711842298972974f45a47384add88c6258a55cc5c51d0d1a462ed869091db362421e447388e61a92348c1090d211f0e0ca80be8d232ae4238420f8e761a447324085841e02140de8b21041e02140de8a1916c6156c2fe85c70ec63b9447b8a7a862b0abc8d9844c841f021418a8a7f143607242b2820f16aa0a7c2e287c2841f083c17881391969083e042831515ba286c1788287041e))) (q (q (ReplayFast.packedGroup 6 0xaf615d82bd09c21f5e18c86330f16125c31685338166029442d44e1875e202c29983af02121f1c40587d709c1202e22b84590f8d14ce15e8051059235ea270c2bd075e014c028879708b204246b08d7b059221c42a08e52857b176c15d83af016a02cc23383190c66125c3168dbd02120af440c8533061a202c27086b28a670aec05980a521b6068a15ecdbd021218cc15d8319092e18b417d85db053e0af429986b29b7b36f41d74db99b723cea6dec7a1216a1e5a6dccd892089202e31b862d21b60bec40582a5057936be17d91e0878f157c1e34cf38a86074c14c89788c4b16dc2da8139201e0bc431242bb85761eba458d1970f2d17a60938f5e85770aec1d785e9116120de80e847e8bd317a422b84630f4d17a62e791968a671a9c451450b85420b5215dc81f075e36bc45884970c6e115c2e785e90eea1db43a186b1057633cc2f088370b9e0afc15c85a505f618bc2b885330a110aee2e785e1106e125c22481d908ae17a43b686b10eea1d0c28582fb0606202c15282ba8a1718dc31785710a66142a6d7c5cf11620ebc40f84570bd2115c79f4cf38bc2394a458c5dd119a22c40288013000e1f1c080846711f3042467948ef88ba463a474d0650bcd239630082a10c8523867ff85e491430a9417e82ba905723540e081fd04910ebe472882b1b5e23bc45083af0a7e23842ae88e909a217547cb48a18bc223921d7cdaf11de14ec41588e500aa014c2918db9099a238447c81c711420eba6d7c82b11ca01540288007002a0c64462854111c2074c29b81c71ab636bc6eb48c589aa015402988c491cb239405b80b50af5239647288ef24060c62472c53b1b7a23942e888170eea1d0c6e28de911ca142426988e89b7b014c02a85210a7e23842ae90fd099a17546de4dc58ae623a26decf97105522c645088b108a223ba6ddc48f2195194e1f78652905f023c41742318aae08c26c5c48b1b1523562ab88d48fdb155c3f6402d818a00b2669c63319a51dc6246877089b315ac26c4d678b92446a3f8c5c9207d11b62ff846c8dd70bd482643e38bbe1fc21f0c3e30c2a0f82113cd670c06089c84586ea9acf1b8c3b186c71dca46d418b428d851e0a3405f4cd7987a42ba669c5dd0c5209e48034cc78b0a41942e9845b0bc933162f085790c5532d67828c859dce3cea633c62b04e6183417380f50285309e0cd8ba28fc31f842f34bd1875a11fa5d6c26d20f52e8e1838305017d2d762aa855f16150f9e035807107cd2d66036807109092d562da85b701f10256067809489b313640e584f4967b05f40a3422b83fe08aa58ec06d00de0ba258accc51b8a087c6dd4afb95f6385c66b82211b8d2bee57d821d044a334a57dccc7043e36f23b8c1370ee12b760ff82d295b701142794ad3805e39da566c185028d2b1e00f8fec957b321470681eb1c692ae60ec8b22956709c410c49dd93ba274a103c547040d285e2e49080942b09d40ee412f825e05fc07c4a11941a45d458f4133826612024bcc979186e373c6d341f9838607e24fcc1c31e7127de07985be93bb28cc0ff8a8c92f327744bc49f19bce11246ae49e584ee07724f0c137090927760f881e51891273e63a89c99c5207ac70049998b923fc24bccde31b9e317a4a6c04302012466248910e921303ac07685be91eb0b0c2fb48c58a7a177c291475d8eba378c0f78c5e905f124c7ee47818be6390a3b8c43509011d760f681f718911b2e2e18bac8d530a2c3ae4609851629122fcc433076506f60de8199010911c6136862a848b10341cf41bd848a06f445c84710bf2114c23089188bf327dc22d891688e317e423884d1162a116c4b6447188e2295c0e48ba28bf3114c2308979125e14d436544718ba6116c49681c921a50f4e1e9861a848b06f412288c50ee1091645c81bd0b8a0bc44628471151a2b8489c86af048a04e487c860488e302142fe841f010a18d422785c509220bc426584970bf2129425181970d52283455c84710242182414e89dd11e9182617291990c120ba23b8ca03141e115449246a9963e2cf422a8982872f0e7c1cb8ea68c13005482c42c1942e132a118c4d10a9506f60de82310d520a7445c878105821dc42ff860913a11e062de888701091aa641781bc8c1317142b2906a85831e0453b42318c1222e40de82c10b8a08c2160d1d115b908c68358e6d0b3e3ffa0dec23105820a742de8085110e06f447a90f9055e06f42e286a891eb43e42e28a79151a29bc50684d11eed0b0604285b7033218e423282c0918b08cc04248878946403a401c1c516391a460e289c48bf30bc409889988847177c211459b89a217140e4829f142114962188690884718e423283f78a8217d21f2c2f1061604c4172423388ca31f2118c23105e20f9411983f71406289444389f487ef0f941188233141a17fc46285c505e2108c26883f70c0a1d8c357859b110e14922cdca0d0bfe1d0458b4423966645bc58543f787ca08c411982f114c6221c52a43e584622314304823321f22c7c59e85f915f508ce1788085092215bc88742318c120fdc11885dd13c2283430485dd21f206f42e785c504662894268903e8467171430485dd21f206f48d14231810a06641fb859b0bfe200c0de82311406283c8a58924846317fc0de85c50efe1c3c3b4869f0e6e283430480850c6a2b6c17890cf0392) (ReplayFast.packedGroup 6 0x28c0578202824701dc0918863024a02c405780ad0022028c29482038f2a0b14100c299139104961818c2a8247243403b81f503de02bc00d8f1f059e1f9c03b8049015e02b4035806100da0bac092852107ea0cc4320820104060464186887d05fa332c6c780c3004e048a320c01900de368c7d58d0c8a4301c400c8dad1f56345a092c0191b563eac68a41238246049432042eb809201c4035806100de01b46fc8cc91b1a37dc6f080c3004e048c09283f5066208041018640814315a41aa83e680ef2afc2948f5f00ee424c050805906063162050d0a300ef31bc55f807705d614843c7830301411e3e035806f0ad63cda050c009003614a40e780a123de2022290c0af015a016418642eb957e02bc00d85291e3e3d12050c06b00de0206600808117fa08746014081843e088461a4077957e01c4035806100de01b42948f7718de2dfc3c7890d10fa0bac29090a710c630bc17e8c2d18b6301c63d8c61183e08040ff8203018a0fd4198817101ca02040508641074a3c7403b812a8a4302bc037806d05ce148430b8f8285d72afc48685fd10fa02bc037801b00da14a448381dd16ea312c43182eb05ce316442285bb0c2e202427a855b038244ea625cc2f05fa140c6254b7f957e02bc00d85290bba2dfc26a916c96ff217405880af0af52dd65bf850316e930be037806d18ba31e46174f839e22304a7bbc06b00de30ac03a856b05e609327afc0a3002202b405880af0f2a3d1626a85e10a452afe6378abe9e6f0bbc1264ea1815e02b403a830c98e716dc85f45218a4201bc03682eb1d424612637c0a300123a9a615c06f00da30ca55fcc2b157e315a62cc06f00da0bbc1734abf80de01b4294879d157e0464619c2ed05cd30ae2948f370f3a2434038806f18b231bc615854718ed30ae79b807118de01b461585290f3a189c6198c7311bd3cde161830302310d9e1b38f83199d315e29b88fe986701c40368f37090530066008c33044a315a79bc0b10146007400484890916109c1ae839a98f30b4463c4eaf80e201ac3cc88df074a225c20f8eae91cf15a447342ab8046008415547cd8ad213ca293c4d50a4d1d062ac85fd0b9210c41d287410e92152a29cc5570f9910fe29c843e9e630eb4250847e9ddb17347764f2586921fb277fceff14c53c1629a852f15053bfe1a48a548b2f158c2cb46918d22297275ec1c71d793bce54381c513a53bc653d81c5139528660e381c314313bb611f81d09dd32f7c36a8bdc842f085c4c34ee19f0e138276dc08704a11b4e36c86d29d3f3a7c27040cf873a0e7c0678e5f87b63f9a70cc55d0abe2bc2412c55710491f862ea87e09bdf24ec0e48990934f172c1638bda931311844ba40cf81aa033c1cf43458bb20d124bece011afe0adc72041f99e8a07e24b9c18302fa449a1d7c73d0d49085e4c48217130a14dc1d787cd126525663008e96905709ec41545279c6a149a48dc1c5184911de1a0847707711ece181832a8f031e0472f451f841a3b2221fc1c70b2d0ebe10b855d1309085e455853f09aa17844ac855f075e085c4c5853b12660b24883829f1c521dbc3ba86a70c92269c2c3891d0ae213647a5851e842f0ebc4ac855f0a7e135481a83e3089e25cc2b88967085626242fe843f0f6624742e3908f0ed20d1c1e2869f042e13da3d9c9730856113c26a856b1c3213ca21fc5c721390ebe4ac84d5075e1ecc29f855f0b9a1784142891d0ad613642798c1306b20d1c0e0896712662d3c6f7843f0e0a1bfc357891b12fa3b2e2ff8762923710d448d85be9bdf113c4388cb3131536d62b584f49887035c0cf43e38c660f8c42e4bad88222eb2604cdb51812310a6dacdb503d6079c6e54db59b6a07c46f74c218092012c0268c209c5f0fbc1f98e2e9d7f008c00d8015001a0bc48684eb9891212440a140958c2a18641264033806602524ebc9d7038e26fa427c431109d3a8e8a782e8902f175440b4b4f8b8e17244964b318ad213ea4cacb4f132a11545984e958af610443164e8784e60862450c5d903b22282740ce811ba638a40f28e009d033a040f981e91bc53a066df81ed1b4d39f631b8ba30c5939ee06f84ca96db14ec5b64e77838607145434b6d8a6e14c45b647958f2a02fa086c0e5021939c6072812a98e711ac6394e6b88d2102467b4d4f9a9e11246a34e698c4e43f2733c07912490b5615282d49ccb062c08a4e5380ce019465c4e399bee0adc71c4e4389aa14f427a4e35836a09bc78f4e179e2200dc0548ea681e720640f080f31fa50cee203833b06d9383619a91ba8f7f122425184808eaf09dc0f045978f7e165c3ab47bf8f7e179a6f4c49711dd0d0e2dc8481090a0d0c8dd4de7a28e10fa6ebc45f124920ae26887370e9620ac2734dcf8c7211942fa4dc590e2113c37183010d8e125c8f983129393015c3ae89c89b7b141c2808e4a9b0f082c0424d6182fa01b406f8f24840b05f40a0416982d605a2040c33107ea013403481710cd2198437386930cae0e9c102812701012e962b6829290b7056c0a148199e12077a405c36d0046077a3ebc3f91f7114ce1f784451f7113861fa833106c10af61e08fca81df03bc5d242bb89c20ebc15e87a7057623342318d7d08ce34d2270c2c905770af415d83190c66125c31684e11afa1f5c299879c8faf014c2f985411b0e3442270c2bb0fad)) (q (ReplayFast.packedGroup 6 0x325c06d8bfb0802008400580130032312c5c3867d034e324c18e830d0bc244b40f781e7194a323428785bf01ee0a4c1779096834f036c0d3467d84d638f22bfc401003e146c28a8f4b0afd036e04e8c89003e036c64b82b7191e3c7c1bd8c01193d036e20080130032312c1b5838101b6329405f827904d61a82200c02106da0274644800501c6007c05e83eb081a101c20081dd1946327464f8c8f02f201a4637867d1e4607a45fd8c5d20c519f62008c9f18de0274644804b07d610346518179000a101c64e80690cbe1934084844319420dc41bf8c991ed62fea16cc26903b50a3e1dc8c9c84c7324c0d3c1eb17f5027e00980191896030463780bf080a327a04ecc4b022900a610c8d3d04250016129801f1e3e094c010800b002600646258c8f04c2095c12d8c97192632440028c3717f600a489682e105b2425c0f38c8c8053323c12b8c9318960064129800504c2325c00980bf04b6324400f8edd051e0c32002cc8f04c6329c2058c9d081e326c19884111946096c64882571926098464b809f013a094c071801f0426086411a82cf05c2323464581a7199e19f4002802918ad31d61f982650cc52f265e48c9684bf09b4799424183da324a11ec241047a13240d1420784be081a639c26d0af515fe6498ca50afe329a625cc4b191e05fc0c08c2f191131be0658c5698c307646474c5d86fa07bc6524c5b86f2326a0ddc1bb043131660648c5783d22fea625c0b91e3e00340538ea717f6029c05c8f1f035a32340f88c9305322fec64a81f1064e324a60fcf1f191d2e8611a829497133d0464643a987da0cbc1d446a19742329a0f4c1e9171232947c98c8d03e61a846494ba18afe324a0f4cc8f171232945d08ca7180e07a46494c0797122f0a5d0cc8f1742307c6494ba184da035c601829897132e846538c07192a2e246494c3189fa09bc6488269192609dc653804b18621b742bf8ca50a2a0d9464d4c0184d2324c13b8c00987309a41358c8f185f0adc64b49f781e227da06dc0db193e03646498381185d30de02780d9017d30c6033825d0cc530be2c18ca48d7705e40ba86ba985b04446444c07980e323c60fcf9303ca3232603cba1194e09dc28981dd001a3aa25d0cf0d1912301c5d08c92980f307c1348c06983f323c64a82b7064e3ef464b4c09817a301e7ab8c03864e3252600c581194d2ff62c08c9e979305dc0b986ba88ef102423b46bb8d7632225e1c57f194907b60f681eb194a2fec5d0c5810726327a5bfc1f119191aee7ef8c8a8a2305bc08a41e983d23b3c646450b8d76142a286c5110a192aa62fe8aa896eb2dd4110821d19592dd6654821f1aa92c7624980fe826712340994aa98bfe18045544abfa0da35024e7c9cf1a920f0464f49cf878a0ef464e48c9881e23224e4c5cd1d052326464851b00460db24acc46717c12436022835c8ca3030c32849078b960b345c648ff8b96442a479c5cb11bf0b345cb48d1881e0db245ac5cb059a2dea001c00306c121f64298dd31c02079c63a485390a607bc0f48c3690a7369c0fa8c488ebb1d744e747fb8722080a091cc7f024630540f58d1c81eb03d40a04123824607b460642039812214c10187fb1812214c1018c3490a730240f981f503d2311a3fdc1ed18611f9e17a80fe8f07010c7b146cb86de13ca243c5d30d950bae20a84b8816310ac229843a80ef12447d440118a76004203ac2a10ff50046008807500ee01c403688b50fce02c417588df0916120a175c011116a0bac008885318ad0bae008890d0bfa01d447985c708262344175845109321e0a058c90d016200741b688970ab217f447980b1014601c40368427082a21f446f848709062344214861508a2423c1a383490efa23fa43ec071074a398c24c88d08fcf01dc058801d0fce0db2429c07100d60d541f047e78022243445a80750fce125c2fe88f30b8e0bac45588d1112e11443c947e78022315a320c01d003210da008c07701620074008836c824707bc0fb8d0e8023004400e800900da14a432088570246046418f91aa8f1f41142e3902e8c8301d48b345498442087c67e407580ee02c400e807508460db2236c2ed16390a5e2e28bc2840315b474840758c8201dc0568019121a2344088820103321f9c3cc88df052e0bec61580750a9211b214bc1990fce10c414b830310c601d409382d50a923bbc23a45499d5e0e94429446d80e201b44318119024e367a14bc06d1856218c08c8d9c8403243443e85db015e00440518071003a002403685e10c6a1e6446f878f0c56146c10082fd10c631648d58809052e185c1438eaf1ad9080643e82eb015e028c038806f00da08044048297050e35ac7088d9b1c5637945e482b50a9211b2100cc590402218a3c7c87d0bfa0bac05780ad05f60c3442285c90f1e0bbc74b827b1871214e2b688968f1f21142e481251011190603b80b1003a0db2290c5b70b761472175c5551219080642286010b9201ac037895910a609ec0e08246824b1584834412385e60bb403a407780ee048c10081250585080600880ad0162028c0578795024a14a405780a30401049629481250232215c02c420383de07dc0fa8da4824702c405780ad0022028c037806d0a52048c101819905d6218c0428ec90f2a31cc5d042eb921a17f403b81f50aaa162442242038a5201dc00880ad0162) (ReplayFast.packedGroup 6 0x118e084846286bf14c41af485b874a240c2a547ef899e0eaa333c6670c591ece78489e48e43175438fc5c31e911aee181866721b5088e11186bb08ba375a340c1c70d011b9e31b82ed0f651b8630082a50ec91aee22f86ba8d871d6c39a83448d77150c2a0891f1242112c48a42238446150c2a089fd13fe133c4e286a1838e455434d42238446280a34bc8e90b091a062e487690c0a1cdc35786808d2715940e487330d4e1a063f784e68cfb144c3ab46738bc212942bb86288cd30d5459846678c6e0cac5d6862a8c8b01cc5ba8d53044a3592081c00d020515fe0548fc08aeb034404b45218bc218b228eceb30c5914460ff81e88a1f0d244f540e981d2050a24fc03b0125118e08d8673114508f62d5823c887f18048ca4409882a1612200c5c91d2d0fae1818a3487570d2445d43678aba10fa134d05b04d211842318b0e85b301c40298277226d0a3e038840920f109a682d8269168909be20f81a484d3416c22f8b16840f081c4c5896f08a225ea131c187156d096e69a8ced022e3042103c2071966259a103c45d12c507b62978a8883d315548e441ab8ad613e20bdc0e51e3104b62158349087103e61f8817b0cbd03de13c907e813b03a442d400187e2031c1df846b02561a0478e86e70cb60e9c000807c800b027464980dd000902760f48bfb03e207ac04e8c8d035a323a04ec005015207a45fd81eb183d001607c800501ee323a002c0f9013a09dc6538bfd013a09dc65380f91786316c0f48bfb000a03e48608b7e800b027413b8ca704de32440338275192e094c07c838519320cb427e83fb18b207a45fd8049000a312c1b186dd0222198c0bb8c88813b03e40f4809d17f503e66498263194a081c07c8c8f0a2a431a07cc269193e324c1038055189604b407c83f307da329c64e826d00e202fa07cc12d192a324c1038055189603e4653826d1f1202fc08c831d185503e6649812d040e01540028c4b01f232740388401017d03e6649828f03da324412d8269193e31bc0f48bfb009206ac03386690d8603e20d5cc9519263eec5e4412d83da32440d5825b03d22fec1348c9f18de324c1038049017a0fac2068407081e328c64e8ca70d76019c3338697025907b60f48bfb03ce07b2134cc9304c632941bc82079806081a11ec56d1099081e287820703d22fec6258b8703ce0a4c11e8c8c840f302464d828f1896327c24f8c9d040e32440378f7f1ef6323c1d58051191207a45fd82690c8a098416c426982ee0b62103cc9b051e07a45fd8c9f093e32741038269191e096c1b386450a223222134cc091896014c1348794840f127c64e8c9b193e081c287cf4f191d081e14781e917f63dc436d86930356096c3228f89194e2f24103826b1ecd127e6048005189601c47bd8c8f18060a64200c26b192e0adc61643ab9896308c7bf4367992a0c7461743319c6a3d0412742d98642325a147cc6109fa431a131c1e917f607bc0fa8b89191d097e78481dc848300e475341ed992632340edc267174104b614a821b040d0386205826d186d036e1f78eaa813f038412f409d9e222dfa002c02101b6326c04f8c8b000a0fac1fc83f503b6328a002c09d194e0014647812d1946004c00c81e9175a098a04ec24103da324c04e8c89000a0a3c64741ed800a07b46474241800a323c04e8c8905b2329c15b8c9704d6090216cc00506cd069e20481a683b732740d3c47b077100160968ca301b6326c04e8c890096001462581db017a09bc13a826904ee324464b8c93194e019c0bb8c590cd21b9c16c81a7088a12b425f8ca0834f069c04e8c8903b609a46498c5904ea325c0bb8c3085b3027c64580db193611a423d83ab193904b600f812d191e3c8464b812d191e0b646498c59013a32240bc80db1936112400f81df18623c7a096c09d19120adc64b80f7192604b424b8c95063a450c165428f856e325c64a831d1ead04b607b8c93013a322404f8c8b189609b415b8c97064203741868135033903de0f58c56813f03dc0968ca700260064625826d013e0a3c06e80be851f04b4653809d191205c403280db1936012c00283eb081610443348c9d19461b8414740f7825a329c04e8c8902e2019406d8c9b009600146498c59080219a437080f70816104464e8ca3051f0cc4224836081ef036c64d809d191204b46538c9301ee323c15b8c970c4e328c2248c5902e20014032804b080219a43908021093e11a4235828e8803027464480f7191e0adc64b812d194e036c64d83f90c4e328a1b3cc8f013a322413c8c2e825b03dc647809d191204b41b38c93180e2fec15b867d192d0d9e096809d18723222096c0db193603dc6478507013a322407180130032312c09680c118de316405f8c9f19260adc20183ff192e32546518c9d063a3d841b3412d81ee323c120809d191203dc6478c95056e325c06d8c9b07f605c40028065009619a437086610cf6141c071802118960c7418682cf025a11a48548bfb05323f440558c9f07723dc464e40f781ee069e00f81de81ef007c79084fd192e03dc652851301b6326c65383fb013a32240b88065009600140718021003e0b646498c591e3e38d43308667017a324433d871f05a204b423483b9193a03e62a3857481ef027406d81210a5203dc13b81da81ef2d54290851d0b7203e206dc09d191215fc6478c95056e))))) (q (q (q (ReplayFast.packedGroup 6 0x105c7aa807e84d30cb4026420784d2081a618c445088638b2026c04d07f63c9a617c5bf185b10d4219802484df15b41374c1f866a0d541d94c098306132a490c635216e24842654c07807a074a4ccc5631331300e20583b29803277c7f08fd8879701bc1e5478d80ca1e321e1c443021903d60c282df01e90ef61e183bd0a952e8618189bb85da0b8a2a4c549000923863158bad0c590abe47082ae907720ec7c084e0935b0bdc60089ad05de269430089a3136e2e842eb89bb115626e45e1c55d0d012e8617b89b7136210ac4d182ef134a0a8430085c9174226e42ae8bc31d092e8617b89b7136210ac4d182ef134a0a8430085c918062e847424c0385ee30044d688ab1376134c4de4c0185ee268c17789a517fb0a84300855f1d6d2fee2058cf69793157c3bf4bc385ee13444de46818a6e1a025d0c55513792e266c487d0945315743fb48a18bfe180451446c585fa1b1445048258b8a20925c3c28b22f12dfe20a858c8a9f17442a74b758a7e304a189c7250d8e0c4c6d784b496ab060428e4b318aaa07b2546c2f70c32184c30b80d720952a262ea8dea950b136476c46cb86f21b2a239c12708e63cea2f1c5e3058929fe73d819c94ef30f43e84a6d85fa3bf230fc2a1038e187a530c55515d50d0e30c8617068613e20a6cc85029909862ae895a84bb098412e8de094a732c423f4a439b120ab2087c0f1021d0d6e2b0835a9243037c490422b8ab608aa518c1831f9d06f626f81bc93d707ac841483b87ea20ea1d4c3bd075108f6247823c93bf0fbc7dc40e180e203824e8c4891e61270e0618fc48faf11043eb49638c7236ea339c6350ce524e60318e5281ab035472f459b8612319a2b2c5650b35163e2ff858e8c3f155c30f43698bfa0da2482c563138523862e391288d1b156c346488d8bfa277a09ec4ab027902560e881d3035e025242fc5c30b9229e2420c0d11fd1098e23d82628d6b0104780410d82e20432359c2732021130e13a81e083db1acc0f68a8d098629fc530845d10823b5c35a8a8903da2a342618a7f14c211741758b74908316540f68a8d098629fc530845d0b8643ac54246b5898629fc0f68a8d14c21174359885f0ede1bf40588a6c8b2b07b454686b30b3e130c53f8a6108ba165447046b392c607b631984c314fe07b4529841514c2130c53f88411f3629b20f6ca610d6607b4761870b13a2130c2e584571df22a142e286b50ed245f4544470b8b96080222bc457010907b635985cb098629fc0f68a430ad21a1c77c854314c2171c74889d10ac23712359c4c303da068222bc56d19c507b653684c314fe07b454685dd1082115c2cf8ef921b6125c446893888af298422b8a530abe1c2c24b893922e61aca385c939098629fc20a884109661c9c3858a6d1dbe10ac53048ef85f61eb2420ca6d098629fc22c893888af29b42618a7f1272116422b849710821c9425a484190821b8c2e38a6088af07b454684571272450c66986b3170e2412359c1ed151a177486d8a3122321acc4f54457898629fc22b8a6c911b2cc476f484183da2a342e58a6d098629fc5bf848b08af29dc53084991c2624e221fc5bd0b6a436c23c888883db07b453685d3098629fc22b85c30c6e10fc529855f082a14ec2f2876f0eee1cac25984970c5e0c0c84d8a30887f29b42e984c314fe115c42088ee83db29b42e984c314fe115c446843f0aee07b4477ca6108562382446c57114da174c2618a7f08ae0c142bc8273151207b442f87750c9210245298a6116aa3be42618a7f0c6e29b44778497093218b453b85ab091622345bfc5530ac23b144e848ef898629fc53685d311dd2d5631b82ed1bd21fd221fc43f0af527ae53682fb13d510fe5bf85e114da174c2618a7f08ae10fc51890db092e2d52333c6370ccd2d5679f8df08d6b1ad449c46c98bbe43a46db8f9518251ad65368b55092e446417d85410bbe171c3648a4321b63be451882a50f5a1ad43b146c98b8e1b225aac42b098629fc5aa8ede8d93446417d84c314fe371418985a10d921ad43d64b87891615a445583550af610648a94b7f9d86157c5bac8ab14a52d562618a7f08be2cc6385872709690cce1d08333073d215e2a088568813157c20444c3898629b2482ca851d862412261c4c3092e24e47098a6093ff150c47a49eb854a1eb21ecc3d9237526862478fa88bcf419c2f344c38c6a130a4b1c53b1519219e1a3877c908307b429a88ab150920f62b68ffc868b133c1a247e18ac21d8a34bc5cd10cd130e261869708ca2a3234bca6d0986113c736876f0dfa02c453044c3907a210426184cb08261a5c5218193127229b43f08963060a10924b1d1190c5e1484546857103da331a3f0c5530ac23b0c77589d08d2f130c265841312c6446431685210d2e2a342d581ed0aa615847d489d105de1f8417e8a3092c7130c2658e7b107a2104490896322862a324b1c841107a130c73d84cb124218a42e7888b107207b47a64921880a03da34bd1190c5a18bc2908a8d0b9e15c40f68696898724e4530848914ee10b424784c3239a0ed4546867308c207b454485d111c1130e24889a114c2123c529855f0b8e12248e384c300e63fe2261c49101fe2984261848914ee10b42478a530abe171c8e389cf21cd240e2b091b689b7136c10c46458c8a2dd465548e981ba068a45dc2ab0679) (q (ReplayFast.packedGroup 6 0x168c273433f8ada023c12743198c9215744158586862b1a8c39d42d38ae20a5a165c3a50fd90aee20a8e4e856b0bc46414289800e128c3cc89210259073e224871c825b128c82940b387564064096407ba1b616d4244883680ab1b0c2044053800e192c807820d185901462f085210c520bec2b882d30b4a1532027c5690349011e0be81550339005e2248c00802b0374813401393ee0442003c2bb002a01ec0298051009e001c3cb87a708461ff40098017088a354460c81c703ea1ed42a18d62802f01ec00382bb08461ff400b801500a6013c6288e1d1b6207d42a18e0e8027005403d805500a6013c6d58c4d038e07d43da85431c0d001e00380130202005c00a82890165005e408807a802b0054003807b03a62314029804f1afa005c3dc88110a860a24091401780f6005400381d31afa005c02a80531022150c6a28d1b0a06353200bc2bb008e01ec22785cb000e00540e782f3002e01ec00380151c290a46196834a8513011c028804f064e096a13fc42b119508fe2ac881c83df1e6c204811b892e15c487f410783ca2dda05bc6710ca502d65d781eb176101ee03d82ba8167014c02780b3016a30340f28c0e816b079c0f88d0e8167014c0278cf91b82302a052cd0f1c62303a03dc2c9016a02940298051009e02dc13f84bf00f623340848d5f183a07ac0f381ef1ad2355c6bf8295047e0e3c1c4826f195e35e46b983c5112501ee227805300a2013c73680b300f604246af81ef183901ee2278e6d0ede1bf405a80a500a6014402780b30212357c60e8d7f03d6079c1c783891ad2355c6bc8d73052a08fc1378caf078a01ea059c7770cea1dbc37e84af00aa014444c8291020e02cc6ba82b70569041e083811a816712bc0238013000e0a240598d36856b011c2a783211b510a4602a805300a2357c6fb8dff020e0a261fc842e84ff02dc3e385d5089e22c205bc28904fe205c3b685d50b86015402980510f4e1e8405b842b17c635ec6fe8e47056a21bc3fe84490c86395c2668e6885131f1c13fc047000e0144027825b002602ca07dc109053e0c5205bc8730f4e114c3d040b3833203ea058c4971dbd011e1cf82911eb2011a03dc87f0162220a023c33f008e013c03d8c3f157a308c632407b80f607ac61185e680f73944023c319016a0cfc7ab80470bce07ac0f88e04808f02d419f8f5700a601440278047183640e460c4047816a02cc19f85f11eae02940ce816302aa052415d8319016e0154029804f008e0b2c6238c4d18522ffc702828904fe01940b8807b0caa197c1f78c53098222fa165c0b51eae0a441cf8055009e19140f28c63088a076416585411185191605a833f1eae02dc027828b186917c618c80b500a2013c70d86451eae17c40f28c0a8c8b045c0f38ce48be3013c607433f802a001c19f81d28bcf0c6402985e7022e371c0f38dec8bcf014c0288d550bc7079c6ae44c981022bec08b86448523005400384c900a6013c05280b50522207a264c39f09920b3405980a503461ebc0ce44c980a6013c05a80a50532365c10143198992178c17d83190bce17c46e7431993560c622f8c39f067e13242f182fb0f6a02dc29485f10a821ee42ae828b099e18ac2b885870eb21ccc34d87968bc70aec26487a7016e015402980510846178c611828b0ffa27c22f3c5dd0991178e26484650f4e02dc02a805118460a2c2f385e3186235ba2f3c0b705160cfc3da855d0b8a128c86f87a8867f0aec1cf833f206a0b3219fc33f073d12762b9835a887314bc2f3442f8fa2127438d86dd1f720d84217843898a70154029804f18a60fe46264c41853e452255ec053009e07c40f28c508bcf17442f34a898ae607b22f3c5550ae6179a43cc29f151121ae17b808f0ada094240fc1cf04051ebe17b856b123113c631a8f0a89930b141cfc7af0f42207c3d78796802f01540278017000e0e7c1ce841f099213c41ae481f8f5e21ac0098007103e21e43d3810108a634d243cc86b0f5e1f1a40fc44f0b321f1a3d7c86b00aa01440278013000e040412d87af097e207c4668ced1a5e112469b481f80a2013c00380130202096c2278e6d0ede1a9c451881f021233b2439c46108b62262437c86f00aa014c71c82b7088a37f2437c0510a9e35c42228e3e8a9f015402980510a9d21ae3c5881188ca0aea2a7ce391b0102de05b80b5014a014c0278007002a153c43c8cf30f39153e4358873016e02d40528053009e0a642a789790ede070435382b1102121ae43580b7016a0294029804f05321d72435c0b5014a001c00a853f0532074c05b8053009e25e2434c5550ae6161205bc0b718b9178e029804f157902de43480b70632119481a886f084621cc05a80a50532178c251886b0bfe10c4408886d899e171434d91590e61178e18c8465206a014c0278007002a074c4368dc9188207ac6d940b7816a178c43c8497228602dc2bd85e310f2108c15d4c5d8bc621e201fc043007d1aee176830322f61aea62dcba30ccd31667328f352231315e1aa87cc823b047415f81e7055913961af84e50b0d0ef61de85848fdb1fb4118d0370461312e50c8ef0987b01b483a4c39987233640668cd4987303140638e268d471a8c1154c3780f20012369c3c5005e0cb406d86d30699151e031806919790d961fd836487db0bbc17143a98a8e0ea203fc3ed077e) (ReplayFast.packedGroup 6 0x8c86b4721835e09c21b3c5350e420d9c0f64cf383b22a0a21ec34908792cee2ff85fd16750abe2b182ae868b14b41a2454d85ee15323c9c55f0f2522fe20888be91cf0fac4734ce3a26a43fa66dc2f505920caa66cc2ab1985333e00681de99970bd46414c6185ee318203fc0c700fd331e30085fd15312a8e30085fd15452bd62aa855f15e9220e2158882982b342c69581f1182932f62b58b7491db23b44514b7f8abe2dfa29fc53f23b532ce25380be996318f4542451789121202286c50d0a2e0e6a26ecf1707260f8200ec01b003a137201cc0391d5131564c183a512c1313620284030c5d23164188c55189920d641a88c4994f0a2c6534caf95562a6c2288aa496d314c45b44cad8e4a1d640f74afd8abe2bf2655c637060a3312402c2a5100932a61d28642994f0a144f34aa783b22a9a652ca0304fe283a0bac4d3024e05d2321c7a50c860d7a40bc81722b60d7a651d12f160532868868b2c993f1bec35882be993b283c03c8af6993743dc5924c9996a22dac2288b32992f0c1c0a047f7854a1fda64ac561237925062ff86011281324e2aa8fb0992315542b9885a991f09ec8954c8d9ed218ba122c24506651eee669857a8687185c1a184f900da1eea645c3a50b1d32265018aed00f226c2642c6010bfa2ac2332c66503ae18aa63fc1810c5931ee79a8e650c5905160a28185030e18b2099c4ab026530f62a48cfa93db1cf43bf486990d227b48054509899e14221efcc3d07bd0c662958318960f157c2ae8b0684c3157c1304c79a2ee232a605c36d07312afe0dd8246939f273c55f8d3e8a07302c0f28c0c8a0337f408b8d5e89ff13fc28085031c9913fe6fb84ff1c0530fe70f8e8b187e07ac6e342219b4e33241108de098ef087c00b4c6f815202e40cf4c679eda067a118c23118491d8601380048be312242f8458d8ec21632632c0df084d318e7268e030a06396a3f0c60111950d2e2ae85c7038a1f841a588ca98c3123434b4c5d850a08aa2d1c5a30879316e037806b049d314e76d80be98a3003c1dc4c4785fa3cf2014c0a9005130f619d8398986b128c881435986b206aa618c5fd0e3d27c61a482ca8e4317f42ab872091cb15ac03b48798a76239443c89f091cb239429d85d50bca1dbc35388a303d930be0e382b091cb14ec2aa88e4984f261c20a895c867f21ac00a833e9483076452049c18b6a42da370c4d30dc123962fe8f468aff071c0e289c0825f15fc32940f182260454078812e857b030c15e413b8f32309a00cc0190275220e2e488e48fe70c0c44140538fe6014a3b6c7cd0ed903d62db80f48b2b17f42ca4a3181be28c23e6c4d70f99151e0328546932b059c07f42278b92089a42dc5fd213d143e2b1850e8b3702e42cd42bd805e0af22b2c5fd0ac91b2629e86c882eb156442d400182ea0002229c453132930b62e491588b1318042c440f58b7a03d43df471b86160c2438d4b558c6a128c5aa90b698530c0c4704c278946308e33991030af2192a144c5e105111ed631b83030a41117622e918a82770bbc010800b0f6a1ddc105813b017d303e15290a4855f0a7c1a482ae874342ec1d04a53891216cc52940f5894603d485b4bff8b9a15a44d04be381fe00124ecc6010bfa2762529c5b90946294c0964bad85ee1a5a5d1c8d11f6e18a23e6c3530f9929862af8a60967b15ac42640ed81da25323e3c56b0f8d2bee05480bd084d2af605583329357004429483590f7613ca4c4c0a90125242619d83e088c33b8c484445b9356262458843a18d1e00cc1d0445388a62c4c22d896a88a711842298976950b122430d4a43868e376a4fbc249180e09324f8c9f1125a116c52b49f188a61184497428989120a224d5c45b08a625a2490c55f1d951f0e20887c2920315e42bb80be887710ac521843a8a9b124c2a6420f841e4322231c45908c5239e1818c2b0ffa129c2ee863705da166c0cd80be91c33a5431548cd8c5e060418648c59c96336c72c8e551afe005c72248c3815602ec0ce48bf832a063c7568007027230ca458c637032a063c18f8a35198a02fa44cc40507c1224e2c08c768fdb18dc19087ec91073a843d7487f967a05b21adc1ff0ae607a4884835a81f7176c07d47fd8bba1ff48a148738cca075c318433f85ee0cfa437cf99049120de04883e090570c0c31b90db240218aa1e5c29f0f6d01ee251807a858312441604007800e0f2a40fc007187920760038c5a9023001c6174801800e30b235dc0070d751ff600389208d6b001c35a47ed800e23823e3c0071509199e0038666851f001c147409f800e027a07bc00701ed1f0e00387c28f77001c40047b9800e39f23dac00721a11e560038794851b001c14647af800e2e8a3d4c007184d1e9e0038d608f43001c5d6441b800e106a3cbc00722591dde00391aa8edb001c4734359800e0d62396c0071efd1c76003907a8e37001c83746a3800e39ba329c0071fdd192e00387ba8c8b001c7c640bf800e02fa212c0070849009600380248c871d1c39f45f98abe2402160c0070c6a0b022f8c4a30f7e17e424145e789a23c4c61245c39a9e33d22d2cfd70905153e2b68ec48a9b001c04788a9105e35840b645398ada4472217c3490aba40ac39287590f364814204427184323a1c138862a873f14dc29c42d5824e1f4480a82d4862b0c54612434b8e5a))) (q (q (ReplayFast.packedGroup 6 0x126c6248049078a031c0318bbf1f7e37cc077821b1fb2197432b86f90ed612bc6ae8329064a03e47be816f0cc2097411b8d11132a186a07cc32904363f6432a8df309362efc07c825d046e1bac68840f99be6031c03180f881df3efc6f9849b189201240638063014e03bc0a48ad30caa0a5412980f98cbe05dc0b9876c81df3efc6f9849b189201241e280c700c6029c16886f50de61b9414a825304ce09b432f80f91bc2380c0bb81731bfe0ea46af8d8d01de37e2168c76b095e319a148cdf300da01bc0388c2b1b1a37841f082d1109109f601a8c491992378c14886d7006a31246f18cc904fa0a461e286590ea600b42c0821b043e369c4008e0284fb378c62483c5005e1b744f581f71a2209f46fb8f4306fa140213ec32d07de0d8c14889df069a175c582873f0b02142201ac27d006a344224dc3f307e2380c3d08dfe84fb029c753421182aa344206cc3c50dee2b4a053c9e101ae312406c80a70936084405180ab04fa02a438e8de301ae3124454865089371bc4280421187761dca06cc21101b2378c06f8dfb0b060e54700421181a2332424d8df704fa02ac05480a318921c746f18a310d6625e446381c1014602ac054871d1bc6037c6fd86b30a52009c19682110cb21b7436b89df01b60d342c085d70a12410c4714211814602ac054871d1bc612fc01380c10ea601f410d821f029237840d086e7042128c61dd80d119921dce06f8dfb078a37d413e83bf1c1a37e224dc773146109f606f8dfb1bfe09f42588dfd01ba378c24d8df70ee70df4359c0df1bf6160c700449b81be37ec6ff8415014e02a405580df1bf6194c66480dd1bc6126c10d8225043e369c6f086b316e1126e05380a90156037c6fd86531992035c6248027009203746f184b11bfa0fc406087530cb21b744f582810ee6126c4ef88c7871237d213ec0df1bf637fc0688cc901ae03746248de3004e2a2c6fc88c704fa01fa545c0d7189203746f18c3301be37ec1f880c11516105c37a89790cae1d4c10d821f10012a2e06f8dfb01560eec1e28a8a991f3d0c6af4c339c0628c406f85811bf52dc62c08e02951743646fa4a3181ba378a4f0c0d11991231e62480270092378c03180df1bf60fc406080a9077e01fc20b821b043e1bcc4bc8de10f1a03e41088d8d05c237ca454c21b044a087c6d390111bc120063598de08edb36347ef8d5e8de33c54688454d8b8a40f2277c5cb0c66115a255c5cd1a69083e14281c5041d0c5614281c50a6e0c521dcc63b0a863a321a9c80113c2009219fc0bb09561eea17ec54309b104de1648d0e820315cc05040eb89a63242050c87915c20bf455840298ad600a42e682f700ed00a6463808f09260bdc2e680a11a061bc469a810107720d4c82f833f09b21db440081370ee204cc0b6862311d2068c07580290f3d0cfe45488c709de0cfa1a9c8c709260284518877115150406463856b0042003c1a98ef7034602e4080854c9517073419f48c7892617342a746f186aa20ba323c6cf0d160c5c6478152844f089c378420b8b8e191a00cc019017e050c1058c3290cb231c545829f10ca3ada463c5fd16e121962aa8b708b47345c45144e9855a231c35684e90e06168a2b3c5670b921d8a2f1c5e3187d1ff623287fc810f128c2b6848f0c6a16bc30985ab090204b4316818504f22194043901301ba09326b7c46512c6107c1224d6d926a14ac49b4d2b88aa11444994d0d8b8a34aa605cc0b150d30f66868c3c944735b473b8a229adb071c7794d6b85ea173431b8d349aaf15848fc4d559f663cea6a9c5dd07d618cc2e5856b187631c675d86c986e21b2261dc30305da15ac31590db11c231cc0548273049a05a474d428388be401418941f98a620a140ec81f911ed08ae141822a93f3172484d4903850a08aa1e4c1c712060f2434e422b838608ac7d289f893c70a2c14289e2839b07340e580249833374463881e71bf528fe06891308aff15fc51f81c313c5305e29e8db491ab27f40e18a5c918b021410a48a583fe08ac80b88d4863315cc18c48318ad2430a36cc63d07f119ae0e0858887f317346ab43af86be0ebc45142df85be415a001c66b0db211241fc80031da90f4e5808eb487a30f441e945e38bc620c445281e5118a111460c48a59876111460b4831906207c40f588a4983706040c19118867b0cf45d145e39aa611146aa85e31835145e25f82050a2d358605e8f729abb3d6c4744cc39c6a431c12343b199860ec26abc5691ce5354e4628dc29aa3130c3ab885c87fb07640848ce687f70ff41fd8e489a9f37bc4924d499bee0fe46ff4d458332081a3ddc7bb2285279650a89e510b91db626c8025039a1db26a0c48b0a7134fe2e58633040130de492896101fe025c61b891290d315844e947758bca1dd4324886893e71b8c4f94d3d8ac242448fc4d3589263e9a12fc1dd1602097a695c5c70b92297267dc17f19f5347e5b685451b95345e77381529a1f3df41954d0d800a15241128d1e9a1707140e3891499fb049c53c4cfb80263b8c08844a189420eb42d24c9b8c0217f44a34c0b8a562a2a5e8ca811da2298a210c0ab0842302a4e8c06f00d60932137c5b104010236046835704dd21962478b5913a202fa22ec45d19351f0e2548bd08c1b0a3c43243e58c6e0bd418183e50c1a436c3e1862a911712a42bb888a99ef) (ReplayFast.packedGroup 6 0x2042648b15211a0af4660402f8b6a11e423e90ff11321eea015c1e10bc233a2008c1950c6e183c017849316b204cc3e181990ada154c6b582f50f5e02fc662803519a621742ee857104ee31cc40e8cfb00560124026801100fa14a4023404d89261e1c78b804d02da21c423d87fb07c101f600885f3187d011e22785f5009a178c02d804700bf312c0e2822280b72c444ba845f167d013624987871e2e3a9c26e816d001e069a024c8d105562fc2023c04703da012411186930eb2355a024ca1b041e2d9a023c493184a08c439983a30eb212140ab910107c100d624987c302662d643d78637017e33146b5854516da336c7bd82c9022a25f2017c88708ad00ae6b582f50c6e124c0e8808f0ada20bc749826f21aa0eb409983e5051a1c8412640158c6e35da008c2030f66004400a8c8703e2377200ac1f703e63112008ce3718d207d46e64003800236f463140019a2203fc0658789002237d40a4800302aa06440cc8d8d191e00040b88015098213146ff8dfd078619b433d8e7108d211ac74c8df8802b3124061804900c637ec00a8e01005e00ac1f783731bed00be62480010c9a270a015c1710cf2197c094825305fe0b3c1868df2802b05c401380010076270c1dd83bf0c9a37e433c8e7108d22fec14840118022030c04f40118292000c25780111bfa00541c8837f1bf637dc1f780d8802b05240008c4919de13146fd4011991e004422284431bee37fc0aa802f068e01cc0a480031b1a05c40728015077601f432a8679025611a42608ecd07c100566c68003033200bc248814900022efc5de8bc1002a01f432a8679025205947d4894b0aa629b200ac3c5098237ea008c003005e052400080150dbe196c008807d1bee0eec1e08df91d3a11a40aa8d8d02e205ea00ac0010029004629987d71bf613046ff40038002029c5df804d008e37d4008802b029200d41dd83d5199200bc01d8c4907220e4c1bd805f1bfa38046fb8d5f065a111402d807d0cb2195436e866f000641440868dff1c0636340ae862107a1016e02680010056052401a83bb00220f5466480471bea00bc01d8c4906f637dc1c88dfd014e017c6af844501363ee436f801582aa19c400a403b9386030c7e44035809a00d4008402da37e2f42015c011009a029c01583d5093d00ae04f8cc9009a00441ff802b0002013400883ff014e109c1dd865104361d42015ccc90002270c3278657014e369c21383bb0ca200b410d82211bc63dbc3964011809a029c04e80e700be00446fe838f0056038c07e402b808e37d4053809d00be31240158df9000205240b18cc91386030c1e08fc880230044664809d1f3a032c008c0111c02029c04e805f008e31246fa8df9065e000415e80c30782052402d84e31f8e369a008c0a7013a017c62480471bea37e4197804d00020de46fb83f5007633244e183c10022193422086d11bfe0e9c201818b0a3100ee0b1803b1d4a02766fc804d0002029c6af80ad071e0de41c98dfd1bee312422280d50022138466486df093e19c41dd810d10763634234817d013902b605680e11bf9038e020887c81c3113c2fd820681ab011c6fa800102920af4065c1631991011e026800107060e1c1b78dfd189237dc3c18d5f088a011c6fc801109c2332436f80d50ce2056c00a4047989237dc6fe8d5f088a011c01a40b7882202fa026c04d1bfa1e2c10340ad8f3a119a026cdfb0002029c0268df500860e2c1b88c491bee02b433f80fd1d4a37fc0718d5f089202dc76a40ad9bf631240658df7000205240b181551992363401389c30c9a193c33c865700fa41841dd8df9129a1e0c0718d5f02e2000c0958e6b1bfd0136026809f8f123122026c0ff000205240b18cef1991011e00083db079e33240088df8806b029c1ff8426802b04346c640119dc2270a000c035189203e400a8cc9006a3124061804900c600046fd80a7098a00440cf867f02de06040bf8dff1be6357c1c78377070638046fb8d491bea112419683610dba198c12c825d1bc6076c4294011800237ec1c18df506ee37dc196838f1c02131401a8c4913d6378c00882111b1900460088df7002a332401a8c490186018c0008dfb1aba3efc0c78df3013e05cc70184ff04ca0132000c001002b1a546884001999200040be8d8d1f42357c68880e5030237cc13e80ad0936012c06380ff0292063c71d80151bc100067d08d5f04fa03bc6fa8cc90826029c0008dfd0a0231241c68e0106ea011c6f9826b0642067416088e8808f37dc22280110936012c063806302ee011c6ff87a11c0613fc63a86dd06c9011e6fb80c709620a440708df9077e3a7a000c0ef1bea09f47d08d5f0096332406380a7177e34440218fbf1be604140ce88e9008e05240b28167097e131c6c6861b1bfe03941f880011c7637e46f0833504ce08dc3bb8214820b03bc6fa8d1100860a3c0cc8104851f09f41948fa11abe2efc05380ef1bea0e2c6248d111f7e37cc0bb804b1992031c0cf814902aa1bac6c680e5051e37fc1f88e3b1bc2099c11b88c4851f031c03180a706e237dc1f78e3b1bc2099c003828f1c0637e41328f2d20c10b0628082c1189200441c68e00852315f4701427d81de37d40538241189203e405380ef1bea09041c4875c81f314047a18d1081df33241e28347082600d413e80ef015e3efc1488f5681df)) (q (ReplayFast.packedGroup 6 0x6640c987a90256066c2d280bf223242dc31783a304da09cc2da87bf1fb6081400f800b004202441d980bb099605041aa804e8283113c45c81d5187a276465283671442402c50f40bb8006128c0cc848900f6064c2d287990f5242dc2da87bf040a008420f83b2800718d444580bb015602f404384a300f612240cc84a10b4a025c1ff840b080e472c30684cb042a338c31785b50a2e3f7c18f8321003e28540a083950716000a0a0cac712f1021e251807b0c6a1224179869702fe06640c4808708fe062c05d840b028218bc00f800b10820c8455990c5048d000e41a80030a7621920c5c1990316021e03d8489010e153a0c5c489094618d403d817f031211fc1d98021040906262da8435192e18b20bfc2f3094618d424487bf0906338c2198e75180505c655a91e8828b071c4c840f98f1603be18f911881cb039407c893481cb03941b380ef127503e607c83bb028a113c0b890351275051607c88ab01f2051449d83bb02e105160bf893701ca03e46b5890f169e18dc2ee8a89050a24546a089310312249c0a28127031505fe49b8b4f151203940bf89370a6203e40c489270c02069469e8d411229069607280f91ad6243c0bf8189124e24c409385dd0c6e05140c5c18b0323150c3ce418b926e14c46a881d91b2217cc6c94189926e14c42ee80e501f215a42e6863707d6227461d848b122a24c42ff8d3c82ff24ec49b8173887207b2072c0f901ca24ec1dd836702e224d2072c92902e6039449a4173925240d42a1846503da16542aa817e81f303e449a8367127603bc49480e582e603946b640f98322062449d818b10e2113c3ce86330bba24ac5a7892d01f224dc3f489330a62105449785d7085635447058afb058630a465681ed0dc2249a07cc18901f224ea0c8c189127603e40ec8936831706242a1893a831324ac496855f0b2a121c497417f969e3714499417386ce24ec0778367127624a4072893703da15cc446817f122903be2e284df01de24dc29681730aba24ac0c48571068a1cfc3a18733219224546a0882d12610626077893710ba0c0c2ec89270c020a94497892d085628a2077c4df01de24ac29b817281df24bc496842b0a8221c4227855d01de24546a0846f126103be29b80ef0ae20da40f6417f83da284c0e08825068e16542e285550dc61d642a6874509a23e2c42d8297077a161c20981fd074624ac13d8feb1f3d05ee247883c82e724d40bd892d0bba05cc49b8423126624bc695842e82f724d41b3893a82e7133c2b1863707561cc439b873d02e6249c181862b0ae20d120b9c601201905c6495856902e222ac1aa89370ba205cc0bd877503d905ee4958171115624dc2e881730bca1dbc37e848b12621f444964173889e0d544558569237e123c20f81a51e2e0f7a0b8c52f0a6a24dc455893482df31544cb40a190f207b405081891561059e56d84f482cb186417182e705523ae20aec4d709f1056e4b08e671225027e685809e8267288c6e9412b8336064c6558673017d04a60c1819e81e33d0c8fd80f0821b082485741058b9a2cf207ec1d90001039607c84230a823b0c07240f98a8221c42118933169e0f8c455857112562cc420a859501f215ac48a8285213903e626a86c909e503be42e8303124e0bec2e282a5211207b2072c933169e16546e240e388be10ba017cf79005d03867828c0a81ab123c88740cb88ba3262056c53701a9027652d8b2512ce2c3c04e8b23053e176455c8109057e1adc3a1835e813b02740658a5b053e172405689fb161e176c07088ab1a822c8458c8537038e17fc21885e7164903865928ae50abe17f48ce8a5a813b038459080ad13f615ac065809d164a155452d85c90dc61d8c39f8ee506be0ac459181c11c85038656080cb0a6e296c06ac55d05162f0c188859d0d35032e0658b270baa2c9429d8c308197155459240ad964a1c4452d40a78ac220fa04ec5fd1649026e0e386810b423972045c57305161392019c09b06ce0a4c4f1808b013a151427e81d1059a36fc04f803318be045c6b48f431a4900ce1c68393070200ca04fc91f038624d2019cdbf1c42389c71180310da6036c1968cd50db63dd4019409d93c6027414982c51c51022e4f1809b013a17ac3bc86cf01160c5c2bf408b93c60744149808a813b14ec04dc293194e0744511808b858a36fa040cadf16d62874555822b150101f61c9897880bf0134325405d90f2329a026c4a3025a09e485b4011892618dc17a8d6b002241046658e8f07ce1f0c0998195033202fc655854516da119c1038bf6808f2e0c5db803583e22f5a017c637052a1ebc23840118ada00442da802f21261fb2017c02f0ada35ac00886370c1e066422b81d10b6a19942de85b905ea124c0ca818f0452119c1038035037e30fc16488111e523a0423e84dc806b18dc01a862b12021d5a01ac6370f5e222c261402f8c6e00bc655888b006a06540c78794806b18dc017888b19560bd424980110ada183c0cc8457045235ac0e885b50cca16f42dc81bf1022011c3f68034808f3ca402e881e806b1504101402f85ea124c008856d0c6e183c0cc8457045235ac0e885b50cca10d42de85b90292354419e833f037e0444408808b005e06546c58f290fe620743dc87ed0c5611dc10185710be630fc2f1805b00be00d45a083cd14cd00d62948223050a) (ReplayFast.packedGroup 6 0x16cc2b985d90a6217d44028d53010d0366059835514f503460598a7b0a7a03d2059c367150214dc53380b3149a299c04e842b0bb6031c31d80df1a8229c40728d2b02120344384844d092e34fc2ee862d133e436c17d82d5010d0346582809c816702742688d2b0165031e0638a7d0bc204fc31980d914f604fc0f68111149a157c51e828b0a6e0c4406841418dfa1f42088c111018e29f429b88ab14f504460a08a7b02220d9c5404111828229ec0638a7d0c6607b4268811113dd050606388ab14f9031e29880c6827f21e454040c7818e2a0451e828b02e5031e06391f714f5031e51e828b018e037c177828b0aba1714188809d0fde29342b681ed0b2a0c643b440c7818e28f2088c5cb01be113c533809d0166293410081a081bf04445408141147a037c294814d0bbe203c0728a67021218ec4e5828503da316409f862d0f6a21cc18e808703fe359209fc1111502037c0a08a3d029a177c294863b0bea299c04e842b0b8e039408485db089e272c0f6855b0bfa125c4f940df827e272c14281ed0ab617f406f414d94fa14c409f81ed13960d7c39a875b1aad050609f89cb03da050453e84d30a621b0c24e414182222a0431981ed139604fc4018a7b02222a0429e85df061e23d209fc1ed02222a044e585710ae629f42f0863307c618ac53d82fb062a14dc043891b06061cec19c8a3c82770b1407e4111939614ec0f6855b0bfa0442097c3510ef904b60ca81831201044638f85d314cd03d61af8a7c81bf161c3ac91730139036629e88f481a33c9404e40c78d8a021a060c55d15f902ee2b08784817317346ef408794560a7c04340a18d4216745e14087953e02748a4894280ff1a9c617404d858a0002001c87900fe02ec06080b9009a30d42b88579094618d429082890ce6000c3cc80870f7e04840c280bf01ba194c05080d10a2e0be40eb801f00160fe40ea80c7187a276c0a689d281a3000c05c8799009a30d425186350a4219cc2bc807f0f7e061420d80bf01ae122423f80bb01ea030416d82c7172e41f428640a1817218d403f80030182122405088df1079028625180870c6a013429087bf030a000c2f0851c810f021c31a848900fe16bc41e804d0bc2000c5aa40878142030405c804d186a15e431a867300061e6424480d1027a02fc06e808681a310a405d80b9000601fc2518635009a148417d8289089e0be41fc8c851f0a036406888cb1405036651987e114c5034664280d901a207244658b2c81b3232c54d40d185423ce435286b915ba2ccc21d8b50818f26944d489a3137a26e44cd82870392229203fc4a30c6a01342908c350af219cc3cc85f1030a10940638799009a19cc61a8579094618d429085f1030a02fc06e800301760a6c06080b9095e194c06b82c717c634c46088d211a4a34cc3b0821f00fd031e0268673094618d42f885210bc202ec00181850a3a0b6c14d8a5301ea03044798ea2818303fc05dc13b009902e602684650511028600182c280bf02e42bd404f993a26da026c799094618d4244804f0142065c0aa87bf090616d4026860d00bd028607f804e80fb031c06c404f809e000c2518635091201f488c90b70c5e16d423f87bf1fbe05f405082d901762db42a2897c8177446416240a180fa128c85b85b50c6a18bc244847f081602a42bd407d80fa000c25184890302028405480ab0182065c06f80d701a23ebc09f81110f76000c2518489095e11a4163857b025a16d423f87bf06760a6c6108be300c634cc6908d2519da34dc6978d3b07e609540bc81ce8143060400187990946028407b827908160c343e0819c81430604027807d0006128c244812d0b6a11fc3df829b014202f40ce80bb025e1e7c1238cf7076504be2518003228600ca050c4a3025a16d43df80030f3218d40a080be80fb000c3cc807d1ac21a8a03ec0dd094618d424490b70c5e16d4136847f081601f2027c003094618d4244804f01ba028434b82ef20ee18bc1368bad118601f2050cfc31919013e00184a30c6a1224027848308fe05f42da851d009a04b409c88c30af5013e251804f000618d4317812d0b6a1efc0c081410142035c0ce815907f2458c1d940a18006128c31a804f0c5e060409685b50f7e050405d9143058e21e44328fdf0676122405084c50f4e29fc12d827506122eb449289551292265c27f835a8177055c09740a18946013c8a184890c6a18bc001812d0b6a1efc14d82c71fbe0cec05d8bad0141050605e88c30272233205dc0030946013c8a182c7187218d4317812d0b6a1efc14d88791fbe0cec2e684af0142052409c81591906233405e8275183e0e6c2768ca71832388466a8e2f01b102864618be3183e34cc6908d2519da34dc6978c771a59013e205804f0af5021e6538d2480fb1e64251881f01ee27043df404f800618d424480a90172013c5d6819c809f102c054804d0b6a1efc2518cd30b6609dc13c80b9217215c41d186350912013c1d990d90042003c03e84cb0142021c3fa40a18242000c43c8865058e028427b839512f101f62da87bf0242000c43c88650b66128c31a80bb0fea0b1c050807d09ed028643c8c851f0a070405084d30a961d243a7874b1dca1b3c0a08a451e722a3a0a0cf5d2076280a05dc00f0042021e7878342809f000c5ff81590339000e3cc84a30c6a122403d80870006)))) (q (q (q (ReplayFast.packedGroup 6 0x742021c63b039200f40d780430f16431c18e805b00be3dbc08a81cf1baa36c415b8d58808718ec0d781c9007a010c02d805f012a073e102817d056211443558969122e45f44b541af8ad2085204ac05b1a0e34a40f981e51a9a346c2a181b7035d017e04f8463143100f62b6853903f600dc6a0878b0b9602542f685430a820f4c67b90a103a6415401e8421039e0e6420c87b90f5e12b402f885c839f0de448440958ada14e40fd80370f1618ec2fa81cf0b66177c62b824b07ba0d5c1938094806f0bcc78b8ecf206a00da0fdc56d05e61e2c0fd8f17049e094418e887110ba055c2a090b883f70bcc2b68d4103f6010c2e58209043f3b1c74d42158a8640ca108ce35218e0922104c5dd0f1618ec2fa911922860c7433e80a4840b115422c809c83f7010c3c5863b0b960bd42498457077207ec6a0808f064e21fc862886a83f70ee402d80f10b9618ec22b804303a2172c0d78d07118233942218d090366177445d41b3881a3edc2a0875e808703fc1dc91170b9618ec0d887e70926115c45c9041045207ec0d9894d00860f5c00f835283f72aa48ce41b3802203fa0d8c63b0e1506be0e181c71432275c6dc89fc82fb261c0fc891c8227118c048cc410139023603c85a280b7016c31d81c880b706bc02d808d206a02440ec817d218a044c8608755181a346c6738117046105f60e08057216607640be8a69075e2d220d7d035011a29ac5798b47053e0854589409180b603fc3c5805b0122023481a8c59063e0c9c19181af0362292453481d90a5a26740028079138e05cc1118d1d071a0e4c1c0820483631e2c02d8091011a40d462c831f035e0c8c193844b13662bc445180050d5601e43a18a0904a2185410f41af936a29ac5798b47038e00146728d0100f20adc505817319f105f629681fa811b18ec04680cf8a8605f42fa408d8f16033c0e8856d05e6016c67b8091064e3e4c12681af03a60d5c04684211836067a067c09100b61e2c0d880570366082407f8327019e08445a385490791082653589c7056629a20d9c78b01220bcc2b6832704a106c6048823f03c6077c86081e1218e05cc006801f015208c40898ea70992033e5058209138d024602d863b1e2e033c0d881e303be43040f090c7001a02a40498fa30121033e2a185f5019e16cc62b83a10ad636d43658abd226106c678b805b04821d540e890c519ee3cbc01e81d3036206cc51f878b0b96350421b81230bda16fa120cf17047f016c3c580ff046f0c9c052423181ca25dc2258974845703940e3895a844702940f181df03c205cc7cf800d131106de0f181b7098626ea110c3070849043e17682e9021e0b9a10fc63b0d2e0d7c5a44215838e158c1a484e883ab091c2b7405b80b618ec0ea81c914d5075602d81d510e214a42a18541168e25dc69f819915e62d040718b1283ab21c402d85290a8615045a38a0b053e1a345a6405b83aa016c4388543042307e4104c44b1411081668c80051a2a30046894141a2f6046202dc78b10e214a42a185ed03aa0bd431d85cb040a332c2258b371a7e01dc578805b16222cfc0a08cac840b15b40ea844b16922bc40cc84d30ae6015459f403784a200dc04a41d590e2150c53480e50a52083c4e3863b0b96080452481990166038c52b41b98e6a0d7c0f6419da18a3d4a066c34909d610f2025c4c3218e0caa00ec003040d004e00985dd0a8a004c2ee8b6d03a9004e20f83bb0c6a000c25781b9003a16c42dd8013033a18b43148963029a3efc164827916da15146d08e291afe395472c825f019a012c1f88001082e095c3c686f2833b107c2528205042a151406c819d03360b0a0cec01d091e107c25281b90006081431a8215043e151406c81b70422185c2b68209015e08a4470831f033908462d8848f04223ea210fc15718a23a9a10ac3331e2e035c1208909072d08162328204803b007410280d904230c8c161401d803a08165b6854503ab0b2469c41b98c6a129c63f401d883e18d400185cb01b2373c232896301aa0cf4252856d040a16fc00e910502ae0e6419b81d50372082616181d10411081606a856d03a2258c6e780030c822c0423b89e502ae0814104c7ed014908160ab856d03a22e94052c0a51c66140a0edc71b07d902ee30080ba83af116439141d58b96150c7ea41cf8f9a33da0e4c5df07ed06fe0d281bf010e05fc4a2800312822f0c07241bf927e24f44a3855519361e3a0d3c28b16fd069643c894881171554298808a832727b41af418b8e7606263578c2e830312445d6417f88ca40d20bcc5430cd23e4c0bc417d8b66315a01dcb891145009e013803a82f3108c6b74173a182330a0abc38d09b9055626a8c16829b061416f40558a62015209fc199117d01ee03d88e6822315843a640f5885a049c2398daf0a150366232878a81a317243b1820b1dca0d1c8f282b0818f134c11f40b383da17f40598a810aaa208a059c0df016629ec2b580c70c76036406885df1d761b242fa40d194fa03640598a7b01be034417e8a4d018e18ec32181d90a62077c1d28a7118c203fc68e40d98166150c53d40d1813a171c06380b314f617f406f8d4114e210b406c85290a7a034453e873f09a615cc2ec88050e8e1d9404381e9053a07f45d040d9813a037c0638d4114e210b431d80b314f6171c2b585fd01b23aec2798a7d099a) (ReplayFast.packedGroup 6 0x5a40ac8cb90a8e001c42c8cbf196e141c19d8cba81f3018c0338110818b1a7c08840a5814a03b406240f382962462076c4650021031606287e51216035645985550bfa01940318890818b210c052806500d2000c46e80c510c212dc35f8717019f3fcc45940c5814a124417a863d00c2052c86a80770b620f92052c0a5018a033c3e480c5014a033c46e88b308be2362067c0cf01aa1e8c06a806902e2226a06ac011089e2362067c8b70f56209c620889e818b029447888d3117a10c4008844f00ca01a423a80b30e321b0425b80870bba436c24b85250f6103063779098814b019403180a50182210c0628861096e1afc34480cf02a21f92067c843018a218425b86bd0e96033c47e902d1215033e17a86370b9a027a062c637060610fc46780c50fca189480780cd827e18aa062c06500c622cc77a81508183030406687eb1a822054067880d018a0392067c06500d2018c03382a505ae1af43768874819b172c31b822d19961f2c032806300ce03940a786830d121ae4062880d05ae164c05d40c58bba436c24b881b1c262082060c14b0b9618dc66580b70faa1e4406087cf11463bec25b40c18bba436c24b8d830fb102de0328063045d0296032806311e202cc052822f0fb902962e5863705ea027e0a58c82812b122c2a7407b8b923c0a02fc0e51e7606fa02dccfd1465009601287970a3d010e6498b5d00523e1201ccb970c3500de0c180b6802318ec0e48010802706b4603401180261e2402d8013001e00441028f0d11f100460088870804714c429b898c80232d3c072805b00263c3478b800f002214a41c683930702150c011829f006e00e42288969089625aa01cc5db04c214a45f98d8519c21e04730810b00c6111c22484b30b1a1c943948281018a1d9432485850a0a09a201bcc27089610544ad401390e2150c3c588710bda14a4007801100b6172c0098023006e0394102805f00722a0c0218a4e80bf039452f8043148d00e601b80e500b6004400788710a52008c01c80e314a100e602d803701ca042401c86fb215d00e60ec86b10e7a0ae44a78344806f00dc225803700b6004400788710a52008c009803912b625a40ec841508a235447044039806e1e2c02d8011001e21c42948023002617b42e5820500722b9c021c10903b210546c280f31c1100e602d800f215e1bf439287010c921e2c00888710a52008c66b82050bda00e40f78a928073016c007878b002221c429480231b06125c2f690da806f1e2c02d8011001e21c429480230bda00dc594898d1b06335c24b90db155900de008803712d60abc4ae403780b6004400788710a52008c2ae81c70b12004c10283cb15d22a5c0848415036e36146408dd91fbe045408782351edd008e059809d018210ac0118b6115fe071c06640238182175c0118985215e0a7c08481d9193d008e0c59046802700440078c65080a100c8a1400f8022016c31d8423001e1854248848901fe004c78b8f0d004608544388d5107020e4c1c681af006e00e41fe822b139e472c7f24039931a2ca46208a82806f03fc0e380e507fa294452f84550692350a011c013001e185401b817f03a1004e0078423002218ec2ee90350026008c67b90a1121a44646698ba304420e62009c63b0bba108c00785cb00262e8c45d84bd21b5004e3c590350c76016c2ee8c7b001e124407f84231aa218642f1831d0282446451a8497094e0a340094023884612ec122854319ee24340d983988027230404f80cf0085003e0bf819b03321e2c19184230022003c011910f03be003404981730add003e3c5805b08463e84193807b001e025400980e503363e4c01c8397098223040e3898d0a62170a01cc0391e2e016c7d080110726406c460822b2376273a011c78b00b63e84193807b00be178a007c023001e33dc0ef8ea90bc501ee3c58095064e108c03d80d5001e33dc75480a481ab108c31d80d4812b06643c583270c76016c7d084230f121dec081875503be178c10181b306f2406a009c63b0846004c03d809501ab06cc1b6841d203502563c5800f19ee3aa411b407b83c202f44054013833606643c5832700b63e84211801100263c5c8988093199e178a009c4230f16004c0b9863b03320c9c02d8fa100be091c2f18ea9001a177403d827080bf1e2c191831f0282004467b8f93121a0e64017c4c10ff9004e0cc878b064e016c7d080110aea074400988c1019e042447c844119e1004e0e888c10212001447c8ceb08aa08944e24011802200bc0bc80128087384c34840138846004a017c0ff033200460088789002203e4017803d8306310a017c0111e2e03e417a849302da098c0ab887080231e2c07c80430b96004418f8323005e41042b481d1046e00f4191831f028222c46a8403d98de0784438851310b900be30a84930916087a008cb1d00b61e2c01e80e50166116407c80430c76172c0088ec70bba017c0e8812908ae04640178c3f0392354202fc3b901fd004631d85cb01fe115c31d85cb1996004407683d71fb61212021c0f90a72124c0218d410ada0bcc2e5821e808715b417980d4807b172c01e848f0a9e016c01e8fa10086017c04a842312c6107c24b819b019e06bc19d8fb7001e0d3c41b41af81fe2302067c1c7013e384c46a4095833200f202fc1790079010e0bc81d0807b18ec01e8043019e)) (q (ReplayFast.packedGroup 6 0xc3c31985dd015a27fc4bf400f801e0264008844f12ca25c421589810bfa1554465409992a2003e04c842308ca003c0bf8ad908962b5a04cc5dd01322b5404e8011089e2cd466b80870bb6042486d84970219026604c8b0d1596117c14f87b7166e150c05b84d511562bd459d80d0816f00446a88b390a6207e40ec8a051a3a02e46a980ff09262a745fe8aee8133026422c80a5a15e1bec38286b10cee1abc14f85db0212047204fc0110bba15042f98d510d762a9c000409992ca044c586408f9aa203f203cc879003901a61798068801b17842ee88650a6216cc2d585b70b6a0b1407e84c31c6a05cc860802b0eae077c1f680a9001a024c03c8e410202396a03cc8310a89017e2ee85e100bd01ce0fc8a0e80d31774164804a80c715cc0f681f91449012e31b85e10bba012c07e805390f22192018c601178500668bd8018803b03944cb85fd0b9200744c885570312181200ec053077600744b789970bfa03943e284df0aaa007c10591891d6e0cbc01881a9054618fa029c0e500a625bc4c589970bfa17244b085590ec61bfc03140678b1227e47c5875903e6162a00ec01d03fa265c2fe80e50b921554856401d81ca01a40a28053131600744aa806700d207044cb855505e625bc2fe856b049e01cc03c802912c221d4376903a80f325bc4cb85fd01ca244c75b8891212a0a740908ec9034901a64cb85fd01ca15548c4405380d2023c04f800302de014c492815b01fe30dc5f180a90156026406983b5001a349c6828213043a348a029c0031306027c48980e500a6264465a81a520e201e2029c96f011e25844cb805301c9027e00e819912a9023e00e89550332123c034801d12aa18f4072809f034a0bb436c8991014a20f407f808e814b265c04f81a5003a255417686d91322155c07285fd1a9e462204fc09f124a265c2ad909501c9027e247856d01fe00744aa806901ca04144268991011f071c5c84069932e01a44c88557038217f48c480e480d3070407290e3003a255403482f30ad601e40df80e50b9a00744aa863d150a260c65a8077122501e600e895505e6173431e856b150a260c38986d902de25bc21691a080d300744aa8069034a0bb436c81990d0a244c0ad815280d3249434e899703823172031d04512f5017e0fc8864803b00740318990803b265c2aa801d130617fc07285c90ec63b9402f801d130617fc072806700d200a448989970aaa46240e085c90c0a15ac177864680d3019c2b58997003a260c2ff80e50b9225840b7892117923b943a287a510ca41245ba4067924a265c2aa801d130617fc07291890386039200ec01d12de03944cb85fd0aaa019675b85a71195018e4cb80e50b9217f42ab86050d5e228c07240618b8e1812029c1c7120900be52a89a300f2274a00fc87900ca01a400f86850d063b94387808f00a6228c413401f80a6007c0328063005e05443ed402f829600bc00f806500d2019c80187cb0faa17247f987131dca0ac461781c10fbe390c03087e2811f3fcc23a84311135018607585c080a70184017801f014a000c3e588130166400c344881b0d9a20e40294061816e029400f87d300061f7401786330bba1f54141879080a7400c345872f2232125c4108451096900be485801f01aa1f9200fc01f00d2019402986990e1e00bc06788dc805f000c0174053803e014c40380a501f221ea029c02f0006007c46e80530e2a1d2c485801f029226b4017902d11fa17344724053803e019403480ce805f007c421801f11e200bc403801f0b9201a4033890b0bfa3f3447e8029112a1564810402f803e029443d806300ce23dc06286aa803f0294017801f010a018402991cb011e44648a18faf01ed023e0478053003e18cc2ee85cb013e336449c83d902d1027e31985dd0cc9023e02982632232334c0c2830c80a7007c31985dd00ca01a403380530cca3662029c01f00a618cc2e5815f02c203ca029c6330bba01a403180670cca334200fc06900c6019c029808f0182027c05e8cd10a8e44646698acd003e086205ed1cb013e023c02985cb017a24e42ee8d3f223205341d840bd813e030404787f92285027e060808f00a601940318067013e061c0c6854719721fe442e409f811e03040298ab70bba172c2a3814720ae21dc00f85bf095a018c034806719a202f4208840d09b6027c2e040c189de023c8e6805300c6023c034806719a2151c1708828813f33740ee8ccc811f0bdc2e58633013d014e17b85cb0c66027c029808f01820194033810f021622144288999104d042e03280690bfe042c7f9410f80ca019c440884b1332206a085c5c50e2e042c8d2881482171c6436087170b8a12dc8d288468183014c03280690182215446b8833096e1afc38b8ff3114d0306029810b011e0bf431985dd00ca01a403391cd04e23662029c6330216023c2e5806100ca01a40338053239a36645d48bab0472043c0aa85c101d6223c47580c1203d043e03085cb021618cc029808f00ca01a403390b3021e235c2c788fa80a7020c04482f7091a04f415a8053047612a41738309017d043e04785c500ca01a403390b3239a2eac3bf8fcd0e1e22b47f988da821718cc0b082f70b9603ce0a5861a805f00bc17b80f2805f052c211846502160184248802e8217246417885c1092218e42e5806500c6019c2658c09032e) (ReplayFast.packedGroup 6 0x840c0800c8043005c00185dd0bc221e44328a1114c60084596401790f2005a01bc4cf09a62dba00cc7f71465005e2ee85e110ca005c298801913a621a414280370eb6018c2c340378372219200cc0170bba178443281ed011601a452240178bba178443280170032013c0398b4503f2287401b8b030126021c0248b6b0c4a15cc269874116ad00de2ee85ab005200dc02540938bba2d142f0886503f228742b5842b0b662c0c2af86010b1243bc8474073809e17742f08865002e024c04a80ad00e62f5413f40ad80920254049804f0bba17844328017142e173c05680b70ae6134c02a8af7152a14c42158804816f17742fc8b0a815b025404985dd0bc2219400b8a170b9e16dc3128b5d142202b45a88b0b16be14c420a8499239e1634090828b11122b82056c4d301570a7c3b2873f06bd025602785dd0bfa42d45a84093809e00642ee85e110ca024c85a8072812700a4024404f8bba17844328a170b9e16ac04e8531053e07640fc8a03166617f42b984d3011601542d480d315da0254508404b80762d5a024c069001900de04a800c8033177400c8b2d0bba2d2c85a8b64804321b4301809a803317742f0844b10c9005e2f085dd005a21e443280170896328200bc5dd005a21e42f08865002e01cc0fc8a1d08a2280a00bc0690bba21e42f08865002e00640e581df0275006600b856b0bba21e42f08865058a003407e82f70421005e2ee88790bc2219450b80cb1f0a17f40c9400b860630ac1768637002e000c0cc819b0016436c315859b006d002e00b8199000e21e40018b5d0606066c00e897305da18dc2db888901d2050c005802101260edc5f180490032012c0278c4d06ba273c52a8af718822bb2027c1050592182a024c87921f23224027845518f100ae1818637019a436a00bc00706060bb431b801721b600ac4b983030c6e0bb40038136802f001c18182ed0c6e005c09f862b0057012c66d4017860625cc1768637026d001e2e580110bba306c00383030d76436c42e8327097e20ac09f843f007a31bc01585dd0d7603fc00885f30245001e0088017097e02b460d85dd0c6e001c0c880eb063e3a543de8c6f18c212fc24b844f16b6030402480b3010e02740558cd702f902ae50389031685012625a83010e4e171c2e4873503da0d7c52f40078bba02b4055831f10ba172c0088a350092005c25f8c1b0f7a17cc02c8d51000e3e4c67b890d18ca0e6a003c5dd0fda004425f8c1b0b9618dc10180d71e2e310c00381d5199502ae05680111aa2005c3ce8395071e177402c87ed0c6e25e40e882f30656189c07b4017a286004488c831f0f3a41dc18d8cd3015a306c2ee85cb0c6e078402c839501561ee48e5840f0a8603641c48c59033e005c30a816b091a02dc12680ee802f00043ce838f0b96186c2b7821b01be34cc6928d3703d625e46368c1d18d6090c00b8c0481bf334c2ee85cb08c2058c7ed911709063ac435a8abe8157450c66980ad015615ea056c0ad01f64462056c5dd0c6e02b407d862a815b32ac0808f1f003619142ee87ed00223c4481184bf092e113c60d85770cfa2324480812d0ca6035c081824716b603041cd834701be02b45a78300815b091c61e919d137e27144e382a5015904060088c1b0bba03ec42e810112021fb409680d710ae17cc07f81228203046442b40fb863e215a07cc1d1026503de4bc8001218a3d4c692919303d6224a079c0ff182103be0e8897881d7217418f819080970c9c02540e38ce632ac18187b51856066c65940df81be027414f915e81a3175c44140ada15e10ac06886fa80c3014c58980eb15e6157c03085fd1699018605681c114d640c403040ad81d62bcc5898a6b01c602b45a3856b01de13ec1a38b4d0ab2082a077c0ad0a862d1a075ca6b162603ac07785990c662192077cb1301de2d0422f897681df03ac31c845281d702b45a380e3162603ac56785cd01de2d04247883d15423cec35386c7188d03be0568b4701d644cc432854318ae16cc47a40ad81d62b3c5358367015a2192075c053002211945a08011089e29ac589829f22be00445898a6b089e172c31b80ef0aa6401401d87251672332c4da855d0b4612e45a383c501d62bca077ca6b1e0e2d32075c5cd012a038e5058b4d0ab629ac2fe883e81ab172407540d381a621e48fb8ac881a72b0c06983671591034e0698ac50a8247ba069cac3089628da068c5db02121ac438387ad23ea1132067c29f114603ec35284970d6223bc85b40c58932075a060c5a11546331c77c9149193502f624781048173144c315401f803e09a2033c55f0b92105403340b783762c0410c4099802231f2007c8790132003c5af8555233d027e5ba81c1231102660078a7910be0264525855f235d026653c836714e622ac53a881703d9003e2ee800f14b2026451d801108ca039453280b3085602dc407809f14e602e4525841503ae125c07740b994ca18cc2ee8c7b01ca0ee445580ff14ea35441fe409f813228ec00884650166113c0728a6502122964215855d0a6e038c525809f1142232a05bc5410be6023c53a409f802218cc2ee8c7b08ca172c1678457013e03fc67a40998c66177418788f50a8229d404581ec801f18cc2ee800f061e02b404c89ff163502660568099061e18cc2ee8283016e08cc5a940b78c66177418789fe8133))) (q (q (ReplayFast.packedGroup 6 0x4de43c8608826721e47c2412d90f2225a094c8791089048643c8b16823b21e4552411990f22d1208bc87914dd045643c8a8e822321e456f410f90f22bb2086c87913e9042e43c8a54820f21e455d410590f2266a081c8791489040643c8a3281f721e453140f790f2280a075c879143903a643c89e681cf21e440440df90f22a5206ec87913b5036e43c8a9a81b321e443140d790f2283a066c87913a5032e43c89a2819321e44db40c390f226c2060c87916b902f643c81bd0d0e026205cc2c9004d007643c81ed053e2d4459991490039010e43c8042816f1dc400740b59c6a077c2618ebe815b14ec29b8098815742bc22a914481332dbc2fe8c93233a2a1a025c56d091e012a04ac4650131024e2e486a880ef28e456885fd00ee467203ec003001d01de2aa8ad08013002461d4073801232c2037c00900ed01ae00489a080d300242a740638012115a02fc0091f51016e0048200809f002440c404b80122132024c0091139011e0048ec4808b00242df40418166268c51985e914dd00e6245800e806f113c0324035801205ea013c00d0d75007e638801080270a4c65382c519a90026024801f17be004c2e5800917ca0e041ca838d17ba2f845ed8879003a1b5478b8b8c801300245e2801f0b062f7a00fc0130b9a16b42d585cb07260dec5f2805b00260e4c5f28009178a385c0f98bb28027004c00f804b006a17340f5819d1725007e00f802700822dca013c1f1020d007e0048b79008e2ec2009c0090b9a172c009854516da078c5c18bd7007200242e686130c1e06b401b40138096011400f8027008a017c009804b003e17340e8804f0a2600e2027c5cd03a2013a02fc04b008a007c28a851b17ea16045fc40138096011400f8013004f2e0c5c085130b022e12009c04b008a007c0098beb17da144c2c08bee8027012c022801f0026144c1cd80270071004e10d804b09fa007c2e6805f00c601a45f480db0db6195c7ec81f1171e004c5dc40698b02012a031c5cb05922f7a02fc027009f013c0f88bb4809f16040f88bb8809700240248bc4808b00240228b79003e2f4c294857d17b2146c1cd8009004e017a022c1f70095009e02289c8803f013c013801f001207dc02fc1f51761013e00f800916f2012e01381f316e5007e01a8027003e002405a800903e2011e0f38bba803f009c00f8047036a3c82023c0090c26183c124805f0b9a172c00d4035804e2dcc0048b79020e009c5b980090b9a184c2e5860f1c6a092400d401f803e00d41c78b82806b007c0048047071e00d2023c01f004e0e3c5db401f804e007c02f404183d62eba00fc047001216ac303801f16f22e0c0f280b916ed007e0208009009e002400f83850069007e023804100120e7400f81f11799007e27e800903e22f2c0f38bbb0a262f6400f804b0d2a2e5200fc2650012007c0bb8b9d172a039c7b2404f83e22f3a020c02706f20102025c0090192030c5c54047804e002402385cd0b961512020c009008d00e60f88bb6806f27dc0e84027809200245e28b7b004e07ac00040278c22184c303860f006e00e200dc87914450026013800900de006c0358cdf212500de02089c8804f009c01b8327009500de06e8f1a804f00dc0278063029203742e58f5b059a22d40d18f8917ce009c5c68eed11fe079c7a88000804f172c16685290b9a01cc5f08069003a0394013876708b6070c2cb4073895e0df41c78389097e0fec5ef807d17b501a630886130c0e183c08b8b9f1e8600e2027c5cb064e013a031c5cb071a0e541c083931e2e018c03483271a8a2f82034c5cb059a269c4838ee917c1018e2e58078809f06646a28958806f00dc024804e806f00dc7ad8327031e012a024c5cb059100de2e580dd0b9a01245118037017e0a642e586110b9a16b42d586130c0e183c1938be516da0dac29180390d2a0cc2024c0dd0c22173430986070c1e00dc14c832717664314024405f8b960b245d9405b8a462db2027c53b17c9012e30886130c0e183c07f803880933d4c01c40378b56181c13584708043076407e85f31a39006629b861e802f005c43c8b2d0042034c21180191651008600b887901da2cb200cc08b1655005e5888a5d022625a2006c5e10bba21e40068b6d0042005c00180490032177443c85e110ca003401b8a110b9e013c5a88b4b0096143c11e8af6809f000c43c90f9003a42bc61686fa80972d445a58565141d01262ee887903da003454385e110ca005c0018a79003214ac2b9804b047a083c4e9401990f2003400b80030bba43e450885e110ca18d450b85cf0b56324c0248a8714f207b45228a8901c232544e9804b091e15b47fe801880973bfc1658a54809321e46498865006e000c87c87f0801b005c00185dd21f2178443280490096003402789d3047a022c522404f802e17740018a110bc221942698a170b9e02aa006c6350bba28940c0823d0019012e00b80030bba43e45ae804b233a07b2025c5dd002e000c50885e110ca285c2e7804b14f232a452a404b89a6000c87c80aa8093005c00185dd21f217844328a1700be29e454481ed0096012452a404b89a6000c5ff808b148a35ac17689a300b6303c5194049818e1d145e440218bba1784010887910ca298c0fc8a02804321e400b8021000617842ee8865163e012405e8aed19522cca024c0170c6a) (ReplayFast.packedGroup 6 0x18d40c08003003a03040158053142e00542b5866b16e900ae03e83a50006180406085730f4a1d2c3ff8769019616440ba40138006003c06080b30b1207040098529005602642b58c13028900ae05980310005004e05980c1000616243008111001e00745e181c10c0202642b5809316ea01b2007c003059e003c040800301824254081807d003a042c1d28003059e051c06686350c02285c6ca812505f6004a007c01d0006003c059890301d5004e2b88573007e18aa007c003003a030403e800f03fe004c08581990196049c6454013800607fc03e82cf1e76355435582fb0e96144402984f10ae239fc016400f80fa000c0668cb503320412005c0410165000e001804b001e002c08580a70219003e2fe801c8017002c02e80c1002600ac01282f1003a01f40178a17004a01f408b8431020600742fe8e89092e003a017c5fd0b92159c0e187851dca0ab473c87170b4e0a745d3401380ba0a4c1628bc7018200cc0328013233a00ba032cf2b012e1a3c8a080a90a7e07844bc405d80160172025c003018204fc06e883f0201000e060801d0bfa000c06f81010b92012c08a8065010e42643b487030c922f0c0d380990a6215ac02980db0efa04740a18a4280cb04042e485fd00fa0e945e487450f4a014c0808bc3013215ac04f404b80060364032812b00950196060801d000604042fe80db02860192037c5b902a21f1a036c57300a5000e0018069803a17f4060919c809b18d4006862902764762023c03900d101162aa801c807f1784029400f803a0e945988129142e2f2430287450d9e1e94029803f001e308c042403f988e0402016c10d0216240c06f402b801e00b408682f1004a00ac5ff8032805b00b4029800f005603a401280e70516157c14980cd058a2f1c20082fb0c6a19cc662864a805b13f401581d9016a0132015c199004900a621880c4804b0214007c01d0006003c1cf8098801f15ac0078047029e003401290da801f0b1401682f10ad6000c00e800f1ac209240fe8cbd01aa014a007c02d05e215ac007802904a1003e2b5800f004a00b401f82f10056022404180bf02620c2c3bb835102b900a6178856b005a003c012803f10de08340148159005601bc001801d008609ec843804500e20bec172806d026a16cc1ac40718b9217f40a48401074a0aec088406d8ad618c45ba8c72808b083401682f1001e009401585bb05520d6201fc2f100de02a46c38309049204dc13685b70c6100b6001801d0086070457c402b8ad601b405180af13a2449c14c402585e215ac0128347092e01bc00185c9003a00a4021802b021e050439c402b8bfa0e9482e83c70139009600e80250ad6000c021877d005a014a012c56b003a00ac2b9877d00a5003e001801d0052010c1788139029e1a5c00786230c42187417382e503fa16f414e85bb02a60e8c8928e0d0a4e06ac02981c1055a134c2a8400f829e04e4178808b016e003c03885b906820092016c5730bfa1ba4063402b8052000c02185fd0056014c29880930016041a015c02b09aa00a409680030b9215ac29484d902ce04bc4d58797026a00b2015c5e10052000c02185fd012600ac083402d80860bc42fe82e5005a1784022402d85f600a42da802d020e0a2c0a440258ad600940e6803f09f1022e09c814f02ad01ce0f38cfe8097014c02083af0039006e039804b003501ce04c813d0036014c04d804080370264029801b0a8a07441e680cd050a347c0768b6d064e03e2020c199142e005659880030202022c00a810b000604043008b31008240943b4909b0dfe1cd43248725021601f4059800d029a43fc2b8840903da057c056807d0ad601ca0afc35f00a5053603e80b3092e0532020c0150216000c08080cb024e010407d81ed02520e9476987150e961e9409580528083000c080860116621dfc3878040802b000c080860101962cc43bf870f02be18dc034803901f600340939073092e18b417d801482bf000c0808b310117426c045415b88d212520acc4690769003e240800e82af120c0074153890a003a09cc139001d054621a800e829f1234007413785de076a070c55d054d01ae04a84ee80ab14dc1a5402d88da0f9200ac6011f59000e177800300d603ec2ca8b31022e00b413f40038216000c05980151ace165401685f88007005404c810b003a000c007805500a603842b989f101f50156085801d0006003c1d2801501320b4c00e80150216000c0078d672206045c24b8f90802b042c00e805500a604dc2b880150166000c0a89103001e1c3c08b8497109d005602a8053026e15c4257856b029e178400a808b8d8e022a09bc10b026e1d140a8c595142e2f2209bc05500a615ac0858595003a0bbc59881510166000c02f80e30ce6003c1da8103026e285c1d28e7f058a3bf40fe8e2505f63d6c0b241518016042c20a84af00aa014c2b58b31026e162c3ac814f8dfa01ca045cc4f020501ce08b80fb005a053a02ac10b003a15cc269856b05de022c65480550206003c03980b2829f219c6ed414d805a1e6a0a5c56906aa22ac1ef4075955e263c03a8b6280d715b403541499d2e041a04cc8790131010643c8040802721e400940f990f203e2017c879005d020643c8080828f21e44ee414590f22da20a1c879195d050643c8ca2827f21e4642413d90f22c1a09dc8791419)) (q (ReplayFast.packedGroup 6 0x5e24b80170027001c00e8005800a00ac22780a5003e0062002c0050025005e018800d0036002c012802700020bec2b8828b005e33ca006c02b089e0034010801b05060c4c03f80168063039400d800b004a03f417d8b87131900be16e80e0805b00ac1ca8002803f0764009c00b0001003e010801f0026003a002c0051481000e001800523dd00ae3c5800280530c440014027a286000a012d119000500863198002803f177c001401d800a034a00cc00512a5004e2a080028023150c001400f8bee000a005cd510005002600282c2800f01dc002c0030022001c00c802b0c76005400280850ad6002c2f78008800b000c00c802b0c760bd42558013001e005404e8005198e00745488a99014e10544ea8bad0ad6053c00580291952018200ec003000a003c00c802b0c760bd42558a610b1207043ff8743198e029c00e8aeb13d20d7c0aa8ae8803b000c0078cc7002a007c04e40198006007400380ff002600ac0078015002217cc002844f0226228c3568675023e015c57180190cd100762af8005003a3c1c0078005140202344d7401d87760074001801505e6004400385f30c7600ac34b815b0ad6002c07f800f115e2cbc0378020803b000c0078015013a10542af80050022113c2fe807a802700ac00780050026255c2af801d004a467200ec003001e004c4ab802b000a18ec00e81c10386245c4b68bad02aa053c654896a803b000c007801312ae157c00a809d000a00442278589037e0074356872b004e1e6a00ec2b10009004e0158569001e00142e48013007217fc00e81c105621abc302855512d900ae015800f002d00ae0508004804f000c00880070bde475a009c013000d00860018011000e17bc27e8531009e0082007c00f000616842cf800521560042012c0250bfa0014491808d12210096001800701fe17f400885f30ad6002c4c985311735007e00380110bde00142e4844f00ce046c3c9400f801e007c00185530022001c002844f00762d6c01c8012803f000c2af85550aa60044002844f223a00ec01c895f0006001c00885f30aa6447422780050aaa157c01d814f01fe00e46208e1909b2002c0ef8025161100760018007002217cc334400f8006004401b80048017007c001400987d60022003c0030036001c0e8879d001e004442b839501fe354407980730001001e001801b004e215c02c8007000617741798667060e0c140028095001e1724023801d1d963b9415881c11d82002a00ec003000a009c04a855d0aaa01d400b401b8322000a007c00305ea001c0358d3f0c7612ac3ce8529001e006c45c820b0009006e0028017198e3af2007c00305ea001c24982290bba065400d8347001e3c5c3f6863b095634fc42b8d5101dd006e0018011071e1e72002c003000a001a00ac09500050016001800503da00541dc801d139a134400d89c5085618ec0768063137e22e468685fd0bb60a94742401d800603b4059801b000a0ee400a88b91a1a039431d806303da17f400e8a5d145a10ac0ff80bb0c0a1dfc38686c10e8a07a454180b100a1007600180ed0036039431d800500c60ee400a81ed111a0c54517854103a2071429b80f10212356a00dc003000a18ec0768063077200540f68a69144e0c544e340158362000a002c0030022001407f801b002a150c33490c103da007403080258a62008200ec0e5003a297c298810903b23e846b1401d800617f4008844f0aaa09fa00ac01501c9006e07280051156005653480ab14b9001600180ff01da0044227855d0036005429b8b991a7201546378ec106fa0e241c78d2f1a5a34cc13f8c01000a306c3294015800603b405980e5000614dc00885f301fe03b422780151736015c78b8f0d06fe0e4401e80551bce00146a38d4b0b86300200dc5370006039452b801b021200442f785f301fe18ec63d8cf48037000c42b808f14bd006600180110be6006200ac003095e03fc00885f30a6e005400cc32718de3c440914015800600442f983271829004e00183232081003e00183e907c2185c8e5881c80170bcc2b68c5b051a314a001c045003a17f400180fb022e452c03c4003802a004c001800f0031000e00a801300fa17fc31a800b0006006c01a80c900ee035c099822680370054009801980fa002c0068019023a01f431a80f50191006601680da802b004c00580030c6a016c05e80148027002c0098025002b010c84a811c8027002c08c801301720682009c01300f2117c005811d0026000c53b90950266011c0d040138242002e0058019013a118c03c400f8006123c31a804901c615a400d400b801601e403e813b001a033a005c079089e081c22a800b0006123c20f86351812154c2ae856100be026407b8a8d0295002e03e85ff0c6a000c84a80db006a029c07b40038182285c00186010dc61c94007807900d2002c085400f8006030484a81168017002c22c82ea8017003c009800b002a00340cc807d000600ac016ccb5018500ae03e80030c6e03d40cc80c90033310403c40158026003c001801d002a014c08c84d3013a002c06886a51e7500560078015002615ac005809d023210ac3be834711d90056001800f0026002c00e80190131004e0078013003a005404c8d67000600ac03e83a50c022f2414b870f0ae20132015c0030032042a00ac0030182005484a810a802b) (ReplayFast.packedGroup 2 0x240078013002a001c000801f12d6003452f4001803a00540168005000e360c07280030036002c0118011002e00042ce860316fa071c0f5802909cd004607280111786005e00f898c800f027400e80b31882007c10b4005802a125c00b809d003200140034019803a0064018401d803e018200cc0910165))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27612 : (runProg 6 (evenMask 217) (s27612,get4 s27612 0) p27612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h10 h20 h27 h28 h30 h46 h56 h64 h76 h80 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27612 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4235,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R (R Z5273 u106 106) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2010 71),Z6719,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z271,(R Z4515 u106 106),Z271,Z271⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5401 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2344 u125 125),Z6874,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3449⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4695 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u27 Z1565 27),(R Z5734 u117 117),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2620,(R Z7086 u10 10),Z2620,Z2620⟩,Z3712⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4879 u76 76) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1854 100),Z6010,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2888 56),Z7258,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4279 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨(R u100 Z2069 100),Z6757,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u127 Z3245 127),(R Z7689 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4562 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5554 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,(R Z6897 u10 10),Z2429,Z2429⟩,Z3533⟩,⟨⟨Z599,(R Z4779 u76 76),Z599,Z599⟩,⟨(R u80 Z1640 80),(R Z5768 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2662,(R (R Z7108 u10 10) u28 28),Z2662,Z2662⟩,Z3757⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4948 u90 90) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1870 100),(R Z6195 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2944 57),(R Z7360 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4300 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5347 u90 90),Z1115,Z1115⟩,⟨Z2194,Z6803,Z2194,Z2194⟩,⟨Z3319,(R Z7739 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z334,(R Z4600 u107 107),Z334,Z334⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z5610 u106 106),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R u80 Z2489 80),Z6948,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3596⟩,⟨⟨Z646,(R Z4818 u76 76),Z646,Z646⟩,⟨(R u65 Z1703 65),(R Z5797 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2700 100),(R Z7147 u10 10),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3787⟩,⟨⟨Z864,(R Z5195 u90 90),Z864,Z864⟩,⟨Z1931,(R Z6411 u28 28),Z1931,Z1931⟩,⟨Z2965,Z7513,Z2965,Z2965⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨Z194,Z4415,Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z6830,Z2258,Z2258⟩,⟨Z3384,Z7823,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z370 71),Z4650,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,(R Z5648 u117 117),Z1487,Z1487⟩,⟨Z2570,Z7027,Z2570,Z2570⟩,Z3651⟩,⟨⟨Z687,(R Z4857 u76 76),Z687,Z687⟩,⟨(R Z1787 u36 36),Z5838,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7223,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3831⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5238 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1972,(R Z6554 u28 28),Z1972,Z1972⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7568 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R Z5279 u107 107),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z6731 u10 10),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),Z7623,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z290,Z4531,Z290,Z290⟩,⟨(R u20 Z1199 20),(R (R Z5408 u90 90) u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u126 Z2377 126),(R Z6884 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3456⟩,⟨⟨(R u27 Z503 27),(R Z4714 u117 117),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u127 Z1594 127),(R Z5743 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2635,(R Z7092 u10 10),Z2635,Z2635⟩,Z3718⟩,⟨⟨(R u71 Z748 71),(R (R Z4885 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1858 100),Z6039,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2901 56),Z7308,(R u56 Z2901 56),(R u56 Z2901 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4284 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5332 u90 90),Z1095,Z1095⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7695 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4570 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R Z5562 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2441 127),Z6903,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3566⟩,⟨⟨Z620,(R (R Z4786 u76 76) u90 90),Z620,Z620⟩,⟨(R u80 Z1652 80),(R Z5774 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2666,(R Z7124 u10 10),Z2666,Z2666⟩,Z3761⟩,⟨⟨(R u1 Z819 1),Z4989,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,Z6269,Z1894,Z1894⟩,⟨(R u57 Z2948 57),Z7492,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R (R Z5364 u90 90) u107 107),Z1124,Z1124⟩,⟨Z2207,(R Z6808 u28 28),Z2207,Z2207⟩,⟨Z3335,(R Z7751 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4607 u107 107) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5615 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2500 80),(R Z6961 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3616⟩,⟨⟨Z652,(R Z4824 u76 76),Z652,Z652⟩,⟨Z1729,(R (R Z5803 u107 107) u117 117),Z1729,Z1729⟩,⟨Z2738,(R Z7158 u10 10),Z2738,Z2738⟩,Z3805⟩,⟨⟨Z882,(R Z5200 u90 90),Z882,Z882⟩,⟨(R Z1948 u46 46),Z6497,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7519,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6838,Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u65 Z418 65),(R Z4658 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),(R Z5712 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2585,(R Z7041 u10 10),Z2585,Z2585⟩,Z3671⟩,⟨⟨(R u80 Z692 80),(R (R Z4862 u76 76) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u100 Z1792 100),Z5845,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2815 126),(R Z7238 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3839⟩,⟨⟨(R u20 Z974 20),(R Z5258 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1976,Z6626,Z1976,Z1976⟩,⟨(R (R Z3094 u28 28) u64 64),Z7582,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4262 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z5285,Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R (R Z6738 u10 10) u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),Z7634,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z294,(R Z4540 u117 117),Z294,Z294⟩,⟨(R Z1229 u84 84),(R Z5532 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2390 126),(R Z6889 u10 10),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3515⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4747 u76 76) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5755 u106 106) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R (R Z7097 u10 10) u28 28),Z2644,Z2644⟩,Z3735⟩,⟨⟨(R u80 Z788 80),(R Z4892 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1862 100),(R Z6114 u10 10),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2936 57),Z7328,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4290 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7723,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4582 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z5582 u117 117),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨Z2459,Z6909,Z2459,Z2459⟩,Z3572⟩,⟨⟨Z628,(R (R Z4791 u76 76) u90 90),Z628,Z628⟩,⟨(R u1 Z1672 1),(R Z5781 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z7131 u10 10) u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3775⟩,⟨⟨(R u65 Z845 65),(R Z5019 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z6358,Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z7497,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4391,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R Z5368 u90 90),Z1128,Z1128⟩,⟨Z2243,Z6814,Z2243,Z2243⟩,⟨Z3353,(R Z7757 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4616 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1461,(R (R Z5621 u107 107) u117 117),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4830 u76 76),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u100 Z1741 100),(R (R Z5812 u107 107) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2744,Z7202,Z2744,Z2744⟩,Z3823⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1952,Z6509,Z1952,Z1952⟩,⟨(R u57 Z3020 57),(R Z7526 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4447,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5390 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2318 u46 46),(R Z6843 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),Z4667,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1536 126),(R Z5719 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2605,(R Z7046 u10 10),Z2605,Z2605⟩,Z3679⟩,⟨⟨(R u7 Z716 7),(R (R Z4868 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),(R Z5864 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2825,(R Z7248 u28 28),Z2825,Z2825⟩,Z3860⟩,⟨⟨(R u20 Z982 20),Z5262,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1986 7),Z6653,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3115,Z7587,Z3115,Z3115⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4274 u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u117 117),Z5292,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u100 Z2057 100),Z6751,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3209 126),(R Z7646 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z298,(R (R Z4554 u106 106) u107 107),Z298,Z298⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5547 u106 106) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2402,(R Z6893 u10 10),Z2402,Z2402⟩,Z3527⟩,⟨⟨(R (R (R Z567 u10 10) u16 16) u28 28),(R (R Z4775 u76 76) u107 107),(R (R (R Z567 u10 10) u16 16) u28 28),(R (R (R Z567 u10 10) u16 16) u28 28)⟩,⟨Z1634,(R Z5761 u106 106),Z1634,Z1634⟩,⟨Z2656,(R Z7102 u10 10),Z2656,Z2656⟩,Z3741⟩,⟨⟨(R u80 Z800 80),(R Z4933 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1866 100),(R (R Z6131 u10 10) u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2940 57),Z7337,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4295 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5343 u90 90) u107 107),Z1108,Z1108⟩,⟨(R Z2157 u46 46),Z6797,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3302 126),(R Z7734 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4592 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z5604 u117 117),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6920,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3589⟩,⟨⟨Z635,(R (R (R Z4795 u76 76) u90 90) u117 117),Z635,Z635⟩,⟨(R u65 Z1695 65),(R Z5791 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2681 20),(R (R Z7135 u10 10) u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3782⟩,⟨⟨(R u65 Z853 65),Z5045,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),Z6398,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z7503,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4403,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1137 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,(R Z6819 u28 28),Z2249,Z2249⟩,⟨Z3375,(R Z7766 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),Z4631,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1475,Z5627,Z1475,Z1475⟩,⟨(R u121 Z2542 121),(R Z6996 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨(R u80 Z681 80),(R Z4852 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u100 Z1754 100),(R Z5824 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2780 62),Z7211,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3827⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z5231 u117 117),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1960,Z6530,Z1960,Z1960⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7557,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z267,Z4462,Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,Z6849,Z2334,Z2334⟩,Z3441⟩,⟨⟨Z436,(R Z4678 u117 117),Z436,Z436⟩,⟨(R Z1547 u90 90),(R Z5728 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,(R Z7082 u10 10),Z2611,Z2611⟩,Z3696⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1850 100),Z5986,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2869 127),(R Z7252 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3864⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5269 u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1995 7),Z6710,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3120,(R Z7591 u28 28),Z3120,Z3120⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4239 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,(R Z5275 u106 106),Z1041,Z1041⟩,⟨(R u71 Z2012 71),Z6720,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3181 62),(R Z7596 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z287,(R Z4518 u107 107),Z287,Z287⟩,⟨(R u20 Z1193 20),(R Z5403 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2345 u125 125),Z6876,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3451⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4696 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u127 Z1583 127),Z5736,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2623,(R Z7088 u10 10),Z2623,Z2623⟩,Z3713⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4881 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1855 100),Z6022,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2897 56),Z7267,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4280 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,Z5301,Z1083,Z1083⟩,⟨Z2071,Z6759,Z2071,Z2071⟩,⟨(R u127 Z3247 127),(R Z7690 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4564 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),(R (R Z5555 u107 107) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u127 Z2430 127),(R Z6898 u10 10),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3534⟩,⟨⟨Z602,(R (R Z4780 u76 76) u117 117),Z602,Z602⟩,⟨(R u80 Z1644 80),(R Z5769 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2663,(R Z7112 u10 10),Z2663,Z2663⟩,Z3758⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4950 u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1871,Z6245,Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7489,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4307 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R (R Z5348 u90 90) u117 117),Z1119,Z1119⟩,⟨Z2196,Z6804,Z2196,Z2196⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),(R Z4602 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5611 u106 106),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2495 80),(R Z6949 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3613⟩,⟨⟨Z647,(R Z4819 u76 76),Z647,Z647⟩,⟨(R u65 Z1704 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2706 100),(R Z7148 u10 10),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3789⟩,⟨⟨(R u20 Z875 20),(R Z5197 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1936,(R Z6455 u28 28),Z1936,Z1936⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7515,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4416,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,Z6832,Z2261,Z2261⟩,⟨Z3385,Z7834,Z3385,Z3385⟩⟩,⟨⟨Z387,Z4651,Z387,Z387⟩,⟨(R Z1495 u125 125),(R (R Z5708 u106 106) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2576,(R Z7037 u10 10),Z2576,Z2576⟩,Z3661⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1788 u36 36),(R Z5839 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2789 62),Z7225,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩,⟨⟨(R Z969 u91 91),Z5241,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1973,(R Z6555 u28 28),Z1973,Z1973⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4258 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,(R Z5280 u107 107),Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z6734 u10 10),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z7625,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z291,Z4532,Z291,Z291⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5410 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u126 Z2382 126),(R Z6885 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨(R u27 Z512 27),(R Z4715 u117 117),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u127 Z1595 127),(R Z5748 u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2638,(R Z7093 u10 10),Z2638,Z2638⟩,Z3719⟩,⟨⟨(R u71 Z749 71),(R Z4887 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1859 100),Z6058,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7309,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4286 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5333 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R Z6769 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7699,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4571 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5570,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u127 Z2443 127),Z6905,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3568⟩,⟨⟨Z621,(R (R Z4788 u76 76) u90 90),Z621,Z621⟩,⟨Z1654,(R (R Z5775 u106 106) u117 117),Z1654,Z1654⟩,⟨(R u56 Z2667 56),(R Z7126 u10 10),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),(R Z5008 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6271,Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z7494,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R Z5365 u90 90),Z1125,Z1125⟩,⟨Z2210,Z6809,Z2210,Z2210⟩,⟨Z3337,(R Z7752 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4608 u107 107) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5617 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2501,Z6962,Z2501,Z2501⟩,Z3617⟩,⟨⟨(R (R (R Z674 u10 10) u16 16) u46 46),(R Z4827 u76 76),(R (R (R Z674 u10 10) u16 16) u46 46),(R (R (R Z674 u10 10) u16 16) u46 46)⟩,⟨(R Z1734 u36 36),(R Z5805 u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2740,(R Z7165 u10 10),Z2740,Z2740⟩,Z3806⟩,⟨⟨Z897,(R Z5201 u90 90),Z897,Z897⟩,⟨(R Z1949 u46 46),Z6498,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7520,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4438,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z6840 u28 28),Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R Z4659 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),(R (R Z5713 u106 106) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2586,(R Z7042 u10 10),Z2586,Z2586⟩,Z3674⟩,⟨⟨(R u80 Z693 80),(R (R Z4863 u76 76) u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1797 100),(R Z5848 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2816 126),Z7239,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩,⟨⟨(R u20 Z976 20),(R Z5259 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,Z6634,Z1977,Z1977⟩,⟨(R (R Z3097 u28 28) u64 64),Z7583,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4263 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),Z5286,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R Z6739 u10 10),Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7637,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z295,Z4546,Z295,Z295⟩,⟨(R (R Z1230 u84 84) u120 120),Z5536,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),(R Z6890 u10 10),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4749 u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5756 u106 106) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z7099 u10 10),Z2646,Z2646⟩,Z3737⟩,⟨⟨(R u80 Z794 80),(R (R Z4894 u76 76) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1863 100),(R Z6118 u10 10),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2937 57),Z7330,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4291 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R Z5338 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7725,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4583 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u27 Z1353 27),(R Z5598 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6912,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3574⟩,⟨⟨Z629,(R (R Z4792 u76 76) u90 90),Z629,Z629⟩,⟨(R u65 Z1689 65),(R (R Z5784 u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2675 20),(R (R Z7132 u10 10) u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3776⟩,⟨⟨(R u65 Z847 65),(R Z5023 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R Z6362 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z7498,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4396,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5369 u90 90) u117 117),Z1129,Z1129⟩,⟨Z2245,Z6815,Z2245,Z2245⟩,⟨Z3355,(R Z7760 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R Z5623 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2518 57),Z6978,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z4833 u76 76),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1744,Z5817,Z1744,Z1744⟩,⟨Z2772,Z7203,Z2772,Z2772⟩,Z3824⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5206 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1953,Z6514,Z1953,Z1953⟩,⟨(R u57 Z3021 57),(R Z7529 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4071⟩⟩,⟨⟨⟨Z247,Z4450,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5391 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2319 u46 46),(R Z6845 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3433⟩,⟨⟨(R u65 Z428 65),Z4668,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R Z5720 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2607,(R Z7049 u10 10),Z2607,Z2607⟩,Z3689⟩,⟨⟨(R u7 Z719 7),(R (R Z4869 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1847 100),Z5974,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u56 Z2826 56),(R Z7249 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3861⟩,⟨⟨(R u20 Z983 20),(R Z5264 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1987 7),Z6675,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3117,(R Z7588 u28 28),Z3117,Z3117⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4275 u90 90) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5294 u117 117),Z1076,Z1076⟩,⟨Z2058,Z6753,Z2058,Z2058⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7647 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4555 u106 106) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5549 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2408,(R Z6894 u10 10),Z2408,Z2408⟩,Z3528⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),(R Z4776 u76 76),(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨(R u80 Z1635 80),(R Z5762 u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2658,(R Z7103 u10 10),Z2658,Z2658⟩,Z3753⟩,⟨⟨(R u80 Z804 80),Z4935,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1867 100),(R Z6163 u10 10),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2941 57),Z7344,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4296 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R Z5344 u90 90),Z1112,Z1112⟩,⟨(R (R Z2159 u10 10) u46 46),Z6799,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 Z3303 126),(R Z7735 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4594 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u27 Z1363 27) u28 28),Z5606,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2482,Z6925,Z2482,Z2482⟩,Z3593⟩,⟨⟨Z637,(R (R Z4797 u76 76) u90 90),Z637,Z637⟩,⟨(R u65 Z1698 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z7136 u10 10) u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3783⟩,⟨⟨(R u65 Z854 65),Z5049,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7506,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4404,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1141 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2252,Z6820,Z2252,Z2252⟩,⟨Z3376,(R Z7768 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z367 71),(R Z4635 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1476,(R Z5628 u117 117),Z1476,Z1476⟩,⟨(R u121 Z2548 121),(R Z6999 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨Z683,(R Z4853 u76 76),Z683,Z683⟩,⟨Z1757,(R Z5828 u117 117),Z1757,Z1757⟩,⟨(R u62 Z2781 62),Z7213,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3828⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5233,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1963,(R Z6538 u28 28),Z1963,Z1963⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7559,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,Z4091⟩⟩,⟨⟨⟨Z268,Z4463,Z268,Z268⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨Z2336,Z6850,Z2336,Z2336⟩,Z3443⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4679 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2612,(R Z7083 u10 10),Z2612,Z2612⟩,Z3707⟩,⟨⟨(R u7 Z725 7),(R (R Z4874 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),(R Z5990 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7253 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3866⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5270 u106 106),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1996 7),(R Z6713 u10 10),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3121,(R Z7592 u28 28),Z3121,Z3121⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5277 u107 107),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z6721 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7607,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z288,Z4523,Z288,Z288⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5404 u90 90) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2346 u125 125),Z6878,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3454⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4703,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u127 Z1588 127),(R Z5739 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2625,(R Z7089 u10 10),Z2625,Z2625⟩,Z3715⟩,⟨⟨(R u71 Z745 71),(R Z4883 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1856 100),Z6026,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7283,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5308 u117 117),Z1088,Z1088⟩,⟨(R u100 Z2074 100),Z6760,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3256 127),(R Z7691 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4566 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5557 u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u127 Z2435 127),(R Z6899 u10 10),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3563⟩,⟨⟨Z605,(R Z4782 u76 76),Z605,Z605⟩,⟨(R u80 Z1646 80),(R (R Z5770 u106 106) u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2664,(R (R Z7118 u10 10) u28 28),Z2664,Z2664⟩,Z3759⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4977,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1879,Z6247,Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z7490,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4308 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5350 u90 90),Z1121,Z1121⟩,⟨Z2198,Z6805,Z2198,Z2198⟩,⟨Z3328,(R Z7746 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),(R Z4603 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5612 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2498 80),Z6953,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3614⟩,⟨⟨Z649,(R Z4820 u76 76),Z649,Z649⟩,⟨Z1706,(R Z5800 u107 107),Z1706,Z1706⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7154 u10 10),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3801⟩,⟨⟨(R u20 Z877 20),(R (R Z5198 u90 90) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,(R Z6494 u28 28),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7516,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4427,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2285 100),Z6835,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3386⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u125 125),(R Z5710 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2581,(R Z7039 u10 10),Z2581,Z2581⟩,Z3663⟩,⟨⟨(R u80 Z690 80),(R (R Z4860 u76 76) u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1790 u36 36),Z5841,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 Z2790 62),Z7227,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩,⟨⟨(R u20 Z971 20),(R Z5243 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1974,(R Z6562 u28 28),Z1974,Z1974⟩,⟨(R Z3092 u64 64),Z7579,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4259 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R (R Z5281 u107 107) u117 117),Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R Z6735 u10 10),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z7627,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z292,Z4535,Z292,Z292⟩,⟨Z1210,(R (R Z5413 u90 90) u117 117),Z1210,Z1210⟩,⟨(R u126 Z2384 126),(R Z6887 u10 10),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3509⟩,⟨⟨Z515,(R Z4716 u117 117),Z515,Z515⟩,⟨(R Z1600 u91 91),(R (R Z5753 u106 106) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2640,(R Z7095 u10 10),Z2640,Z2640⟩,Z3722⟩,⟨⟨(R u71 Z751 71),(R Z4889 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1860 100),(R Z6062 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7322 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4287 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,(R Z5334 u90 90),Z1099,Z1099⟩,⟨(R u57 Z2089 57),Z6770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7715,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4575 u106 106) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5572,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),Z6906,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3569⟩,⟨⟨Z625,(R (R (R Z4789 u76 76) u90 90) u106 106),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z5777 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2670 20),(R (R Z7129 u10 10) u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z6278,Z1899,Z1899⟩,⟨(R u121 Z2951 121),Z7495,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R Z5366 u90 90),Z1126,Z1126⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,⟨Z3351,(R Z7753 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R Z4614 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5618 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,Z3618⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R Z4828 u76 76) u106 106),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1735 u36 36),(R (R Z5807 u107 107) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2741,(R Z7168 u10 10),Z2741,Z2741⟩,Z3808⟩,⟨⟨Z909,(R Z5202 u90 90),Z909,Z909⟩,⟨(R Z1950 u46 46),Z6502,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7521,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4442,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,(R Z6841 u28 28),Z2313,Z2313⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R Z4660 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),(R Z5715 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2599,(R (R Z7043 u10 10) u28 28),Z2599,Z2599⟩,Z3675⟩,⟨⟨Z703,(R (R (R Z4864 u76 76) u106 106) u117 117),Z703,Z703⟩,⟨(R Z1817 u107 107),Z5855,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z7242,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3858⟩,⟨⟨(R u20 Z977 20),Z5260,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1981 7),Z6646,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3106,Z7584,Z3106,Z3106⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4271 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1073 u117 117),(R Z5288 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2044 56),(R Z6746 u10 10),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3207 126),Z7638,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z296,Z4547,Z296,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),Z5540,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2396 u106 106),(R (R Z6891 u10 10) u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3522⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4768 u76 76) u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2649,(R Z7100 u10 10),Z2649,Z2649⟩,Z3738⟩,⟨⟨(R u80 Z798 80),(R Z4896 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1864 100),(R Z6126 u10 10),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2938 57),Z7332,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4292 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5341 u90 90),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7727,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4584 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u27 Z1355 27),Z5600,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6918,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3575⟩,⟨⟨Z631,(R (R Z4793 u76 76) u90 90),Z631,Z631⟩,⟨(R u65 Z1692 65),(R Z5789 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2677 56),(R (R Z7133 u10 10) u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3778⟩,⟨⟨(R u65 Z849 65),(R Z5024 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),Z6382,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),Z7499,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4399,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5371 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,Z6816,Z2246,Z2246⟩,⟨Z3372,(R Z7761 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),Z4624,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),Z5625,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6982 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R u80 Z679 80),(R Z4836 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1750 100),(R Z5819 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7204,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3825⟩,⟨⟨(R Z915 u90 90),(R Z5225 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1954,Z6515,Z1954,Z1954⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7535,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z261,Z4451,Z261,Z261⟩,⟨(R u71 Z1172 71),(R Z5392 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2320 u46 46),(R Z6846 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3437⟩,⟨⟨(R u65 Z430 65),Z4674,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),(R (R Z5721 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2608,(R Z7051 u10 10),Z2608,Z2608⟩,Z3690⟩,⟨⟨(R u7 Z720 7),(R (R Z4870 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1848 100),Z5977,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2851 u63 63),(R Z7250 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3862⟩,⟨⟨(R u20 Z986 20),Z5266,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1990 7),Z6682,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3118,(R Z7589 u28 28),Z3118,Z3118⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4276 u90 90) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R u100 Z2061 100),(R Z6754 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3243 127),(R Z7650 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4556 u106 106) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5551 u107 107),Z1235,Z1235⟩,⟨Z2423,(R Z6895 u10 10),Z2423,Z2423⟩,Z3530⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4777 u76 76),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1637,(R (R Z5764 u106 106) u117 117),Z1637,Z1637⟩,⟨Z2660,(R Z7105 u10 10),Z2660,Z2660⟩,Z3754⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4943 u90 90) u107 107),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u100 Z1868 100),Z6190,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2942 57),(R Z7353 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4298 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R Z5345 u90 90),Z1113,Z1113⟩,⟨(R (R Z2161 u10 10) u46 46),Z6801,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 Z3306 126),(R Z7736 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4595 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5608 u106 106) u107 107),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u80 Z2484 80),Z6926,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3594⟩,⟨⟨Z641,(R (R Z4816 u76 76) u106 106),Z641,Z641⟩,⟨(R u65 Z1700 65),(R Z5794 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,(R Z7141 u10 10),Z2694,Z2694⟩,Z3784⟩,⟨⟨(R u65 Z856 65),(R Z5052 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z6409 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7508,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4407 u117 117),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u7 Z1143 7),(R (R Z5376 u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6822,Z2254,Z2254⟩,⟨Z3380,Z7789,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4643,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1484,(R Z5634 u117 117),Z1484,Z1484⟩,⟨(R Z2556 u117 117),Z7016,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3645⟩,⟨⟨Z684,(R Z4854 u76 76),Z684,Z684⟩,⟨(R Z1763 u106 106),Z5830,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7216,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3829⟩,⟨⟨(R Z966 u84 84),Z5236,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R Z6542 u28 28),Z1968,Z1968⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7566,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4095⟩⟩,⟨⟨⟨Z269,Z4464,Z269,Z269⟩,⟨(R u20 Z1183 20),(R Z5398 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2339,Z6852,Z2339,Z2339⟩,Z3445⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4687,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u27 Z1554 27),Z5732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2613,(R Z7084 u10 10),Z2613,Z2613⟩,Z3708⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4876 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1852 100),(R Z5991 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2884 56),(R Z7254 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3868⟩,⟨⟨Z1023,(R Z5271 u106 106),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z5278 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6722,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z7616,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z289,Z4528,Z289,Z289⟩,⟨(R u56 Z1197 56),(R Z5406 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2347 u125 125),Z6883,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3455⟩,⟨⟨(R u27 Z499 27),Z4704,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u127 Z1589 127),Z5741,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2632,(R Z7091 u10 10),Z2632,Z2632⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z4884 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1857 100),(R Z6030 u10 10),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7285,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4283 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1092,(R (R Z5331 u90 90) u107 107),Z1092,Z1092⟩,⟨(R Z2080 u120 120),Z6762,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z3257 127),(R Z7692 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4567 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5561,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2437 127),(R Z6900 u10 10),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3564⟩,⟨⟨Z609,(R (R Z4785 u76 76) u90 90),Z609,Z609⟩,⟨(R u80 Z1649 80),(R Z5772 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2665,(R Z7122 u10 10),Z2665,Z2665⟩,Z3760⟩,⟨⟨(R u1 Z814 1),(R Z4987 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z6255 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z88,Z4379,Z88,Z88⟩,⟨Z1123,(R (R Z5363 u90 90) u106 106),Z1123,Z1123⟩,⟨Z2204,Z6807,Z2204,Z2204⟩,⟨Z3333,(R Z7750 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z338 7),(R Z4604 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5613 u106 106) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u80 Z2499 80),Z6955,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3615⟩,⟨⟨Z651,(R (R Z4822 u76 76) u117 117),Z651,Z651⟩,⟨Z1712,(R Z5802 u107 107),Z1712,Z1712⟩,⟨Z2735,(R Z7156 u10 10),Z2735,Z2735⟩,Z3803⟩,⟨⟨(R u20 Z879 20),(R (R Z5199 u90 90) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1945 u46 46),(R Z6495 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7518,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4430 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6837,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3388⟩,⟨⟨(R u65 Z415 65),Z4655,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u125 125),(R Z5711 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2582,(R Z7040 u10 10),Z2582,Z2582⟩,Z3670⟩,⟨⟨(R u80 Z691 80),(R (R Z4861 u76 76) u106 106),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1791,(R Z5843 u117 117),Z1791,Z1791⟩,⟨(R u62 Z2792 62),(R Z7228 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3837⟩,⟨⟨(R u20 Z973 20),Z5245,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1975,(R Z6566 u28 28),Z1975,Z1975⟩,⟨(R (R Z3093 u28 28) u64 64),Z7581,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1060,(R Z5283 u107 107),Z1060,Z1060⟩,⟨(R u71 Z2022 71),(R Z6737 u10 10),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z7628,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z293,(R Z4539 u117 117),Z293,Z293⟩,⟨Z1222,Z5519,Z1222,Z1222⟩,⟨(R u126 Z2388 126),(R Z6888 u10 10),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3512⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4735 u76 76) u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,(R (R Z5754 u106 106) u107 107),Z1606,Z1606⟩,⟨Z2642,(R Z7096 u10 10),Z2642,Z2642⟩,Z3733⟩,⟨⟨(R u80 Z787 80),(R (R Z4890 u76 76) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1861 100),Z6098,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2935 57),Z7323,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3966⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4288 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R Z5335 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2091 57),Z6772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7717,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4576 u106 106) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5573 u117 117),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2454,(R Z6907 u28 28),Z2454,Z2454⟩,Z3570⟩,⟨⟨Z626,(R (R (R Z4790 u76 76) u90 90) u107 107),Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R Z5779 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2671 56),(R (R Z7130 u10 10) u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3764⟩,⟨⟨(R u65 Z843 65),(R (R Z5017 u106 106) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z6350,Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z7496,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,(R Z5367 u90 90),Z1127,Z1127⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨Z3352,(R Z7754 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),(R Z4615 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R Z5620 u107 107),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4829 u76 76) u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1739 100),(R Z5809 u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2743,(R Z7170 u10 10),Z2743,Z2743⟩,Z3809⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5203 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,Z6506,Z1951,Z1951⟩,⟨Z3018,(R Z7525 u28 28),Z3018,Z3018⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4446,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2316 u46 46),(R Z6842 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1535 126),(R Z5717 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,(R Z7044 u10 10),Z2602,Z2602⟩,Z3677⟩,⟨⟨Z705,(R (R Z4866 u76 76) u106 106),Z705,Z705⟩,⟨(R u100 Z1845 100),(R Z5858 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7245,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3859⟩,⟨⟨(R u20 Z980 20),Z5261,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1984 7),Z6650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,Z7586,Z3107,Z3107⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4272 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u117 117),Z5290,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2052 u36 36),Z6750,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3208 126),Z7639,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z297,Z4548,Z297,Z297⟩,⟨(R Z1232 u120 120),(R Z5546 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2401,(R Z6892 u10 10),Z2401,Z2401⟩,Z3524⟩,⟨⟨Z555,(R (R Z4774 u76 76) u106 106),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5759 u106 106) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7101 u10 10),Z2651,Z2651⟩,Z3739⟩,⟨⟨(R u80 Z799 80),(R (R Z4899 u76 76) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1865 100),(R (R Z6130 u10 10) u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2939 57),(R Z7333 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4294 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R Z5342 u90 90) u106 106),Z1106,Z1106⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6796 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7732,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4591 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u27 Z1358 27),Z5602,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6919,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3577⟩,⟨⟨Z632,(R (R Z4794 u76 76) u90 90),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5790 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z7134 u10 10) u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R Z5027 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),Z6394,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7502 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z6818,Z2248,Z2248⟩,⟨Z3373,(R Z7763 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4627,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1472 u30 30),Z5626,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z6988,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R u80 Z680 80),(R (R Z4849 u76 76) u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1751 100),Z5821,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 Z2777 62),(R Z7205 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3826⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5229,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1956,Z6526,Z1956,Z1956⟩,⟨(R u57 Z3032 57),Z7550,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨Z265,(R Z4455 u117 117),Z265,Z265⟩,⟨(R u71 Z1174 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,(R Z6847 u28 28),Z2332,Z2332⟩,Z3439⟩,⟨⟨(R u65 Z431 65),Z4675,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),(R Z5723 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,(R Z7055 u10 10),Z2610,Z2610⟩,Z3691⟩,⟨⟨(R u7 Z722 7),(R (R Z4871 u76 76) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1849 100),Z5978,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u127 Z2868 127),(R Z7251 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3863⟩,⟨⟨(R u20 Z989 20),(R (R Z5268 u106 106) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1992 7),Z6694,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3119,(R Z7590 u28 28),Z3119,Z3119⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4278 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5298,Z1079,Z1079⟩,⟨(R u100 Z2067 100),Z6755,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 Z3244 127),(R Z7688 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4559 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5552 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2427 u63 63),(R Z6896 u10 10),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3531⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),(R Z4778 u76 76),(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R u80 Z1638 80),(R Z5766 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2661,(R Z7107 u10 10),Z2661,Z2661⟩,Z3756⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4945 u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1869 100),(R Z6194 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2943 57),(R Z7356 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4299 u90 90) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5346 u90 90),Z1114,Z1114⟩,⟨(R (R Z2162 u10 10) u46 46),Z6802,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3317,(R Z7737 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),(R Z4598 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5609 u106 106),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u80 Z2487 80),Z6931,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3595⟩,⟨⟨Z644,(R (R Z4817 u76 76) u107 107),Z644,Z644⟩,⟨(R u65 Z1701 65),(R Z5796 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2695 100),(R Z7146 u10 10),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3786⟩,⟨⟨Z859,(R Z5194 u90 90),Z859,Z859⟩,⟨Z1928,(R Z6410 u28 28),Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7512 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4408 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5377 u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z6829 u28 28),Z2255,Z2255⟩,⟨Z3382,Z7808,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4644,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1485,Z5636,Z1485,Z1485⟩,⟨Z2560,Z7026,Z2560,Z2560⟩,Z3647⟩,⟨⟨Z686,(R (R Z4855 u76 76) u117 117),Z686,Z686⟩,⟨Z1765,(R Z5833 u117 117),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7217 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3830⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5237 u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1971,(R Z6550 u28 28),Z1971,Z1971⟩,⟨(R u121 Z3046 121),Z7567,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4099⟩⟩,⟨⟨⟨Z270,(R Z4514 u106 106),Z270,Z270⟩,⟨(R u20 Z1187 20),(R (R Z5399 u90 90) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2342 u125 125),Z6864,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4688,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u27 Z1564 27),Z5733,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2619,(R (R Z7085 u10 10) u28 28),Z2619,Z2619⟩,Z3710⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4877 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1853 100),Z6001,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2885 56),(R Z7255 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3873⟩,⟨⟨Z1032,(R Z5272 u106 106),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6718,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27612 ok27612)
