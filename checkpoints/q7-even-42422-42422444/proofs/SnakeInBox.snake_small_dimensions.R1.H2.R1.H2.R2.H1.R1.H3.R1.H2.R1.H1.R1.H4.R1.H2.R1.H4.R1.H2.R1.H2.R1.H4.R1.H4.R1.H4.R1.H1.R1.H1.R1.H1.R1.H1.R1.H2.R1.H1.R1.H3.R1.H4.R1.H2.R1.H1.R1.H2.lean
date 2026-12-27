import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 8560081971703559094304) (lf 90117)) (node (lf 10805829783) (lf 6346382606463792283672) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 9371927868729675431980) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 892973) (lf 1044928579017981960) (lf 892973) (lf 892973))) (node (node (lf 352267) (lf 83572212432920) (lf 882806693846089776) (lf 352267)) (node (lf 2751766533) (lf 83568655761432) (lf 2751766533) (lf 2751766533)) (node (lf 5167996941) (lf 1144019866924777536) (lf 5167996941) (lf 5167996941)) (node (lf 141303956185273) (lf 8781343810401557757964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422724115) (lf 918828887084204043) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 8265060165114212745244) (lf 3288719403) (lf 3288719403)) (node (lf 15034163352) (lf 1035947767908483156) (lf 15034163352) (lf 15034163352)) (node (lf 3162383) (lf 6051252713483388846100) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667668) (lf 123154362794056) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16577454231) (lf 1035940071326973992) (lf 16577454231) (lf 16577454231)) (node (lf 123710025212065) (lf 738671705165299720) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 891813891356016662) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335429) (lf 3375481) (lf 828753601907441700) (lf 1335429)) (node (lf 35736342700049) (lf 918817891967893528) (lf 35736342700049) (lf 35736342700049)) (node (lf 42336097181763) (lf 119852807815226) (lf 42336097181763) (lf 42336097181763)) (node (lf 909421) (lf 118760006991880) (lf 909421) (lf 909421))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 118760007991358) (lf 112711552966797)) (node (lf 1035923583015338118) (lf 9150593950447406153752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647239) (lf 1008918473160097864) (lf 647239) (lf 647239)) (node (lf 2089087) (lf 8560036924712169029644) (lf 2089087) (lf 2089087))) (node (node (lf 1677893651) (lf 105557411708939) (lf 1677893651) (lf 1677893651)) (node (lf 16040452267) (lf 9150566931048665137180) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 1117019159478976598) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 972868788909555732) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 1117004865827602443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104749883086422042) (lf 1117012562409111592) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1900708) (lf 765694402843820040) (lf 1900708) (lf 1900708)) (node (lf 3506497) (lf 828750302701420570) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 972886382169604132) (lf 4630585349)) (node (lf 123705863938201) (lf 864774695634288664) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768226848774) (lf 139646433132602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1008892084880637963) (lf 130856380727406) (lf 1187975)) (node (lf 10994520702000933650442) (lf 774704902646890524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 647241) (lf 1035947767908483144) (lf 647241) (lf 647241)) (node (lf 17249067257) (lf 891813890684928012) (lf 17249067257) (lf 17249067257))) (node (node (lf 85771907383428) (lf 136348502523962) (lf 85771907383428) (lf 85771907383428)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008927827197264028) (lf 666609718919331852) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178789) (lf 972885281584218132) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638235) (lf 123154362794070) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114341567) (lf 864785691287486508) (lf 17114341567) (lf 17114341567)) (node (lf 135805726957799) (lf 909811792090447880) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 7305676349792728727578) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 136348502523915) (lf 8191210143922015158310) (lf 581639)) (node (lf 2885984291) (lf 9150449835259330035736) (lf 2885984291) (lf 2885984291)) (node (lf 7047028745) (lf 105558888218688) (lf 7047028745) (lf 7047028745)) (node (lf 16712130791) (lf 5903633720499123699724) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 123154362794024) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 1144000075715264540) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1117004865827684428) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 999917873928060940) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 1008911876090232843) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328146415636) (lf 981890277923356712) (lf 169328146415636) (lf 169328146415636)) (node (lf 140202833862875) (lf 675616911396012040) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195179) (lf 6493974572352735019030) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939732) (lf 1035951068658057312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389105) (lf 918828887621337132) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274569) (lf 101166075904008) (lf 7047274569) (lf 7047274569)) (node (lf 3391835) (lf 972886381498515482) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 909828290536620064) (lf 155655)) (node (lf 12819095707) (lf 7526974227183351070744) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 7449927727) (lf 909823886718533640) (lf 7449927727) (lf 7449927727))) (node (node (lf 1400971) (lf 83572212531224) (lf 999900284157935664) (lf 1400971)) (node (lf 94569074278532) (lf 1116976278525345816) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315496973) (lf 8265123235300205346880) (lf 7315496973) (lf 7315496973)) (node (lf 1153058410315186360) (lf 828750301761896460) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570224147) (lf 94567060389932) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 981870486714220572) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007576) (lf 1117015860944044116) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 126450682888203) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986675349635222) (lf 119852807913512) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709890961569) (lf 855765297221763080) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 8191210135125922136086) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3473785) (lf 828755800930730020) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 1008889885857480728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953832472922519257092) (lf 139646433034298) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909361) (lf 1044942872669356040) (lf 909361) (lf 909361))) (node (node (lf 7527046286980775231620) (lf 864776894657298443) (lf 999906881764573252) (lf 7527046286980775231620)) (node (lf 26940786663433) (lf 9372062965723380514840) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 5772050504) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544902398014) (lf 7453250294686092181516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46731190542357) (lf 112155286781959) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 9371954881531346681884) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 9150593986731289870426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 7305703368091958116372) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 119852807913483) (lf 1286173) (lf 1286173)) (node (lf 105565801250972) (lf 1144037459110920232) (lf 105565801250972) (lf 105565801250972)) (node (lf 1892455) (lf 891795194289242120) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 972865490777276442) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7305703377987562766374) (lf 2483200005)) (node (lf 106113677861009) (lf 83568655548440) (lf 106113677861009) (lf 106113677861009)) (node (lf 126457193447558) (lf 136347495612474) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 999917877283504190) (lf 1302667)) (node (lf 783720904639398026) (lf 8264916049926136627228) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167980561) (lf 1117015860944044104) (lf 5167980561) (lf 5167980561)) (node (lf 17249018049) (lf 7305766414088694906892) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830836387863) (lf 139646432919563) (lf 47830836387863) (lf 47830836387863)) (node (lf 864788446912544912) (lf 112155286781992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701911) (lf 101165405528090) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 8191246162823429537812) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 136347495612423) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 135805324288167) (lf 747685501624123400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 7305703371390492999706) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541666164741) (lf 702645114081869848) (lf 8191246172719034187814) (lf 22541666164741)) (node (lf 6644097059) (lf 83568655663128) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500821782538) (lf 1116998268757803072) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023655) (lf 7453160222693544607756) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 126450682626059) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 8043645193033766928412) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 9371927886321861476428) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 6493929535256949604372) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527668744) (lf 1144019867529101376) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12416606359) (lf 1144019866924613672) (lf 12416606359) (lf 12416606359)) (node (lf 140202699612367) (lf 747674506507681800) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 8191075027137100775446) (lf 3440941) (lf 3440941))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 94563772039212) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032777) (lf 792724797103849480) (lf 8121032777) (lf 8121032777)) (node (lf 3162463) (lf 8781650062872800903194) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 7305793446681575456800) (lf 548875)) (node (lf 14966841503) (lf 8264843990133075312664) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 105558888153146) (lf 13356277955) (lf 13356277955)) (node (lf 17114718439) (lf 107764488110088) (lf 17114718439) (lf 17114718439))) (node (node (lf 80999653353768227677749252) (lf 1008889888475185176) (lf 7305793455477668479024) (lf 80999653353768227677749252)) (node (lf 10846892702916925472774) (lf 1035911484024733720) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121509793800333) (lf 8486511185782886891584) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007707) (lf 972865489837752332) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 1144000075715477532) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002698) (lf 1144050653250650196) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 6125057704176870785044) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 139647037456456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 139646433132584) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 118757188075528) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244351) (lf 8191246163922941165590) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3219847) (lf 972874287541518372) (lf 1335443)) (node (lf 88521357631641) (lf 774702702684110872) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 1008918473160097850) (lf 1630279) (lf 1630279)) (node (lf 1657385143260479536) (lf 118760812396552) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 90119) (lf 85767544340491) (lf 118760544862278) (lf 90119)) (node (lf 57727649128485) (lf 85767544438812) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 136347495596104) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388927) (lf 828759097855049740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704425477) (lf 5637619723) (lf 5704425477) (lf 5704425477)) (node (lf 4362477615) (lf 864785690750451752) (lf 4362477615) (lf 4362477615)) (node (lf 990912328639266970) (lf 9372063002007264231514) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 882806691967041556) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 126452897726548) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 94562832302124) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273252903) (lf 1044917583901540360) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 828753601236353050) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 9060024331) (lf 882806693175001126) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 1116976278525132824) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 57729259987013) (lf 1144034160575987770) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 3892641803) (lf 1044953873959944260) (lf 1433735)) (node (lf 24741897609229) (lf 864776894657544220) (lf 24741897609229) (lf 24741897609229)) (node (lf 598033) (lf 1144050653250650184) (lf 598033) (lf 598033)) (node (lf 3187075) (lf 8191237151226128269324) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 918839882200645643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 483379) (lf 123151745237032) (lf 483379) (lf 483379)) (node (lf 52232909938767) (lf 101166210834470) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 1071975468502990868) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638229) (lf 1008926172358901850) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028272) (lf 918828887084433452) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 891800691847462920) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 882806692369694746) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134926082057) (lf 83566776221703) (lf 8781650069469870669862) (lf 40134926082057)) (node (lf 12013838499) (lf 1116976278525247512) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 8265060184905422045248) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924214) (lf 6125012663782550487052) (lf 25233924214) (lf 25233924214))) (node (node (lf 401425) (lf 139647037456424) (lf 401425) (lf 401425)) (node (lf 103915728511117) (lf 85767544700956) (lf 103915728511117) (lf 103915728511117)) (node (lf 65427317907527) (lf 9150621000632472748108) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260681) (lf 8559964871516177481748) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394327) (lf 5637734411) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416508055) (lf 119852807815208) (lf 12416508055) (lf 12416508055)) (node (lf 1144037465621479582) (lf 882782497342062600) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211569) (lf 7305658333195195957270) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 1116987273641623596) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712016103) (lf 909818389160312840) (lf 16712016103) (lf 16712016103)) (node (lf 3342687) (lf 7305658338692754096160) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 999917875270238240) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 774702701744554008) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 1144019866924613690) (lf 14161600707) (lf 14161600707)) (node (lf 17114718383) (lf 122058139484168) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479126669) (lf 1143997876691730443) (lf 8560181059691454447664) (lf 112710479126669)) (node (lf 10847144907794593103878) (lf 8486484142194890063896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 9372062987713613070400) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105565) (lf 972867688861040652) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 1116987273641295883) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 1116978477548617756) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350227) (lf 1144034160575987798) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326231) (lf 972867689397911572) (lf 3326231) (lf 3326231))) (node (node (lf 120407194837147) (lf 981896874993221643) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 136347495612456) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 693636807732150280) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 8560289131788860375062) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3441021) (lf 118759605174308) (lf 1089541)) (node (lf 123705863954585) (lf 8043555118842196099096) (lf 123705863954585) (lf 123705863954585)) (node (lf 56630687883331) (lf 119852807913530) (lf 56630687883331) (lf 56630687883331)) (node (lf 974899) (lf 127557845188616) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 85771235803164) (lf 118760813297738) (lf 647199)) (node (lf 10920940892388331913224) (lf 1035913683047612444) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966972615) (lf 126450683002952) (lf 14966972615) (lf 14966972615)) (node (lf 1153061708850118846) (lf 8191147079233580695564) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 702645114753925252) (lf 119852807700491) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477609) (lf 94563771711528) (lf 4362477609) (lf 4362477609)) (node (lf 14832853149) (lf 82471626653704) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 1071957876316946452) (lf 3211553) (lf 3211553))) (node (node (lf 1279038238836817932) (lf 139647037456468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719620923834398) (lf 981879282807029804) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 65427854647335) (lf 792718200033984520) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 6494019610548032061466) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 112159246352395) (lf 999900283486847014) (lf 1105927)) (node (lf 8265006124671624741008) (lf 864774696976515096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729259986953) (lf 1117019159478976570) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 972858892767887372) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 112159246352424) (lf 8560289158177139441734) (lf 1695919)) (node (lf 11068532859376786292772) (lf 85767678803996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 1117004865827668044) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 8560181039900245147660) (lf 3260675) (lf 3260675))) (node (node (lf 711652314142883974) (lf 105562176667712) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466515) (lf 105557948629032) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 14497022075) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424553) (lf 828747003898052630) (lf 3424553) (lf 3424553))) (node (node (lf 103914386137229) (lf 1117012562409111563) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 1008900880974020652) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108013067185733798) (lf 1044923081459761160) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408215) (lf 999900282681540634) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605869320014209030) (lf 864774700399067160) (lf 891813892698193962) (lf 79791760605869320014209030)) (node (lf 801734203301724323) (lf 8265060162915189489688) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14698504387) (lf 981890277923520576) (lf 14698504387) (lf 14698504387)) (node (lf 136905775456473) (lf 7305604284502109274124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 96767761850508) (lf 864785690750451723) (lf 96767761850508) (lf 96767761850508)) (node (lf 846773498580123788) (lf 1035913683047874588) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672278) (lf 126450683002964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 5771952139) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819259543) (lf 139646433034280) (lf 12819259543) (lf 12819259543)) (node (lf 1843297) (lf 1044912086343319560) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 828759098526138390) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 1144040757645852683) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 1116987273641639980) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1949866) (lf 1071947978161569800) (lf 1949866) (lf 1949866)) (node (lf 3490145) (lf 7305676353091263610912) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 8781442900588476366880) (lf 155653)) (node (lf 12819112095) (lf 702645108646051864) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 8486511174787770613804) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315497005) (lf 101166881308680) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 918817895927611416) (lf 891813893100847152) (lf 614411)) (node (lf 10773096719422698307588) (lf 981868287690965016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 981890277923536960) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956054201) (lf 6051252709085342334988) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570207763) (lf 94567060373548) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007576) (lf 1117012562409111636) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211535) (lf 6125039689778361270292) (lf 3211535) (lf 3211535))) (node (node (lf 972878685320454294) (lf 123151745351691) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 855785096216887446) (lf 1117004865827602472) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 141302345490649) (lf 747678904554258440) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 118759605059606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 3408249) (lf 7305658340891777351716) (lf 1597573)) (node (lf 53330676293657) (lf 83568521183256) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734143692867) (lf 123151745351738) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449976881) (lf 999903577189629960) (lf 7449976881) (lf 7449976881))) (node (node (lf 6346382602072256233604) (lf 85765799510023) (lf 891820490707484740) (lf 6346382602072256233604)) (node (lf 26940786663461) (lf 9371954879332323426328) (lf 26940786663461) (lf 26940786663461)) (node (lf 778319) (lf 1035940071326974024) (lf 778319) (lf 778319)) (node (lf 69826438225983) (lf 828755799320117260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946329107) (lf 9060286522) (lf 1946329107) (lf 1946329107)) (node (lf 12819226791) (lf 9371927859933582409756) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 1144040757645852758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 8191102047635353419796) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615114) (lf 1144026463994478603) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559213) (lf 1144034160575987752) (lf 12953559213) (lf 12953559213)) (node (lf 15570862244) (lf 792716001010696200) (lf 15570862244) (lf 15570862244)) (node (lf 3522881) (lf 7010483408616565243930) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 999917875538673700) (lf 1409392645)) (node (lf 106113677893777) (lf 83567716024344) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768159698950) (lf 119852807929914) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1008892087766876188) (lf 1044957171689521246) (lf 1302673)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 794703) (lf 1117012562409111624) (lf 794703) (lf 794703)) (node (lf 17249067233) (lf 909828289194442764) (lf 17249067233) (lf 17249067233))) (node (node (lf 85772108734596) (lf 136347495383051) (lf 85772108734596) (lf 85772108734596)) (node (lf 864788446912544912) (lf 1144008871808172072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 792714906532446228) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8191237155624174780436) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682651) (lf 123151745466379) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117039) (lf 864785692092792876) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407277777095) (lf 118757590777864) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 7453250302382673575962) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 139647037456395) (lf 7305793449980110340134) (lf 1237127)) (node (lf 6644080675) (lf 9371810764144247308312) (lf 6644080675) (lf 6644080675)) (node (lf 1663051) (lf 981890277923422272) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 6272568601973985820684) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 123151745089547) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511147) (lf 864776895194464284) (lf 103915728511147) (lf 103915728511147)) (node (lf 119860928987282) (lf 1144026463994560588) (lf 119860928987282) (lf 119860928987282)) (node (lf 3449251) (lf 1071975467966119948) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 1035933476472012864) (lf 18143619751945) (lf 18143619751945)) (node (lf 20669825044) (lf 1008911876090232872) (lf 20669825044) (lf 20669825044)) (node (lf 123710025195679) (lf 693631310173929480) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 828750302432985110) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939724) (lf 1035951066443415563) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389089) (lf 918828887755554860) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274537) (lf 891802890870751240) (lf 7047274537) (lf 7047274537)) (node (lf 3440987) (lf 972888580521803802) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 118759605141536) (lf 548871)) (node (lf 14966579355) (lf 702645110390882328) (lf 14966579355) (lf 14966579355)) (node (lf 6644342851) (lf 9372062976718496792620) (lf 6644342851) (lf 6644342851)) (node (lf 8523735119) (lf 118759067353096) (lf 8523735119) (lf 8523735119))) (node (node (lf 1663115) (lf 83571944112152) (lf 1044936280431722544) (lf 1663115)) (node (lf 1368103) (lf 1143997876692221976) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 8486484164185122619456) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153058410315055288) (lf 7010483400919983849484) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 94563771711499) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 1008892084881096732) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1144037459110920276) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 972865490374623252) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 126453166161992) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287171734) (lf 123151745450024) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 141302345441441) (lf 882786895388639240) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522875) (lf 7305793441184017317910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3506553) (lf 972870989006585892) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 1035911484024356888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931139) (lf 112155823800378) (lf 13758931139) (lf 13758931139)) (node (lf 893033) (lf 118760543928328) (lf 893033) (lf 893033))) (node (node (lf 139275) (lf 85770967253020) (lf 1044942878038360132) (lf 139275)) (node (lf 57727649128487) (lf 85765799608348) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 119852807913544) (lf 7449731147) (lf 7449731147)) (node (lf 14093884496544365527102) (lf 972870987395973132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677893637) (lf 112155286781963) (lf 1677893637) (lf 1677893637)) (node (lf 26941189365801) (lf 9150620974244193681436) (lf 26941189365801) (lf 26941189365801)) (node (lf 999920078253867210) (lf 9371954915616207143002) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326235) (lf 972874286467776532) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 123151745449991) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1117019159478976552) (lf 1564735) (lf 1564735)) (node (lf 57731273482311) (lf 909809593067159560) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227973) (lf 7305649328194964455450) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 972874287675736102) (lf 4630683653)) (node (lf 123705863905425) (lf 981868287690752024) (lf 123705863905425) (lf 123705863905425)) (node (lf 126457663250566) (lf 1008926169741606970) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 7453376426261984362564) (lf 1433739)) (node (lf 1417261) (lf 8486276978811053899804) (lf 1417261) (lf 1417261)) (node (lf 794701) (lf 1144037459110920264) (lf 794701) (lf 794701)) (node (lf 17248821441) (lf 7453340366678639755276) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256524826167014998022) (lf 105562176553024) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105564995960976) (lf 5637619752) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690001951) (lf 792721503602212896) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 8560181044298291658772) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 136348502523990) (lf 103914386186381) (lf 103914386186381)) (node (lf 1144019871287591070) (lf 8486367059599694495788) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108608413863) (lf 792721498568917000) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 7453277323980437848090) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852209157) (lf 83571943735320) (lf 8560181054193896308774) (lf 40133852209157)) (node (lf 3422904355) (lf 981868287690866712) (lf 3422904355) (lf 3422904355)) (node (lf 12175256455500754599946) (lf 1144019866924679232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 8191029985643268849676) (lf 2039929) (lf 2039929))) (node (node (lf 139273) (lf 126453166161960) (lf 139273) (lf 139273)) (node (lf 103915460059277) (lf 9150449837458353291292) (lf 103915460059277) (lf 103915460059277)) (node (lf 186922681532436) (lf 8486511192379956658252) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178761) (lf 828744804740546580) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 1144019866924613643) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819308711) (lf 112155286896680) (lf 12819308711) (lf 12819308711)) (node (lf 140202699612319) (lf 765688905285599240) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 1144037459715145824) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 981879282807242796) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032745) (lf 101166210138120) (lf 8121032745) (lf 8121032745)) (node (lf 3244383) (lf 7305649331493499338784) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3539313) (lf 972886381901168672) (lf 286739)) (node (lf 8191210140627843104918) (lf 8486204919017992585240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 981890277923356730) (lf 13624713411) (lf 13624713411)) (node (lf 16040911055) (lf 108863999754248) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 1035911486239457304) (lf 972885283463266352) (lf 81000833945388945089052676)) (node (lf 88859811084653856798556166) (lf 1116976278525362200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 9150593972437638709312) (lf 120960038027460) (lf 120960038027460)) (node (lf 1007675) (lf 8781370831999322030092) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 981870486714236956) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844703002650) (lf 1008926169741606998) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 6493992585651732906004) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 112155823800331) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622809) (lf 119852807929896) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564909216) (lf 999880487445102600) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277119) (lf 8560181045397803286550) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8560081973902582349860) (lf 1597587)) (node (lf 106113677910173) (lf 7084324427007554584600) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 1117004865827602490) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007735) (lf 999910174259494920) (lf 1007735) (lf 1007735))) (node (node (lf 253963) (lf 85771235786780) (lf 999907981276201030) (lf 253963)) (node (lf 57727112224777) (lf 85767678656540) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 139646433132616) (lf 13893198023) (lf 13893198023)) (node (lf 140204310257855) (lf 7305703363693911605260) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83418980732527781374738436) (lf 9328820282) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 94562832187432) (lf 35737416605737) (lf 35737416605737)) (node (lf 999919527894007962) (lf 9150621011627589025888) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 891813891221798932) (lf 3490077) (lf 3490077))) (node (node (lf 10477894764999764770828) (lf 126450682986507) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956079) (lf 918828887084318764) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808365639) (lf 720660604922314760) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 7305658335394219212826) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 94567060045835) (lf 891813892429758502) (lf 11074183301)) (node (lf 8264866511433774596240) (lf 1143997876692008984) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 40136939708425) (lf 1035951066443415610) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 105562176487464) (lf 972888583474593862) (lf 1695879)) (node (lf 59926403964965) (lf 85766739279900) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644405983100600336) (lf 981896874993287244) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 10268893331) (lf 105562176651328) (lf 10268893331) (lf 10268893331)) (node (lf 417827) (lf 126450682773544) (lf 417827) (lf 417827)) (node (lf 69825364451415) (lf 118758396878886) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 8560289130689348747284) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682645) (lf 1008926169741606923) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926223028256) (lf 94563637723180) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365787996358) (lf 909815090625380360) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3490133) (lf 891813891624452122) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79790579942186610048679940) (lf 83571943882776) (lf 828759099868315690) (lf 79790579942186610048679940)) (node (lf 11476983971) (lf 1143997876692123672) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 9150503900445091135552) (lf 13758980291) (lf 13758980291)) (node (lf 25233924200) (lf 6272586616372495335436) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805715085) (lf 139646432772107) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 85767678918684) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 9372062994310682837068) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 6051225691885624573972) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007063) (lf 9328820296) (lf 119309428007063) (lf 119309428007063)) (node (lf 16577405095) (lf 123151745351720) (lf 16577405095) (lf 16577405095)) (node (lf 9371954918371161129118) (lf 891789696731021320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 972868789043773462) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 1144008871808499756) (lf 141300197695665) (lf 141300197695665)) (node (lf 16644907238) (lf 118758396182536) (lf 16644907238) (lf 16644907238)) (node (lf 3375457) (lf 972868789714862112) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 1071975469308297248) (lf 1106053)) (node (lf 53328528777241) (lf 83566776352792) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 112155286896698) (lf 14161633475) (lf 14161633475)) (node (lf 140203773452495) (lf 127555697704968) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552868493) (lf 1143997877564981272) (lf 999917876343980080) (lf 112711552868493)) (node (lf 11745419427) (lf 9150566928849641881624) (lf 11745419427) (lf 11745419427)) (node (lf 120960037978252) (lf 112155823800392) (lf 120960037978252) (lf 120960037978252)) (node (lf 2105533) (lf 6494001588452941152268) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 1144008872412823596) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1144000075715493916) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350219) (lf 1035951066443415638) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 6494001592850987663380) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603027) (lf 1008918475777507404) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957909034) (lf 139646433148968) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1594330349826490402) (lf 720658405899026440) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3408193) (lf 6051252716781923729434) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3473789) (lf 999900283352629284) (lf 872488965)) (node (lf 123708011454623) (lf 8486276976612030644248) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687948871) (lf 123151745450042) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007715) (lf 130856380121096) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 981870486713761803) (lf 999910180299456586) (lf 647215)) (node (lf 1400875) (lf 1116978477548240924) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 136347495612488) (lf 16040714439) (lf 16040714439)) (node (lf 1153061708849987774) (lf 8560081960708442816524) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 702645114753925252) (lf 123154362794042) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288670225) (lf 981879282806915112) (lf 3288670225) (lf 3288670225)) (node (lf 15101305037) (lf 87969184874504) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 7305766418486741418004) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305586188) (lf 139646433132555) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732696719070832476190) (lf 1008900880973905964) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 108203214782563847118798918) (lf 101165404733448) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 828755800259641370) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 9060401163) (lf 1044936279760633894) (lf 73735)) (node (lf 8265006124671490523280) (lf 8043645190834743672856) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7047028805) (lf 1144050653250650170) (lf 7047028805) (lf 7047028805)) (node (lf 8523800663) (lf 8191020978444014092300) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842271574581133446) (lf 5637472267) (lf 8781650087062056714310) (lf 7600842271574581133446)) (node (lf 90673421184014633310388236) (lf 981870486714007580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 1144026463994544204) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 8781541968785162420236) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 105558888153099) (lf 1253401) (lf 1253401)) (node (lf 3422855189) (lf 918839882200645672) (lf 3422855189) (lf 3422855189)) (node (lf 105784551419033653416149022) (lf 118760544362566) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 7305604289999667413014) (lf 3457321) (lf 3457321))) (node (node (lf 121506572181645) (lf 1117012563684425818) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421881) (lf 1035922479140896812) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720617126) (lf 747687700647411720) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424599) (lf 7453340374375221149722) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 864774695634010123) (lf 909828291207708714) (lf 1138699)) (node (lf 1351717) (lf 8486421091800106762264) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 1008911876090396736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905775456441) (lf 7453178237092054122508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 94562832187399) (lf 1204243) (lf 1204243)) (node (lf 846771849111306380) (lf 1116978477548503068) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419007622332438) (lf 136347495612500) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 7305604288900155785236) (lf 3244301) (lf 3244301))) (node (node (lf 119309428072601) (lf 9328836680) (lf 119309428072601) (lf 119309428072601)) (node (lf 12013854871) (lf 112155823800360) (lf 12013854871) (lf 12013854871)) (node (lf 6510338081) (lf 675621309442588680) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 7305703369191469744150) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 1144050653250650119) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 1144008871808516140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1654954) (lf 101166478606344) (lf 1654954) (lf 1654954)) (node (lf 3514795) (lf 8191120068630932701216) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 882806692772347936) (lf 286725)) (node (lf 14966595743) (lf 7084252369413516525592) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 882802288551657480) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 83571944095768) (lf 909828291610361904) (lf 1155211)) (node (lf 11611185315) (lf 1008889885857841176) (lf 11611185315) (lf 11611185315)) (node (lf 7315497029) (lf 1035933474257289280) (lf 7315497029) (lf 7315497029)) (node (lf 136904835801273) (lf 6125039685380314759180) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 94563637493771) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 9371864809538799108124) (lf 4228259887) (lf 4228259887)) (node (lf 16644776088) (lf 1144034160575987796) (lf 16644776088) (lf 16644776088)) (node (lf 3244303) (lf 828750302298767380) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320454292) (lf 123154631229512) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1107989974287270054) (lf 1144026463994478632) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025179297) (lf 792714901499052040) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 999900282413105174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3424633) (lf 972868789983297572) (lf 1204359)) (node (lf 53330676293649) (lf 83568655400984) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 126450682888250) (lf 46734412161093) (lf 46734412161093)) (node (lf 909417) (lf 891820483057057800) (lf 909417) (lf 909417))) (node (node (lf 7526974222789667537028) (lf 85765799510027) (lf 909834889216999492) (lf 7526974222789667537028)) (node (lf 22542605918217) (lf 9150620972045170425880) (lf 22542605918217) (lf 22542605918217)) (node (lf 909391) (lf 1117004865827602504) (lf 909391) (lf 909391)) (node (lf 14093884496544902529118) (lf 7010528436916257636364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5704425491) (lf 4832313355) (lf 5704425491) (lf 5704425491)) (node (lf 16040452263) (lf 8486511165991677591580) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 1144050653250650198) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 972870987932844052) (lf 3244315) (lf 3244315))) (node (node (lf 981870491076804746) (lf 9060401236) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 1035951066443415592) (lf 12953559197) (lf 12953559197)) (node (lf 1605796) (lf 101165136265224) (lf 1605796) (lf 1605796)) (node (lf 3547567) (lf 7305631313796454940698) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 828755801064947750) (lf 2483134469)) (node (lf 123705863938193) (lf 918817891968040984) (lf 123705863938193) (lf 123705863938193)) (node (lf 113263053914246) (lf 123151745466426) (lf 113263053914246) (lf 113263053914246)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1035913683047514123) (lf 972886383914434622) (lf 1433745)) (node (lf 11611234467) (lf 774704903452196892) (lf 11611234467) (lf 11611234467)) (node (lf 6510190665) (lf 1144034160575987784) (lf 6510190665) (lf 6510190665)) (node (lf 17249067201) (lf 118759604977676) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237015) (lf 136348770959418) (lf 1237015) (lf 1237015)) (node (lf 105564995961004) (lf 105557411708968) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690034775) (lf 101165002874900) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 7453376399873705295892) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 126452897726550) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117023) (lf 864785692227010604) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777063) (lf 1044919782924828680) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 972870988335497242) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 702645113813434392) (lf 7453376409769309945894) (lf 1368199)) (node (lf 2886000675) (lf 918817891968155672) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1008911876090298432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783975) (lf 7010438364923710062604) (lf 17114783975) (lf 17114783975))) (node (node (lf 139277) (lf 123154631229480) (lf 139277) (lf 139277)) (node (lf 97318390292621) (lf 864776895999770652) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647172) (lf 8265123241897275113548) (lf 186922681647172) (lf 186922681647172)) (node (lf 3482023) (lf 8781650055176219508748) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527685140) (lf 1035933474257109003) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819308723) (lf 1035933474257109032) (lf 12819308723) (lf 12819308723)) (node (lf 140202833862863) (lf 720652908340805640) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 7305631311597431685142) (lf 3309867) (lf 3309867))) (node (node (lf 8117414155484147122316) (lf 1117015861950873696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 8265060173910305767468) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500754985) (lf 118758261948424) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490139) (lf 8560199061995336056858) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 999900283084193824) (lf 155659)) (node (lf 12819095703) (lf 702645110525100056) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 105557948629050) (lf 5033746499) (lf 5033746499)) (node (lf 8523735087) (lf 1044931877552914440) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 981868287690473483) (lf 7305766433879904206896) (lf 1155085)) (node (lf 56627600613411) (lf 981868287690981400) (lf 56627600613411) (lf 56627600613411)) (node (lf 112713566560397) (lf 9150566950839874437184) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531562716496056) (lf 7305631306099873546252) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 1035913683047972892) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905995) (lf 1117019159478976596) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 8191075026037589147668) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 136348502523976) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989973884518550) (lf 126450682986536) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1153045214564942040) (lf 891794094777597960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162431) (lf 7453376400973216923670) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 3539321) (lf 828759099465662500) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 1116976278524985368) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 112155958018106) (lf 13758931077) (lf 13758931077)) (node (lf 892977) (lf 999907975236206600) (lf 892977) (lf 892977))) (node (node (lf 253969) (lf 918820090991050763) (lf 1071964475802632260) (lf 253969)) (node (lf 57727112241161) (lf 864776894657396764) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 123151745450056) (lf 6375989319) (lf 6375989319)) (node (lf 141304358756543) (lf 8191120057635816423436) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5704458261) (lf 112159514787898) (lf 5704458261) (lf 5704458261)) (node (lf 35737416622121) (lf 9372062967922403770396) (lf 35737416622121) (lf 35737416622121)) (node (lf 999920078253867162) (lf 9150621008329054142554) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 8560081965106489327636) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 123154362794068) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 1144040757645852712) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 118757322309640) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 7453223280784909303834) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 8560081975002093977638) (lf 10000375941)) (node (lf 123708011454617) (lf 1008889885857628184) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035941177349128326) (lf 1035947767908483130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1144000076319801372) (lf 972886384317087812) (lf 1695883)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 794697) (lf 1117019159478976584) (lf 794697) (lf 794697)) (node (lf 1157564758855778496) (lf 8191210129628363997196) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 84023517438318590189256710) (lf 105557948629003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105564995944592) (lf 5771837480) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825498701903) (lf 101165808181280) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 8560199058696801173524) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230797) (lf 139647037456470) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 101165807435784) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 8191147086930162090010) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 83565568262155) (lf 999917875672891430) (lf 40133852274697)) (node (lf 11208532131) (lf 1008889885857742872) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 918839882737614912) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307161192) (lf 8781325796003048243212) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 136348502523944) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 9371810766343270563868) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470535) (lf 9150593979034708475980) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 112155286896651) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819308695) (lf 5637734440) (lf 12819308695) (lf 12819308695)) (node (lf 1144037465621479630) (lf 792710503452475400) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522861) (lf 7305649325995941199894) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 1144037459110920203) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 1008900880974118956) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047028777) (lf 855775192826560520) (lf 7047028777) (lf 7047028777)) (node (lf 3277151) (lf 6494001599448057430048) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 8191246169420499304480) (lf 548883)) (node (lf 1318945) (lf 9150287705672744402968) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1008911876090232890) (lf 14161584323) (lf 14161584323)) (node (lf 16040911023) (lf 111063023042568) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 1116976279532273688) (lf 972886382974910512) (lf 81000834017446539126980612)) (node (lf 10847144904496058220550) (lf 1143997876692238360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713499443340) (lf 9371954901322555981888) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007725) (lf 828752500785184780) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 1035922479140667403) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1008892084881113116) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844702937114) (lf 1035947767908483158) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 828752501322055700) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 112159246434380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184537) (lf 123151745466408) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214430691488) (lf 1044916484389896200) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309887) (lf 972888580253368342) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3391869) (lf 855785095276511268) (lf 1597603)) (node (lf 123705863954589) (lf 774702703623634968) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 1144026463994478650) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 1044946171204288520) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 85770967367708) (lf 1044943977549987910) (lf 385035)) (node (lf 57727649128457) (lf 981870486713860124) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 119852807929928) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86321931657363) (lf 9060401210) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703017) (lf 918828887084204072) (lf 3288703017) (lf 3288703017)) (node (lf 15101305051) (lf 9372063008604333998182) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 118759605043220) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635348) (lf 136348502523988) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956063) (lf 94563637608492) (lf 69823350956063) (lf 69823350956063)) (node (lf 56631493189671) (lf 747682203089190920) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 7453232287984164061210) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 9060171787) (lf 909828290939273254) (lf 13221666949)) (node (lf 8265006124671624773784) (lf 864774696171208728) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7047028807) (lf 1117015860944044090) (lf 7047028807) (lf 7047028807)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 105557411561483) (lf 999917877820375110) (lf 1433759)) (node (lf 26941055082509) (lf 918820090991296540) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1008918473160163404) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 972886380558991372) (lf 3227907) (lf 3227907))) (node (node (lf 10671562903) (lf 105558753935371) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 136347495383080) (lf 417811) (lf 417811)) (node (lf 69825364451407) (lf 101166881923120) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375401) (lf 8781695095570539806740) (lf 3375401) (lf 3375401))) (node (node (lf 103914654638221) (lf 1035947770123173978) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 94563771940908) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365787996326) (lf 118757993480200) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539285) (lf 909828290133966874) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 83566776221707) (lf 7453277332776530870314) (lf 79791760533807327459983364)) (node (lf 12013854883) (lf 918817892505059352) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 9371864829330008408128) (lf 14698520779) (lf 14698520779)) (node (lf 141303956300009) (lf 828747003226963980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879456909) (lf 139647305891880) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123812) (lf 981870486714122268) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 65426780905495) (lf 119852807929940) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349909) (lf 5771952135) (lf 101715631349909) (lf 101715631349909)) (node (lf 16577405079) (lf 126450682888232) (lf 16577405079) (lf 16577405079)) (node (lf 1144037465621381278) (lf 118756651139080) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 1008900880974135340) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040681643) (lf 999890383049900040) (lf 16040681643) (lf 16040681643)) (node (lf 3408225) (lf 8191102054232423186464) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 8781695102167609573408) (lf 1138821)) (node (lf 35736342732817) (lf 864774695634141208) (lf 35736342732817) (lf 35736342732817)) (node (lf 945866985711370435) (lf 5637734458) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140203773452463) (lf 130854232637448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 85764591550475) (lf 891817192172601406) (lf 95118293049477)) (node (lf 15503515811) (lf 9371927857734559154200) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 112155958018120) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 828753600296828940) (lf 1810621) (lf 1810621))) (node (node (lf 7748434236364146507923) (lf 1144008871808172043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8265123215508996046876) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439179) (lf 1117015860944044118) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424537) (lf 828753600833699860) (lf 3424537) (lf 3424537))) (node (node (lf 120407194820755) (lf 1008918473160097803) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751532957909018) (lf 1008926169741606952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15637979301) (lf 738672804676943880) (lf 15637979301) (lf 15637979301)) (node (lf 3440961) (lf 6125039693076896153626) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1044936279626416164) (lf 1409359877)) (node (lf 88521223381137) (lf 9150359763266782461976) (lf 88521223381137) (lf 88521223381137)) (node (lf 98530627489893313900199942) (lf 126450682986554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 1044957166320730120) (lf 1007699) (lf 1007699))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637959) (lf 122060287705182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 1144000075715117084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 139646433149000) (lf 16040845519) (lf 16040845519)) (node (lf 1153061708313116862) (lf 8781442889593360089100) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85772108734610) (lf 126452897726522) (lf 85772108734610) (lf 85772108734610)) (node (lf 91880723694654925561987088) (lf 1008900880973791272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101304989) (lf 12349038600) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 119855827861590) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 1035922479140782124) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 882790193923571720) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 7010528444612839030810) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 123154362793995) (lf 1071957877524906022) (lf 188423)) (node (lf 1335331) (lf 8265006119719660945432) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 918839882200711232) (lf 4899512329) (lf 4899512329)) (node (lf 7986798679) (lf 8559955859918876213260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 9060401192) (lf 999917878088810570) (lf 1187857)) (node (lf 11068532859376786292748) (lf 1008892084880883740) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839151123) (lf 1008918473160179788) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 8191264172823892541452) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 981890277923356683) (lf 18143619768341) (lf 18143619768341)) (node (lf 20669939748) (lf 105558753935400) (lf 20669939748) (lf 20669939748)) (node (lf 105785658228184424664121374) (lf 127557845344360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522857) (lf 6051252714582900473878) (lf 3522857) (lf 3522857))) (node (node (lf 6936696433977169445004) (lf 1144034161180262490) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421873) (lf 1116987273641525292) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 765702099425329160) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 7305793443383040573466) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106507) (lf 864774700667502616) (lf 118759605223466) (lf 106507)) (node (lf 2751766563) (lf 9150503878454858579992) (lf 2751766563) (lf 2751766563)) (node (lf 1679437) (lf 1035933474257272896) (lf 1679437) (lf 1679437)) (node (lf 136905775325369) (lf 972862191302819852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 94567060275244) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580074636) (lf 1144000075715379228) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 136904298930329) (lf 139646433149012) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 972862191839690772) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635278484) (lf 119855827861576) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819161239) (lf 981896874993221672) (lf 12819161239) (lf 12819161239)) (node (lf 193520556818464) (lf 693635708220506120) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506485) (lf 972874286601994262) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 1144050653854679160) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 8265123224305089069100) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15973564586) (lf 891806189405683720) (lf 15973564586) (lf 15973564586)) (node (lf 3309923) (lf 7305703374689027883040) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 891813892027105312) (lf 548869)) (node (lf 10671579287) (lf 702645109585575960) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 9371954890327439704108) (lf 4765294659) (lf 4765294659)) (node (lf 8523735143) (lf 891809487940616200) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269899) (lf 83568521052171) (lf 118759605272624) (lf 1269899)) (node (lf 11611185285) (lf 1035911484024717336) (lf 11611185285) (lf 11611185285)) (node (lf 5167947789) (lf 1144019866924793920) (lf 5167947789) (lf 5167947789)) (node (lf 1153058410315186392) (lf 6493974566855176880140) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3422740499) (lf 94567328809004) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 85767679016988) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007576) (lf 1035951066443415636) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260687) (lf 7010483405318030360596) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 126452897726536) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270038) (lf 5772050472) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 141302345490593) (lf 101165002031112) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473723) (lf 7305766419586253045782) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3449251) (lf 8560036937906308562980) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 981868287690604568) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926090784102505085681668) (lf 136347495497786) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944113) (lf 118760409694216) (lf 7449944113) (lf 7449944113))) (node (node (lf 7527046280383705464964) (lf 85771235573788) (lf 118760410644548) (lf 7527046280383705464964)) (node (lf 57727112241189) (lf 9371981900930087698456) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 1144026463994478664) (lf 5302214727) (lf 5302214727)) (node (lf 14093884496544902529086) (lf 7305676342096147333132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1946361877) (lf 9328721978) (lf 1946361877) (lf 1946361877)) (node (lf 16040583343) (lf 9150593952646429409308) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 828759098391920660) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 5772050443) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12684992669) (lf 1117015860944044072) (lf 12684992669) (lf 12684992669)) (node (lf 15570862244) (lf 882787994900283400) (lf 15570862244) (lf 15570862244)) (node (lf 3178821) (lf 7453205266386399789082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 828759099599880230) (lf 4630618117)) (node (lf 123708011454621) (lf 83568521330712) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 126450683002938) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13651140118577370775602) (lf 6051198665889813790732) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695889) (lf 1116978477548142599) (lf 8560181067388035842110) (lf 1695889)) (node (lf 11745452195) (lf 774704903586414620) (lf 11745452195) (lf 11745452195)) (node (lf 630857) (lf 1035951066443415624) (lf 630857) (lf 630857)) (node (lf 17249018081) (lf 999900281742016524) (lf 17249018081) (lf 17249018081))) (node (node (lf 47830433718291) (lf 139647037456442) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318457409680) (lf 4832313384) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701915) (lf 720658412006014998) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 972886381095862292) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 126450683002891) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325167) (lf 8043645201829859950636) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 738678302235164680) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260753) (lf 8191120065332397817882) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 702645106632753163) (lf 972886382303821862) (lf 1630343)) (node (lf 3422871587) (lf 83568521445400) (lf 3422871587) (lf 3422871587)) (node (lf 12175202411205714526218) (lf 1035933474257174592) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089207) (lf 7305586270103599759372) (lf 2089207) (lf 2089207))) (node (node (lf 2214731785) (lf 126452897726504) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 864776896133988380) (lf 103915460059301) (lf 103915460059301)) (node (lf 186922681647124) (lf 9150566957436944203852) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 8781695091172493295628) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527685128) (lf 1116998269764829248) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416606375) (lf 1116998268757737512) (lf 12416606375) (lf 12416606375)) (node (lf 140202833862815) (lf 738667307118723080) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 972865490508840982) (lf 3391789) (lf 3391789))) (node (node (lf 8117414157133615890572) (lf 1117015860944044043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744817) (lf 9150503889449974857772) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273269289) (lf 1044925280483049480) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539291) (lf 999917874867585050) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 7453340377673756033056) (lf 286731)) (node (lf 14966579351) (lf 8043483061248158040088) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 105558753935418) (lf 6644359235) (lf 6644359235)) (node (lf 13503584176538181550126) (lf 104465953177608) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 42334217805837) (lf 981868290979348504) (lf 8560145030894435418160) (lf 42334217805837)) (node (lf 56628003282983) (lf 1008889885857857560) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 9371927879724791709760) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040507) (lf 7453205258689818394636) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1116978477548601372) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1144040757645852756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 8560009907512451268628) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 136348770959432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 136347495596072) (lf 12953526425) (lf 12953526425)) (node (lf 1013431976714764448) (lf 909808493555515400) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211583) (lf 972886381230080022) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7305703376888051138596) (lf 1597579)) (node (lf 87046201075363972785569808) (lf 1143997876691861528) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 112163408068740) (lf 981896874993221690) (lf 112163408068740) (lf 112163408068740)) (node (lf 860209) (lf 1044943972181000200) (lf 860209) (lf 860209))) (node (node (lf 385041) (lf 85770967351324) (lf 909835988728627270) (lf 385041)) (node (lf 26940786647049) (lf 85766739132444) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 126450682986568) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388959) (lf 8781415867995595816972) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5704491029) (lf 9060384826) (lf 5704491029) (lf 5704491029)) (node (lf 3288719401) (lf 94561892663336) (lf 3288719401) (lf 3288719401)) (node (lf 999920078253801626) (lf 9371981937213971415130) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 855785094202769428) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 123154631229524) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 1144050653250650152) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616103) (lf 999881586956746760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 6272640667264605274138) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 83571943604235) (lf 855785095410728998) (lf 11074117765)) (node (lf 123708011454609) (lf 1035911484024504344) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528773) (lf 1117012562409111610) (lf 4899528773) (lf 4899528773)) (node (lf 16510501042) (lf 828743704692031500) (lf 16510501042) (lf 16510501042))) (node (node (lf 1302663) (lf 94567328481320) (lf 8560181070686570725444) (lf 1302663)) (node (lf 26941055131661) (lf 9371720694350722990108) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510157841) (lf 1144040757645852744) (lf 6510157841) (lf 6510157841)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044749778950) (lf 105562444988480) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466419) (lf 119852807700520) (lf 1466419) (lf 1466419)) (node (lf 69825498701855) (lf 101166076616740) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 999917874464931860) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 139646433148939) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 9371810775139363586092) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 882793492458504200) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 8560081968405024210970) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134926016521) (lf 774702701744422923) (lf 8560289140584953397286) (lf 40134926016521)) (node (lf 11476967587) (lf 1035911484024619032) (lf 11476967587) (lf 11476967587)) (node (lf 13893214411) (lf 918839882871832640) (lf 13893214411) (lf 13893214411)) (node (lf 206716307161192) (lf 6051225687487578062860) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 270353) (lf 136347495235595) (lf 270353) (lf 270353)) (node (lf 97318390243469) (lf 918820090991411228) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 9371954907919625748556) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 972859992816402452) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 9060384840) (lf 101715631349911) (lf 101715631349911)) (node (lf 16577454265) (lf 5771952168) (lf 16577454265) (lf 16577454265)) (node (lf 1008928926708908190) (lf 101164465094664) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 1144037459983581280) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 1035922479140995116) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500509225) (lf 891803990382395400) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 8560181050895361425440) (lf 548899)) (node (lf 35736342749213) (lf 9371648634557661675544) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 1116998268757737530) (lf 13624729795) (lf 13624729795)) (node (lf 17114718415) (lf 14497021960) (lf 17114718415) (lf 17114718415))) (node (node (lf 95118293082253) (lf 1143997877296545816) (lf 8191246178216592326704) (lf 95118293082253)) (node (lf 10847144907794660253702) (lf 8265123213309972791320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120960038027404) (lf 9150620994035402981440) (lf 120960038027404) (lf 120960038027404)) (node (lf 25502367852) (lf 7305649320498383061004) (lf 25502367852) (lf 25502367852))) (node (node (lf 14161207443) (lf 1116987274648551468) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 1035913683047989276) (lf 11879702695) (lf 11879702695)) (node (lf 12765696388194831515674) (lf 1117012562409111638) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 7305649324896429572116) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 112155958018059) (lf 87421711769747) (lf 87421711769747)) (node (lf 136352328261784) (lf 126450683002920) (lf 136352328261784) (lf 136352328261784)) (node (lf 6913024067) (lf 1071938082556772360) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 999917874599149590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 891813892295540772) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 774702704428941336) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630687899719) (lf 5772050490) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 122060286967816) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 85767678558219) (lf 1071965575314260038) (lf 385055)) (node (lf 10920940892388331929636) (lf 1008892084880736284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714443) (lf 123151745466440) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708850118878) (lf 972874285930905612) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 86321931657349) (lf 5771837451) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362477613) (lf 94563637493800) (lf 4362477613) (lf 4362477613)) (node (lf 14832853197) (lf 81372115009544) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 999900282278887444) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635340) (lf 136347495596043) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 94563771826220) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029808136231) (lf 765696601867108360) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 8560036932408750424090) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 105562176487435) (lf 118759605190694) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 7527136356769936703512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899528713) (lf 1144037459110920250) (lf 4899528713) (lf 4899528713)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 9060286504) (lf 1044953874094161990) (lf 1695903)) (node (lf 11068262641749675245580) (lf 85767544586268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 1035940071327039564) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 8191246158425383026700) (lf 3252619) (lf 3252619))) (node (node (lf 10671546515) (lf 105562445086784) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 139646432919592) (lf 1466531) (lf 1466531)) (node (lf 69825364418639) (lf 118759067967536) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408169) (lf 6272586621870053474326) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682637) (lf 1035947767908483083) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 981879282807144492) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1071984270166769830) (lf 999887084514967560) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359063) (lf 118759605092378) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 83572212318232) (lf 972874287944171562) (lf 79791760605864921497911300)) (node (lf 12013887651) (lf 8043699234030272217112) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 105558888316992) (lf 14698537163) (lf 14698537163)) (node (lf 141303956299993) (lf 7010456379322219577356) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11879587985) (lf 94561892663307) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1008892084880998428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 123151745466452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 828747003763834900) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394325) (lf 9060401224) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819259559) (lf 136347495497768) (lf 12819259559) (lf 12819259559)) (node (lf 1144036915530023070) (lf 999876089398525960) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391797) (lf 7305676347593705472022) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 1144040758250029158) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 1035922479141011500) (lf 141300197630113) (lf 141300197630113)) (node (lf 1949898) (lf 1044926379994693640) (lf 1949898) (lf 1949898)) (node (lf 3440993) (lf 8560036935707285307424) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 6494001601647080685604) (lf 1204357)) (node (lf 53330676293661) (lf 83567715876888) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 5771952186) (lf 1613893) (lf 1613893)) (node (lf 1144045712428351662) (lf 891817184522125320) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112710479093893) (lf 774704900767711243) (lf 909831590682116158) (lf 112710479093893)) (node (lf 15503581351) (lf 8486511163792654336024) (lf 15503581351) (lf 15503581351)) (node (lf 647243) (lf 981896874993221704) (lf 647243) (lf 647243)) (node (lf 17181671612) (lf 7305658327697637818380) (lf 17181671612) (lf 17181671612))) (node (node (lf 1220629) (lf 105562176487482) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 8486484144393913319452) (lf 12819226795) (lf 12819226795)) (node (lf 121510733439131) (lf 1144037459110920278) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490073) (lf 7305658332095684329492) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 1035940071326973963) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11585104751532957843482) (lf 1035947767908483112) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1900740) (lf 747680004065902600) (lf 1900740) (lf 1900740)) (node (lf 3473729) (lf 6272613645666841002010) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 1071957877390688292) (lf 2483101701)) (node (lf 106113677893785) (lf 9371720692151699734552) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217785703672605851654) (lf 136347495596090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007667) (lf 1071978764487606280) (lf 1007667) (lf 1007667))) (node (node (lf 1187979) (lf 1008892087498440732) (lf 127557845844072) (lf 1187979)) (node (lf 10994466657705893576714) (lf 774704901707366428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302231113) (lf 1008926169741606984) (lf 5302231113) (lf 5302231113)) (node (lf 1148553160883421374) (lf 882806691430170636) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 83572884127876) (lf 126450682773515) (lf 83572884127876) (lf 83572884127876)) (node (lf 106114751783085) (lf 1035922479140667432) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738461) (lf 14496522248) (lf 14832738461) (lf 14832738461)) (node (lf 3326241) (lf 7453367392674450538516) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 119852807929867) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 1116987273641410604) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 891797393312530440) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342667) (lf 7231889373497756303386) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 126452897726475) (lf 7305766428382346068006) (lf 319495)) (node (lf 2617548835) (lf 8486367048604578218008) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 105558754000960) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114800375) (lf 8781316788803793485836) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140957193) (lf 5771689995) (lf 8781695136252470034526) (lf 1140957193)) (node (lf 11068532859376786243596) (lf 1116978477548388380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 1035940071327055948) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 8781559983183671934988) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 1008911878707740736) (lf 13745439023113) (lf 13745439023113)) (node (lf 20669939732) (lf 105558888153128) (lf 20669939732) (lf 20669939732)) (node (lf 105785658228184424395685918) (lf 666609712007053320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 6125039690877872898070) (lf 3162411) (lf 3162411))) (node (node (lf 8117288054694580748428) (lf 1144034160575987723) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421857) (lf 1144008871808401452) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121032807) (lf 792723697592205320) (lf 8121032807) (lf 8121032807)) (node (lf 3359067) (lf 7453376403172240179226) (lf 3359067) (lf 3359067)))) (node (node (node (lf 221195) (lf 83571943997464) (lf 999900283755282474) (lf 221195)) (node (lf 3020234789) (lf 9371864807339775852568) (lf 3020234789) (lf 3020234789)) (node (lf 5167996997) (lf 1116998268757901376) (lf 5167996997) (lf 5167996997)) (node (lf 141303956185305) (lf 8191048000041778364428) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812111379) (lf 94567328710700) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 918820091528314908) (lf 1433647) (lf 1433647)) (node (lf 16644833497) (lf 1008926169741606996) (lf 16644833497) (lf 16644833497)) (node (lf 3326221) (lf 8559982885914686996500) (lf 3326221) (lf 3326221))) (node (node (lf 972865490711134356) (lf 119852807815179) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16577454247) (lf 1008918473160097832) (lf 16577454247) (lf 16577454247)) (node (lf 123710025212121) (lf 720657306387382280) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 882806692101259286) (lf 3522869) (lf 3522869))) (node (node (lf 10805829787) (lf 702645107438092312) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 9150566939844758159404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893005) (lf 118758664650760) (lf 893005) (lf 893005)) (node (lf 3359079) (lf 972874287273082912) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p40097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3641a35281807602528e7d1cf017949fe063834aa4f7127c02d840d24f549f602d927b88ae10fa93bd277017949e63708090a4ef1c1437780768e171c2c05e527582ee1402939c05b02c20532938c0c324df03541a3526d8dde1f1236bc05b0dad49ae05e8707100a1e4c1db5269817a1c1c40287930775488e0b09222a4cf1c0405e526587320eea931d1a905254986107838c902f20dc40b8646a4bf0eac1c6525d882210ba92dc1790271496602d82a5007e01ca92bc16101ce0aa41818750a4ab15ec4e1525380b6010422f8074a4a307a406180d50d460ee48dcc3cd06951d4602d91d70fde1d441488013000a46e28ebc05b0de61c5c8eb51cfa39e0a5a927c8050f2549361658342a37f006405e91bf0da51d963f78764a497018c0ac820d07094926085924780c6083c0ac523f83ea01fc91f47ab903e1eaa922c26f05f11ede3cb87b6a4870f841a55241821604fa91fc3b7031e1e543f787288dc31b8405e523d809e0ba491dc26f05111c0e38180bca473484c1ec523781ea0d0a91ac05b01be024403a92338dde1bea15ec399057948c626d85450a2548be104922d86320f2a90fc0d5243d48ae15b875b105148a619983d8a44f0ec41e85225908a1e0e41b8782a447016c07381ed044e052c910c7130e75487e061834aa42303d4908521d8d0a0e5a90dc0f7069548663e487970dfd485e029813ea42b03d41778342a3cf021407a82ef23cd484e412879ca4230bbc1a3466f8cde483e34b8823106e20d2906c77b0eb720443ad46e78dce1f4a8a6d14d0af9482e329866ea41321143f0c8370fc11e063c088430f32481e19c83d0a2eb45d43c04825904e2092384c709017948163ee87fb10951f3641b87cca2830d441af475f8ebe450419e517da2fa1e02354c65b0a921aa2901c35106b9468e07991a29083210c420918aa40304148f851ff857e1d8605e91bf0ec147f6417875ea3f709942db8298a3f3207c3a651f78e761bbe40f86eea3d7017c15491eaa3eb01740a551f382c2089a8f8c05d017a47440a851ef90861e028f6c35d231219ba8f5c03d00e51be641886f8a1ff191c34b90ff102947a637486a8a3cf013c05151e58e96478e4188760a39f473c3a651dd848e100a8e5c05f23b91b86380882f0ded1b763db80bd0dc21c2a368c7490ea21b4436e86eb0f6a472a8f0c70501791b5e05e87010e0a1b4436b86eb0f62472e8e58076a3bf207c3d851dd84ca0a4a8edc40d09e6110a8ecc10523a5475e039800302951dc6048833d0df220c43b851d5a3a202f28e9d1cd01791c4e40f8712a3a31c4c8e7c81f0e094736383913502951dce36e8772a397001c21f51a3810a073c8d1470f905e1c3a8e4c05d007e039c0b091c780e6469605e91a50dd51c9e4028726a38b1eb439b51b3a36602f28dad1b50e91470e0f9814aa38320bc3a4472390621c8a3d6c82f0f5946fe4188702a37b0f941e551bb8e6e08a28d9d1b30e11068e04381a28e2b1c54402874ea373052c03991b78e1e46d641786ea8e1b20c438651b3852246c636e8750a35f03bc11351ad863246ae07a8346a3531d4405e86dd0e11069e04381a6a34f099414841a78226069a3b7c33d017a1dbc8d2c82f0e01468e02680a2a3430194191826d05412126424880f8c621b96372880ea33f43bc336519d80ce1044224519b8046466601a8288a32f1a9c374c8410dd220ce4198696a32b021c0d350f18ca643c28c9c0d7079545ae8b5878084eb09d432746e78dce20aa8c8c21b0af9463e04c849aa31b06240da518b8ca645ba8afd15f0f0146264118777906e1dda371c8250dc61e741e8518789ae139a8c2c65d086e13da8c1c0d90ae9460633186c907221a2a8bfd12f006d45f63748798a2f715f426b87f722f31f3c273517784460f4a8bac6e90f320f4a8b9c339221545c610f83d2a2df1a3c35447798ef20f4c371879ca2db21048b5c8430ee945a61af91318d2e44c43bc48199032191a8b3c7310f9f209c3e747df8fbe210c39651658cbe1ae238fc6e70e3d458e3f287fb0f11458642187dea2bf210c410515d8c8e1f8c4138818a2b713dc8acc7cb0faf210c3eb51578e6245564138778a2a70e9434f5151863e0b228a7c53708ea124a8a6c825104e1fda8a5c6c10d11452626b84e4a28f007c019842ea28b09bc17382c88ae3105c2b8514388aa38aa8a0c82f0edd44fe06180c70add1e36417878ca27b1b1489dc3a30d3d44e606380d704a511160338444a26f1ecc89ac8050e2944ce2e3864ea263209c41c512f84e2193a896c06709661112895c65f0ad944a60ba8138a24f1a140bd8508a24b12f406d51238222138a890c53b092d447e102856ea23b00cc0a0511b82ee14223f4c82f0fd1096e29d849a84ab096c0618254a233197c34551178696445606a8256a22703dc888c3f10695443e26987ad105e1f02886c31b0c3d15c604584b308f5111e0338411088d15b62b880d70ad9442e34b83d1106a20dc3cd51098a7e441e1d3869ea20b0e94881c53f0d3d440628886970fbe43fe4218832a1fb09cc16450fb85b243e634b876b102220ea87bc53b0d3d43d6088811b03c143ce329868f0bb2176c2ee860521e319bc35390ef904243b64218840a1d7195c33850e98ce2439e31c835ca1cb1a442a284db0a21438e19b860105b1438626384cd19d9) (ReplayFast.packedGroup 6 0x424a9a7c2070226067a2c9c5930d32163a9a6c0910e7208a29a5c1f923e94d260728047090e02529a3c19f0346046c29553458dd601da9a1c04d027d4d062c5869ea67f142c2b7533d8b9a193a99dc6670d6d4ce620c864e8e0f020418583990e0d46d68da8292a66f495c217533587ee0fbc34f533387ba0d22998c31901ee0f941a1532f89b21442996c54504514cae1008158a653097c9629258a64f03dc98653258dd64c8e25187b8a643018c10680daa63f0fac34f531d807611742438075263748cc04953198c2e1ada98bc3a703c94c5618d83468f27018c3c9531387ca4c4618c921aa61f0c348f0530d87ca0d2a985c39903ea063a984c3e106320d2a892c21122491d1613082bf0e8a0a0a983c40708794c1602b842ea6070564980c03308894bfe11480930e731be439c52cf897a4b3a97ec38106f2193a97dc4b9089944961939124a5f312e422552f7841a47ea97ad1f704514bce20892f189721112967c6b5259d4bbe018813ea5db0d441cd52eb84524ba639d92e78e26052a972c48701254a3e94786faa5c70d743bb879b07a14b862e1844ca5bf1c5414c46d9a26a1b6296ec2f30d3d4b6e8f78832a5b3104422252d58f721c2c37587b725a94b5e3428504a5ab01dc969c00708794b462798150a3771ee48dd52cf864e187a966c1a902811ab6356869ea597009c14452c98dde01da963c03105114b1637592c3a3820a42960c407087d4afe25d80daa57b0e940f052bb8f82134a95cc04f01e60bcc94bc1d501454a3e8fc8290a50f0f3491152818fba191a93ec70f238549ce37d871323e91d7e04082cd04c21d7a933c6970f460f4a931c53b04ad495e20a864ea46b07dc3dc520180e646dc8e151198d8244623a2c7450ec51ba637486a48ee30c0c15180e3008a0b543b851fb821605628f4c1612385476e34285f28717013492043838706192c1c5470181e21c023afc3010ebd4476011911c8ee301f43b851cf80fa4a5a8e4c05f24c5445e02f91cea1e31a3c8f4484380aa447236ec4a70db91b4603086d0907f07b48e442bd81020af241ec0eb250d20ee041928e90730c3c900483780c247ea418c4a923b520be03e9234904f03dc88b414b83da052a40fc1ed24e520760f692569033128493e481180fa4a02403c0530511200e34790f080ef016c03b407380b601ca03ac05b00e901e602d80788a2b1a4428a45118d2214420c7c07f031d0a4602f8290812b01f404a42bf81020afa0c8c07f0321065603f8194887f018421f409180fa0242233c08308cd10f6030843c88870184221444180c211020c9c07f03250a5602f82948533017c14c429380be0a4a14bc05f052d054602e8150829b01740a6414f80ba053a232c08308c911a60418468812701f404942c181020b02235c08308d51a9634786a487371a4c1cd45178d22145a289c6910a250e8634983a0873f1a4c1cf439d8d260e72353c68f0d4d1aae34786aa9003209c40c47ff904e20023edc8270fb51d6641387588e3b209c38e47fb906e20723b3c8370ecd1cbe41b872e8dab207c36a4745903e1d123dcc82f24cd1b3e41786ce8f4b20bc3dc47a38f4a1e8a3c5c7a50f151dfe3d2877e8edb1e943b6475d8f4a1d7239ac7a50e691fe63fd87f88fcb1fec3f247dd8ff61f723e9c7fb0fa51cce3fd87328fe3204440146df90861b7a3f7c8430ffd1e5e3cb87f08f931e5c3e4459b8fde166a402c7ef100d1d1e3f787468fdb20143f6473d900a1cf2369c8310da51ea641887a88e8720c43a14697907e1a5a41ac83d0d2d207641a8696903720ec34b481590721a5a323c81d0c8d1ff640d86468dbf2054323459b8ffa166a00cc6df00311b6e36d80188db31b6400c46d58daa0062369c6d300311b3e3678018a56f0e640fa830b076d469e02f91a6a387041402e91c2a56b014c894529b83d64a6a918c69124611aa634786a8a2a302248a851458112451223dc08b08f502a604280a8814f021405342a180ca0a82164c089059143f604490fc814b021405240a3810a028a0acc06302b1068604381a0833f021c0cf41a5810e0692224c0670891112e033844aa25b105c89651eb8d861a7a3afc75f057d1d2615480ed0606017c0b1874923d54a6e03f80ff0356063a3b5c8110ed5077e07491ea83bb077c34e81dca4d30c1407683cf06791c0694d857b0e0220bc39b8337045915462a9855124d14ace0e7804d02854ac6102858504a54abe2c28254889b019c22652ad8d0a141a955c585255308142ba52a7a3ae1e563f787948e9b1a6434e83fa88031d3440f879087f3100434d83f8a54b07e43a847bf8f2e1efa951c6f70e4320bc39052a180fa038c16a80450121052e07e815d02954a7e17d929d81ea0d2a3c9c20101b51d8606180c70aed1c1e3b082c0817b02f438388050f260ee294dc0f1094602f294cc70701794a5e3708094a52b0c6c1a551cd80b602f402d91cca1ff2cc459783b11685143628690fea52702048f852918f5a1baa36ec05b01061b7493d5221a44208b2947c40d08d5469e18491a68f7720c43dd528d81120c5406d528b80b602f4380882f0dd601dc0029262a3a303dc12947b1817a47440a64705817a1c04382882f103e1bac3d88075000e10f2944c065062e036a3a4c6eb105e1d248d3528788ba134a900c1f500fe4802942c0c72507)) (q (ReplayFast.packedGroup 6 0x12ec22654918b964fe27fbd00105523fdaa47c48d291b104c23d548b81fe06bc0c854898cce1ae2a43c525232952160f9810502a1520e02e81fb0e11520606080bf0826015401b416b82d60562a3fc5270ae151f61848298828707140a1547b874e078c9aa810d232951e631c86370bee17e423182bb0a22458c1cd547790ca04bc4425475824e04b4457547380ca0a8401680daa8e3199435b546f8caa19b2a36c6cb227551ae31b8639284151a629e8590a837199c1e0941aa8cf080c9de49f98bf627e42fb546588ea1262a31c5a10b3e015c4625461858617e2a2fc69908de125aa2ec5470a21516e1d380a105f1516602880a8a8af0fec1948630a8ab1984a29c6c90d11514640a915506b946d68da8076a89f022c0429120a89b04a48c3544b87561ae2a24c2d51d45511e18487b8a88b10348df53c1a78215f2a21d0ed0d4d510632387d309c950fe042802b003a021c09f81e4a87b14fc24b543b8c0a1a9a77bcf051dee06b4727542b8a6a50aaa1cc823286f1ddc8a0490f8116021c26a84d90a62243aa1ac35f28671dfc4168670a8633c040d68e469313262434b5131a262480aa17c823285b1ddc901542b8116021c2b0852ea853483ca13c5eb0cd950962ee85a0a84704b41af941d11671364273486990d2049c097888890d321a409688b2a843139ca0fc35f283b1dfc3ea541b8d8a1aeaa04c80f10354a4606580bf06953e8e25392909e0f022c04485fa9df31a4c3fd4e8b9df2502478381af1d153be677c8fa2a8330d448b454178a8e144aa0ac03b00ea48cc4085413847e0ff2a08c085010e14f412081e2a81f032c05f8346a81b1b9440d5179a2f22052a05c93f09c93be677c81b11ced50260d581ad1ca13a460d78e90a80f3cd47eb81af1d89501618e82730541500e9299401a36e47d29ffc31727f14ff602880a68c8318d432084f6a7f709dc32753f984da0a829fbc05f04be1b3a9fac0f707e20d0a9f9c5b708814fc604184a90f714fbe15a905aa7db0c3c0fe91e0a7d703d417280a6a7d308240cf53e78cb21a9a9f2c0f727c7080c06d53e181ee4f7e10280daa7bb117479853db8976112a9ecc315068d4f5e18a82e127ab09bc164508d87e20f8c84653d3820a07cc02e870323c247c436991f908720a62874c3d30f361e743bb882521d121064208820a7a3120423f8e52a79f0cdc88553cd8c621b944145351a6a210f2904d2090a254f2e0af8f7ca79300ec2408092a78f143c232418f83e604140c753c58f461f9a9e1d23301214f063fc8834a77f03ac24f87b0a77b022418f80daa77703f40828e42a77304648ca53b78da61bb23d8c05d0f614ed602b8036a7671b0c35b53b18cd2193a9d7c30104c20b3415f49b3896626ca8eac1ed23aa053a1a6c0f5014d0d161a680c506894eb68aa879ca7570ff40e9869ea75314fc05081e6a74f12f488653a5a1da1a929bdc4d726f54e7e2a493818d524dfe2be87f910954dee35484e70f9e211a9b9c6c90d3d050e086819e827b050c00f813c93f30c848a249f3897a187a4f1c6c913af0e5434549b3882e11324c4c7350371217e4c4885f099a278a4cfc051091a2316209842e90bf26244d988c510be27cc363869f26f64dfc03f807d26e60e9c9c0493f8fa620d2462c4cd13c624fc29d85350a7a1f8c4cf89d7118a1f3c21284d9025e13a24b2c4d711d31f34272485f90be27e4474882310421f343f090ed273e267c4b289d713664e6c26a84e52747107c8a753a187620e7a9cfc8e9104a217c4fc868f273b17fc40a539b8a6e194c23a852b0bee18142a186a4a73316842cf8057082a10ba9cbc78522aa45029c7d38f09cd4e5612383fca6eb14dc9ba53938c4a1a929c8c5470a294e3e3e9938d905619c29c5c07f01064d949c4c4d922f21f8a9c3c6530ce14e0e18f83ca90bf217c36189e3099a262242fc85f0fce1e2c9b9c07f01024dca9bbc6570ce2484c1e94235848a08d406d4915866e0b7242fc91513c624fc4b289d710be4ddc4cf53818f12231439989c7825e06e2474c8e90cda195c4e348e98bd623a29bbc4c71311217e48a89e30ac2217c9bac4750a55217e23a891513c6158442f807b0a5e192435d82090d6e0c9c30b80db268e09142c8496580fe020c9ba493f80fe020c29a9376922b01fc041937b122a24fc3c487e5270124fe48a937b12ca231429f893ea70317fc4cf853726ef4dd44eb4965922a4dec333807f01064ddc35d854312ca1cb48b0851513ae14dc49f496580fe01f40dc812f136524fe2ff899e922b24fc9c088c500fe02049c18915227a25941a8936d07424e168f7872ca70718049bd5381a6f61a7c1d3937f8c0224529bec6970c6619c29bdc07f010224fc9bcc69310660d448f783a0a6ef01fc04083ab073e24fa9bad36513654dce49f937186a20e829b7d20f0ce14db603f807d043e06da9b4d23126d21f8a9b5c5dd083e167a9b4c8250ce14d9e365869ea6cb136428b5363810a03cc06d5361803e0a229afc5370a611ff63f887fc8e73089c39c8090a6bb0144052535b8df21eba948c40d08b244de21f929100ed20c602e84f3106244dc0a8535980860174070935902961c3c37b5359836202429abc305079e0eda22fc04101d20ad422f8076a4d70c141e7926aa6ab14f40f353538082114c21f9351a52201d2849d09508a6) (q (ReplayFast.packedGroup 6 0x53fc0328f1f0b3a234c78b552b820e019c6c684611e963d1c07594ff1e92018c77680651e3e13342c2857f0b063c240f681610b3a3c5c34f803f04be0a9492c86ed0de21d0c39e8283045208b416581a9079a0ea2a81d4ff248700a400d842e820f115c0834d3785522382469c2a511c1041e6c988d3020e3fcc2838d90820f01946c180631af6361c06980592a5635fc0f68d9129fe540c250845501de1a1408384371a6e3624a96807d010601fc6af8d8f1afa149ca474d8980ca360c06880c1061e0c0c6c492431b0954b60f6870923620a6269bc0651b06097c2ce8d8084d309a413386de820f34dc0328d8300c635ec02c885b139654cca96830f23c247c48ef8015020e042422185b90b6a54baa96d52d1b2d54ce2db831123c2477c221801523e154be33686df104154ae2c28d9091a7361c4698d7f02f63642469c0651b06364c0318d7b00ce08540bf951109fa115422788d31b2e16dca9586690bb5234e031821502fe15fc2c194ff2a061a7c2ce8d810052006c21780ef089e115425084fd02b635ec6c380d1004a009ca9784372a56234c2718523224217eca98c2eb059154be30280651b06018c6bd805910b6272ca8a952d9b12200c35a89ccaa5727c44d889c509de13d427486e70cd9234e0328d8301a203042e0864f071e0d941a58d891b0a0f3c15188d2aa531ecc8ef913523c200340a654c7a98e37daa93c3a5072d54961878750aa471ddc1b1550f819e0304a87527382f6437a0e3c0250036071c0a04fa5807649cc0494e799cf23e940d78e8c9cf306c40d58e78aa43191431c84f6aa3f1c3c8fa551d80ce018c7b2815f1e11546e42887b8aa33194c352551788ea17da178c2f10685545618791d4aa27028424d55119fe613faa87c17b04b154360bc8506aa1710342325509819e00948ca54f190461ddc1ae5439a87219caa69d4af1afe357c0d68d7ca95f52bc6b281af1b6552be0d881ab1ac545ee06780c102b60964a6e485980fa020c42c8d6f091a38528acc85b0f613fce7f9915922f61a14a69950901a203040338065295e414ca78834b294952be06880c100ca115c2278deb1c2253c42ce834b295d542634288e112be0344060806706960ce4701845721055386a7c8e12a9a7018c7f9917b0d0a19e40328389069e0e0c1d594fd22b221fc4a5898112de25dca70877d0f42018c1af94d307a5541e3bc9140aa0b019c70984551c35540e0338d9508aa36328bdd4fd22f544de00b8005226d53de03380631b6211546d454f380ce376422a8dd0a9a310dc717517ba2f60e4ca68517ba9de45eaa68d17b29e6034c067914b0ae945ee8bd94d12297197c8a554e180c61f4c3fc91870afa534e08f94a3842a05f28bdc39310fd45661c886c922b21a2433094e129e6261ca69806529ee41628acd17b023e45644c0896f294625daa80c04100ea10a43d486eca947019403194a3070626441d5937aa2b317c48bd811f2a02456426689aca2b313348ac550188ba5402a7dc4d7230945664e089e109ae46148ac84e8a2f753ec8bd85f1099a019c4e089e1086e3cca8bdd4fb29fa018c43f898112de05f44bb821522f553eea8294fb00c605f411f80672a06541c859550381a6033ca81550788ae5356a6a896eaa0b034c0678e192a07528c2ba550180ce113c70954ff80ce53fc22b845d1e7953fe0338d8d089e362aa6ec06329b953f60ad94fb8a023fcaa7cc45708ba428a9add35b012553de2d890c2a8a7198c1c89452a9e7019ca71ce3d21b211847164e3d88ae115471e54c388ae42ca7f9d1811fe541c609684ea9fe7538ca79907111ae21fc06780c104b203447f982a929860d2c7ff54f3a0e2538c06780c123020964a618dd4a0e3538c8c080cf01820964a7994ef019e030412c8dd501a241c4266895f069653d619c8e0aa9e753bc033806308ae3e3c0b09012a9df133444854e3a9de0e4ca7154f1899a235aa77c393217953b63cd94eb86720f629a9c40726a553a603380651bde539e81182af2091539615182a51c153fce03280631be63dcc0b08ff2a9c3034c06794e0a9c7034c06794e30d8215d2a71c0d3019e1a2ca70c65f0ae95376a6d94dd1b0e018ca6fc15d1b4953760318dcd29b7536c0b081631dd5536e782815f1ec51c5614c871502a15366012801b027d535e1c88258a1bf033c06090db84b20e94129507191c2088c469506fa1b641bc83485ad20e1436e86f90d90b5e436a86fc5b10b6e437a9d2d3a50fe5535609788aaa9a7019c85954d181a2033c03280630706198ca2983caa99f181c35254cd879a51daa65c3d129931e8c42654c7854638329d4c3a7275153163bb835ea987260443f82231295530621b88dca97f1a7ca5ec53f085d52ee6e482ab1b9551de06880c106953fb615682b51fd951d6a3a9476a97314e434f54b780ca3c3c78182ad1afd52d609694a1296750748a054b180ce018c7c08e1302c2401aa57cde10546380aa56c2a9054a40b2a55c2a910d552a603380650bb1529e0338e13054a40daa52c0671c260aa484154a380ca018c1e08382a94304b48c3549f8de21ecc22b843d000e01d29abc1ef26ad527618191c88da31b44149549b8c9a09e2a45c119021e0782951c0e503ee06bc28792e52546522aa4cc53903cd525e12f831105254b2626992c90f8952563d587bca927) (ReplayFast.packedGroup 6 0x36326c5c1c7089e362c78f8dce9b1326542af8d7b80ce2422083c9950abe019c08389099c26215e2278e1088a34fa46dd4107932a163c03381072a723632083c58f0abe041c0e3c025003614f492d94fe820f041c2af8995044213cc0e3422180c6113c6d341c78abe26542c781071e76071c34f94ff0d861b2c34184ad03e227344e585e910ae096c4ac885b01a2030402c81791116086411088b52a66544c0e28803069254fc41c8db8838f018c22881c71af636c40bc955b0d0a549a228c4512a72362a0e3c4f3095a07c406880270b4a3cf46c48d951af205e4aaf81c71c1a0b244844d898d3a016400d80270d0a54e46af8d89051201f4070946d25320e5c89a815b029d3cf600d802705e60a2279dc9950b1e01946f595391b05265622e89949e3f553c9a04f1782c24bd40394eed85aa02524cac4570abe163c23080672146433c3428f3d02f214122afc0290036157c2174857898e26522afc8570b1e009400d953d0abd3b5603280ef1b91363e3dd84668e0351dc1f9c3f3263d157e0838701095a215c2c7806308ae11546bd8d9509e6157c2bc857b224e35fa2afcd8f0b3a3604268855e9b1f01f40418d5f091a363a2afc0651b06097c6c480631af607ec02c91e10e1647e43cb855f05321a8406980d10b52181c30f8d968e03215c2c781071daa13340338d8d08c23d2c93c8f092a06019c0318eed1b1a058479d81fb01d6019478f805908fa1c0472a848d1e8a4fc4375859d24b23c5a380c06700c63bb46c681611e7607ec25180eb00b201f401d9299239e1cf4380822d299a3ca293cc0671b1a11847a591298d0a05ec2824f3b80ca019c78f8303061e3ca479d90cd87c251da76ac8572a72163a4e8c6070b751b9e3738672935b1dfc1b148d39b0e115c7994857820e234c2568029003610bc23e88570b1e150c0328063004a115c22a95051b0e37ac6d28859135a07ec2798dcd01de15ec4e885910cfe1b0c09f805902b654544e5956b1399274603195531b49234e2c7810700ce3ccc4d690070af6234a4d6c17729b1234e0338e132962551c80348578b1e041c0338029003610bc29d85370916542442b84571e6642bc7e994d90a1e05dc4e8857b200d215e014801b085e14dca84848b0a76361c70a8dbb29b2143c0bb89d10af637322c7c58f020e150c03395632ad2215c76a9129135a54ac86b901308ba15ec46990cca253150c42b8ed508ae555276ac0cf0182074c0ba825290af009400d85930a7a44a22c7c10700ca018cab095690b1e26b425688571c1636b46f980f10606113c2798e2710b61674a418de52362217612f82a30521163eab1845700ce435ca95854300c642547c7845d01d6128c154830303f643342ce9041007e163ca9690130af6217441f458f819e030403380590b1a163c365817504a206a40e78ed500fa0b5493c556f8cda46241af556d81d20aa418187b90f621bac0018072aad754cc401556980ce559e6c884571e8d5586ab095632acb0faca3b5561aac2558e0338e1708ae42c242bc45710ad558634f83f328ed55560318dd51b5a15ecaa9c4f3138126b60338e2a90af019c8a18e38820f215c22b8106838f009400d83a70271041e08389ad038e215caaa806721621174866954d2aa5472e18491caaabf0bb4403555d854a4ca2aadc02500360502811d55901d2019c03290231d3e00fc16a8811246601caaacc329055253a2aaac6cb2aaa115c03394772129555622b952b2aae019c40e9554aaaf019c0318f8eaaab43542c3901290af071c4d6810700ce38ac70b8067228638dc71c844f0942389caa6859d1bca215caa9c5952a9e1a7a42bc0651be6097c0318dad00b21b2c36186c70b0e51dc6ea8e0b03da03bc18182a310ae0a448fc91e110c2218c314880290af0c0c0f68059079e0a4442b91a8aaa32104905554f82ea009400d81d102715536014801b0a7610baaa5c19f1b7d242670082cf1211377632f86869ad7034401382cb059237746b382cd1ad5551616485fa9bbb0b3c16a8ddcaa7f256419b8908a667184435c41c7aa7e041c0e395391c31071e08389ad2a7e551422a84cd01a2030403280630b0a15fc2c194d902b605e46f58da51b9a1a7c0e38dbb020a552c184830f060637ec7078e0305c64ccaaa5c44f1c2200a400d842f08fa21640328deb1c3616746f0825f01de018c6d281ed0942034406080590f721ec439b8437045a47241e682a30696380aaa4c0d101820d1aaa2d53f020e019ca9c8e12aa8719042dd553f935a041c26680672a1a54fc2c295432a8a05e4a7c95478036039c033806500c6009422b84611f0242d482981ed0b3a40dc92c86f10e7a4b341145545a9b2041aa19d4332281550e033953908ae401aaa0c457202154fe03380250036115c859953d82f204faa9cc17929b15436012801b02b604fa4d6d5112a1a54e44d6953b889e389a4d6c4cd1fe627944d6953900c636b4a868067083e450c33988230f9a13a427789c0aa73115ca86c0672a1a5444a9bce2b2a6b1174866552f874e2442a86c4cd2a1a041aa96c0cf0182019c0ba825304b206a40e783cd0ee23b52a86cff300ce5434a96952aaa1b019c032950d1c26414c23090b50b3a529c470552d9c56435c469c59d11a64102a95c06700ca419a86bc46121ad041e26681072a56019c6c684611e96)))) (q (q (ReplayFast.packedGroup 6 0xb247c682cb093e1dbc1e688c89f17018c03380651ee216747b6825f060605ec06780c107c609440d482910e961be479e88c91ccd3cf616a8090897f157c08382f11222019c7678f170b3a37f40bd803d00c603ac03986eb0e1e12fca558f7b01fa4d2c846950f0b0a425c441c1fb23e912fe0338f170b3a244401e806500c63dc482480fd00c6019c0328f7101d605ec42780591bfa01cc375870f1e7a417c18281f90f7212fc24f8883204612348324f3d80c6019c0328f7107c6543c2c291f503f641a278bc17b12223c5c0af884f1e7a0f8ca87858508c2057c033806500b241ac84c90d9060603ac0ef81fb26493cf678b806700ca11848359099218e0c0c07582a925493c5e033806308c23e4a767c55f00ce3a342af806705e244a4a9a4eb3866e0f62746c45d08c2433a488c3f128ed236606780c10a7e498a464c0cf018205eca878251115f16242c5842183aa1a7a178c55f020e019c03282f1200e3fc44578ffd0842552446482ef1fd60a94060801b014a1c0446c853d098a2382464c0670e021244488442180ce018c7b280fd00ca3fc408f951d007a0164014801b1d1a01f406f88c91d661bec0488093059611f46df8feb24b2097c37686d3084210bc8084eb380ce3a3406f80651fe2047ca8e803d0dde01cc92c82ad1fd6405c2ce891188ba4042464c067019e00940d4819f1cf122be083855f05e2019c08f951d00ca3fc40ef86ed0e8600f403280671fe20aa4068802708ba1184aa090170b3a3fac12f828305960b341648ff885e3041c2af803d00ce019403180e702c6244417888af03da3dc47bd845d08c213340ef82a91f163e4c37686f10e861cf4117806300ce01947b8859d1eda097c19b8282915f157c083816301ce00f4033806508ba118426682290e761bbc0398dfd115e077c831859d20d522be03390910b3a4262432c06700ca529482942f192220bc42af80e7020e00f4033811f01a201940318865099a22bc8298f81205e07b478b853d26aa529c9b39214915f041c2af891108ba2194457806700c600a400d8f8b297a1c02457c0fd250e51da432c9110abe041c0b1811f00c621940bf855f020e058c432845d08c2242427e88af116a232426b86570cda23a44114911804a06a406781070abe11740cf89109d3f00a400d8537085d3a5e29b84969c3f01648e94911835606a40b180e700ce0304032806300b2006c73c8fb31fa63d6c7ee80a503da12442468fdf0e02020c24f8fc903be0c0c8d242f18abe041c03380c100ca018c00d869b0d3a0bc42c88e97122206a40d5845d1d3e39e47d98fdd014a028c24682eb05e63f7c7e987011f823eac041849f1eb637f4184883e9223157c083816305e21a7434d85950b22150c4888e970af2039c01e806700c6117474f8e1f00e61bc439e822903da07ac7ad4e1f874a0e9c06880c11c3d3a7e0338029003654246b985271e7a3b3a74bc69d0d360bc42c885430b2a157c0838163023e033c0148025003602340d8891103ba4654293912108ba10bc0d8816301ce019c0318f8b219603f40f684811f49244643284fd115e22d446484d70cae13dc3ee938c85e340bc4888107023e019c17881dd1cf2242626688be85e31a7434d855f121213344708dfd07e60bc2488c55f00ce01946b989111d3e133474b8d371d653a5e03280671d3e1a7406880c107e623841a182a505da3a5a817c55f020e058c08f806302fa53ba488c107036235cc488855f02c600f426681ed01ce0344060934d117e3c5c16583a51c3f0d0c6df8dfc9223041c03380631f02399c26689109ae7033c01281cb033d2446068806700c6009c0d888bf074e0b244888f77059e0b4434e80671b7e35cc81742f181a203041784dfdaab2019ca748dcf854a40ba6dfc01b259535ce06880c107e60d0a2afc067020e384c6fe8d731ba2157c2bc806700c636a40ae8dce9b1706c407080929ae7019c71580631b5203f46c5950f00ce018c6d483e31c3e07e40328def07e2381c18190a301e213048f8883900fa36fc0df8d729b17019c715817b00c636a42c28e2d03f6362c07e90a324b7091c1cb50a382f601940338def00c636a406780c12562094471683f103f6381c18180f109463d1642d91f09bfb019c6fe8e2a9e7b44842174e05819e00940e0819e9bfb019c2af810700c636a47098e0502b605740a48dd10b12162c6c58f450d3d362e03385851c5a128c2c5858900ca37bc06880cf01820164014801b004e1a146c5842f0d3e11f41f68251035207541d38d73059201f402180e5012637f478fd4470ded3816033855f00c636a478f8e050b0a38b40fd84a31e793d161f683969e7b213c033810700c636a407e80651bde384c06880592226381c18180f123a53cee26388829e3f019c709817b1c0938a602592a29c0b041c033855f0af237446e7c0ef00ce018c6d481ed00b24bac0678067004a06a40d5954a932b06c497f49098036009c96e82888abf019c0838e130abe0e4c03384ff1c55157e03380631b52033c0608e2b0a0e3fcc2af94d71ba1157e0ae857b1121041e4ca855f00ce24242af8995020e362a6dcc0671b9e113c6e84d8b80ce3624712845b1c5d362622a858f889e38a2083d4ff0b1e05e408392ac9ae3113c6b841c7889e3812083c9950abe163c03381071b12071c6c58dd11e3e) (q (ReplayFast.packedGroup 6 0x56c1eb81c7086a128422a873909fa00a400d842f11b213bc27a954d083e016418783030622238438c814a91c301b4219847d092e115425087bf11c226d44818601122e119c2fd82e51c11240e3188965101523863368823105220b43e686e50f4618c430083d109ca240ca36895291b303bc0f6857900b2216c4e5814d0e2654543d8873b060608b4371867290cb00a400d842f08fa128407e80591ba653cc041840d0b3a371c024876f84be00643df84668e7301b426484cd138213cca884435838e00a400d842f038e11442458701038e12341eb806d00ca10d403e8d691ada11546bc859d1ace0a8c4284435838e123423e84c907ae11440bd806d020e10d46e58d65094253cc078873903f607cc6eb8db30a4e542239cc04300ca37241818059239e0b542ce8dc6886b071c246847d09920f5c228817b02b6041c07e806d019e019402c802503da1dbc6b48d6d094203bc26683030e7210d427982291aee06a4a5788598a4e06823b7c1ed02b6041c02180e1099a265239cc1ed01da1ec20e3c3d70e7201b40e384c908a205ec6dc80ed03da056c08380cf004a113c266876f045206a40d5819f1b791dbe02c92e8886b1cec39b87130f7210d40a6473987ae1324228817b02b601b40838db903da5524a3b85a505960f341778d71008606c407087388abf138c32744c980da115c2644507836206ac73e44cf825e2692264c10700da047c0318507099205fc26784351115133e2838107023e018c264817f1baa114442781ed01fa016426780ef23a5133e0328df306060c3c70590cd1c411326283845100da041c22784a11c4e236426784c901fa01648e9807d010635d4718848d2485133e06880f110c91326036844f1c4e1324aa681f31b8638142af44c988a201b408380fd0a0e12843b784c9099e033c060825710b2236410a80651be601648e981fb03e613347f98dc312be27940e1870111c2382c15190e891b301946f980d1060621968898e0a899f033c060876f04ae21640328df300b20c3c0fc91d30993133c26480f11336382c46c870090b301f403f8d75037e370a3b7c0651be601641f883e31c16388418180f103f2474c1c7884e8d671fe43d0450780da54ec083815d1baa056c22880cf018200a400d850704a6096486f83f5297d161e324864d0719141e083845102ba3754aa6850707ea0fb434f4507aa9a01b4083815b02ba375406780c104a2141c2afc06d094201946f9810701fa114434f87010b0e382c71b830301e207ec2798f448a0f12840328df301a2009c0ea81c1074e35d46e182c900fa010c0728dff061209949e94451820e1144283855f02be385a2afc50700c63e0a283c06d00c6141c22b8da48a0f041c08f845129ba056c036815f1af6157c2798e190b0a53f4283455f8d661144083815f023e53740ad806d019e0304250855f22f60944aa6858b0b0a38640fd924308fa216434f81a900ca37ac0688059004e07541d38d6f059203940498f1f1bf5157e014801b0ede157c217476f88a2041c08f94dd048e049c45a455f88a2041c08f94dd02b6033c06082530a7e01942288107023e53740ad806321be157c34f46b380ca1144083815f023e53740ad80cf0182018c021804b009235bc7088de1097e4ae434f858b04b2157e1f4838288a301b408383d7089e54147088451009216746f0445193c211f443283d7020e018c6d280fd00da12842278e110abe07ec279876f1c061acc38886f908a254140328deb01a2030402c859d1bc2097c369840d1c2a122c24693351ade0394926809493c30f5c036844f24863842432c3d700da113c708885908fa490a3b7c0631b4a01946f5830301e245622afc45107ae01b422a956300ca37ac03380631c3216142668ff313ca0e0c1d5855e8d6711441eb806d08aa558c08380631b4a03f40328deb00ce4d2c70781df1c3216142668ff313ca157eaa889eb0d6a1acc70e85b70bb62782228c3d700da128408380631b4a047c02c817d1b9a213c07784cd25ce018c6d281ed00ca37ac02c80250e764784114830f035206ac2288e0e897f00a400d8491085d0f5e22b806c85e3103423341df83f613cc0a6406d80ce157c03694f90abe019c03681df08c242d20efc10700c6019c0368f810abe057c032905301d6077c37592590b3a40da0efc06d0abe041c03180671f02057c07e82f1097e077c2c290b303f6547a0efc55f00da019c08380631f02057c075806520a601641eb90b303f6128c3b7908310ca0c0c0ef951b0dd51dbe03682f10ede0344060930c8edf018c032838287af01b417880630bba01942a18ff3099a27943b783d712230eac1c143d780ce420c10a909d07ca257c1eb92130ce51dbe2af806700da13340328d3720a512fe03390b100db0bc4033891100da42540368ecf020e157c03380e92aae057c25f952b05520c0c2ce9329208112fe03390d680db3b3c083855f05e2244401e806700c605ec78b859d1bfa12fc0af806d1ef63db47c58f871e7a399c7bb876f037e03fc7ad4f3d80c6019c032815f1ee200f4093825f06064a3c79e476f80c6019c0328f71060605ec02c8f77037e1dbc7ad872700fe07d426092989eef033c060801b04a2094c051858928d91dbe031806700ca3dc418180d301a2016401381a9037e3d6c03f81f5261606447bb850b291e) (ReplayFast.packedGroup 6 0x3e2e32b938e9f0f10b414385a49e5f3cbc79c86a31e6d3e068aa835e9ef7181c9f34f7780ba47527b8c12d025e28427b6c5b111913d6e2ef860711913d161c783829e7b1a3c3fd882324153cee18a834a9e3f04bc78b48ab80da22aa78bc4eb1ddb50741b1496f80da25ba76ac65f0d753b3e0ff82569d3f48943534e9189ce39f6322835e9ccf04bc4c44e3d8d1e194c9b74e35a41e19ca719c549119138c632b936e9c3f03ac9644e098a7a51ea383c1f50e0d214e070885293a319644e84e0581d6527a700cfed1fed37fe02f93ec906307ec4184dfd8616499236ec0eb0db9278632b89e09bf701147764df98a6e51926fbc4af27e537c607292e49bdb0c649f24ddd81ca4c7215ec30b0579374e253883a906f0c3441b482f807620ba45fc49f117d132610584c89b9f082c42c422f81ea08ba6c5c0431b15372e29f95129b930c6c889416b840205aa0a5c05d0295204606f88109aef1b146bb48e1841623826e3c31f2289370e3608ddc9b7b1b048b24db9863a43f26dac5b70da136ce03f808126e136ae25e8da78642036a6d0c6931035367608f83629b33091ca344d898be21a241b585d485bb43e416e4d7b8cae19b26bbc3c1291135d61d594888e0b1c14000801126a135ce07992969ae311ec2fd4d6ba26e0a526b3c1612a49359607486d09ac719341c44d61a36e01d269cc2cd24d11b4689b86d09a6f0994a3e4b758d861aea4f2c0530281278626b84fa8a0f141c7488fa89383197432b865b1a69266e22b8e8c932b19a42e94917922e257e2ef85eb16e9245e5bb85e31999240e4819142921338e4481c45721ad219601d886491c3046ca4348dd84be0c3c14848d981ca12948e748c98ca6467c35248bf881211fc232486b8b86524a432c0df278601ca3a0c11b0a52465238fd4e70552373a2b9d33b0795132625a85270ae5114623985f687b708fc1d286c507f90f5e18b82a0845f0b94110c0510145071e20384a1090e011c9a491cf0df605248ef843c820f094ca36825080db01b40e3810708ae018c6d6410780c6071c228806d045e041c22b8d9b224e53da083c06d08ae071c03680290036041c21783da820f041c0e3806307ae35840d88215044208bc08f8909097f14fc0f343d7838e018c69c822f08a201b41ed84bf08aa53dc26686850e0227946d18673104618b43fd4221838e01b41eb841f08a608821ebc451045e49cc03181c700da115c6cd83d71b4d10d63d2846687af071c03180651b3e11440368107094253dc26680ef0b3a3674024825f2aca368c18184351ac235cc1eb8d99074e06ac45f4435899a041c0d882d52a5e24221ebc3d70182018c02c801b1ae6029c0518d99091a075407f8dab1b3610340f591be87af03440318027010201f46d095311ac108be0e383d700c653dc03683db045e16746ce422f80c6071c1eb845100da0f6caa694f70d0a041c11784351b4603c422a84a100ca367c02c804904be0a8c43588ed10a2237418184370866195ca4e82930cda1d2c410882b0da61f5c38f810302ce07c427c422fa9ee55342bc80630052006c0bd8d9b085e167423e8d9d045e1c046d1422f80c601946cf825f02b60c0c15184c900c601946cf82a304be012407780c100361bdc39b87411b160a0c6b082cb066e028c0d4822e89934704a60829287b7115c11041c780da115c1ed81c70992114403688650a0922460df80a490cb1a146c4484f89aa13923b7c4d909c91ce635290ef0ce10f6e0e3810707b6057479d810707b605740e384cd1122553442780ef03da01b422a845708a20344032847d10a61ce46bc8df7091a38d44328e0d0ede0fcc02492151bcd21960ae8303122d1dbe036840d08ae11540328df7020e05740f680ef099a214c6bc81c7109e128407e845101a2016470683f3242a1dbc6f348538086265239cc4c908a21a140e3850487b701b422b81c7099211441ed8739255a53ca39cc0cf018200a400d825321be1ce4a5f43db87b601b422a8457038e132422881072a9a21942c588531af23ddc12388c890a7167434284a1019e0304032869f086a0fb412888c9074e07046b48d671ada35ac6b1804904be03c4181885327a5219622b92d729e50f6e03681c70992041c1ed84508e730fd4a87443587e60e5a1edc04325ae115c014808d07b6006c217848b086a11f4072807d08aa128406880cf0182019402c802729e637dc2c5858521ee38f41f681fb04a206a41d3809305921bdca238e00886b1424342868329e6437c34f43db8052006c21780cf01821ce4890853f0a12094c34294f2838f132408384510052006c0bd83d7038e0f6c04684352a9a3a7c21795090a7e52bc4844435886a071c1ed808d0e7300a400d8497085d0f6e036810708a213241eb81c7086a12840bd80650e723b546f88d69099a020c25f83db0e0237a21edc06502f637240f6815b01fa00941ed814d0f621c4c182873b1bda08a40d481ab27d236d21edc4bf00ca05ec6e4815b01a6034406784f31bea219418283071bda37e435a85750b061a7c1ed83ca90cb07b44814739820e01b422884c907ae071c21a817b10ca071c014801b09921ce4217810700da0f5c21a954d092e13f422a84a102b603f446c84f311c2245c041807f1c6637042c18d730d3d245e07781ed0942240e07e8e1e91c301b408380fd0992))) (q (ReplayFast.packedGroup 6 0x1a44ae6c5ff0d2d31d663984c718d1252e0458c752bb211e4643806d1322252cae68922990f14f41d38235006e321c0cd809703c5576623d841b27620d3c1ae877b0efe1b9441686310cda482c2ff865719c5382611a80db012e382263ac3a701160ca417c809718ea11e4643927980da252c19c88d6990f14f4aec80da98eb11ec20d93b1069e31d419c835d0efe20b4336920b0cae2e6a63ad27918ea306464385ff0d2638c2aecc1990ac600dcaebc4e10a5957561d3853d233e18542f95523aa46202aadecd310d2256f2ae9c5ff0cdd57461cb9512a8d319b49059468ab9f195469155cd8762200aae5c0a128b611d418d834b0186091470455c9874e0bec17a80972529571e25b808b0c92138401b80d12952187aae2c2ab056a37aaae1c5ff28511d268438e172016415c83e87491e69570626695bf8996327aadeccf319322ebc2ff95bb86725022adccd290996339aadbc53d28d956d632b8976ab6701b447e55b185aa2192ad7d0870c524302ad6c6591a4156ae2c685950aca08d2ad4c6570cdd569e26c84d71905557eaaf8832ab4b196c90286a4a413196c2a984db24121a924ebc6c709fa275aad1c65b232d507e26c941eab4355a48755205a40a13e2acfc6450a2555a6411882110561f343eb87f92ad121063298840ab3b1d9c3cd559ba432134aaccc7a50ded4fb69f68814a83b507427454f1aabe1dd2a21d4f101b52026a218808ab2f196c26d8553241245baacac18703c14dfe9bf916eab270e4c3445591825a428e40a91690f9e428aac7c12d259556363fd879b1d654e969d2857cab17151c2a48a8ca9df151ca775589aaea0f42a55c7fb0756202ca558dbcab0f0c846de5585a75a0d7aac1c7770e3556063608dbd097a3b52977c02125dd55fe25a856ea57f019c95f557d8a8a15f2abdd33908994d0e0f0934303c53c5e0968f16aaf304b49c655778b3e015c14450ef8ce243bc35355758dca1e7a9b4c65726d155ce33286b8aae318141d58dbcaad70ce45e05569a30e13e40ae857caacb0cdc19a8b60aac70cd43185561866e5022aafd1610a25556e34383950a0155662668c9aaaaf152482f5555866e0ce459b555386722ceaaa8d53100a20792aa7c425281555361c9868ca33346642175509aa1214c2aa5c6591971552619b8630aa8300c401a84e2a61b04b49864bc9aa822f2419c8b3caa830cdcaa05547825a0d8aaa0c33516c554fe0638574aa7b10948a4553b825a22caa9cc27f17411e9e36787a7085154d62a186baaa67088c1ec553183c2079407980a6aa5f008401a842eaa5b18dca05537da6fa1dfc1ae863f0c724dbaa0bc4d9282d54ae2f9859eaa4f10ac2d2551f866a0b62a8ec33307a1546e042808b092d5456036887eaa2705641c15511896a12dc9735509896a15d2a82c4bd223d540e043808503c94efe04193bea9ff0c3caae54fd83c207940798258a6fb20b49be54f781b215ba8ecc05d23b153ce2f8868ca9e3090c1ff54ef8a92320aa74d4cb0d4d539e13f835ca99f154ca8c54cda79a482aa60c5d90baa52fe25d8444a97b154c352525989b649621eac21507a952c684e8360a7e71a449f954af8ff61e6c1ec54ab8c0a18c2a53c43713a152962a3905ea5cf1b049734f819f0218cc31f9434a93f01340514ff99ff219caa43c4db0a2151f62a985471a3951ee0388168a8df194c32b8d18a8d3195432b8d22a8cb09fc5d44f81a6de205431c8f808baf44b42eb54478cc6193a371c6e30cd94ba619492e8a83f136c67d518f8a7e463aa0cc12d09cd439e3bf90e6a7e71364a0553eda2aa439a9f2c12d21954f4e15d82faa78703cc051538f89e6396a9c6d41f09d54e062a486a4a6cf135c84e534d8fde2082484c7dd0fa6196c26b854912114d0613d85a0a6771e7438e8168a6530354128531da63a20d2992c12d140d4c7e8aa87cf21460d8298ec7d329414c36a0f94a0a5d70ca488552e9842a0f62973c65f0d6d4b9620d864ea59726b434b52c9825e432a95cc04f01494ab610f9266a19751ac86552a589fe415a951c12f28d6499294bc27b06b94a3e3be877f0fa61a5c31e84e89cfb39f427452878a924f0293cd4f124153b9e097938a9d7b3af43178ee6a4e719842ed52659ff219c2931c6210d4949662a98510a49b196c2a990f0a4870e8c9b952398d823b52909c06d1319483e036894aa3ab06249b8431f863e46fe10483ca8d671acc1ec51b7830e4dc28d2c033004604fa8cfc6c70d3d462619483d8a2db48e4338516b8462036a8b2c7e522bf212c35251598d8a1ada8a2d16b25d9450e3499418a26f0ec4905915f25d944a68a091892415449e33285daa1fb104c2cf4d758c0a35d287cc5df28dd43668b686a6a1af181c2ef8802a19f081c08981a0a19b09ec2d250cb8ce2431e41187770f9a3a42851c64509cd4276a0e84e6a12f09ec848c41f0b4940be2f8902ea11b3bb427350698be2167a832c93f09d1418e3428dcca0bf1964a67502f8cc2174a79cc6291e71408e8aa8362a023151c2a48cf49ffb04bc0968a169ff3548c4114ff789b25172484c4e5089e13da481c90312113fb6097812d14093fae9d683d89f17135c7c54fdd86820bf27e4c0d504b13ece9b8916b2405210642086709f5715241d8821f27013ea609791869f4b034401b4f8b825e3e2a7c6d0ed1ef5) (q (ReplayFast.packedGroup 6 0x5a164fe854913955a0e0c18181047e0502b40c15f02ba3762b3fc69306a21b7a9fbcdeb0b6e384a9a2c03f27ee4d129dbd3b700ed59f6279881eacf7019c0329646930301b44c056798ba2562a702c4a11c0937f60fa8dfc9fef02847fb4d998d9636626fdc0e31bf53b563608ed4abaf14e4aeb563d8d1e58f20b5c10b02d559b633186c7072659b20e3c05d038d49461899250a3a701748e953ab874a4eaa935c1ef24d554a602e95289b1319846c4535188ba010403a481f82c2381422b9135103e005400193509fd73fac8a0567786820cfc06d565f8d8614d4b2f413b80aa451c09d56758756481a76ac65f0d6e0c9c76a5673a28e5772b38c6650c3a1ae2b37c12f228159b627e868aacd7015421756698ace16420c7c723031d599e8c69157a2ae4502b32c351024e50d2ae9c5df2ba5598e18d93e0acc30f141e180daacbf15842c85585ab0a586ab2ec21f0af9596e79a8e1702be3e0a7eec0971fb959662fc8db90bb51dc684390391d8a1dc482b5657ac660d1ab2ac3b129d1594e0a98388aca31924325811cac9f3aac298502b818608f48154fa581963e926d1c16302ba368ab26c7230dd956b632995acac97173c3275355874a091c9aa564989b213a2b23c6690bb159169c182030412078ab21c2850b413f260628fc8ac8307fc8ca55cf83ce078c08692169c1f413c1528e0ea4bf497c37149c19382573a86cc3b121b2480aa6fc3750c9d536ea6d8dcd29be361ab1fc3512c6d586613f9618ac7b1a443498c50ac770b3497656398d4640d2b13c2bb25d951261d89618a0ef1a6c0f3507387625472814d073289240a2815d19503c53aae04596269d333a6483b8eb705a240c274cce99059a0b547554e999d320b3c815563787620e72aebc19b2bad58d62ba852eac670c5418d85f8ac630c54164562f840e0562afcc5a12bf258b602b859eac5715ec7ff4df1808e37c2abbc2712aed58a61049194a6c300c49b05627882600da777cdad1e1636440b08eee9ecf00343dc4dadac4e36b40b18f66ac4f05740af8dd48837106c23d524ba4960e223bcc77906b9589670b90870552415aad6c9c12b59588e1c281730719588619182a0ac3f06fc0e28184ac3b0c343a2561b87620f4ab0cd51d275a480ab0bc4790bed432680c90c9079e426ab0ad0a1217a1a8c8605613833214b2b08c06d295a235ab07c6492981583633495f70c9d582e01e8074abbf09fc7d954adabbe3784a569020ac1309fc15b560784fe480ab02cc7f076230fab01c3892c03045c32755ff97221dbc5d155fd818a030c1e555fb88aa118470955f98bf648ec2d055f786ae57da63ac06501a231d2af9c15302fd577eaf995de805300a42fc55f786b200daafac06d11ad562e19282a0a1df194c87747398ca61ce2ab6c05f2ad9403682c8e1921123e1440e900ca0234044ac55225876245bc912839eabe70abc1518deaabe3066411881e093d727ac4ee8545139957be70d908b0552416aaf6c15502fd57ae9018c40abd30284a1e55e78c9a0e1274fc3b11d3e0e7aaf2c5ff26f1578e1d8839aabc3058c701558b99ee154c67f4a8fab162a5c2a98a8e952b2a742a28a94abbf411ca568e028e0b018438255dd80aa04fa355c3b10736489435555db986e154c61c55d98cc652a2ae4c53d233d571e3e687fb09ca57162ff8c2aab83043c088864eab7b031c06b8258ab73046c32754a986b20e128b5c23d22d5522e10183caa8fb571482382ad1c053fde29f84989f1b14e42954c8787260e124a5d2030762451249dc3b10e9324ec2a48934842750bc905402980521684142859f00ae17ec209894b096e022c1d382130a72571c34f86cd0e9214e433086152952193c01b810f291604640f2852d040a4d8a3a4c94b0bf600a42cf85a100ae0a1410985390826571c25b808b0c3e034406a803703363e32109c413096e022c1d3847b291e14fca2d831b0696030407b8037275204340f14029ab9217744a585fb096e18141d3859d190e41a430a85c50b821b3434f85390ada0e9c366869f0a7e17ec29c847b0836193c01483cb06ca030c101834b09fe0be40ed874880530e9c366869f0a7e17ec29c847b0066106c32780290116118c1a7853f0a7209ec10982ef0696030c07b919503ba047c1b087750efe458441686732b7a56e4a0f947d0a21084e1d382f9012e07340eb81db01b6084c1b484ff0e91321e2fd84b70c3e0a1c142894b0bf612dc045860501a2035418d8c870a7211e401b819b09c23e362ba852c990f516c2fd847b083617eca2d827b0bba118c64386630c9e0d3caec8f8d099651441ae877521da4584aed8ff72b81576e61595d519ad51462668c5c9f1b1a3c1a7945118e230c4675920307623e343ba54518bfe5142aecd5cb0996133465355d587623deaae5ccef098e332a643c27b190e56f4ae5920318aa132c61955cb8d1e1dd43bf91610d2e17fc6768ce71fee3362643cc870c7e18e41a8866d1046572c3fd88c90bfe30b42a98c2eab972d5cae18c34990f0d743bf882d28d1252e2fd95cb28c617ec25b95c92b960a1c142827b0c0a1774aea894b0c3d31d603180cf07960e0a4a5c3a70a7a467c045894b242631d423c8c8698eb11ec20d93b1069e576463a835d0ef61ddc372879b0c620f442ff8c33076233caaeccc7506720d745d08b830efe) (ReplayFast.packedGroup 6 0x5a247f9464180c60604b2d9689217916ae0ba80d3019e15d44c0806700ca018c1b7868f0b56194c9c3882121da51d42a486a91c6e43548368f971e9e0c3c2778f6d01fa07e40af91f504d24b7a2d5c36f02ea034c067857500c616ac4e5839311163bbc06780c129ad16ae4c0806700ca018c02c85491fe638dc86a906d1f2e3d3c430803d02be03f444a817f042a26d421dc4ef0cb61524347857d0fea1fcc3e690ed04d2452435484070db24d2a1b7c06d132105d60ba89cd023e26040318025003626e409f91870fa61f3441587f506de060c10a86470af90dbe4e690eb072627f20bac11f01a6033c2ba898100ca018c012801b004e050409f81a902b60dbc2a48e371fe641b47cb90bd02ea01b480c80e708760c3c40e955d2136410c14482cb05de20bc770443b8a9221041dad37b13690dbe012801b027e05044c0811f01a6033c2ba818f134a0ed41b790cb2d0a0e4c29c806500c6060c0de8d630a590ed64f5836f9fe6432c4e5418f8cce21540c787011fe619444fe868f06de26d426b84f70fb21f743fd884b24c50dbe42a87011fe6063c2d5864101a6033c2ba88930cd227c421d806500c63dd443189fd10c226044da968f02b60dbc1d583b3076a0e0ca8781791fea3c8c112812523a50dbe9cf937b20c2085408f836f02f9224e42a87011fe6063c4fe8981131a26d2431c0d3019e15d47f989fd13025a444da4855831e1c047f989ca8e03198c0c789810cce5a12323c06700c642c42798f828c8326044b38ff30cbe25a42a48958831f16ac320818f130225642a4866712d119060c786410cce27aa320c18f0b56260432085390ca219c441187830eee191c96489a50a92199c4dc46478a861c0445a46419302063c2a185ab0c9214b40c38641043e26042a186510ce2208c3c187770c8e1c062a48667119a1c0463a46478c8e3d0c49a4641831e16ac32046478c8e1d261d889348e031c0447846418ca219c441687a307a60f6418281fd10461e0c42a806d00b2128c07887b90dd618b419c937d26de3e0402480771a7634f4a878d3e831f19044c085ab0ca2034c0678671104243b43a486690cce15d40c7896320be25a20c7c6510ce220b43d1806500c6224c0c783d307a20854194900d06de4184711881d1f11063e33386510ce220ac3fc965d119a200441087d710461e0c3bb815b00ca018c1d5838311e21c044ee84db26d213e40f991c310c61c441d6818e8e03192429c89470a5a480cb03818704f6246c9b883a705761c0417a48938ca219c4334882121da21041d8943490c719c441087d710461f8426d936921ca13e403f849f23b1200641687a3044a03c41ec44dd81fa137427c47498cd2191c7ad89c48c83190406785ab0cd60194012884107565742320c6410c8f199c4e646418b560304067825913021944069806700ca018c334866713ee25a42ba8863112e088c0368f691fea40546eb916d028e16c421c815f055203a49a28ff88b5719444c0968d0e92199c40085ab0c8227344ee889709b643ac411882110561ddc3eb87f909f215f40ae9141128d19062d588010e922604b4686410e7219a430389c48c83190433488410e720c4c1e686510c8e181c4ea4647a1d620ac3fc919110421f5c411877709b64da42be84f9028e05748a0923e8c8319a47ad88928b57200433387492d1a55a43288669071e3d141d5963d108219ac4e689b913ee251c26b969906a21f2c3e986470fae20ac32085ab0cd955a6031802500360e3cb41547580da25daa1ad05f127947163c18f42900350d40c380d3019e199c2ba874913025a343288063004a200433491c5071e3d141d5916f033e211411f878302fa3d0c08f893526f624ba8e2c66b00ce01940318025003604fc281906d1f2e38dc86a8f4f02be3db4449518b89ae208c410882b2ad21f3487687d70ff224248c391492316546427b857d025e101c0f784af2389200632889cd13722004a3a51c581de089c8e2843ea8eb135c7a295a1112d200626b8651075619a44fb89470d260d447a18785104a1f6c400866d0b5613daa1ad68d0cd61d2406980cf0cce15d4324852d0a7250d4012801b028226040318f4507560e3c0be9697042a15f43fa87f30f9a43b48c5969913993d1603280631e8950d6012801b028251d42818f4e9c7f06249184e2d80ce38b42db8e3e8e93199c3a448559b662152084c10901fa139a7a1c35107391d264c0968d0ca25a844e6874906a23d0cb44969528693d0e1a8865100c650d408f84cf1e8622d2b50c9810a925a34b4fd0eb10461ddc3e68947240609ec4dc969da1224522b4dd4a113715a6603185031372461c08f812f02fa08fc466569780c6009400d9682ad2b04b44d256938c0a1ce27b6c5b71ed95a36333968ca3ef039c11391f700e95a46033806520da43544c6d691109624244c6568f93025a1406980cf0aea26d4012801b112a04fc281812d1e9d5a364c0866313fa5a1406980cf0aea26d44e5806700ca5a3483690d52d222114b4787cd29422252b48c6510d4a16dc33489f0ad1b198c27f4f43847e5a326c9c3130afa129407781ef25321ee439e86eb044e06a409781411b264d447a1568f80c6211442587cd0ff2461c2be811f042a5a361c7817c93d726044f585490a8e26f2b45c06d2d0d5a2644b854911155a1e4bb85491321))))) (q (q (q (ReplayFast.packedGroup 6 0x3a863608d891b793a2625e96629ce318449734e61897a12d42fb4e2d8cca18442ea4e239c46531c6f34e239c460aa415290329c47409c157904c9bef07cc0fb8f989b53016c02e80611b5108ae2bd822a9beb016c07483012531375e2a395189b6b196c902916e9b5f14d429e81a09b5b1a7417c4da38812119ca4a842893e3452426b915a93d7368c4f589f09b4706c44f84d9f836206ac7384d9b8c92579a6c9c4af1b6935961f892949ac7037c03b4d478d8a598435d49fd93fa39524fbc9f71c9134ee2ec861e926704bc4994aed9cb23bf40d68f0a93fb3c240d68efa93ef3bd40d68f0293e33a240d58e7493d706bc7d049dd85523a8249dc03f1275275615a8078939b00fc03a49cb85523dca4e2ce1702c23e0a4dece0b02c23df24dcc2a106e609d24dac03b012126c6ae08138934b04140c8498d82b605624b4c3a503c5259e9fd82c892c712d4293948c92b308249a349538a1625024a3c4571e95250625a948c927b4fec8a8493b855e01ca49ac03b00e924be105819e852b0a546d18d84923f020403f8e7292373934723875f1c9505760f6815d244247d20aec15d1c9d24460d68045012523c61d395c891db2bf457b854715e9233e3638594919b17c42d048b5a9fa08040f04897822658ba44acf7b0672532a449c893192a298c10d8aec9127224c59482191545224e111821f142d222e18d927f2219183e258860e910b14d42b0852c90f3150c2be4873853a0a22431c4b508f521861d5880b28ad1ff63fe85ba90b7155c94c48418c0a200a400c2370fe70efc1fc47b188f214aa3cec38f047e0fe23a4c0571d551c7642293928e0309ec17e46df8606359236cc25304a214ec99a464783fe067a210c1d70841190610191bc8b57016c93b454f8112021417b88ce8a9b172c22344f18322593403a44ed86ce0dccabd443b894e103421e440f81fe07ac0c843b58226373a1adc1fb25a10a560b181611dd105e68e2879a80b30164a3a4175a6ce4502095c3ab2a69034e074807680b3033c06080590a863fcc06982590a0604ac090c063004a006c2a640d380b2150c06780d30ade05d40908ff302f1063e1d294b882f304ac0bc894121d6208c3e694a1125d05e609586c5296a26d406780c100c610ec6d690df2972094a095c895076a21ca090c0590a8605e202cc175283654544c080590446048202cd51500b2048648f94b512a501660c780c1019e0964a8a8067004a006c320818f0182033c12c85ab02ea54542a780631ec6366c02c82ad072e1a147b54059831e0304067825900ce018c7b284ed09e2366c6a3898102ea54542a785ab00da016432391770f3a1e6438e826902ca04ac090835b00ee1bac8e08291052a02d421c93b686b7018c6a382691b36019c7b280d100b202bc05580e901be0a447b08e610e9648543698f5d081e0d6c36f464782ea0eac91c85028c8313cc6e8815f027e3c222d5c06700ca018c7af84f31fe1153ea0d80cf0182018c012801b04b2153609f8eee8877195ca1943b5a1d6208c3bb87cd240622141b7c27b2d39063e0ba8981019e03047f9818f112a43aca0d8823105a096443c88730eee1e8c40092030a0601940318e3720da3e5c80c881d2aba08961d683d0831f05d40c780cf0182018c0bc90bd1c6e3e5c0b0901904b20fd41f186ba82f33fcc2814175831e0ed4112898102ea0dbc875882121da019c03285490d521ce4302854d0762176c49e417582ea0ed4112866b0a0610ec06980cf0aea26040ad817902f65a7c2a4969300da019403185490e7216ac7ba8ff51bea153c79145ab80ce018c2db8e2d202a3e447a4854f81ce052c01e8d608a9b152432b918b00ce01942ed89b0899f1eac214443b98ea260487588230f9a19acb4c90eb104243b403280630c8d08961da8225023e27343299433126908960ba83b5087616ac4e68959270e20b43d1806d10b62604033806500c601640ad89a52196049409884cf0a9e153432083d321de0f4411283070f6247848ef86ef00ea367c6fb8da88c8324ec4ac44cf8e92210221dc175076a216c4e6898101a6033c2ba8059004a006c1e684cf0b56056c21d89a5137a4e1c39c8841104620ac3e687f90ede107c6c945ab8cd6140a267c66b13d6140c21dc9a52196133c45a843b0a7208fc95e443b819e018c012838f02fa08fc0cf43b5876a19044e543b588760ed40ad8175031e5a3c0ad80d3019e15d44c080c11fe627ac2a485ab04b225a48bd82230d0a23c4a5b812d137116ae4c08ff30a92056c06780c10722537412985390db21e143e7969a887754341dac1751302019403185ab0876047c0bc87011fe627f41c183ab07691c06b4589808db30194031838307120eac326852d128e061c7a1443b8b5605d406980cf0aea260436c806d08765a1c7f9443b82f6019c032806300b227f4b428861136a10ec380838f03da259c1128967136a135c32d886111da1fcc3548845108e21343e687db0f460f44196810909ee215625091d28fe7259c1d889408e03135c32d806700ca018c27c95a51b5e3dd47c887d9095e16dc07387cd26a6452221dcdd71e1a3fd480a8f69007a049421d46d98b562604031817d042a1904b4289fd00ca018c2be87f321da191e48886a88c832604b458ff28b57191c4c0417581a6033c2ba898102ea16ac3204647912a) (q (ReplayFast.packedGroup 6 0x13cc2204f779bfa392a48dc0d522265372276c7051cba357c0738e5101ae246c72382af1c9a393c8c88e5f1eee39542e584eca323030c06a85c5262a0d2ca0294ca9eef07a418984af1eee13cc72d820b1c864eec03f91d29eef54a47bb80811ecf004472584430b52501248dc7051cba357c07380d529224fe472a85a90b8a397c25793532d191c166af80e71ca23d9c72f891b23220acc72393ff2d3216a472a84590e0a396c1058e4323d21c6489a87b70de201d40038818a3233d9c72f8d5f01ce07a48eb8e47007e48040398e430dd6082c3878e5b232213cc8c58e54a3af3d9c72f8d5f01ce3944b4c8e5508b21c1403c8e5b0dd6082c38791e91c85246e7b38e5f1abe039c72881e901ae03547268305079e0ad495391d70d421e543b9935724d20b2c6dc861f1c9617441cc8e551236390c382820b1cb53d9eb308d5f01ce5a54721820b1cb612c4ad081e9019e032402d969b0566391c727826d06e60d9c327811b276a394c92994031ece1baab4dce511cb6039c0f491d70f2a4942953c0e7079e0ad495383b8ad3303542e893f88e0b039c0f480c301aa116427984ad0e0a0c141858e4d1c965a5e1708346ad2b56846af96951caa12bc8e65695ab42357c8e684ab1cae105c06b8444a39b041403f81e92399568606b80c3019e357c057830d06260c1c7258e511c9a519c10682091c8a3904721816127ae391c01f82b324014e3e07585aa907f09cc725826d1c8e00b401395a10ba220fc9c78e54ab4309cc725826d1c8e00d40168027292639542798e5b1cb212f489286b52b424aac07c56938ba2524ab48d3cf1ca135ae22c82ad0b6235aa0bdc15b23ea39640f6817b1c895a3e25a8e5aad1b1674729568ba7fe543c723568981ee1e4ab43c37b0c9e495c08b84e2ad0b127c2048466ad0717d47255663801a47d2b30c6271c9958d60fc805d0e2a47848f891f900260a6238ac00d001e1c52af7d6351c8120fe6af85d11caa171472e80dd007e116415980770dd647f441f93af1c9920fe41f84a1094a39542e88e5e907f03dc72280dd0e1e1eb42d480812bde395440c8015107e02dc1858e5106fa39040b091f4ac030454b00483f80b620fc3dc8e4103de58d61be8e50abdf00fc2e58e5d08c251142d486eb238257bc72485d10b96397cb17c6251cb957be1308309054a0a4aad0d5e701ba357c07b8e452b423924062962f1caa57bc150562f81ee39146af816103da020402d80dd08ae207c27989cd1cb61bac37787b92a6a0c347289613a59e397aaf7c035018e1132af3c49f0942395c4d98e54ab430584184955c9f13084435a85f51f1215daac9c7b3226a053aac2ce4b2ad30b841a2554b83de0c143dc553581020c2c8f0551982de393a96fc4a1093e128c2528e551cae396c72f808b13663a2496f8e4caa1f0a9472783711c914ed692b93b4aa1b50d472754fd822605628dcd1b9045953763148e4ca9af357ca2182af007e5112a65c3a305f5531e1f08e4ea71f44949c754bb80260a42a5bd21b292b0fc4727547d8c52397aa2bc5850a01512e3178e4ca88b03ac03b544388ae357aa1ac3711c8150c61b88e4ea82b05541c353cf86d6393a9dbc0f106220aa46c9c4571b2540f62d791b520794e4e2d48303236a4a2c2509369a25a39528dac001001e46d29a2d12d1cad4cb6041849f25154b7e2e192d18c5e397295ed4051c9505ce72781731cb149de9cb8f428b8317043275263874e025c0f35241aa3a4eb4a73523f889e115c7134ef793d63bda910cb9107622d2a8f9c0e723e5485663f812f15d548167fe8a8a94032804093812d1589280651b812f1401476629c9612a38b14fc24951bd890e11fc72b519182c2053a8c5c4bb2cf2174401a844ca2f703f48e9515b81be505286fc04d0281435602a8140a07b0c44156928a9d3707cc89a87270e7a053499681909af3288c09789fe9adb50149ff82fa9ad3005421e42a7854e40f482d82a51c350a9e6b482ad054e37826b4d021056637aa509ca13025a2c324eec9dd1af235b41558d689af30ab415a8e9a93bb3aec4ee8d789f4351f4af74e019c0252ec6ec4ddf9bbe388e711822304362ab2711cb6304322ada6efca29143a087c4ff4ddb8232067a158ce2305623e846ed8e2305623e846ef4de9ab825772158ce2305620acc1538de89bb70aac6ed509b8d1e1a4c614506d8cb6552a830c6632b251ace11186b30af941361d2813ca0870e4c1c1458f88ae163a819c4fd0ad9409e02a9240a03f0ec47845015843e4632576c12f22d1141e2838aeca01b14f48f54ff5819a032404580872c6924fe49f91869fe3458c28b4f9b8c024f3a780c3512b093a362ee84591d193bcea188ef29d073a0c7cd81af1e013e8615682b50566407a7ccc4a728893e4626d85129d0b1a4c10f94ae9cf306bc74249fd9cf227f27c4c5750a6a14c27c1c1ad04513e061a582f69ef700cc26f935f125e14aa7b1c3a71ec5048e1aa812306bd3dd6a0285f89edb2a842658a7c9ed30a2c2de4f658a4e447a133c25f04ce0d727b1d6772885214e0f888529ec303dc17e4f5f81d64d427aec26f0e913d26593812f1a113d160968b0e9e4704bc55b4a95941a04bc5404a8f951e2a545514f0d8c2217e2784c69322153c0e1c28389041a580c0ac4efd87a21814a254ef58c2235da774c6911029) (ReplayFast.packedGroup 6 0x1d3c72740af9062397c8e18e55015e02ec07d814d06b2476c2d485c50c22184cb258e5d022e138472085771cb60d6c38c87b708aa475a8edc0af05fe473601882a090630c4c4188e50a38702bcb4880af00660c4cb498e5e90634f3c0574641906239020aed2d91ca902be72483031c9a053401582ff02ba357c1878e51004a37b472280db0612392c1888e5f017602bc019803122a20d049c183590d6a46443088e5b022e524c720967d1ca9057672483031c9a0c3c72883111cbe02bc17f80fb029a12f472d91c30c820f2c1ac8e45079a0f842bd96030702057472051c38622185c72f51918d62193a8c5c1fd06da3942888c1fb03ee07c47208e431c8a044c0a6951902b13dde270960c9adb00d42244d6183f607f4af7483f8636036c1a584bd283500560fc805d207a058441f8d610dd61bbc3d6870f23ea003400a87911cbe462c72a84a1103254d42d492bc9ac340f49a88e5324ae01d422b84611caa39742e58448907f07e402e903d0002001c001803f23ea391c38c871327fe1edc2d488191caa174472f8791894a0c4c8f0416f9ca207e472081f51c86044c0f78e45029a05bc0ac40d38552034a3a7c359022e537a36bc6d703fa07c47288e45298e4c4236bc457207a12bc030830d01024a643dc870b226a1bac3db874f0dae16dc72493ff1c8e00fc03b968b1c8213cc6b4835a8daf020418684af0e9e018481e870923621c2c3db84570dae475c720968b106e39223a7c061207a1c2c3db87b90dd6115c0a685a91032475c0038e4100ea056c0ac8359022e4ec2383c30d057d12c62d484b11c920c5c1a583470b930e8c6b644b19abe16a4250903d00c205342db8e5f097a0c6c88692cf0d423944258928d01b6392c04382650e0e390a258c30f00c639040fc8e4f1b9251dc72283cd02c20ee43c8924f0e26598c94c41e9a36234da0a6cd5f029a20fc72a80d708ba13b20a6c14d093e395c41f9368829b357c8888e45207a053403f8001001a390c10382091c8239440b08d61269505368888e45207a3ddc0a68e4903d235043a78e5d055a12c49458e5b061e0c0c2bd8e510b9201e4378873d045a18ac88551898f92134a3a7c83f1caa1d3c72f85c31c9e476c72c474fa07a20fc72a814d1c92017c0f480d70e9e0c448f086ef26a213b2888d03d1eee053472481e9040207fc1018d5f1c82390c9dd8e5100fe0c3c94591d30552393c3a78e4d1b92397a81ec0eb1abd3dde2d4883f1caa035c2254d67899e47826b2c5f51eed20fe0a68e49107e39041068e51061e07a41038e4300fe080472280ef00be357c22b84a123c2477c6b385b71aca397a6b3c6d1087e0a9415684071c8e5a3472e4d65907e39040a68e49041a083c06b80d50b5216c430f8e5d247217ca69cc44f260d20fe250814d1c9207a441f8e4501de34e42798e5b0422082c7288e4327760c3c03f91d302c2357a69cc83f1c8a1284077893b903e357a41fc4a1029a39240ff82050406357c7218e5b1ca203ac27988388e0b105c43545c98406083472281611c8113b696c8e528963053472481e9041e08441028e411ca2359c722444381d2357a0ddc0e912750536a18814c829f172c150414d829e397c7208d5f0e9e05340dd414f9c8203540a792532cf239546af81611c8a393c0ff82050406390c9dd8e5b1ca2110c1ad414f829e0534720414f84da09cc725814f018639140ff82031c86394472783991aca392c7238e4d05ee0b3459744438e221c648f187b70886097413682731c8e392c15e82cb059a4fd47264443854259e42d485c51caa3974256845923ad06ee72282031ca2081472d81ff1c8606ec9298e5f238612c41898717239a1e5407491e8837739141018e5103fe390c0a780d701aa033c0648d4104da09cc7238e4b0732286c8b5823715562d140dd87350e661a5c3d082d3165e462417b414d9abe053c07381610886397c929826d04e6391c725803f00e61bac379870f0ee6053472887051a7246420a6c1e9041220fc9dd814c8887357c0b080e703d240f42218001000600fc8e98e47060e0c3472693d71c95110e0b0814f01ce07a42218073001a5002221c74f00b6053c0f480e72402471c7218313041239420a7d50d01aa357c0a7874f02c201c472f8e4524a207fc102826d27f24eec72d96790b5239541ad84f3095a1c643db8440829f07a406a8d5f029e4fe4a028e4724a2392ca878e5f01020c347208e4f06d613b472295e701d607fc9dd91d2829f444472e8d5f0b5217142e585c91cbe3954257814f1c82080472280e726a6394c06780c9053a543c1bd8157276a391a0a7d1111cba171472f85cb1caa12bc6af814f1cb6084410284ed1c89053e72a84f31cbe16a40f4814f0e321edc8eb844300de004400a91d306265a42888cd5f0186035415a8e4f1c9a0dc41b58e410e0a4444722525381aa0a842e28e5d2cf239542d481e91abe11649298e5b095a50c472084f32b26475a929c20f0422081472087051c89494672382b3055e464672e91911c991d3e72c815b0e9e397496b8e4e9237112c72a474f9c9e40f43a78e49123650d281ec4af09564d1472a474f8b5e0ab418881e90e9e39041008e4501ce118481e474f862207a40b08e4503fe08141018e431cb6394403f8297222e1d3c074924f23d34944726491b82c2391448d8e4ea3af))) (q (ReplayFast.packedGroup 6 0x391c42ac3152d2d20ee18391e08e0f0d1c165870690735a3c72b47b38a4e46523aac4a1089e4b02385ce551c920c0c030903d093a18a472f84b7097a395c72d80832886444438487b923621bac38547179cbe12dc72b84bd1cb6020c030903d093a09b41398e471c960c046b087090eca4eba2e9c5d30976397cb1786df9ada053a2e9c2bd029a51ca1bfc14d09720dfc18b82bd28e50dfe25c8e4d089a00d4ac5947c863b053494482bd81ee07a672280159c9e0dc41b5837306ce390400a8e5082f70c0c37791f923d105461548303088616a499693931cad047672e85c31cbd02ee0ac8e40815f0c942e29472815b1044435406983e24fc200bd2531caa128400b80ad1c89005e9298e55063a3924a21802b004a01a472f837f1cb63a24726811d1abe1b7c2d480bb1c8202bc02e8017207a0af496a81f9259e394208ec0691cbe0c74724837f1cb6009401580ad1c8a3a246af82a91c9902b681e801724a6395405d893b1c8101a681e801724a6395405d8e4100d224ec722406980d218a472680170176390418e8e49207a02bc9298e550b6e1d52034c017063a39249298e550176390405780ad00d2397c2db96351ca20c64a6e40ad802e0c7472492531caa02ec72080fb015a110c726831b062a054472f8e4b0e2e16dc0f44069802e02ec72080af01f60c9c1908e511c9607e49494017a07a494c72a80bb1c82396418e8e4906fe396c08e8e4301f60094015801703da07e47228e510b0a1c646af83d71cbe395c2db840d00d24edc40c8e4d0f664f841f291352b7a05ec72740698b0a031406c92ab223e0f0c0cd8ece802f494c72a80bb1c820c74724805d015e03ec2e98e5f057a478438191d30dde47e400b8437087201a4385d2511abd01a618e8e490176390402e80fb051a1b4c0348d5e802f02ec72080af01f6474c02e91e123f2477c18e8e4924a6395488b8299002e10fc0388d5e8ba7174c18e8e4924a6395405d8e4100ba02bc2db870b23c2477c8fc8299002e510c21f470ba4a6395418e8e490b6e18141bf8e5b023a390c012802b029a020c42f8e57096a149c06d91270ec1174e18e8e4906fe396c08e8e4324a639540a680d90ba602040418e4b1cae0c842938e5f0aee16dc893885e8ba71c2c726831d1c9202ec720805d015e47848fc86291cbe0c8472585d3234d1c2e18e8e4924a6395405d8e4100ba02bc18d83151cbe392c2db8081077346a469b431d86fe396c41c831d1c96020405783171c9a110c05d8e4100ba0c8c72881f90e161efc42a87090f2a03640a6883b1c8a0f3c0fc85770d420ee242ac11d1c86494c72a850b0a4e374c72b483b90720c747258081015e0c5c72684430176390402e83231ca207e438587bf01b20dfc72d811d1c86494c72a8e590b0a0f5c88f8e570a16374a41cc11d1c86046c019801f004a00ac018960d05411c6625e86b525550f5e25a8f6486ff0f5c7248719023a390c08d811906fe193a38cce5124a6395407d80bb1c820d6c38c87b70e260f5c72481fb09e60174057903d23e254d47b343d7a4a639541eb8e5f0b6e02ec72081fb09e602bc07d903d0e2a47c23aad6351ca2393c1f0921a87af02ec72081fb24a6395427980af01f640f48f882bd8102020c72585f51cad04769298e55094201fc1eb8e49017639040f9811d1c9a110c15e85a9015e445c2e9c2a91abd047608e8e5f017639040f9807f24a6395405780fb004a00ac0a6831b207a174c06d80f71abe39140b088548ba7047472f80bb1c8207cc03f92531caa0174057849d096e12f43858e571cb61edc20684f3288610f215ed2531caa128472682bd1ca2110c08e8e5f017639040f9807f24a6395405780fb23e213cc257d2cf1cb50af615e8443023a397c1eb8e49017639040f9807f24a6395402e80af004a00ac0a68f770e061c2441c8d650f761e542798e4b1cb6396441d80db0bea395c206846b0a161d842b786a10b0a0ee41e78e44857b110c08e8e5f07ae392405d8e4103e6494c72a80af01f6053406c8327064239447258399057a35940ca84ad0a16396c30c857684d349ec72b411da4a6395425783d71c9216dc05d81871c8207cc03f805d015e03ec6a08359023a135481e87090e16474c8f8911723621edc27a86290532005c12f8269087e1d54038845505710f5e01885d3239a110c1eb8e4ca39b3ddc8e6831d06460c5c7258e511aca39328e6c5d323993dde92984a11ca9174e9e7903d0ba639742e292531caa397c25780bb030e594472081f300fe02bc07d91d302b639641ac92d7070d35969298e550176390403f81f301f602bc8f88e5909e6396c8e9815b00ba1c243ca87030e464c2c1cc92b7035249ac1e692af1c89174e72892531caa128405d9253030e17742e9903d0b5239040f9807f1caa017405780fb0066007c012802b029a1c2438592990f2a1edc89a835b1cb612f422a843f081a395c6b286a11eee15da2e9d6510ba54a9e0638444a51718a4b09526982c23912929d3010972396c05d8e41093a07ec81e80fb015e12cc72b80831cb2474c0ad84bb1cbe393c31292d71cb915362a68e5ca4a31ca403b51e98552034c394c00505210af639487950eca1c948fc8265057a0a4419992b6a3b7395c2d489b29077127425d84bd096e395472d8e570a1e20ea8e1c2ad1abd20c6357864e8177) (q (ReplayFast.packedGroup 6 0x5ea0a7c269001a00040b98e4103f202bc06e8d5f029e393407b8e4508ba0584a008074829f09a40408e4b02de1eb49688273015e0314a02814f052d05be6af86eb08be39740b7940484d305cc72081f9015e03740628d5f00b61ee48f086eb23be02f41348e4d1ca60acc22f82af1cba391ca4893f9052f39542d4875484d305cc72081f91abe016c05780dd0f721bac06380c1017e005c05e8e4d1c9e0d9c1b981511c8e00fc15794d70b5605ee72a84610a99054613693b4817b02bc15e8d5e802705cc7208e5103f202bc06e80c71abe016c05e95252aba0ab47238e5d01a61ee48f091d30dd647e4001801326a201d414c8e5308ae16a42238e5481a702bc0b98e4101ba357c00691f50b3a44d472986f126a102f60b98e411ca207e405780dd018e357c0b08e4501ee393415480bd1ca64b6472a845704d2000400792c501a502f602082b308ba16ac375800f258502be0bd8e55058202bc25c91111cb502be0a8817b1caa02bc05e8e490606357c15483150dd647041488297000a16a44d984471cae10d4729431582f639546af80af017a392415482b309d90b060a8817b1caa02bc05e8e490606357c15484430582394c020845d0b5646d404191da858305ec72a841102f63954222817b1caa02bc25d947c8567010422e944482a305442518e5a82a305ec72a92f31ca6357c05c817b1caa02bc05e8e49093e117472b8151136505ce00b814d02e6056205dc15b002e05340a480ba83d305c40ac417b886202bc05e8e490606357c1548443029a4edc38584570942397c36885a902f6392c044832101b6018c72081e910a209a602d91e10b5647e439441e983f20acc728417b817a39246af80af05520c0c250844308ae1b442d493b71cbe10c4385826503d2394419382690566390499080870116390c72b840d02f61d8c3de82c1031611aa159c1fb095d09a605e8e4904ca02042508d5f015e0c0c154844300b646ca0f4c0bd1c92099404084a11abe02bc18182a90886016c8d98d5f08ae02bc05e8e4906060aa42218017029a07e4720829123821bac4c68078817b02bc05e832528f902f60578329017a512c72e40bd815e02f40b7c5c528f902f605e8e55015e0ca40a694dd05421c5ca3940bd8b961b7a057cd5f1c9a0acc72e80af017a392418b85cb0ba502f672680af00ce053413480bd094a127c72f8e570636022c06d40bd82de07a472583090102357c81e8e4d017a016c1dc416f9c9e3934984816e84d307a472582650612357c727903d1c9a02bc02d80d9093a12e425d8e5b1cbe09a48c581fb1c8109a604087090eca1c1a0f4cd5f03d20a9443541e9a07a39340578067017a05347278269251a07a424e84b9096612ec7238e5b1cae397c12f8083292e0c448d885fd239109a6727903d1c9a02bc03380bd056639746af805b029a392c0408309239647e48d8831504d2036c24e84b90e12396c2fed18b29063902134c08b04d223aa18ace4b010240f46af805b06360c6472f8e5102de1e42134c5c30bf907a642a8e4c815f07a472a80bd029a09a472b80af1c96022494692891c921d1c0318e411abe0c5436e830f10710c560f681f9062902be72a80bd1abe09a472b927b0f6a46c40578d371c9102be15d826903d20acc72e814d015e17f2134ce550942357c81e81e900b6053404592891c921b5c3a38e4b06964a5472783191cbe39440b782688e8f0534a3b928c8daf07a40a6808b2512392472a80bd0dae397cb4184a11abe40f402d8e4f07c239440b7953523f234da36bc4a11abe40f402d83110e8e0a947238e4f07e20f847228e5103de21547258269aa6a47e441b41e99caa03641a59283093a02f46af81e91c92525472280e70dae397c25e84b704d2396c72b91df010637fc41cd4c71ca11b5e6af83110e8e0a947238e4f05c20f84725816f0dae1b7441c47479abe40f46c942699abe12dc13441e981b2357ca5b81e88963115ca22443588ba46f42049445063b10d437543159276394205ec0bd252a397c18e8e490b6e39542d489b31cae357c18a919d1ca50c56255804108ba46f46d140bd863a39242d480bd262a0d1c72f83150b6e395419fc9b30bf502f6159831d1c920cfc16585a91cba357c2f980bd1caa16dc22b84b11cbe172472382e1298e48e488685cf896e17ea2e4c2a504be00fca22845985061d1c37940bd8b520c74724814d1366116425c80bd0976397a05ece5b1cae127c041903d079a357c02d8311298e394435181fd0179116603380db005e113218ec5a9280a392c18e8e5f1ac239546af86d70962396a18ec317262a17241a542b39abe3c1c2e785a90566239c724831d27fe40f4723803f1ac239542d684591cbe01dc25b84bd0dd6395c72d87ad0876393c27994349ac30c5c2e98d5e91cf173c783814d0b5e16c472f8e5506364afa2e7cd5f0b9e019472482ad11ce173c2ee967a8c8309d415045cf8b9e189472f45cf9e0e357c0a6831b01b640f424e84bb096e395472b927b0f6a46c42e782b31f4600fc72393ff1ac23922159cd5f055a0acc72493ff1c8d173e7838d5f096e395c25d8e5524f61edc37a87b5236212f472d849d08c240f418d8d611c92173c320943100ea3904727911324d119066af80170006010401f8e531c8e09b49da837b0c8135866b58d5e92770f94722486b9c9a) (ReplayFast.packedGroup 6 0x43747708e370902456a7c1c72b0a613dee26d855309ed339626684c719c939460f58e509eef1804aa44f67895a475a6fac65b2701163e22a858e88e311c47bd49d5810237d2488c0e1122103a607489d49ecb0e947ee4f5d85524fba767c4a72a153a5e23f96849a73128469c41e9840207a249ac0df1269358e01d8d62881f06ac2074801871e20024e0c6a12b59247e33589c08ea71b0c3a945d3837a174a103c07d123d069e10381a6838f113c0e34e5f86b2580a72ec4df2c1d270632989c09cb714e4af84e59996a33142a48cbe9caf44b424b4da78bee17ec25d8da69cab03cc9ae489181e62242160c5270581394e029917e9ca303847c14e4f8e2647e4a5d934a936b0b3c4da4e4d84124ef21f3c3dd07ce1a7a725d23f2a6d392628884632389391e32a95d29c8b072c74b4e438b321e9a3a3c6c50e8d39068a690ea8dbf0e9436f4dff853a09e214bc391052d374e32d83b1244e53248b74dc7acda05626c9c53b23d535b60c4955e9ad74f343364d65823e56526b0c6011e79357e31183d09a83180440a4d378cb6135c27b87dd22bd2a1e2f8945294271804a8f49c5825e13aa4c6c64d06ae067cb274989825e06d249dc6110bed246e2fd85f711d70c8430f48e7810247fa435c0f704b121561a8836090a33fbc7b781611bd520ee33f869e8e8f1d1c35d439b87560e6a31ac635287617e20b3c05d00b6059a41cd42f270d20de1078574903f0ec435447ef8d1e4c723dbc06d2426200c4c847b58942207a3c8c1ed04511dce093812d15c91b6607b86d88ea719942b2861b0d6d1d4632e87d70fde550a3a3c6c507fa0fec74486b88e57067c0d2820b0a551ca6072803b26b649ea38bc08d059e40a2385d33908891c1e06293288de7284c0978127150d1b7e1c794128dbb12a49e346d783c601340f046d181063e62356c0bf0192095a2fec10d0341174e08681ff0341174602680a48b9f4ce422445cb8bb6176430285dd119116fe2a393a48b5717ec17d84b7291d158e2b191d88a9b00d4164832108a113b6701845d210112be2f59427067248aa22fc219024e3faa1cdc2bb07350dfe32b8d1306e751bc1b986570c72194436186b907560f046218c8306fe0ce41e8879b0f060e6c221c2bb0bf110d61d381e086e70dcca374417ab1218c21ebc5ff2a9d0ee63198e3486ff195c5c94129825245e21b9c6570caa184468a435b8066008c09c433d825a049c5844315811612d49ef42c1841655fa15ec6490c9a0e1a159c4370b7d0a5e36583a5272905460328150852727148054291825e09a6a5984ea82e718142fc416f8efe180434b415d826a4ea20a7c4750bf5053625181fd0f71047619393e281a7056c09e94da817b03b441d40bb89460394240850f03221cac39387bf0dfa1194003809281731a6483b40af81de4c8a00bc0511d5500562e7861e802703d417293d8801f11bc2fb4005891a4ff2001c005000602f4724400da7d245448ca853924c5000e72781731c82357c0068e4502c202bc06e80131c8e00fc001830f1ca20c0c72683e10612392c0078017029a0d1417192011c864fa4a4c91948027000c1878e51060639341f083092b09003e0018d5f001e3924181830f06120a947268e511c96391c72783e12ad1003e0068e450006357c9e78e51060a0054726400d815e03dc002ce4d00060c147288303279e3922001c0030942395405c81731c8202bc06e80c71abe001472484a5093e397c72b8417001a03dc72281610ea2470c9708e5c801b000c05780c125be03e2002c4a11caa357c25184a51cb6397c2e8837e8007000c72493cf0019000e00180051c8e097c96280051c8e357c01f8003015e031c15984b102ba394a002c003015e03046af80170026003c37582b31ca600143a991f923621edc05d80810106392c7ae8e568177357c05781731c820acc72980dd00b64784a4180bb1cb64bcc72a845725a612c2002c0031abe003c37582b31ca6015c1488d5f0566394c05780c1017e005c12e8005006e12c42088e54801f00346af81731c82004c72781611c8a0f8c00180af01ba016c00b91c1001e1ee40f981fb234e390c72d8e4b27d2371c0e186ad2bf9003e00782908027000c00681731c8202bc06e8d5f00b635040098e4d01a60f340a786eb0de21bcc08e873d0ee6391419e81ed23e618043dc807f1311053e00180af01ba357c039816f0002053a08ec3e31c9d034e0098e4d000600340b98e41015e03146af814d01a6053c0fd8e5b023a39549db8e5f0d6a0f2a08ec1731c8207ec72d800d0c5e18a408e928a82df02bc0b98e4103f6396c06e8d5f26a201e4729944325e639520a7c0131c9a000c0b98e41015e03740638d5f00b61ee48f091c72ada1bac8fc800500f20a4c21b85a91235034e0b98e41015e03746af80b30ea1004e00181731c8202bc06e8d5f01ee39140f68750800705cc72080af01ba357c02d82a923860a947268e5d1c8e03dc722816103da034c3dc86eb0026000c8e940d382e6390405780f71c8a07b46af816101a5004e05780dd018e357c9a880751ca6115c0ae400d9ca2004c7248269029e394c00b80811c9609cc0418e57015e03043a48e4700fe390c006800102e6390406380bd1c9a03e472c816f0dd61c3c96c8e5506b6396c0bdc58507ad05be6af82af015e0374063807729ae)))) (q (q (ReplayFast.packedGroup 6 0x6c43f4063804e018c036896f12ee248c0ba811f29aa08fc0be4295880e109a090d0b120ae16dc86040cf8d960e948ee4059a426016406740d1825a50ca02cc96f00da056c013850512ee43ac41187cd289a22ac068824700b103460ad8120819f54540678027049a01b44bb90eb10461ddc06888fd023e450449140d1871e009a067c02700c65454a3a84ff00da43ac4b7882309ae1f34273811f02fe08fca6a40c19b9a15ec70c40679e3636141528f12804b135c27c401b82b625bc0368977004e03040338063004a006c09f805911fa596c096824725622602013c7790f6e0a5490e802680cb4f2c7954027a72651dcafa802729ea483a013c027272257d43db8779004a01940af816124f2033c7958fff256a23c41cb406580ca018c4e58f7c804f4e44afa920f01a2030403183432b660ccc4de80271ffd033eafa806520620a948254027819e03043db82512b6603441a1801b004e36fc9ca8d7305923a629cac7790f6e57241cb4295804e006c14a95f500ca0304068834305120ac29c9c7b700b10a5603295f501a203041a593910f6e1de4907806306720e5c9c98e0129b20a529c9c7b7019e030412c88f104a14e463db9514a6ef142c23d5369825a39f292fc3a705e926462ff937c91af107c8a447b78ef20e4c036920f00ce019446b93410bba497c33485db0c0a1edc49183b126d226423dbd3690f6d497e3bc839311ae261e2f9934091af1de41c9921300da235c92f967b130e179441187772406248a92fc5dd241e1de41c9921300da235c2f983390cd2497c1ae877f105a56d4336525f80ca018c1a7863924bd3fce1d380a105f93bae361957298eb07c411449819dd63ccc2798f368ef3260447e811f0ef2484c865896e9303018c0328383075608549078779242601b49bb897692fb1414b2d48fd80c605f4a6d95148ef31de4907806300ca31d403686c107060eac49188d72a2a59b44c08ff312ee25bc2a281752c3225f4a6a88fd270314e48834779a41e198c031806507120d3c03688d707060eac06880c106964e0419c827b1c063de40b08778a7030194b08536980ce0194893c611224d390e2cb8e42a6b70abc6f9499b8bee17ec19089668b1f266c2c78e2ea51f13342658c1a9d4318447505065a51e0d7c31f864520c94d5e13685a09de712044084e6f9cde3bca741c18926f139be74181b1035639ba9a8d12d0bed3a561668e94a54f1044953534b8d2617fc898534586f64c54b434e7b80fa020c73d532d8c9e4ca629184b508354aee2bd92baa4330624acb4dfd8e221ea4214478f893e1204269921901291c8e0fa8dfd07321e3c3918192a647136c63c5321ab163dd2984d3090add4c56327930b89c24c2a988c2410a7a10d2985c4df006d4c262bb86c30d714c0617485faa5c72d0419b8b66a5c304449d852df8b2a08142c651c7a38e246a96bc6c30b1927964f290d50b494b56248935ca5a7092c07c52d18d1e1a4c62d430984ca0c2415f52c5881e593403952c3858a17e26d5c0891b5548d603f9234a577127c077806925754b061048ddaa57f151c2a28cbca57b50bc33652b7871a0e3c92352af826a077294ac6b91d121aea906d20d03b94a2e0ee81e70a7258a2039c03d01ce058c039520da932069a8b7c08106024782753c08100fa3a9a328d20d0571088624b822109250f568b783a716320f5432d8b2d0cba2cac328928b16062b7c34d8611252a51c435c8b210a860eaca3c516f874e45bc57d43d5874e2bec1ea916f899a2c9a1eac3a716322c3c57d83a315d62b7c34d83d507560ec4596866729122dd42a18611165610dc95b89f087ab0e9c58792af16422c649458b0315be0f5495e876f0f9643b48f7916f25da2cb415d8f0ca57b0e9c1d18aeb15be0d4420f85a523b609ec97143d5874e2c3c9578b2115f60e8c5758b1915be1a4c59583d5256f107ca9543d5886e135c34e869b0ede502c4f887d50a8618b43d183d50b214abe1d3928b16064a56175929388ea4482946c27b24054a2e1d38b0f16322b7c34985ff106a1f4ca9e8afaa51312dca4652838bfe20ca935c6670ac22dd28b7c65b0d4e45bc30285532a2e2c82934c70b0bb5494e0c38178a4a30b1413c523f8be61682915c20b034548168b1939085e7086c09391412b0651ea175c2eb05e616944cf85faa40304b48bf51ff8c7253122f2c6550bca19b28fcc7f50f36088c8fc917687371a6c3089489073617e28fcc12b0af946ce07291b282f305e41e951f3a12213928f8c08505ed47a619383caa3b70ce455d51d98542501418b82f6a3af3ff490281271621474e0c491b4a39b50dc3cd51cb95c20d8a8e4c189222304bc88851c78c2a17da8e1c18929e24502570cae1025e31028e0d14721a946d619e812f150546ce240849f239d455e0c4812722ae06d28d4c16900e22e828c5c0f304a145fea5988b29e8b45fc0938f44a2ff2a240978a14a2bf049c6db514d87621a3c41990f123de18e4b1b5135975e0ce464c4129824e04a432291689ed73c3cb408f6aa00718bc31290029b6f0864780481d9f723e7c7d78f57103a36da88bc3b11129444e58292c919b544468ab8988a1bb41dc56b812d140541de0978127148d40f6187830b20893f76571822315ed3e8e0d5961a9f334b2456845d58b42518c4fc43778c9617541bb86b89dc3) (q (ReplayFast.packedGroup 6 0x177c5c648e98bd2257a421c5710bed122e1a280f8803717742cf86690cd613fc00d848b0856469420892570bb2240c1b3837b2cb61ce653284cb14d9122e33584ff0bba531c00d85a1050e167cb2186691e0e00dc2179319272203ecae09315022e046c2b694a3072e0f341d1884307ea442434f913909161c2c2fb89030c0a23b439c8f4f1ffa32ca421c56d28ea40647f38f4f1f2e38dc0d59222803719ac27f94c70bba1684143859f2c8619a478388e90856104442185d9074e4cdc00d83672992060c0e9823f0d9a1a7a474c66b09fe1774a63859f083e1684143827b2c8619a47838037085e4c6498a9011071e4e44ae086cd09aa4424af9821504ae1c2c4ca89030c0a23b472088e9254632caa6ac5dd0b3d532e2f58b58a9930d9c1bd8180a98f17742d094c58b3e015c3348289233652daa5dd3350b2152de9ab94c0847308e40be54b38542562ca3054b18d263102a51c56d2cb62a3c85e501182a657040c048e9a70e1ce441188e9202147a610491e8a9332abc9648b6ca5734ae417c4f8b94d23e2c533500b9c2e3cd40b1900aa92f55dc2d0484380ae19a478385dd2a5e10bc9cc84ff082217649d8884300360d9c0c04257818e035c12b48eda7be23b49648cb2a6f7199c1e485670d7520e69c3882d0f46208c3c183b1107258ec9135179825e45e26dac4d70a9236d49bd937f023e0514a5146d78a6a1a7a15ec2bd0c81029e11983a50a72066436b80a712d1525611983fc9e473c8c5c5547d874a5262a3dc0c32a7d51e602881e692cb25944225477878e036aa3ad1231dde2a3aa38c411297d51be1b5837d0301519e2ba820b0a61512e569821f1845510ea0d84bd1aed0f6e1c783da823b092c08e543b89b6470a455c535115550de2a984db070a0e241d581451b6950d61ac9652a863480c9d6d3ad244d3ba62ff8ee8a85f150c27b541d853a591a9e6c3c127991c762a4871ca8270c140a654039ab24dba38ec71d0c561fea8cbc68f232d50060858388a7ff054c01b53fd877e036a9f8c4d7025e52c29f7c5490e71272e4e58c9aa7a709ec9e953e389b250748a053e18a7616529efce590a8e154c65b53d7814214fc0f14635857618d29e7c6130c2a036a815d02b0bed4f36333838f0e8d4f2e19c8b6ea78f0ce422f5115818a44529dec6650c221afa9ddc0c701ae094275fd3bb090211fc75f53bba14a121c7614343868607929dbc6bb2a0a1ae29dad19512d14ece3029488a74b1fec8fc539588ea24ea974d3a925d23fca6b9c3a71ae54a7e94f82f4916b225c45a52698c9a49a29a2c2d516654c9609793249c832bdc7208af2a1d714f4875401b80364d126d5c01b1b554c5600d9314a617006c9854e538036394a94ac01b2529369e00d8da6931b006c4c64e4d803639323a3c01b0e8d0c5600d8314802f006c00b539380364ed23a4c01b0e9120fe00d883e823b006c08e4f6380363d8a9c8c01b2c19351e00d8d46a6c7006cb3b4e8980363a228b5c01b22d53aae00d8eaaa633006cafb4e098036382295ac01b28cd49e600d93e0a46f006c9de4ded803637b290ec01b26c508d600d8234a24b006c89240db8036036a01bc01b006d484e04c80f8a41f087ca7551f39dda52828eec21907b144062b09374a1d7006c36195aaa13704bc0ba502ba25a176a718c6031c613ffe10c81272a0d3df69a3852e9ed30f4415d832928b518dea05863726dd3cee29f809920553c6e1d2853f26e53c4e06a80c3068e20026dfc3ab1f35361612093a89ae7028417d49cb899632b2047c189011e06e24dec64908364ca498c49818bfe4fca4bbc3a3080525be30b92e6815302a4a2c804f0b492566b199236924f132c62e49238a6e11d44ac852e8f63006c98587b1006d23f610f8a6c9157158496b487f8ac24eca3fbc5370d3d1fd675995751eed1ede15d81728b6f326c0978aee884f426c3498427181a1a4461085b718461de62b0941a8c771844a3845b78d26109c6068691184218fc3bc8537183e16dc921937317620e945698c1d025e461c3ea877f0f6e0d822dbc6932136109c60686c50ef21a446108c270b6e0f1431d86b52a2d16de34986911842545c2db821521361a4c2138c0d0d8a18fc34a86050c2230942ef90f9104620a43bb86e50c620ca41ff83a31762539c5a347798d264a3a31dc53708ea4dd4297910509c2067a2dbc693084e303484d941b0b6e1a4c3488c212136307c2b08c230a86109c6068779184e18f4319863b0c0a184435a8c250afa1fdc3ed87ff09f20514a298391070617747b445b78d26426c2138d7718190f6e1e083da884f1a4c60e8779184e18fc2db877706ba0d7c0978ad3084e1ede13f8b46884f1a443498c210a72426c36084270d3d16de34985b71846426c3bc8c270d223084493879b0fea1edc2a185690ad65974569887f1b7a0eac1e886930b6e308c84d8779184e1b04947833722122ec243fc01b0c32036c9478475013250f23dbc6930b6e308c84d8779184e1b043488c2124720eac1e983d1043e0cdc5698427297116de34987790b6e309a3bcc693183a18f4319869526fa19c413d88230f9a47ca2dbc6910d26308429a909b0ac218fc96b84fd1486307c9868c1c884f0e9c5d84343ac82079a036c5350a6e3282031c6912201016607b8f3a804f58040ac401b804e01641c8806300da) (ReplayFast.packedGroup 6 0xf0cb38563b866a2f32b1ac3a126ca58be15d961388c617ea8acc6650c2224ec8ac913cac23584458384db1611584626c84d71625583e5bd85ff2c1b19b433788230d2618f43e684e51695580e19b8b2eabf711d44fc55f7866a35aa8acc51b22b157d630085ff17cd57ce30085ff166945b619c916caac31804ab055f18d221a4c52550e98cce43a2af7d5a10b49579e21685a4aba713342638b00ab6b17ec2fb861927a956ce3338387248e1aea7f3cfe7082617eaad6c2030d7556ae164915101aa036430c93090d7d569eb14919504161af26b8c0230042186430b82c91ae1560e0d1820904161aeaa83d507185d1ce653c87388ec316343b09582896300fc25855a1a4ae157aacbc4b71ef956562fc80892c2e00da2b9c0d70ae5564e00d8e34ab1312f448d54c7899a368a880c4cb1855248e2b091011246531a0dac219036955b6ab6958904462c9a4a3c9471b2955ce40a86372ae55626530956d15d556162158036aad31814a8b4ef1aad228526d8cef11b623652ac1d2df04a2165220ec64d083915362a69016aaef0314063861e8dd31a3c37455758c022fcaab9c68f0d223412831c64d225a418c224555d8bf640c42fb50e1a1c25572ab6c21b0432324aab4caa1043e2982862c6c70d15388671084572189557e2f48e3491fb23f452a55098b8a17e29e8c6910d26313a9adc4791f053f660fd8fd8a37b542429649698d320fdc4b4501788e617ea48bc917217d3daeaa794d29e7f115c80b4ef19ed6058c0b08ef09b0746f49e88f3e9b0336041518d829c7313342638b7e9c4f4d6c5b9445b9c4e116c22e8e38aabb32942658cc89c63109c51a8a6514e238c45344db1ad0236c2aa7ce6f054a27da53cc4cd098e29e2aa5d12d27b617da9adc54916f116be9ad8dea8b5b16b42d785b1216d16b682985ad20b955262d28eab0bf5550e8968856a177119c85d553f940e53962638a08a6b7115c82950d1a25a170c2fb504b81ee595a818c3210591389e86884611c4d409681294e51bca0aa48185025a0964d6c812553780aa26c2820cde508ae4102032d53705520192a9bcf2102be3dcaa94c457206d54968108e9d05a241126f9cdf308ae419a840d0832102114c701551fa5b25382a8cc5c70e154f7e06280d504a54afe79e8b90a4df49bc1294e59a7be396495f8ccaaa2b00f401d80029c4b039c116458f9c4a163a831d0630a655386afd951490af215ca7055159c36115c85a550fa5f24f6c973550daa1a429aa7cc5f128a9215ea7c8856aa1b385c22990b0aa1758841c45063a5f210726eacdd920c637529a6d34d0cd9541e61685451861541696f918aa9ef199c43f4fa3ac7e3e8c8a054f58112021417d54f1898e30c2a6fc66b0be553765838b0d086e2bc2991d5a7264539262a28e48a9b30ce491354d7866a2f12a6ad3a929973fcc02c8d729fdb30ac2658c3a8ee73fb43b98a58a98f19245ba54c5886e42d27bdc65b1ef526d606f89b48e2b02d438a422b81de08aa3dac0e70f693a363258e8ca96f08240d15123882a448a238c53708e14dee361937a9cf701fc73d41d382ee074c09e4d6d8d2635b22d5c5ab0bf126361ac898c8da30184368400d8412003274dc1051d353e2625e8f88838f03940e3471786521c5a394c4810e511c560598714a94703b4aa540af83e202ba05dc1f7017508ae0f8822aa2631a4c8985493a2922eda934c64924d13a363268e8d110951d611a81e09dfb20b43d188290dca0cdc77e8f76a82b0cdc9135323a64631da9aac2470a7a4d540868968814f030c053434d85de0d327cecb37066e2d7273cc5df0bd62ae26cfc20f041a1aea4fbc9f71b3e39e47ce424b8496036a95cd2b905e94c5e097938c9d1b15849608b749c4b3a3422a845b1c494b8632986a68c6f18dc95bc63d09c93e0e29a8f82a5470354a7b5223a776164a900d49325f61ada8a9c42b0b3d43a61e49414a0231ad42c84fe78bf217ec30b847a9e9f09ec9be48e9a6c2466c14484e3225d006e00d88e89c83199c1c292b7283536169b1824f07460ffa5b8d2b7070926568b581e68037006c2ee899528c624ea4cacf0700365094a6a80570bba199c2ec829d051210ac9c89319006e4b8408d89950a7e028498b49958bd63d3a4bec0d5004d17662ec84112981257e29e86cb22a523b6985852a8ce300542fc41518ede45245c9401b8bd6006c48f942504f623b42ee859f083e19c441187770f9a04461ae864509c9006e00d895f0cd604441cb86cb1c8250942ee859f00ae0544a97828912fa0e8c36b4151a84a17742cf805712be39043348f0708564c644be8151262904462ee859f12be3904a128669003619ac2ee8111082a104c20891a524ae17641bd897d29b6596c29a85850a5525f62f48b6d16e248045a341518cd252da088cf0700ae4c6433485dd272204444ca8151022e25f24cac6692981257ea1286691e0e17742cf805712be26548a3842f082217641b38150932b177400d9425132a590c2cf80571e0e10ac98c803725c236147a7c5e9293126562ee94c492bf50942ee859f298a590c4af89950bfe17a45b5495f9e0e015c21593190cd200dc0a98387075609ec00d92e102fa085412690e912bd044608895dc9c8317a450f49958bd238f45bc495f8bd2532a00dc5eb0036247c2ef8bad174a2e5c347871c91db))) (q (ReplayFast.packedGroup 6 0x3c1c17e899f0bee4f3c11987f28153168433580a70be619a42d28369228e08bc78391c101520d049ae82370a82069499a84ff030a0f8211bc34126ba470433584ff2c6619ac2f9823707d644e43c9937487d709249a783e1a01654fa124d4db0e7108deb198185030208dcb4493cf08ee17da054c5a5238208bc1d1801b05fa361472a8051133e1b141fc93370bee0eac1bc860529b605f44018a7914e5029e2d291472a5e168433580a9014e58cc82583472a8a03d4a3e9631290217ea053c5a10cd61694aa2866b045e13fc05483a50b420da433585f3014e14e40d485a5228e54bc78383cd04925774aa883e1048606fc9e785f91b721dc21f0c3a50b4a079c1fc805122a25522124c79d0492454409b954881530da42d2952f045e168433591c10152353433483e12a8a0facb19834707ce58c406185f91e1a17146cd967d07090fae27f85a1079a09241f593df059217e474c85c5140258947958f191e4a03c43af43eb9e0e1fcc1fc80f922a24f3c2fc42498cd23c1c400818504924f3c2fb96172cb211dc22243e19a9a02a42d291c106d2451ca97822f003619ac34c869d0a820f84b19904b068e58c41fe80c30bf617e478683ab033e147430284ff25fa200c0c2850729b6285a1f0c5a10b4a54bc3a691510bf2171427f85da877313fc0c243698b4a451c117841f1e0e168400d866b071e1424aee8369074617cc33483b91eca0f8434f83f307ea0bf433981e1013a267c99b85f706ce4f3c81281991a890f8633483a305960e3c2d291470d3214e42d583eb07c20fc4172946b241a465477780d704165234a0d8a8f14f23b821f5c3a30b4a0bf404e84210c050ee62d0866b06d217cc33483a30b4a0e3c1178509083e006c1dc83f305fa19cc9ae805101864cdc4c68367204a35121dcc3690b4a08bc2d0866b0be619a41d19147071e5774284841f00361a642a091590ce6208c3e683b907e20d049ae82fb05760fac9d8834f06ce43448158d3f0bea146c0c3867310461f343c18e350742147e2ff8d4e8a3714cc283851b20e10fae41187cd0a82135428f84e50a0e2c2c2658afe87730e8c69e436986d20fcc6a685a5071e19ac20f801b2cc657cc1dc960c86d335342d085a5228e0e3caee822f0cd60da429c954486d319a42d085a5071e1424a9780a90a824344b2c86150b8a0b242fd85210a3a4ec41b483eb27ea176e812932c87d73bbc28394e51c61093e1278d76845f3c1c1f58d710cd635242d286cb12be36141a083a32ca616ac1178f071ae251b42d091c10be6451c3348843034a3ff41df83e5279e176c1be80d302fa54fa7fec6cb07fa093411d85890b024f3c79a94072c2a3ff45884d8587460bf472a84029ae31b2c1e08d7728864dec6c2834c9a930e3c4af83eb07461694b2985ab0576107c2d0801b0cd617cc3348d71045e0fc4a04867310461e0c3e696511a920d44a1c91d3074150262d29147034a168433585f3108658f420f801b0ce638d441187830f9a50241b393b109aa13948eac5ff23a95026334813d0cd63dac83885cb0a865a4a6b8c3a312be1b2c69ec2fd1caa0144301c3ff06ca4cda1f5c3eb078249ac6b843eb92be5a5cb4a850b0036169420f86030d3a0fac05486cb0b4219ac8e085f32a5e451c33490d12cb2181430a85c5059252b42fd8329209652ec2a18dcf0b963bdc69e965728115a661e086670e8d0fae4af85a5083e168400d866b071e5a5c1f585f32d325a3c30156998b4217ccb31c6692cc55a5e2d285a10cd6594caa256958cd616842d295458be654bcb2786130c2a5234aa2568da28e19a4af746038ce65a3441187cd0c055a4e2828592ad23210c8934d4590461f346a284cb17161dbc5ce4be38bfe2f8aa35c3a703ba0b941ff50c7825e51ac863866ca3ab334c61591d515fd5a3e3a986110cca24ec43f948ca07340e470b82af210d5a3679e8e352d171a4c5ab56878a864612b41c4c719b55a0625e85f6aa7f3bdca9f5071942e41c4588567d9bb646f269fcd3f084d4dd6b2d8738a6bf08dc12491a69a7f34fc22b8d5a849f08ec12791a6a6b711d4a8b8537123612f406b8f7c906311d4a8b814f058a00dc985935f26ea046441852c5a28e54bc217930b26b54afe34e82fc9a9f30ac8a48c2c9a9b537c2d04d49956a1dbc55846378c6e4afa301c603229227145594603966e180c5bd4d4596f61dbc5be4d3d9a9e35446a28d491a9a34f415292c4a56f4adc3fd4be397c218048a48be29ae31694a9791472c9e18646b882c92a9159e623196789087170c421567b812e0274acad3cf2b29146e2a1851b119259e630285f6acef1a7c0f382410d9959c666d84c71965598e2d0850521a240942e29658acc35014990829b0ce1210642085f8a44348845ae5657960a180c56756538d961b5ab28cb4b0ede2d3a81ac5350a59383e7079034ac9f17e42fb82c901b25232b26c6010bfe2eca0abc66702ad58ee16285aaa5c758ec97156418d263fb22a7c085204a153a996ce99167a132c59a454f9d32153a8f2c93b265a4ef27c0c089010a02fc0658f80937b26f42fd51a79e0e0d320abc3c902ae0e32184d1a723ca0c226abc71f1bde0a8c7034d539aae34fc1548d52ac770ce4b1d42d7ab3a0b5a16dc33505b557de30095f6869b186430b80da809f013c1a64be18c0217fc5f043c38d8a) (q (ReplayFast.packedGroup 6 0x3a2ca0293212bde16940a7952e84db09b49904fd98cc600c47ebd3211cbd3e163008a009f0736e4a8441858d9206141fe4f65854255043204f63885610b498c4f5985d2126279cc47919b6147a792cd0d025e2caa78cc12f171d3c0e5f8812f15993bae1de91aa9dc3150c6b64ec587465a6274cc6590cb62e5a745d24b23424fe41c380d502b138d6347968a857b198c15e8382830b061471a4e6f80620d5cad9484990924f9a45ad1fb116939560c48f429c9f2a24684821b161d3906a21856f283538d6aec95129c630e941df949490130ec44044dff8c9a3c0a491c92301324a4a6f1c65b0aa61ba2239c4731fed20264048f7692cb25946fa4d858cba181c6c24db5a5ce135cb434d858a921ba26b2c1ab2461353e33493192c460e1c14e93fe9a9302248f84b058eee1e0c5824d4581c24bfa69fc2c51ae534f6aa191c499b756242fb4cd388e600da0f1c0a1074e14fca658d731fe64ea40f182c3058a04341a5943d2902126a28fc5392bae147a5f1cf391e4d2c6e58d8fd91eb12c6e0f981f71f092c168a08d651e8529e60d5941693ef0624a0b4995aad2200a4c6cdd72cf251724b4c2bb0bf52006411882d0eee1e0c3d18fa28f631b0c3b8d37b0cce0d3435b94890aca51da3b0c21922ad18d689b83b10c691d3634788148e3f04b48f9471d8d8659a231bcf071b4d055e1ac81568c07196c6da45db8cb61c722d5c53d28e9158ea8189948a830f04720451f834a1ec228ec0d9238d146e0d491b48a130c3c72743e18c223baa125c62127dd08e631c880b0eee539a0d2c087011614ba0a8c3ab22ea4bb201ccd4d007219ac0a885a5228e5a3c49d84132cd6184433484ff205606941cb873920164cacb2d41a58cd25324a3791e482a300e43358d4d100216948a3841f0b4219a400d867310461f340d283972bba08e4421824b074e00a41f0853d068614144cf82e50bee40e42e295ff02a2488487943e18cd614248588e170e72115c9f289ca849708e40d28d4d0b4a451c33480390cd6092c34d869d2b4214141a787610a39092e00d88010472069433988230f9a1e0c412851a8473353440085a5228e0694aee952f00723e043358239074e14e401494b905861b3412580d7033251d2125c539074e59ec0f3921b05f908e601c85a5083e006c11c84d5049508e66a68801034a19ac28285a5228e577401c83971f024ec41a7851d258a3e0c02882392c660d2c06180f7033e0f8211cc1a50cd6200401c83970b4a006c33988230f9a107c843903905ee18dc2fa86232181069601c8d4d003619cc41187770b4a107c2d0815b0472158c1a7851f2c660d2c06180c701ba03dc07a95fd277252342fb85c506be047c0ee81a52c22092a28fc66b003600e46a688010ce608e42b1834f10461ddc2d2841f1f0215041d3802905fa0aec161899f012e17dc30993cf22d6147c0c3835f023e57b498884fe8a3f19cc41187cd0f0620941d0851f2ae5150600d80390ce608e441187cd0b4a107c38f854112d216ac26d85ff19a5158eb4685a4847300e46a6801b0ce6208c3bb88010b4a3e0411c96330696031c07b80f50ac60d3c2ed83a70a72265408f835e8bb7006c01c8d4d1002169411c9633069603dc2b1834f0c9a57f407a80dd018616840ad86731046451c20f90d50a3a067c7c190350a86176c17185f90c0a171446481a5160a17fc38f45db8cd21b5c17d85830bea53248154563883e19a49d8933709aa092c1d385390e99092e339898d104508e640080390cd608e4366824b069e4e0428ec039003619cc41187cd0f06169420f851d0ee2180c7f685ff0bb6444a125cd4d100200e400d86731046169420f866927624cdc26a805105fa0e9c4b487708473353440085a52a5e451c01c8f8113ee193411c8563074e59ec17e42398cd219348a392c521aa3e0c028847705ee0b0c2fa902b06ce0dec11c824b02f927de01c8d4d003619cc41188010b4a107c33493b1266e135402882fd074e263638f89698ce620b43d188230f9a1a5427285ab0c06195cb0795c70bfe0ce49138cda91db0ce4b0148019a9a16942d086690036434440088418c225962400c41f0ce6208c3e68be30e3d1fce0a280248f1f3aac47647719c6a1854b20475f81ca1e3a3a6c13728f11c7e38f8f3d29621fea38fc615104619b4319952c8c2b1f3495b45218bfe335228ec0390036169420f84e52292191428e85210bb64b2458d46038bfe31b22d5cc77105a1e8c41187830eee16ac67e45dbabc60ec415d88408b572c1c7d18c368a831dbc8a490c7162514868638ad88a3b431c573451b8b4a107c2d595730a360aec8ea451b89d61dbc09683f3a36a283a1f8c5f726521afa1f5c0d923250da638f8d571bc5092614e838c846f46742d2422fab8227920d2ce6f1d16534ca7f89f6830b08041c1418386ae37fa054d4a9248e0e0a053c2470a7a4d549da4039845e169478385a10cd654bc8a38369014e0b2c1d185f3015206a47b281a52c6608dc2d5884305ca060c1fb8233047e4cd41f281c31ec64f3c284849d1cc217dc75580391d8a42c486090a11fae42f4072809100c20c4c91a86f6830713fc8a381832bba48341244183830a060c89192fd034e25a49d542379eca0e8c29c933509fe08dcaee934328fa0664b3d4237830a060c09b81552b2906967b283a30b4a) (ReplayFast.packedGroup 6 0x458481cc2bb2c26145a7c9c27f14253e3e13f8baa9bb32cac34983511ba32bb46864d838a92597265dc0e7237526f678393ce8b6f2cdc9868a188b2716dc363858d0a7a164cb3691810cc64eec38393750d0d16de363858d0a6a14ec29e869d0b2608546e1865f24724cb488c8ed51b924f7c1d583e32cda0d9409e93bb243a193caa0841b137a0bf42ce8e4b1976109c1e992670f3617fc3978aef193e16dc8c68c1a9977317462f8cbb15c5355e655812f15e932f65c1827f17cd32ee0978d828dbb149c43144838812120c36e9599012532e67c986851f1d32de040930e996b376422a84611ba132a600e802f085d3276285856c87bf1b2c34e83df0b21318666d852a983f549c01c4bd5a7da50a25b7d385138d2bce1d286c5220529a629e95ce92f71984a7949798c02558a4bac69721ce19ba3cacfa901a11c068a291408c37198434445e5825a47e4220c7770f9a186a068cc1f088232e42f28c610e020e441c78cbb14d219540688ca88e03110465c8b6f0bc6179463087011aee18144bd8ec517aa1e06b03860120721dea10dc1270436599a380c441197a41b42f28c611972181c38087810f2a2f5430089750d920e94a5c8e590dd125d62f28c61101b0e94ae447958f021c0447885e518c21e0436487012702110465c8cbd1cb2417c4228f1b193a17fc77c8c1e8f031c0465e85e518c2110465c8cbb1eb6150c3c08bd50be6590c2cf85a12b6e015c28f8e588f03110465c85df1ac11c066548af3088232e465e8607084e04bc5b785e320162f543808cbb0bca31840978427183e0d448bf8aed196a17fc8ab8c9c8e03110465c85e32252307a30dc35f0c8a50622f2c4411972179465d86550bbe19b441187770be6168413d9203183d17969e58b6f0bca110465c84270bc6186c8058bd48c37186c65e870115e6307c22f8a692cda32dc654821f025e3faa380d0c111e232742658cb68bcb181460f85f90576186c65e844119722dbc30e83ab1b7a32ec2f985e50b42208c13d942c8c3b1e04976461b983e110483683510762186c86c86a704f6211442687830f4641acaf1922715e60aec19482cd24be2f5230dc4410c0e32e2220c66927ca18144bd91530bba17142f893df16de32ec11c8bd5088217fc64e8f870c2232f490590f310460eac3bb8c1f240609ec2d28f6308560e341c292510e9e00da220d3e522a617742f88cbb08822034412920b0c2232f2220d3e50c0a454c2ee8b6f0be232eca0493df0b8a19a42d4897912ea18c41948339065e0cec30d8cbd21e623240fe84a30e1247843ca91df076e1104901827b1aad186e9f2860522a617745b785f1197608e45ea833918c20e8c194861b0c3a506c1e086c507fe081490e8c1f0e0244c2a04c77f105a19ca11cc6012bee08e4ab15153a7ca184465e85a116de09ec8a98cbb150e31844b28c1ea2a7006c1098c1e90e719a48a9859f085a530443985a0a7cb4f945ea9351197617e415d8669003640ac5b7828b04fe0cd450996090eb21da29f2d35119762dbc2f58c1f0bf20b0c2fb92c30cd240ac14593e504f6480c109877b197a1d6c77a82b7067231829f2d351197625ec2d28039083e10b475584132a2e12340079391195232d408d93e327ca04bc5348af322d64aba9a8d351205d501e22b8dee849319343248248a0d71e8c3bf878b1f4541266688c690762309a79fc287050a00da441c0fd110537f633183969bdf545403a4dd99e7e37626e9c5491ba50ab651692bd14350aae1568dfd1c5e0aac6f74dfd856a0aa483542ada132381c15690489373039c03c4367864a26e41b3964a90bb0c0c42e4429880e10a26ddce151c32143c6dd4df5a0161edc87d4965867250c2425c84d103d211e2fd851d27a915f626b83d689ef151c0c486a5108a1e0c3f0959f0741052e26b86590a9237d44b295a5108a211c42587cd0fb61fe48c384f70afa012c0a584391bf9500687694a4a7ff0a9470953f5a25a467424953ef8d9643da9f3c27b2261443e243910f0ea9263641188210fc243b44c653df8b864f6a071c0e322dd4ed6ae09216a713132c5b553758be2187a6b4c49f08fe20f2256c70f0f5a13cc2568d6903bd4d56aa0912ea6870cd419c8a32a65b080c1029238a6570ce419a8bc2a4034ce490052ff85860bea69bc5531a6d4b969628b39066e2d7a962c33929ad4ade308902aa4ff036493f5223a5f2488c225513983ce44e40f2529390d6035490d5231a5ca11ea8f9c3191b7926f6ad589bc9fbb3f7410d821918c947c6a69845713f9431633190c486b736ec22b8fd282730d6c09c93192801479697c93db0d6d4756a618e18a3a7199c1e080a9283546f629c91bc9bff19246ff51c7a0a612b482c501da3ae181c3795003a70648b417c46898be21a22800d003203a18a480051ab94320cdc50e405985f6016417e415da2a605748d551b5ac42562c6de51abac8600dc14385a0a343574c57b5193853a49428bac2850b4938ce34795a90c4238ca8abc537248544e60ff886aa2273e1c41850c18d8244226aecd5d0cdd1d463028750a14311d4afc5071a5fa05f2825c6630d8e1a222b7c5230add27de097938913ed405609788b322ce40526dac6012ac220d430287dd1b693ff630085e30c0e3ff281cc6e52ac5402e3008ffda81a558a7fbd19d0b3d3fb67ec86632496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da482e40b780e6415405b90f501ba017482380f71fde439c78e816303624bd449a50e7894643d406e80c71bb21bd43e490e69bb343d4061911f126901ce25190f50186444c3e287c30dde1eec37c8073208e03d407b8e9d1fde37ac2408d8b1bb224d288fc15b23f62142039c305060e413c0398e9d223e4a9c828511f917e37c4285850f035252dc7d84f5d9eba358a039c32921ea03cc6f58fef223e416c7d080e900e6056c42892f71e39447e82e80ad1d2e4142889d0f501ba134c240847f1d3a414407a9047060e447a722d05900163a7407a80f31bd6411c72286290c5e017482e905b20aa02b46b490509c8b37ac02d8fef094643d406e87c10e0b000491a815b10a201de44b8fb08003016c3e287c10dde02bc000807480bb18a4317905d0e0a416a005d059094643d406e80c700fa002c7b7805d03f61ee4889400b80fa416425190f501ba031c06280bf00163fbcb448deb208e016c01d8077246a05347d8904f1c8a387c24390510c52447e317905d015a416a722c1131bd600ec82390f501ba3d748a289350dda1be47228629223d45160ad889680ef00ec87a80dd0dd61f0403b84d30c523d7488fc48720ba02b4828475f9bd600ec82384a321ea0314240875f1c3e0b2c16794ad22374f54822400b80fa4164251911b0f4a02bc005912d20aa1204233511ba1ea037406391138f82439e269848721cd444678e885920a943d62d780c7212a439e96c9050a12b11746f5506d8c52411a7f9c5f5208a16749d790209f1f16748104859835206b47d8810d10b13da62fa90449ec3056c428816324923c72792cdeb1fde397649a8e5582b621446e8c1631ba1391604981a927d137660ad88511ba347ec78e4d999b163c7269fca85043e282a69ac60526a1336e23a8cdb0a5e391434f4d33a3364d842714d2d992e1682690c79b20e5343613f944899e3199c91c838d1756491a4a5c5f112950fd61fa81e0992f11d44234c8783ca0aec8db4c598cb6194c5fc4c098d0a42525d5c663190d2caea97917490d708144354aa5a29e10ac88983a89383453c0a782c5273610b4985494b8cc641a42168f630c9e4c549ab8e5c922f19843434473a64a299c0938af084872ac40938a2282bb48dc6d59308826b0e9c09a93a927ae043455241359b96090c55295c102ba04d44e095bd129611cc29f83a70d3e167422286631bfa446c36689030cca245a552c4731f0e3c1c79f8d3f006d090e23983a70a7e02840f281ff1e0e27047c3869f02ba090c366883106864ee408d89f58cce193a4e0cf070a7e0e9c34f815d01424034014945f058608d2121c3a70a7e02840f28f070486046c08c944692970574a6544738856372a121c15d1e7e532a0aec53f01420e9c34f8f0708e616840ae95cf266a090c119945b0586517c06d44739f0e3c1c1d3894b27524f5c08684731ae61694162958488e73c1c2ce84731e7d252e29f93351fe616746e5415d847e05723b8d66f0eea45848f793652c5e4dc2353d6332571188e31e863f28410b4e1698c588b5717747bb44438d320e9c04b8f6124c50b4e16985ab08860eac34991310d2e09ec3c596270ee1187630e811f22821dd43bb91ef0f363da4976461d8a7e02841d393a903ca085492942d38b560b4c69a8443078e0eac5528c9718120aec30e8baa8b57110c1d58dd9165634344e08e551a59110e2d5862308863482311c2d31a6a16aca4486c31a662a9464b86a706a21a4c31191310d2e45a413d87a3023e4ba44a5462385a634d42d594890d861a6c34c86670d7e1a9c96189f50bfe33c47c385f708a211bca8b9319006e193c88f90f48b570b4c69a86a70c32188c69085ab0bfe302467885f52bd116ae35383a705a634d430c8617154a325c1a8869313ea44c434b937922d209ec3d18187023e4ba42d58cf1099634ca690c3510d262cac4e09371031234b46e88d0d8d4e0b4c69a89f50bfe33c4666c471222527063c291551e4a4502311c2d31a6a18645528c970d260aec31189c11656333469992ad043e17fc0bc8cf10312053c6964ccd85a634d4333926b16ea3484696854309b606246668512938330249f387718d4e0e9c5528c970d264bac17a462385760b4c69a86190d4e27d41cc8623074e302489889c104f634cc17d86c3012e1dc2604c6a7074e0b4c69a8667154a27d42ff8cf1202e35cca2d8f870a7e4c6479f864f243643d24e0c6a7226209ec6b9894b899633c2311caa5192e0b4c69a86671656188c699821f22223432311cb2b05a634d43118b751a5a34842a184db1e4a470a353cc090c023e3a311c2d31a6a0eac93542d3954a325c34982d306521a9c901894b0efe0aecae68cf10c46516c4e046a785a62a9464b86230d4e270619b8c088d4f2a9464b83b10d4e4bb416991ef04f60ca43498ff3250633c2353c27b05a60ca415d82cd1812497c31142d3954a325c1d883d10f462a9464b83b10d421a4c1e894310f361e0c97682bb0d2e0b4c60480290c472a9464b83b10d262cac835884d1e4a45043bb879b244e1a5c4e086230d4d33368b18f42954b2a9469984cd19992a968368aa5071e33346cc92f90be65382552cc5906a23434552930d1a413e3e7c79130a0db41b467885ff1bb23162836cc591a422cac836841f05223432836cb2b0b4a453c13d8d2d2406062426d87751f66) (q (ReplayFast.packedGroup 6 0x3600880b71fde4bcc829822701ea411c02d85fd1ede07b425080dd038e106c377916f208a09dc32680c30d62413c05e905d1f1204640a1800c8d6302dc7f792f320a6089c07a90470942071c02d94a30dd6106e20d859d01d117f60e3805b016e3fbc00890f501ba0de408a904f06ae17f478e803d25e601d482986eb0942089c07a8017208e415404194a28bfb004408a924702da415a0e3c0b70022192c061815b004e214205bc0b702b6515c82b40b7838e414405f80c7018a49e482380c3243a3a746f580110c96193487a89350dd647f405b847d0902415420986dd1f62170441781af1e3a043c02a80371ca609dc81093af208902de87a80b6838f02fc06380c524f2411c061921d1d3a37ac008864b0c9a43d406e84870bfa3ec40e38ddd22b606bc16a8f1d2042043c72984052a01071e2fe8fb101860314063921d1d3a37ac05f9279208e0044325815b004e3dbc82b81f30c52417438c904f060a071c357c2cb05aa0b3c810904504e20b220e3c48721ea016c314905d0022192c061815b004e3dbc01d8811038e46cc37d905320aa1bbc4d985c31eb917f606180c5018e487474e8487017e49e48238deb0b82204437b90570f4a161489f82c10b9b142c2e645c18022192c32680c505960b3c2e045cd917e41522e0c967208903a66f590f5126a26e474e80f51f4102de8ad82d52042167405b4069893e415202ec8591e3900562fe8fb0802303a474e805d20a6004406380c5017e37ac1138fef24f2411c00a80b70a9601a47f7803b21ea101c2e084cf899e1bea2e0c0bf018e031493c904710220b2c167911a8a97411c810841b246637ea00ac01101d202fc06380c500ba414c1138fef24f2411c23e80e91d3a0044240905526520314317862920b641742fa85c10c9e1abc00a42279d3a37ac01d84a121ea03746a882150d6203e407186fb0e4a1cec3de87c5065224d4375829520a2089c2698e5108fa120421dcfb112c64152113c07d0942018406e8579227e142c21d8481091241542938fb1035a07ac11381930f720eb4784443b81ba030c6c580931d9e444214ac9350dda1ea437587ad0076121c9a48d391b160a54300893e81d30174829801121ea03d40798deb208e038c15f90510876106c07484658b3a416a21dc6eb0f5a004402e80f301c60afc8288fef01ea411c6f590530942018487a862920ba0fe482792cf0b5249ec4cf905487f30eac1e794a307f2253215fc0f31fde03d48238deb20a6128403090f501ba01049a980750b521bac37787a50c524174967904f03de54d474b87eb2089038e7f78f611bd5017600880c700ba416c0718e9d01ea18bc82340e3818e004402e905b25e6414424380e3208e03dc6f5843b0c4a417415f957b0d5e443215fd051090e023400890f501ba4cf42e682bf20aa127c269857928f61ad41c2443b9fde1f143e186ef0df237646cc42bf8a464ca412d913e81c7004406380b700bb546497c4011818e4164008857b1fde03dc823805d20a602dc9ef844b24d244ca05bc62f20b5017682c84cb00ba415406180c5018e15ec7f7921d1d3a03dc82380e3059e02da071c0c3018a031c2bd8fef243a3a746f5803b00b603dc82384a321ea037440886fb23be1bbc7ae8d6308360cbc8e7854b1a7201a62ce905080bb15ec7f780f7208e030c06280c7243a3a746f584a321ea1034240805d1de61bec37b91df0f4a10ec2a2846480bb120487a84670f7a1bbc19a8d628023416402e905300223a743828fef01ee01a43af905480d337ac07b904700d2128c87a80dd01c6134c3e186f910220b3c7b440e381ee411c6f5807d00c2128c87a80dd0186121c2fa9051208a0c04071876323c61d943778703290624d40fb8f6f02b653f47d840e3859e0c0403082bf275e0974810874913ea038c0fb81fb1f62044c7b749f58dde16747ae47ed82d63dba382c07d00c2128c06e81f10e0a47843588dea8e0b1c146f547eb8bea4152382c1f100d2181425190f501ba031c6a886b10f8a1fac269847d09021224243905520a252342fa850b207a1574ad1855a8d63085487a80c30d6102beaee905080d3128c87a80dd00d24154206848109a6363c3e14069a0ba18a482380f700c202bc03446b18dde3972057c629208e03dc7f781f11bd6128c87a80dd018e1824306910f20a202bc3e287eb09a6157423e84b18a165232057d0f50186477c3778f67126a3dbc0ad8dd080d33fbc03e90f5018602bc3758f2480230174829905901ea411c0088069087b18a482e4069a0aa37ac82c843d00d2414221ecd690f861eec74b40698bf641540798fef01ea411c6f5806908360ba42ce95f8883737aca5684b1204101a6206808303e2018425190f501ba030c37586f10f5a01a4a51873d24f610f482785a909e60cc4abb8f6f045a1ac40ad8026816f18a487340738bea4172008c0f31fde07c407a904700c2128c06e80730c5e18a482d905d0bea4114180916f0022477c05b401181ea411c03080dd0022101c381905123c63fca05bd0f501ea411c314905d09460374269847d01e63fbc0f88deb018e20642d485f52aee411435089d50fda1574285841b13e901ce0798fef1bd6018425190f501ba1f0438280f52225017682c8e4500e6415405b8e9d01ea017482340b7a0b2391405b8deaa227411c183830121cf) (ReplayFast.packedGroup 6 0x3fbc02e80772626025203bc00d1fde00446f5805b090e056c98980af05964d2437f87c9107a15e494983f707de01dc8e882011ede415c0af8f1d03a61a7a03bc00d1fde0fbc1fb82cb26921bdc827801104664d8c03b831320ba1a7c9d58e89096e070c78e905920aa38a47d84077a09e039403e815b0f7207e40fa80771edd02be0068fef2626413c0088deb00b6039403e800b015e06a46f886f70f4a0d1c93882ff0f7205340fc81f520b23a5c7b78fb120aa044c3d940af82b600347f79313209e00446f5805b090e039403e800b015e1f0c3e087bb068e0bfc3dc814d03f207d482c8e971ede3ec41da9054815f20f42bc926e812b413c043808901163ec48228495073224b202ecdeb1d3a411c04a87ab1bd6411c74e805d012b121c37d87bd102218a4167905d208a17d4b42905480bb411c6f58487008e1bbc7ae842920a618a49ef905c802f07a47b740158e3605a2008c4a5094641747449058801b37ac006821520ae21440ad8011041a0e1433185048023085472a400d842a038c82c81631e3a214408580e702b6192c0088e9d00760de41ab95dd20a2005c02e9053238e25f403b803b20b207c407381ad09064154827803b20b2016c00a8095208a40f4006409580fa0b242fa82cb20ba024418986e080bb225c7d881ad090601368969054802f042caee845d20a10056057904f007601f402d800b260e1ebc8ef86f923c2024418282cb068e411a008c21502c63c74428815b071500361cc807f0aa20e6403f81930e461c9c42d400b817e004432580951fde005474e8deb002e06a4005815b02c63c7402681388017005474e8deb00b603d4823800d20b202547f781f10af6002c251801121ea037406180b7208a017417494ad13721bac378873d277208b47d88331246902de02d81f10af6128c4ea916f0e7a1bbc11683391371017600880c5016d005e00a80171d3900560069059012a3fbc2bd84a321ea037407484d30f861be400a8093007637aa00ac05d1e3a02547f7800b018606a40d6801481d3121c074905080bb003482c80951fde15ec25190f501ba010c0d8805d20a203a4acd809281d3002c063847d0902523482a40958022031c06180c5243a03dc74e90470d5e025205bc2770591025605b86fb01860314063921d1d3a37ac01d800b01ba4d24779809520a2415423e948c816f02dc78e80c3018a031c90e8e9d1bd6004487a86ef126a057c7b780bd20ad02de06180c5018e487474e8deb007603dc005800d20b20044325864d21ea02fc08785d31f6207dc05b80e904e2394c20281151f420a242ce82cb20a2121c2679348822b0044074827101860314063921d1d3a01f46f5803b01ee411c0069059094643d46b1938f0dda0c1c18086f920ba411416485f505963bcc82a40e981860314063921d1d3a01f46f5803b01ee411c0069059094643d4a5690211ac64e3c16a86ed060e0c0437c905d208a3bcc3f540b781ee411c06180c5018e487474e8deb21ea014c02a94ad204241446b182d524664d22005c00d00221934285800b016e3ec4296869d0a6e03a474e81ad035e3fbc78e80f7208e04540298055295a408417e905105aa121c59a41158022142c00580b71f6203a474e81af1e3a043c96640e98022142c05b8fb1001606a40798fef03563c7408790de816f002c0d480110186376a005c00d20b2128c00890f501ba005c74e807d00163fbc07b8deb208e016c01d9057016e02f47b78115134a3ec42e080e90122413ca0986f6822b00ec02d807d0e4a1c9c37786fd2532358c195809081d303dc8238deb002243d496085c1037a20bc0af8f1c817b04540f440b7801a416400881fb03fa02f2005c0171d3a003482c84a3002243d406e82150af607c4005904f06f23dbc02e9051016e156c3cb873f10a208a205bc00d20b2031c27992d920a50176243959b1be1002e006905903e215ec10a80171d3a004406e80c3001608a40ad8851022a0562005c00d20b207c42bd807d094643d406e87370e7e1fa43e4855d09a61a8c240905d20aa17d481e800b0f7201848294017801a4164251801121ea03d40798deb208e3fbc02d801706f2413c1e7822b07f21cda00bc00d20b203cc7f7857b01ea411c6f590f501ba031c7b788510f221cec39b86ef095a3d7c07490530c52414422385c320b9003600890f501ba02dc7f78143001a41446f581c71ebe010437586ed0de21c8437c873d057e3ec400b8df123ee08a474e857901ea44fc823850b079e0644827810500b9005e00b8e9d016e3fbc15f8fb103563c74008810f044e437a15fc00d20a2071c6f58f5f0dd61e941138011018604640d08dcf0b99005e0069051016e071c6f58f5f0dd61e941138fef0022030c0d680171f62415408c81a10a1622fa113c2271f6206a40069051002202dc7f7814321ea03746f581c71ebe01046ee86eb0de247dc74e87210e7a03d411490470af20f3c89f904f0a160de40c881051edd089e0d4800d20a2004405b8fef0286192c32680dd018a37ac0e3805b1ebe37743778e9d01ea0afc04b8099208e259ca3f904520aa127c8b7400d801a37aa0a1c1ef03da02f6827805d86f23dba00bc1b100b9003605b8fef0bfa3dbc0f681c700b6004406e92f320a6128411380f5208e106c377916f208a09dc006808300fe41547d88119002d))) (q (ReplayFast.packedGroup 6 0x34071905081d3142c0748fb0822b37ac810800d208e52b4ad8410ba512593a082c0071e3a06c42bd803a81d3001c78e81af01fe1bac37687210df206440038f1d035e002c0fb81f520b2413c25a92b51bda045206fc201000e002c0ac90db04a6096400f953123a614e400840af815e1044896844501ae002c31b40bb88fa120421780511d3902de0038f1d001a083c102820b1ede3fbc7d881ab0f210136006804c815f41442bc800d1bd6013602680699ebe49b46b4402b896a218ca47847d1d3a03942694007a0ae00ac0038069015e4144208966b0a76395a057c0071bd602ec24f804c80d300ac00580690ba214ec00380af225a124a057c0b700d2001c05790d4816f00ac00580690ba214eca4f8deb001a479c17480e925ba411c82290590b1603c42518fef017602dc828846108c9001e0158deb0af2003482985af094203ac05d905101be11f426987c50dde001c4e68f8e81d315fc2c192dc81bf02ec82880eb00d200ac2bc800d00164d74b358e9d082624d482a86f50902462205dc069005615e400680bb1ebe49b441e4069805615e400681a901be3a740e781c51fde3ec40f5806920a203bc11480918e761bbc7af8dea80d3037c74e81cf1fde07147d881eb00fe06a40158579001a03bc114873b0e7e1bbc3e4809120a6018425091bb1bd616bc4dc89cd00d20cbc810804f208d02466f580df1d3a073c7f781c51f6207ac0158579001a06a407782290e7e1f2439d86ef012226e44e6902100d2013c074406988fa123403484d28123104406f8e9d039e3fbc0e28fb103d600ac2bc800d035203bc114873d03b2118482d966b0b3a4f5c04840df805614f40d48579011a04148288deb02163fbc01d85af0822395cb35403b81be003449a803b0de2416439e8c74822b41144da9046821706a40de8fb10fda041c6f580df001a1bdc37593c9126a415489685ae820f003493e410583520034071cddd1bd501e649a80df263500ee077800d007624d437686f10df21cf404993c91ca211f421d400183e203bc00687c50f8e0004377873d126a01e44e68e251d3a0cb481091e7208d001e82d84311bd600348ef86ef126a01d403c8e9d000e3e8415388190b5a0c6c90840bb801611f424385d11d3900ae82b802b24ea3fba020c8fd140d00ae82b8041027a05b47b781ed1bd600ac828800d212a3d7c375870f0176437c07d91f4817700348288f5f0dda1be437587a51aa23a7414a9053225a3a5c82a40419bd600ac828800d035201046ee8e9c808342540d481c51f6201fc0f580ef001a002c6f5805b00823d7c8fb86eb0de20f3439e822909861ee417f83310696411a015d05701c611f428081771fde05b47b78deb0056414c2d787b509e6416482984a101ce13fc00680bb0b3a40844e686eb0dda1e9437c82f120aa267c1608e9d12223ec2071cdeb0a0205dc7f780e702da3dbc27f802b20a6018402a841f023e00346a8966b080a104c82a8083094e16bc3da84f309ea13bc82c89cb09d61f2c8b080bb0b3a19e48109337007e27341a786eb0dda51043d282630da60414289846a8177416c8a5862f0c4a411c82e831b097a4e9c3308d3a805700ac86a919d2b821984952402b80aa1044217813500564d84057c4112b8216842e384488057015409f905700aa10442178135035200ac7d8800d25e605b40bb9059163637ac7b78fef01ce3a6c048859d233a13fc33085d881231bc4073805b00fe003400590210b4206ec056904720ba0d1c25282ff253100ae08689e500aa1044217853f038a395a008c00d0ada2a3c82c400d9bd602bc048800d1fde056c005801104a6162482b4011802200347f7815b040200ac7b740af82b6002c048800d1fde02ec0578250817700347f782011ede02440ad8deb02be04f478e40af815e0244008800d1fde056c11d8deb0176468c9e18f1d003e057c0ac8f6e8177002c0ad800d1fde0244057823b020d02be0068fef0016056c048825304023dbc0088deb0057057c0154091802200347f7815b0016073c0ea8f1d1bd6057c7b790570402024412c80af030a140a057c1d703aa0fa434f4091802200347f788af20ad01de25b805d8c124172015d2b31e3900460088091001a3fbc9898382802300347f7815b20ae0044282820102b219e472f4011812237ac02e85af20a600347f7816b1e3a3a740ad88971f6206bc100815900560044005905b00ee415404a862520b901de24087290bc601da02ec00d1fde05ac78e8e9d02b6225c7d881af0402056407d805d20a24bcc89690590176415204ac31b096e1e4a048d05702b601748288deb001a3fbc0578f6f012211842d7905b082202f42248dff2265024604a81a91d3a37ac01d904701224084a5692a124665112048c09503523a7402e90511bd600ec82380e500ae16747ae86ed0df226d4071809081d316747d040af812a06a474e805d20a237ac01d904701ca00347f7815f1e3a01540e880af20b63e8423094450dda1be495089b501224084071d045059648ea057c0af01bb411c056843c815f16bc8238e9d0b3a4084a5682fd268902560ad805d20a237ac8238e9d0c5218bc82e905b015a414c2d780951ede057c78e813b08fa16742a5409582b6409c2398f1c80ef00eca2286ed0df203940498e1f035215e4129405da12a3a74243841f001a) (q (ReplayFast.packedGroup 6 0x4e00584b920b23dbc0fd8deb01d6001c78e803d00b600247f7800d2c16005c8278313098e4a1400982cb11b23a7200bc0d9264d0046015800b002202b482e84111bd600247f7800120aa003422284b920b2415c00b850102e23dbc0fd93bf01ba0c4c93f83e5209d00ae057800a8023416c6f5846101a1002e82b801100123fbc026800120aa001c78e800d001607a40b8802b022e4ac47d890590a66143c1f9401180123fbc0268201000241540038f1d001a06a46f5803d20ae07a40b880170056045c7d880110b0a41642d781f70a1e03ac278401180123fbc005825923a646f4008404d9bd601342d780071e3a00f4000905520a61034253800d01d60c7403a404d9ede11f4000905500123fbc240847f1d3a414402888911f6201340758dea809b001c78e800d1bd616bc01e8075020e1baa004c00d001601340f8800901de15ec74e805d20a201a423e935d035208a439d807900ba4144034800120aa104405d406980d2016c6f54069809a15ec077800120aa12a40f88083000e3c740068069257646ec0d481ab1f6216bc0048e9d00ba414400592d5000201342a192d901ae4d1a034c05d20a201a47b7807300f251c482e830700ee411a03cc5af0dde03bc0038f1d001a582c6f5407380123a7402e905100a20214026857b01de07c42a18001000e3c74006800b0e7608a411681a903560cc405192d51f62411c17282ef0226433c3c7949b0a5501a617f804d0af603bc0f8800d001601a4823807720ba01cc389873b237101ce0038f1d01fa0174828804d001a01ca03bc2ff00123a7402e905100a2002c189830d209e41149f582e509220f9c1a440698c5201a482e407383be51c48294069800e3c7407e805d20a201342bd80ef03e20034317833120b608b4056873b20a61c4c0ef405d809a15ec0009055001a01a46f5404da0ae416402685af001a001c78e8deb007a039c03a86eb0e1e01747b780fd03da47d202ed05900e6002474e8051010a0344026905300024154253840d001a001c78e8deb007a039c03a86eb0f5a10fc32e80610106002c6a8820f00ba07ac0a181ef1f62413c08991250702417492b85b3006e0974367810102064a0426e405d810a000482a84a7081a1eb421f80610106002c3dc82ff01b612f402e4073800241540269053094e414423f80071e3a012c0008da320a9013605792f925e641a427f40438d82186a01dd4670ad900060008e9d00ee3fbc004c0071e3a06c400440018086001c78e80771fde01e47d881eb00fe0004046804d08fa00ec828808b0016024417f80db0422413c18980732079024622784a1080e0184077804b1acd01e6000804d091e415c03c81cb0d3e160c16040798002149c9154001809a00ec828844f094201dc7f780ef08fa003482c807903e215ec11484d3035200046f5408d809a00ec828844f094201dc7f780ef08fa001c78e800d096a11b482c807903e215ec11484d3035206ac3e08fb1095a433c7b7404d80ee3fbc01d9051000e3c74006800b01de013406b849d096612d425b905320b201e482e81f10af608a40d481ab014a3ec46f5801f1ebe4d4c0d086eb0a161fa4303855c809b010c6f584a1007641442038061009a150c03b8fef01de001c78e804b08c600346a88f5f26a61bac3d687211a721974046857905823ec403f80ff03d606ac0c8929b0d9e521c26d83510b324572046c00d007641447af86f10e7a1284030804d00ee3fbc07790570116001c78e800b016e036c17f808d1f620b0429386dd0b0615dc019834d2b4d023603f81eb035632ea026c0771fde03bc01d9051000e3c74006905903e215ec03c8229035206ac7d88deb08ba3d7c375804d20a612b49a78f6e809b00ec026905080f3003401d809120a101de021800d007641446f58f5f0dd61eb437780eb00b6415c005875500f23dbc01582011f6201fc03b81f703ea416482784b5062a0f1c95540778942022c00591e105fe01dc06d40798942415c00b800d007641446f58f5f0dd61c3c37780eb00b6002c0ef90590b0a0b0418a8fb105fe01fc0f991e0802f001c78e80fb01fa005a021d12d20a500ee82b80071e3a00344cf8e9d225a414c00480e5036206bc7f78fb11bd616bc6f786eb00563dbc256817b20b100ae08981e880130034071803b00ae37ac004904700563e8443282cb01bd00ae071859d00750026071808d059600242d78411250a1112004c08d059637ac071803b00ae001c78e802b01fe3ec404380fd1ede002407d80e5008600340058079126a11f424086ef20aa104c75586dd04de416482284a3020a3fbc04a933120ba413c0fe8cb68077045401d808d9bd6001c78e802b01fa3dbc07f8fb101f6038c046800d105e16bc2089057088a07a4942934f01d30e9c906402b8056415a06fc2cf2476411201dc2cb011a002c08a93d92a4900ae07180071e3a010c0068deb0056415424080790b5e1184208905b015e11242f884fe805737ac07180e5000e3c74021808d001a44b482985af280e01e441786eb0dda11f4165870f0e421c34099803b1fde132c015905903be3dbc0b881e9112e00c408b80df206a042a015c007001a0394046912d20a6501c37a87c90942104c045858500560b04074403b801a001c78e804300f21224071841f020a00ec82c857905824fcc2078fb081c7) (ReplayFast.packedGroup 6 0x4fcc54d41818ca2480a0bdc33504fe1944a734177a61a18fc98e416384f600e200bc00b184606b400b8c550bd2431c56e937d0bfe180461881351775005e0d6800b1846071c5a8801717760cd40b18a4d00e20ae43ab87772a8d058e00b8bbb0c022d4419a81c7035a05dc1a283931aaa37d200bcb51038e002c61181630cc217c4466817b149a01c4096801682f7058c83485f10cc22d440e38c23030230541c98339211649fca8f4163835a002c0bd8c15030a058c622811f0363135c846418582f630545a88391001629340968c2300e2361c0d8813c82f72d440e381ad18460ce40bd8a4d00e20ae43ad879f23ba06c456e417b835a002c611839302f6131c618813515ba04bc0e28f1482f72d4419c839302f6167461184ed05c20cfc42b417b838e308c0bd8393030a107c7fb885682f72d440e381ad184629340388de702f653c20e3cc230bda2d420d6c1ad16a2308c13f8bbb036304d4a7841ad95ba09ec0d68c550362308c4668c530bce2d420d8c00b15ba04bc13d81ad18aa308c0e388cd03a206c45268b5103a701c46ca41d184f62b740d68c55001604bc0e388cd03a21a146298c23188a10dc11b8f4683a3314c6118f35188a140421b81631e664f7c225927f17c5073e0388d86838f2b740d681c518a905de0bb9180838b279433195c0836306c40dec41f0b4d06c61c98184835b4b2400541939c061a147064191825e002a0c2cc53184642ac622919d298906060bb89e282f72d44526807118a6179c526800b025a365409e8053242e04d49634177a8a6308c33c81632b82279478d94f082c731146118395001653e462984370cba058c2a192f913e2107c42b416382c60f0462b83bf0cc61b246228c23072a002ca7c8c53086e05dc11f817b2166154c0c78c4a82f7112420c907082ef31146118c53086e2b740978f331e6e46742e785531bb6418c6254163988a308c1ca800b29f2314c21b86c90dbe418456e812f1e66543c9ef92f91e5e315a004c6070bbe5332003c0070ac21b0c31d4007acbe4deca15866702f60024746926b000e48746f6817702c61de40c2934f0c8e00c40c041858d864dec746926b0cce1de444284e1004e0e5c0c0924b1d1609cc17b83a90dad06061cb950a82f7185ca7b4177a4d653dc2b0937b285614d41209597023905ae77684e882c7199c00388ab24d653dc2b0937b0ef250ac29a84fd0c2e0d3449180091bda48747468f7d0c9e17d4270919f28c61a1492593f905ee0ea20a6c127164d050e342885682834d5c8da413b8672407a09cccdb26b504ce2f88916822b1a5c3d183d9042a233a089d18f0f61042e1c88d771dea1b041e08107a3a639bcac541058b4203944744103a0d61a5a080cbf11e06419207fc12f20c903f623986f3086e2a5207dc0e5233103ae49988a681cb58b42d040e38b3a107479f40df85da1a7a06ec65929d102f6b1c903a817706243b840b7977e302c1d88bcc815f05b481340ad8cb6152426b868f250e24fc41a86e921e207bc07787dd094a0c4c8bd84f8814b09ec9f840a38fc61e14b1a408d8d8a18441e1863b0cca023204ac4d9131902462a984db299e59e4288408d9e1a39846dc926912cd01e6025840b0da61b6c3d3859b0e2210dc44184fa80ef006c33940758a7e0e9c0508c871ae501a632a934d0b7900ae00d802a80234fdc70e400b80162fb40088b8b00ba31ec0348393150a30ec349807506723ffc8858b0b0bfe187466a407580ee01d468340778022198c61d805d18f60ec468586c107564cca03ac0110cc630ec02e8c7b0762342c36083ab0d7218140348393150a002c5f68b8b0672178c22f8b0b221233542ff8073901e3682034cc3b00d2342c008805d18f62e2c4b283b104f622544668d0680d3002c5f6806919aa04d45858b8b00ba31ec00883390cc626ac36086891a0e32b461d8cf72a1e10dc8418827243e401c26080730c4242dc30c8fd91f0e4a740cf814113d6234a039c21d042e0d443499173226245a41d6827d0356239c9bc4069898e32b202eccad00ba131c66a405d935e002c5f6801107223b146858a871a0e181c61d9157026a33fc5858189241233da01ed0610a01005e9da8d948023342400d801118f630ec01e860500b6342c308801680b70ec4877403d9a12004463d8c3b007a342c333805b007214849f3405b8bee118c2fc82bb00162fb44d781352a2e11447c38b0b19fe4c640c4864f26e213547f8403d803630ec1d88f3d005743bc905882d0f46357a008cc3b1a12006c00880179a0e195433688230eee004e946923e8023002c5f683a31a12006c4d780110bfe335477a81351f0e342c585920b042644a4410827b023e049c87685a5183e2a144e0963b006e0e3c0a984ff03010046349801b0cde195c67b400d8c0209fc6fa400b98761804898827f1715002611a80078ac221fc1938b748003000482a800720a210246f5800d01d6117423f9500800f415c00584110022111425c9059297e46746f580091fde000482a800d000e02f40b888971bfe3ec489985330a1e416c2308a6a800f002c25c905920ba12742d48f6f000e004c836400783f637ac075905d00b6000482a8083000e3c740069045196e0c3437794830e06582c40287bb0c1e154c26384688027002c25c90591ede41740038f1d001a004c375870f1105)))) (q (q (ReplayFast.packedGroup 6 0xbc419783b1065a06a42a4865b0d4215e41a488452aae1a94302834d04024d44633434d8c0a545c2fc82bb069a062471f87e70f164dc21a6ccc3150e33021a4c2f1065e0ec419687770fc238fc77c966f0c02317c6558cb122ae2f4a197c5490cb61aa442287770f060cbc9bf433f8a6e455c09c432f9e8606ac8a042f19f560cbc0d4945105e219842f885790d92556ca2a432f865a15e4870432d8d1e176c71942f185e213346519557108a1ddcb378c9a85e3133457742b38bf219c4abb86a6851b0104084825d899a005a09ccd2d0be204e2084c07914a61a3c084841f148e097451881d10fa64524524425d8212291c20f8091008201e4529825d11e2280c524907709ae45240b587d1271a09ec3f88643119a529c5274109821214ec04886c70d3e010403c8a530d1e0974834859f0b4a293c4fc8607017226cc8058a3128da037c5208a49067210dc17841098082131c52240798592005c00380910d82197c02080790bfe18045228a310a76364c478946d1d42552c5248a032b06290405c8a4f20ee0ce4175813d086e27f4794932d0db101e602082c9002e001caf88a47102a1f3c3ed87ff00f22914a9e8a4880f30b2400b800714961364af880910d82197c12e887510e211f45249149127e107c8348a4f086e461432e84fb0a86042435b860501720acc2dd828d00f10cae6b2957c85931334020425d817217b4020409194a20cb402080910656291452488230f9a54f452340918082133400b8a5114920cac41087d721da20a4372822b14a621dc43a847d0a7602445259517132a11d40a7939b0c0a147426f88c9148e1414a5f85430aae15642978897065e11a43de89c114620b246dc833f0c0225e412e89e11ee618c421b84d129390cfe52484f3065620a43728a311b7225e42849066865f434c2798f9481232944524832b104243b441187e104560244529432d8bd602e2195c22b14a6482c528431d94f222ca115ca511492195c11580070d86292c00d86670cda20947748a450a760c74501910715e628c477e8a40863b29445248657003619b441187cd1f52291a115ca51002e292432b8a470a064b24501822b063a04d45188601072e500a18eca45060f00e413d899084574b245018af309962912020c04114e208ac2ff860114ca28d409a8f8b140d08ae020822b14e108a68aa882506ba18e4a13404180821b245218229060e44ec51a80b9061b09fc898430780820e44440869d2d3229cc52182292262514c2ee85f1017229bcb30860700020a8c03942298bfe18045328a35026a455c1868a06808301041838a43045229ca183ca55008228d419b84271d4202e453783018bc60032020c42706021b045218351060e010453285ff099645a453688f108e5010634f8d93026a14dc0208a0714d647245334307948622041d38a07060e17fc5328aa5061b299c05d8a6a860f0e9c5038a4306a2109c5768a6686030c0405c4305a21644c434b832904f61e2cb1382f486032954539830104f625945214301919a29bc88b8a4285e3381c849868521010bbe096824285270a4c16ad4ad01710ab61949226835b14f488340b985de0c041cb81ad145a289411982d5104a0bc40038a271dd228842f4865714360ab4a19827b0a0a047c6bc94d501710bc61788301835a0bbc51682330bd2257c4ff90c714450bc65178a1d05de28b411985e9144a195c50d82ad286620e489b805b144604c4b0e42ef860228840d682f1145e001c513869105dd0c061788a2f06023a845154301835a0bc45178007144e08cc29d85a927ea288c51285e1086e364c348865f0d8e0c0450e8db5143223c46bc917f14350c0651383a5209a27fc6bc8a1b2b06062477d42f185e228840d6853b0466289432d868f0d8e288c26b83010bba17c451593f5086e181c1838a190c0245e46f189ff144e063c1824307835a23c409e8d791e8e1a147994305943a202450d4301835a1b1c2d0827b060241a420f81ad10e63c7c47889fe8603289411981ad0a761a8451584370c0e04e469b8a2685e31a3c177ca25144615f411941ad8466133451440b9868a06b4843403b897a00ea02cc05901710b562f48d7a859f0e9ca7a42bf84124ee2153c613001d0a5632483f084e302242a741a5834a1e3a135d6911c59098e3008914825704bc26c8189238604ac93b42538be2168a128c6012abd08ce0688b470466094c50f423384a22dcc5b680d1168e08cc11a826316f2389c32d826b16b20ec46e9862d21e109ae36483a5072a08fc1fe83ab0c05098e1288b730466098c5ac8af32711098e1288b730466098c29f938884c708d43608233084e441c5998f9b0c020eac3fd8dbd1016418430285aa84a3094450f8b4701a2094ea5a8b6c846708cc5574251acda08d61168b7702c62ddc1168b6b084e08d411dc5ff12e908b65bb822d026a526211ac01b16ed08ce5a380d121362db2116cb7716661804115c4272b2508a651a8a551a1a287a113c6012261083e30085ff17ba04d46524201999233446138afb1f5631a20fdcd4104fe408a0fcc14b01a107de1c88ec483eb54a46f041f1a1c61edc7bb41df8d26005a0ebc4711061075634886970f164534b1b93a10aaa09ac47341d18c0220d2087c10f026a27920e3c14f2142167491e8df8838b0cd419b8b68835b4d0c8d541859512) (q (ReplayFast.packedGroup 6 0xe9c97380ab245e0be2055c07d012e020475781d525ce3ab4050820b1d49014e33181d5014217d497380532706018c9dc87410c9d018e0ea92e70142025c03f807d1cfe3a041058e7680a707542fa92e7012e0e9c03f807d00c614fcb2280531cfe3a040f28e770d46047c0554053874e1144961809700f607fc0cb84bf006e014c0f1406383aa4b9c050809700fa15c4a46847b246200cc1f281a72c52110c12c844f1cd63b5c76884ef00c602cc4b04063810602c44d189df090a018a227c25900fa082c76d84f31cd9110e03e8ecd1d92399427989c3139e151c4df43e583aa4b9c050809700fe01f473f8e81041639dc1b28e7484171a8c12c89ed0a8a277a0eac0a1012e01fc03e808103aa082c1088e7b1ce617d46de856c83ab028404b957f225639ec076d3b911c2193a055c4831291028609a83a701421b04a5c40a18a72025c1d3807f00fa020405a80ab014239ccb2281d51ced02ae03f8081133a27b400b85ff0d1e02aa059c9ed0762005a050c0b328f6031c06285390336025c03d83e51f1a11e405080ed058a00dc221805300aa1692221c47900f614e48838f3f088503b61d382fb05f2485c89c40a19f1a11e429c83a70ac604dc28f80ed058a4b0c88680a105f50f961d380970332400c29c807b010601f404086490c9a14a47548ecb1dba0b14985825907ca22d409b856287cb020c03e8e6909e61c2c769425992b6273c1d8893681670e9c04b8199200601ec041807d07ca0084059864d0a4a14a476e8da70bee3b4c4de844f112e09647348e8f09e64952227d321175502ce03d80970a720f940cc83a7016604dc22785f90bee0b0c23b8562889f26f463084770bea443417c43e5833606641d383e5006e03b416292c32c6626f433843e58336066401a95951e7102ce0cd81990a72025c1d3825903ce485c17e92ff069502863308e52812f0e9c05986c1297202cc04b80a1059601fc0418b2b1d4252cc22782e90b4a267c8ce8dc107ca3ed42e48fac889f01fc04085fb1fce15c47df8fc1089e260c265896c887f36cc49040b180fe020c04084cb01622542059c0b3014202d403f80810996268c49593a10f16213440f899683ab132c4d183b1125502d603f808112a2579449040b3814226742ff89ed0d1e258403f8081002e02ae96d93a0812f126c0558199012e02742fb85fb058a36ac28f40ab887e1b0405082cb00fe020c04080ab099625444d180b19256266490293a0815702ac05880b3016a01fc4b0899d13da274c00b85ff03a9126e21f86c109360ba4014449b813a028446285a4887f0734883413991e206e4b36853d087e1b1c24d812d2716120c49c8937124a001c26b89490d1e0f5c09c892a893701f4040887b10de21d424acdb309271e1c3b58262887f01fc040890512623ecc13f88da867f098cace8eb2837306e421f833e890f14ec921443fa30213f421f8887101a22c40938483126110fe8c084fd087e121c4068866890f10fc0968483101a229221fc3950e6245543e7812f1d210e5603f807d138d0cfe19f843f11950cfe4af81b983720cfc1ca8943010601fc0dc833f072a27644db93650fce1e2c6d9447f825a4e2a1cac39508fe121c23587e70f16123e6d98930891314048c04487810601fc9b287e70f161f8c3e7953b1b6621d223fc47f137d120e9cb8db288ff0e5444689a9296a24e21cac07f00fa0e544df897f135211fc49c8db30f0a1e243e787332a7a271c4cc8af3117511fe4d4897f137e277c484878908e336cc49c4395872a1b2423587e70f1636cc23587e30fb624c449b89250a8a53ec30d885e88d701fc041936521ca269a19fc1b913a6270c26d807f0106145c3f3878b1b66005a0dcc1b908da1b2419f89490d1e11ac498807f00fa399c0c788a488d718042ff88f722ae24aa19fc6c9067e063c03f807d010236cc3c48733138e230426593790c0211aa19fc00b09961b2419f899288db10fc465845b80fe020422d8135134257944a1445b923223bc03f808104fe3ecc4a1443f936e01fc03e89c70e5a47bc6d98942837301fc03e843f0372250c6d987890e66116c46589c7136d11a62e2958a837306e422d846d00fe01f42348db306a21e143c491550e66271ca7388da88d301fc03e8931025e271c8b3846888db22946d983510f0a4554a73889c88d722b48ab889e83731b1403d818f037207dc44f41b980fe01f423681b908d61cc2236c12f099a25c2235c7cf22aa01ec1af864509ce07dc4824469926211968c38936887f01ec4f3843f03ee244a21fc45b118210fc03f807d001604bc4e3931f0e61116e362818e887f09fc471409f8a7e471424d809f0115057e7938f7902be380a21ec3bd27f910ee29b913c81db491417e40e781ce03b4706408b8116334a218d56d1de110a634b91690efe0d441b18b5504fe2efa20ec0711b21106e32f9200883304f490b910926c1103e380828c881b240c8ce845a88171a3c7fe4407a6c2485a1fcd52312f10fde34791970ff621821f9c19116490fc630384cd0297132c0a543ef8c0205da1f4cded25290f9e3338b7487cb370422b8fde876b450400b43998d86159cad6871c8717409405c406580ca382a033c0671b020abc1548f108703170c97892e6869b0c6c8f9434984660cd4ab5432f9a7e2962196d203002d0bc62658201899a) (ReplayFast.packedGroup 6 0x1cb48f78db2812f00140dc807f00fa02844544063800a06e404b806311522484178895a80f72dbc6d9406380fe020404b806326da1cb48f793a10d4211b4002807b099624ac4a5935a80c7001404b88a500c622dc3c5884a812f00140dc807f00fa025c4548921014336cc3c48733013f271c4aa409788da001403f807d012e229400b966d0212086409381b30e661e84a7588d0812f001403f807d01024e843c48733012e23044e3800a812f01fc04093a10f162134aea885f08da001404b88b70cb634d474f409780fe02049d087890e660ec4236807d1ffe271cb36888680c700140dc807f010222949d088a8800b116c0dc81390009014e096800a800b0284002806300a601fc0408097013e0e4c05593a107621e0c3cd83d12c3602c41998913044621ba058c8e322ee21b2055c07f010202d448e409f80fe020c0408fd520f60c7c84f83b1013d025e331800500c6014c041807d0102005c47b8097075602ac0588ec320f606fc6dc9009070a0f3c13b9631210902c603e808107260a344688223066609fc16b9228815701fc04180811cf63f0c91e88d104fe3eb204bc07f010602040558fc31fb63f549c182030726025c7d340ab81060204055922f063e41d419988d08157020c03e8ecb213e06fc1c9900f012f088c146400580c600142a180530142025c0d340a180a623e4490807f010202c204bc0a100fe020404b801727421e0c69088e2812f028402980971b72018c00284b5021a1e6c42280ab20e6207c46f40ab91a20ccca8e9533075602ac43a410d80fa02ce040876704c5028602980971b72018c00284b512d624744a480a10f361e0c6d940a181420eac4f688f3066654cc44c80ab906e410a050c07f01020e7c3c1879b2a3a23ca04bc06300a6065c029807f010202cc03180050992014c086809711ee01fc0408fbb07260a34468822306663e7c4358fb8812f150c03f8081244a0ec432c865b1f7a08441e583231f763ebc1b687151ead00160318053012e020400280ab014201f475681bf1ff60754490822310ea0e4c83f41d580a6018c0558081034e01fc05841a780fe020447c88f7123a489432d890a8157018c02981a7015607544898549121507560298063034e02ac0ea80170a9224da0eac06300a6025c0298063034e02ac2a381d512ba11d4265895083ab01fc040839f0f0e1dac03e8262815701fc03e808112d624740558948834f018c0298259032e152404b4197923a252403f8081016b577c47940ab89260e7a04fc07d010225ac48e84951291001603180a100a617d46dc80ab032e00142eb885f136641ba002c1cb039a1a7c4ac81bf063e19fc33a86812c3e069c06280d5058e00143a0864f0232027c86480b4834f36e49ea8967052614a40d3419780a617d4055807d1dca18a41a28eb88157065c055805301420d140298063012e01f40ea857b0c5218947438ebb0386070441d41d580fa18a475b41978156014c2fa80a100c6072c0e6869f012e25642bd81bf032e19fc80041978c5258aa055c0a100a6018c04b80ab0bea01f42bd8ee31d26070c0e081ff0d3e1d0433f867727f658c475e40ab80a6018c04b85f5039607340df869f12b215ec800867f2035028605085f500a601fc03e80ab1cfe3fa44ac86291f9904360318053012d02ae0298063012e15ec265810d015625ac4a885472a2e2572086c901123a545c2a3890c815701f4040833e814301fc0408fc7015602847e240ab80c6014c04b820700fe02042bd84211f3d028603f80810d063eea04bc07f00fa02044b089ed002e244c24993a080c7018ca888097014248e49738ed50bea0f2403d80db00fe02041038fbb243a03d41b6836b1039028604b806300a601fc04080a1040e02ac7dd8393021a3e7c0798fc906290436040807f1f7a01fc04083451f720f3c47c833511a902ce47c8921016318049bc40ab80c6014c05086b50bf10286a88865f0bea36f4108856f1279025e031865f00a6025c2fa92e71b7a238449e409780c60284160865f00fa020491c82090e823a8c1b2864e80c71b040298063012e17dc041807f01023f0c02980ab22a209dc6dc8fb50c223f547f1885f0d82197c03f808324021a147ef85b11fc902ae02980630d8201fc04180811b7a02ac7e18fdb1b7240c47da826f084225647d68fa71f960a8c1e788d48157014c03180a18d82025e0e581cd0d3d018e32f8e7b00c648e4470899a80c71b0432f807d010602047548e7b22a224f413b88e11dba39c4761920106da3b4c1a28e6909e63ad496288de80a7025c05081d500a639ec031923925ce58a415f811b2321018e031809700a639ec03e808301023aa40558ecb2bfa3932055c08300a601f404b80ab1dbe02840ea820b1db902ae04b807d0106014c73d91e91d96018c05081a71cd2075476e825909e63b4c96c906900fa020c04088eb1d51018e050809700a607544b7807d0106036473d81a71cd23b748df8ecb00c612ec0868ed280c7020c03e8edd04163b7a029c0a100a6036406b9511096e0f2c03193b90e82511a029c1d50142025c0298207015602c432f90c124720afc91840b1874e081c058807d010247a4752819728b6487c0594197810201f410381a71cc63ab42b88ea7021b13cc12c40b3a32a00cc086921b275211ea058c31b05f102ae04b820703aa))) (q (ReplayFast.packedGroup 6 0x7fe00d8239045218143b481fe86df180433582cb099a3d3c6a6808d084e0d2400d86011e9e00e4006822c867f25d4319863f23d90c7e1b5950c800b00148bd431b800a1e9a056c00501590c4e00291ba861f00147214019800a006217cc0050d9d0b76002929885b7001438442d7800a1b52168d28f002d07160e28bcf06722d0a0ffc1ff0bf10b2657e8127228230a2160c25520310afe7d282a0853315940ae4293a3de45840c4903926e109de5fc80050c020cdc88586970f463acc0f7881b0ed607443f289c901a209dcab084c701de1304302831319c21c0c2fc85f72a2e1be415d84631a2e438c16e891126ca33ea13bc0d10bda2e62137c68f0af908ae2129316815359b40d98ea1021606cc360865f00ea543c054822b14b6223c5468a27153210dc2f6826f068a49fc1f481ad141e560c13b8685027a146c7a54277941e404c7f081ab027a3d1a137c075144e17b419c826e8457042c0d980750456322c5cf83390bda01c413b86c1035a2c7c22f8c4c845702a403a81b32a1e042c2f0822b16c22e4c21b8293068a06e413742938d8206b455a8b4f024e3ffc8a083ab0eea48e46de85430ea109be6049098845701d42f080a90366543c08580710456320c19c826f04ef0d140c9426f8d8206b4589845f1885098e10c8b12845701d403885e1086e043e71586851c5d02a60d9810b01520eac08780750366543c13382631a02322c1158c4c84cf2e245c994b5169d098e0388e13086e33d46418c43045704b48e69206821f06cc32f810b01520f1c7b283ab00ea543c3608a8314b62a345138a99021257c426b8339086e58641eb9083147229dc90d929d035a14ec06f8e131fda043c50795832a9d042e0d9865f13ae042c0d9420987220f0405441d5acda07dc7898e4080eb06cc0ea820900ea04d4115407580ea56fc65f4075820e0dcc03a42118cda208c3bb9203042101d6610823506a217aca13956f1046047c3bb878306ba09ec01c80751aad096606280c71c1108ee2ff936e845732ac6ab90ca84232b6c105d2c9187108260d98207820e330a101c07522fa4ba20ffc2bb1f2507560ea81b283cb1b0c6ba41d597ae041c6618601084e08d413f8bd4820f041c65584270d8208cc19c81d520c259b42ee80d1197e132c64f800d17ae43046ab8175184107566558a6b01a252d461040a98d82197c35d8e6f236a02a2083c6c10cbe318c0ea89d7150e0f046bb8391020d075663180d1230232ac2808c2102ea0f6c6ab41b9aaca554c5e341b3998a2e8c0d98d310bde19cc411877703aa00e468290c7164604d40dc8c0083c70adc9018267061e0eec200829883ab09ec5d181b31a6217bc33988230eee480c62841b78bda05ea0d9c1b703662a74682812d1a32135c466827b20d2107c0b541bf8d8e04ca0dcd60718a106de0d981b9036e46043428ba3153a01c46979661037e4f6c70984371a3106fe00889b30bed06e66478ba3067206cc54e80711a5e179c2668d2b0d8e131c674853b0d3e064c1a2888b05c617e20c9c1931c1506de5d181b3153a01c45d18d2f0bce34647fb94d083671334b368d2a814b02942d241a7825a11020cbc601043e56320c2d0290e2e0b4481641398a063cd2086d367076902d613d8d4c8167198caa640b18446002a055c41f2c9101fe14680ab04f601fc7a288550efa1f4c5449187152502ae2d2841f00fe28541468351262e2a2203fc07f14c2257c1648aa08143480c146407f812201fc0508a7d15362a24055827b0b4a107c4c040ab81424d2c53e40a181562854146807f15360f34050843123922a22050c28d01422aa40558667142a01fc54d86c302562a22055c135147a1804146807f226209ec2d2841f030902861d880ab0c3a0282055c3b100fe2a6c50a81891e8a49da050ca3d2c3228b204bcaed0c8a45e203fc07f155208ac544809702ea2a4a04bc07f15523d1404b8135147a1a4c23a95172b6a027e30294252ac1025e03f8aa9000e3db2040c11f00e901fe0488a2d07620d449208a3d00fe29f430e8a15240e1e6c3bb966f151101fe2ff813a80fb1774ab0407b87c60952002c00500f6208c03b407b8f06123c04b807b0f0601f409a807e80fb36cc495407b8f06020403e80b300f5025e23e809f04f6025a04fc0390009025e002801b0eee0d7431f823a80f7001403d807680ff1e0c397807f00fa36cc4e388a4810336cc47b407b80f6208c3c18db30ece234404b88f70c0209fc04040978f0636cc397807f00fa025c45289c71261025e09a895f1256020e2658016810301f404082da80f701ec4118783087d01ee002801b0cda195c4ad4063a2fa489a002c00500f6018c0dc8083025e3b9c2418938810726a4005895508d61f7c9b6400580c6001403f8083117622c49b287e70f1636cc452407b80fe020c04b872d22c247bc03d806308e1025e031800500fe01f404f80971176271c4d4409f800a06e403f807d013e22a204bc00500fe01f404b80a1036e0e5410c8886814322c423f8866812f59b4236407ba6ca145c26d89a680c7025c03d80631291025e03d8007002e025c03d81b9124224c49b6812f0e621f3c232409780f60014452407b800a01ec4588db30f0a1f3c002807f01023ecc1b788b680f7025c03f807d0142001c03d800a8143018c03f807d00f626ea04bc09726da) (q (ReplayFast.packedGroup 6 0x6de26d829282df05bc66f84c701a105be0b78135162e33e40978c4722fe0a449d18d1482df2fdc0db8b97152209fc068816f190a0ccc03885ed039f0ae43ab875d0ece204c0f841b797ee06dcb3681cf05a506de1b98d1a82df2e5c1288249230205bc27e8a9101a201c411581b717ed08ae12480d119f209444788487162e08ac66f416f849208b469182510d1e09a45fb816f29cd09a667c83a304d2337c68d84c501a109a612486c90fee3c6c68a8b170176311a128c351188d09261698cf9039e2fdc03b92c910462c5c3bb8135007209ec9018c46845b46041b98d1b03a713f410441cf8c024df413f8b96838f0e4ca1a40b5808631fc05a804b18f9010e0e3804307262d7462f85ed045a02d463e85f103a5010e05a8c7d008608b464082490bfe31b409a81cf15ca303c00582f118ed092605a8c7d181e44c411dc27b119908b65e18b5d03c6303a05ac5a9181e08b463f807710461ddc05a9202845b08b4303821d190108b611d822d18fe092462f828b039f317c5ae966d11e2296409e8773039d09265ae85e3045a31fc11d839314b2071c47881d3027a1dcc342841d18bd074e52c8b5d11e2317c09e877303a508ee5e18c0f16ba178c3c0422d845a303c640801b042609ec2d48d4c845b255c11685ff0c0231b45e181351f0e2b940eb8c0f18f2087463f807710424c8c149422d843a31fc32a821d18fe08b4321807710461ddc2d492971a9908760e38b5d042e0872116c01b00d235ac03b88230eee2d741519203181d0876607835114b2317c038821d11e206dc5e1421d800e31e4607865f0d82296462f807115ca04f43b99583031235f210bd66d038d078e300830c838f002c2668c5e8307002c00b812d04d103ae0f18bb9176e107c724405babce00e2025c183009604d40e3869300ee208c3bb9203040209ec2d2842d083e307c439853f0cd2208487687cd0f06209440a821717d2241c7b190d11f064e4481588410c0a55d4a67805b17d603ac5e1421789ca13544879390840319ac13f82510459071e0258183026a01dc41187cd038e09ec2d2841f03c609fc5a586010c29078ea498bb4838f012c0c1813500ee208c3bb835d0c7e071c60e82511769071e03b88230eee1f340258183026a0d741a786450cd2139420f85a523364d840e3855e8307012c3348077104243b441187e10f9a1ddc00d803904f6480c1838c1b185630b48c39149024a04c420f8423007209ec9018c2d125a24a460d866b06ba0cfc1a783532c9a00642cf90d104720e9c14287bf0c9e4c2c61782a7186a09ac308900d052a13fc18f404b80ee208c3bb801b009600e413d814fa406048c1ae863f0c7208ea091cc2b218e2b52025c07710461f8441090ed0fae20b43d1804b04f616940c18777085a3c1c60f82490246080410b835122821a4c3c188251a823be410e814f16ba3e8c0f18b90843b14ec2d28f63085a168433481ab1f0a0e3c9c88f8301d6397caf741ab8a7651b20a7c35100ee208c3c181e300ee2084876814f178632049c889c109aa0a4c63c414f90461ddc8a0882d0f461e0c41094eb1f4606ac9b89391057613540a782931a09085e29d8b4b186e09fc140827d176a51b4607920729d60eac10e821707c231041d989c11872576c7bd86d1290d08060c1800b0402092e2668c1c840301dc0c18249001620b43d1882b0ff208041e6965d22e2483c2a183ab277a4882100c0771046060c77c8601001608045e18be91dea092caba4201809609ec60f8077104616940c18777085a3c1c124914100163d8c23e88212722135414e832b04020dce26680d0865719a441587f910461f8467e832b06e606ca14ec2931dea075c63c4249809609ec60f80770b4a060c2168f07105a1e8c41090ed00362b5c5838ab115e2195c13f8ac527221354b3f82490517133400542498a7651b457292070c6a0eac1f08b108307012c13d85a5085a107c60f807710461f3400d90c70305078e1cd8d92830713948a484d511724e42075c669262a138414e818305764bb49b884750756061c5b8852e809701dc4118777240619a4124823906ba0d3c1ca828506c603ac98a835306aa18e423e882121da1f8400d8211073e012c0f190c715a6228c56c8aab084600643df82a715c24adc77a828b095e2b42153c553299e182c233948683c7092403b88230eee0d741a7866924060d8c31c8239072a0a140759315054e1c2c00d82110b5220b43d1882b0ff220a43ad87e115ae078c5a5439f849201dc411877706ba0d3c334920306c618e411c8395050a03ac98a82a70e16006c10886450b5220b43d1882b0ff220a43ad87e10f9a59442728ad703c730dc195800b0a7651b46079207067245b425781ef03c60a2c2a985ca872b092411c807710461ddc9018669105a1e8c41587f90fc21f342d2841f06ba0d8c1ca8645069e18e4af7965109ca193c56b8c371872045c195800b0a7651b46079207095e0eac1458586872b01dc4118777240619a41ae8363069e03ac1b9d1932629092603b88230eee480c3e6801b06ba0d8c1a7863906e6169420f839501d609221cac2110ede0cfc3008bb48493169421688730cd214dc98a864f053a434423a939515c2172c8798543075614bc9a7824886e721cc8cd93610b3a453c03b88230eee0d741a784e3276108e61438f870071) (ReplayFast.packedGroup 6 0x2f4c083804117a60344a5a8bb0820f058c0028bdf0c0e460427e80d102962f62012cbc1000a31ac2058232800b109c08b82330bc600140128349001a2f02012c117000a058c360865f0d4230340128c65000e23c403a8ae30256317a012c117000a058c60680250082253c36084cb18ba4304571821b04b6041a012c1632cda085c63280d102ea04bc5718135124d00160b186c10466045c32f8025028a1e6c3ec81d72182481ca7583ab03de48e42a180ef045a0104b36944b01a20eb432e8005043e002c153898504b72a943fb400595ee2bc4261817509ae001427c422d86724774569835101a24c3457841d7828a1f643cd802502c608cc19c85e3022e109c1a2920729d60eac10a81d31b7a48e447f86190a86075c02091dd2a662b045ec92130f61075e2d4816307262f4c06882bd0cba1fca0a2c02508fa058c11983390bc6045c2d484270eee1f340a2834503a623ec0eb839317a60344a879083230e197426b843909ca04c4092830f06360d4c40b41d780822f4c9b4812d083e43341b14145804a045c0b190c10f9a05145698795183905167c3816321821f843e687770cbe1a84901914104f616947c0841f1ec611cc327966d09aa03442728af10016075c116402582c608cc19c85e3084e09642ff8c1b028a08cc3cd9675004905163bb87cd240609ec2d2841f19364524068402582c648e42a184270d8208cc2f183390b52096c12c85ff0f361f645958c9b236a0a040209043028a034432e802485030ce48ee953315de06b4650425b884e058c0e98bd10bfe0966a55910a83a73e6cab89560822f058c2d4918103a6058c32f8117074a0e441e0824f0539045e0b18117049f3c1c0fb424b884e093a08bc1630466178c213811701a2092c127c3350019092e5d8909b158108d619b9654841f5754835884c817b02f481f41ff92f21edc509419784fe07fa0b1c16300ee208c3e68777009635342f9827b0b3e0d74901841f0c8a139460e41638496065c57d820f02c631a42138235074e309c1829049201a438211acbdd046a065c57d820f2262309a125c24b184d08d613f82348497065c57d813504b22f720cbcc27032e058c63490490466481c3cd8777049d065e61381971992001c12541978352058c634898f084e065c5ee825b09963334652425b984e092e66180bb1961058e0b18afb04962f74658812f0c02450c613425983c608d2125cc27049633240b18afb084e32c4b379155273a06ac652424b849609646688c270d8a058c57d843b1986199c0958cb084b3058c57d80d105e2309a127d66f1961058e613823312be058c66481350497132c652416383c62f720a7c94708aa0a02091c68527be234a08bc28b024608cc4b981168247092c005411783c607dc5e9405b80b601dc41687a310461ddc08b804b1a9a09ec901814f0246002c56b920f1695048e0258d4d04f601dc411877700b60d7431c864506c6045c9be92030fc21f3400d8f07026204bc196836f0bfe2afc27281230472075c1088ad90a8a058a0a7c04b1a9a09ec03c805b016a01dc4118777240601e47cc40eba5da005a02dc07710461f34333814f026a3c1c2a6824f01d6016c2d29319083e213c32740eb80ee208c3bb827b04b6053c03b88230036045c13d81352b6a11d419f8777065a1f843e686670c9e13549018601026a03aa127c117001601dc411824b0d261fec30084cd17a5003e30b800e829f045c333814f0072093c14a8f0700ee208c3bb827b065a0a1c142807710461f843e687772196480c1ae81310c8a0d3c2729315185e541c0b1424f80ee208c3bb8117007209ec265832c82c7093c997414f80ee208c3bb814f0c7e058c1ae414f80ee208c3bb87fb2b8a058c9014117822e053c1d382590a7a5044a1f4259a6f6001c12c87b0829f045c335829501934dec00386671e0e1ec406282450132463c8758f630a0a0324ad041178d8601e408b814f075243da0a7c295022f006c03b8823022e00e413d8777029d096e1a7835c823b3bdc75f80d31411045e361800700f219ac333853b1e0e1ec406280c70136096c8908413009643dc91f8f631eca0b9c79f864f1cbe17e408b8397071a047480843078bee2504a4685730d79093e26194c68287050c2c741859c7208ca0abd029030a3a54758408d9aee093c046935f0911023612790e100f3023403c8f071ae1032695793b92b7101e604683a31dea032401c86c50782199c03c866b276e0ffc1708fe72a550326a0d83c10cce1b1404683a300f219ac0258e41276e4a8c06483ff1eca48fc1708157202e3cfa046c66b011a35dc30c923f26c24fe42a085f3292d0a9e350807502562bda151c6bb097a1ae214ec6c507f6503c3a34079853a01e41c782951e0e3b1214ac07710461ddc00d803904f60cfc901964c80f31b140c780070cd6140c14a827b00f20a8c03b86672836208c28c87770c9e0d3c1b042a3852a09ec14e82a3054e456437986550bbe391c95e8122854f1a549be42a3811a1bcc7c286550bbe537c6ae4079a27a0a8c04686f31f0a19542ef90f90cde208c349863d0f9a01e483b941915ad0a8e00d829504f63fe214ec2950d8a57ec3fb42958b4219ac02585f2850336342308f4a84d7002c26b8f7104d342748a042518cce0f2493086ba8493480c8e5422d9c7e01d2115d20316a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c093816900d605940b3944d296a4c340a381490faa0d4c39a8989032a1c9416b8405086611147a340fb82b603ec0ad813d024e10740b1c05d02c606940e38219008652d460941c7956a01c419e815b027a361c2f686851b29069602e82631905058e0b1807104cd058e02e815b027a0cf40b1867d0d0a05a438d877706be0d3c6bf93bb02d71c2c0a741639e0a4eec6c393dd25b2234a052c10b002e2c741a88d1300160a4420f80a482c31b041c9861a829713345fe40d1899a322202ec05d01a201e40d9865300360844082c27b009648fa02ec10500ba042c58e80172136344a0a2d3672cdd042e266800480bb0014266805c820b042c002966d072203ec082828d15062a3413781e314ee06ac51c4105827a01c419e8d8681f7099c05c40d181f6313c1a893d101a22c846818aed0bfe06ac67340fb9a52313c0688b2101f606cc1788d1681f70e8c4ed8207279a2e84179807e81a32ffc06881b300ea313c1a88ef500760b4ca0d8d1725f22e842f9843702f642d4038838f00fd03465d08bff0c021d348aa9607189d01b60978d0280af1a3cae14041a862189c86c403d8ca6200c89482130dc6183402482cd0e8900ee2f085e905a500967b8800a800b009401d895f007a00940b1803b230213f402080d1000a11cc8a0877d0fa6015c657944d15f1015e01d8a8702c500f601281630076460427e803d08e601040688005184a2b4c60e944d0faa015c4d6403d804a257c01dc03d008200ec068403d82c659b4012403b807600f460e80570e3d00ee01e806d046600ec02b896480db058c01e8661004a1b1c07d84fd00da1a1a07dc03d0082015c901877d0fa60344a508c5e80db00f42f8816280af08ec0b1403d800a32bc01281632cda010461294b501a100ee0b180252cda0104002803b007a32bc667812d000e015c660403d804a058c363861a8077058c1c88233004a59b402086c7000a00ec6338c25278e2be429e910703c62f6a01dc0d102c60094b368041119a41a413d841f1d4232cc09684d702d500960128005007632bc660803d008204b402bd17f184900f6002803b0466071c0128005007633046578cc7007a015c6678c25000a27dc57c81350996328a02bc163000a331c660898b03aa319c61284cb202a45fc6518af9023e080a01ec16307260094002803b198232bc663898b007a452c0ea859d18ce309426590151946372c57c403d84f608cc0b18393007600f401d8005199e0a141438163198e0094660898b0cc60344136954b1fb250dc07184cb0116328a01ec005199e058ca298c67067250c4612403b82c600943318a8720d223342f8803b046600f40ad8393016640cc2ec8e59020a0a7c86182cb1c320ad4844929d05c23b1c8ad85fb08fa518a01ec163007a14044bd403d8082058c01d85f120d22a1c01286630a02176472c856d020a0dc47cb8e3700da0584160403b8be21b0401e8dc2804b058c01286c1007617c401e8132807700940b186c100764e041198005198e32bc1278af918ce3094097821f06723faa01dc1630466001401d8a87038d00ee0b180250d82001421380570726418430d803a80af009428081630d8200142138dc3026600ee2ee8c6703a62f6a012c057004a00ec0b185391fea41a446685f1129603ea012c03b02c6009402b83a729721a04036c16320d204d4072925d273240bc1b3964680af00ec0b18025072601041c88427027a09542398fdd119a17c413d8f0f0c564b2a01dc163004a0e4c0208233072200146638caf18ce088c0d394ec804b00140b1842700761b24543818f195e30941198af906a2078c5768bdb0bfe009201dc16300da41a446685f10c36015c34c8ff5129654bc92e91472732518c817803b034901b60028ccf198e32bc633823300da2be40a2812d029604d40e3cbdb03c630920a5c005194617fc05680d0828b001421381fb17b604d465185ff214501b60028ccf025e087c7808c24804b455c651400580da00142d4802502c6109c0a28ca70bfe132c34b8ccb0efe23c4b3682c900810516614813526b62bf403a80bb196501b6012814b0bfe08cc0368145026a317488b8c1a828b052c119806d000a17fc0a280d103ae071c44a41d782c63194606966d06a201049868042838f058c1d88339002e2b4cb368041183a47740d3879a828b071c0a28894838f30340eb8ae2828b15e42d483b12896306ca75935b0f325004610406d83f2058c0129243029617fc0e3806d028a06ac5778c9f183602ec64d4145828a005c57b80bb00b9071e0fc802502c6052c2ff81c722ae2bbc0eb8c1a838f07e40028217038e30840eb8af4838f181c32c85470b7e417c42287770f9a1f840e38c1d063a2b4a0e3cf070b52058c8a0920308e609ec3319661038e16947b195ee842f07e401283a3029617fc3038659000a16a41598aef251e327c15d84f683f3058c3648025029617fc30381ad1e3632840fc8c9a83af0bc4068414b82963614068414b8296181c01281630466178c0eb88f102c6109c3fd880b0c6259b419c8773228630320ebc2330bc6052c3038c65067201cc00b414b82c6009411985e307461b24303865907220fda0a2cca10a6e32fa012c025028a0cdc213830104650516012800504662f7c44a83b11761045ea0283250ce1041e8d882da804b009411985e30496) (q (ReplayFast.packedGroup 6 0x584342811c82c318440b0415d817e0014001816309fa03d407b80c30d8e050ca9791472bba23340d691d91b8e034e2d0804d800a1a1446981f5009a034c6bc80fd27fd02fe001816301ea03dc06380c3017e0d3487586c727c20594a8792d902b9059600288cf0d8e4f8400380430d22392c8a391c11b5e371c8f8817f1dde2824505857d1419058e001834d02c646041a541638006058c34e857f29ea4b9c0b280d7107d059634e94f5069a197c6a3921f01b5058e1a6913d0695011617191ea8007197c02282f7000605944b78d49008a4afc32f82f7000605945ba8163256a1c720b2c0070ace0a62001c1651a920314875804525a6000c2d24165800a13f4063804505ee001c021865f02ca16141228b7525ce52dc2fa816722964f7c8ea835b0a1e385422b90ae82cf04f4002865f0d0a0dac158836501720bbc0b54165808a03e2091c02701a5011609180450d3a0bd46a4937b02ca058c2b2814a82cb4dec32f81652c02371a0b2c0450d3a14f417a8123037e03cc0b2940502fe3bbc05c80672a9603f41b44165acda04f20b1c0db246e561a0aec0051b86001c4218e4a8247011429e853b0afe16249738ed502ba13f4002813d000e197c36391e51eca050c9ae91470b42030c6e386850246034ca568d7882bb01142bf8e70808b3524022809b0f61011602288f109fa197c1cc815d0b4a54bc8a388cd0b4246d46e3868501a60b520b0c6c706ed0576046918a808b1b1c0d6966d0d8e4604a828594800700140a5856525b2446400186111b7a0dac93940038cbe052c2b282f725b24104a0290250172000c21689b105de559a001c14b0aca4b64a028df3000e197c9bd815d018a197ca9b825f0172052c2b292d90596460400386c7060e1ad471088dd05de1d2c0018743008a0a0a0a5c59325cd043e0a5810f15cd052e0a58135178a058413f8b5e82c330440a58135044e2f120a5c06b18dd052632f88f1000e56ac7f3410f8292043c05a4149825e02d2040d203228209ec0404147800e010a087c005021e17fc6378c1101760a449d18042821f4194851841f084a1a446378109a29e010a068d077025a2b5a067c12d019347fc93240a7a1a2552a052c6e70edd010629b8042807700142f68005007617845b28b530bba168413d822b0efa1f4c02086c10b3e107c5c689c50ede2ae40218539220e52e485085d4808317742d0827b175a3a64020403b8076001203ac4772d0101b69cc946318c1017642b8004808701740368043074a1b2488183911c6201d4672800480eb033c14b80a711e23baa021c075000a03440a381090192029403a8c8b00da001452d804316c206cc303812d00e2179c6418437021e4f6c22491a51b2d051e03a8b61000a042452d80710192322c0368043190604b421b8d87234a1124709410980ea01b4b36810b1911032603a800500da17c45b085ed019259b40b08393016632240d9903329de430a064c06d00ea010c0028b610bda17c43318a5b00e204b46ca95c1242e577412940a98bc2001203ac3cd00da01d4064966d000a04240dc8a39068a02a459d4109819201b4478805c820b0ec418240c980ea04140648004820b052c00240c980ba04d4672407580ea032400281050bda13345ce410583661a3c6df810503660cdc16583cd068a04248474105836601b42ee85f1000a0414084c3b104b904163008337082e13343038d26819301d40d982cb079a0d14036966d019202e413f80fb92ca0a32064c06d0c020cdc0648b930fde2e22064c005015317b4038819280eb01d403686c10596198c1e68345014a2e7405480b90bca2e22054c3370d8241841c985dd01f501d603686a1066e01d416583cd0bda0d1405280a901920e4c07dcd5503a503263508075099a2a5a054c5ed04fe0cdc03881ce814b1a84054806c807b0ec401e913680db0294036807710461ddc02e8135007209ec0649203169d032602e813500da00e413d807710461ddc1ae92030c7e18e4ae18c2e814b01b403b88230eee029408292031771029603680c9014a01b40cb8b60819301dc41486e510461d9c00d810503e1029602e895f014a00140a5806d00f200140d985e91ac10296036805d026a00e413d80790366257c0528213010630ba052c05d00da04d401c827b0bd62df49a58b4e80db01b40358ce680db001402e813517fe01b462780a512be54e46468337286101b60368075014b1334694406d8366032402e406b898e001202ec0fb00ba313c07d8b2100da45043be8d170fa6461c681405d80ba59b4052405d81f601ac052805d00fe296c50780b902120ce40549431041e09ec4668a9881f705240a3807700b606cc07d83b115b505260a3807700b606cc400820a828f01dc41187cd00ba2ba405a8fa9190503ee3478823104220b43fd90ed0f46357c970406b800a051c05285790292107c035837f00b606cc9c3966510461f344e28c3880d7052420f815b028e146c09e80fb00ba32346818219271a069c14889c506aa1c6c3ea81650e6a06d40f981950e4a1c4ca4285051e164eec035414982b6051c28d80fb00ba05246468d030432069c38d91a88293056c0a3851b014a15e41bf90cd24c9051e07d8b21067a432c58440fb81f6051c58f805d02c6056c0528b13244610dc85885e1156a01c4087414782c606fc052406b834e) (ReplayFast.packedGroup 6 0x15d2004c3390011018602d805700963c1c6a69661108e0a5429f8c9708de4d8403083a5220a018c90b8343013248f421e867101aa46541fa951280c70e947898f3b01b610f4b19879c80c3012c33580610be60392030c345009635349b0805b052a325cb1e8043108e11bc231827b2cc201dc41090ed10461f843bb801b00ae004c335808b247617e43388605064e035417f91950aee57444d9935500c20cb48728dd7021e55845fd406182b606a42bc8241000a17cc7d08063055638041ba8df700c2039ca7184a3062501a60e1869e80af012c02d8069007209ec009891f00f239e4a3488230eee480c124805715a901e602d804b123e01a4009805b007209eca13822910461ddc901824906c61a3c097939d185501b6a1695c480d3012c33585f3002600142f780690096167c2d0841f04f6016c03681ab26b651a40218823105a02943bb87a3016a480caf5811d2bb63d6a036c05b0b4209ec00980050bde012ca3488230eee1334196406980b6024403c806d079a004c2f5804b28d220a437287f10eb6208c3bb87671a9a4d6c13d8043042607fc1ae83630c8628040ad8bbd0bd6435c7ad860713a207f42aa855300d2018414783b7249e0b7419d8e050571024603c86530d1e004c2f5804b28d220a437288230ece00e413d821303fe570c5d94079802617ac025946910521b9441187770ece353413d81ff00f101b600985eb009651a441486e510461ddc3b38d4d04f607fc0368079959e0d8c0978bf280db004c2f5804b28d2208c3b388290dca353413d81ff0eee38f42ff806d15860d8c0978be080db004c2f5804b28d2208c3b388290dca353413d81ff26b619ac0258043002617aca34882121da17cc2cf841f014a2fbc5e195d5176900f619a8339179500ae33592030121004e00284cd00ee208c3bb802b009619ac01e8013155500f601e807710461ddc3e68363228209ec5a590911cf900f602d8e3500ee208c3bb802b00da20946a0801b025e4e745a58b91166e2dec01e81ab016901b655b8191076900ae03c895f005604d41d380790a7a47ac03b8825003601b40218ee9170a2d6c01e8b4880db00ac03c804b026a0e9c29e91eb0cd617cc036402b80b638d403b8825102a18045988b4321fe00aa03cc01b00f22d8c00b805b007a2ea203cc07917521a3c03b88230eee005c901827b007204d41008b3c823b2e3461e94d91a1d041e0c7804281e314ac02140ed8d865222069c3af07a607ac1ce40bf86620892031cfb71f9e0aa46e2404d884a001201dd143187d00ce031963e804713f40028003004610946718a7f296a30d2011c4fd000a000c01184c714fd008e0198351004500ceabc800500065a0a011c0050006131c61a4007a15242942878fd0800702fc003803b000a000c0a192f925e200d4011828904a5001e019952f029200ec27e80bf0066451c923967325e616140018007009a031407680f12336034a078d459091503b606294592ce64c1407c834501a7197c5438f6501a501360198ca9017e15942b380db007613f4001804d07520f0c104404d807602fc2bf91ea806700cc062944f0f6100ce01d944f017e16142b2856709fa001c32f80db006602648c78de901da0772019c0f1006610b400180070cbe23a42d04033807602fc97984fd027a1614003865f0be216740198f65009903c601d80bf000a41a497c8142817f00ec32f8b7525ce04741e0937b1daa13f40018007006602fc0a0814b229600142ce83451b5247540fa816107120004a5693b901722c6c0af84a301e20c0c083885c82971a141b2864f1a6616820a0c65f00764b9c5ba811d0286001208ec65f27be52fc8a58365267102fe00291a52b8252fcaee8142807744649bd83930cbe009c001918102820d1401d937b017e053c0ae814b119e14eca2c8dc301f204720a5c15d028236f488c8dc307264604003865f0e0e052c0b0c5c51ec9052e88c81411b7a37240a5814e82bb053c0a08dbd2232370c9bd80bf0a7a233c6e48245023b40946de95810b8a04720a7c1411b7a446401d83930006001c32f80b9029e3bbc02a912306ce0e341ac83571d56266a0a7d1810006050491c8dbd26f61b1c2c0869f075209148d3414b817e40920a0c14125ce44641b583c700760e4c1b680bf2302000c32f8345204a02e413890eb0752052c2c091ea829754dc77741418d6a052a08ed1b5053651ca05fcdc30b3a00ee05f80448007000c01d80be81ef0bbc6bc40bf8d8e04cca87400380760114001803b0b3a370a022ce4b000900ee01d950f0ea64b64834403b8006001c32f800509fa1b1c02282150b12161496e8b75017e0f7c1d382ed2b0604f40a1841f0b3a3a848a5814f02820d9401d864f09aa03dc10e8243067227741558fcf035e537207bc4e50faa1e8c09680b929d61dca05fc0450d8e162434f404589fa000c36380450a7a0e9c96e95ce808b000c363804525ba0ba429d8005000e3f9c0a140459d4213f409e8003000a0b2c0a1859d229632d40a786f30bc200cc6d880fd19724d6476c403389fa197c9bd80268007001c32f86c700060d340b180c301ee03d405f84fd006614ec8848e57008a04f47868f650b42009c0264033817e13f4001816301ea03dc06380c30cbe0574a8792d9225a1c2c22293030066469408e853d24c5047627e80070342))) (q (ReplayFast.packedGroup 6 0x48e98288cc800b00141458e1a823b039c08e8123230d0b560cb812f02d10b4e085815c856b0bec24685fa81db11f430285f70bf21b0c33380ed0d6e4ca449e41e581560adc14081e50d260d4415a8aed05390796055808381060392055c1e504860adc14080ab059b024409780c881571a4440a87cf0d2e1dfc1b1827b0b4a02ac06442c9839e3b820f2c2430d220adc140869d05920254898827b0b42177416681651f360794ab042cda26209ec2d085dd060a0eac07686052b7605aa164c2430d220adc160c833039e0a4a15bc281055e0aac15b82430bfe05a415cc0bb032d0ade15a829d2cde1ddc3cd85ff02fe483c03b42b38cce0aca15ac167099605a2159d3190c9d0ac69978515031200aa157c5ff031d0aae2ff80e4853b002c2658196850314f429f820684cb01349f9421b8436043a126c24b04b6099a0d1c18f067201da054c2110be602a40d141ab9e7e48fa0d1c1ab2b6e0344365824d028e199c140829d0d761adc1e281a304ca12dc87e9376853b0934140913d01a21b2c2c085670aca0e8c14e8f0726c50a761ff86b505390a0633395b7045d09360d583a32b6e0344365913b0b3e0acc121824d11d617d406b84bd03464704132cf4d1ea6143c77f424d8356518c2fb41bb82ca033ca1d8074835f180406741818c02052a091c12f00f1034606880fd030201ac09181ab0375048e0c0895f01a203f4091820b0c020cd4097827f035e099416f41af81a203f40358181025e065c29d81b912be048c10583350c0209c412686cb035e16442a182810fc61d347c8814701cd0a0613f91550eb21f6ca7382b905165482132c76922aa581c06442178d96090c89d418181a2257c07e802b0096135c0c0814700f21a3c10b82ab02d1085e06880fd12be048c0d582168303257c06880fd005604c409281c7024609c415781690356082c300833504fe0244b0381810ef61df4037875b0ed61f4c15b82df05b21dbc132809305020be437b42af8d2200ac02584d7055717fc026940a842f02440f1820a8247085c0b540fd89fa4602068c95f01ee034407e8a0103e646042c49373266a0fb415540fd92be07cc8c08589248503464af82af03e6000c07b86cb072203441fe83a3250a186c07ad01d0896443470e90b700e203f2068c95f03e6198c1c882af0652000c1ee83bf01a206ac07a824303460ac42ff94f902460acc17289ea8247048c50442b1875607cc1c891d701ee09c4a7c86f3203a212207ac95f248607ca068c3bd077e257c15783dd03e60e4407b8f8514020d1c07a9373075607cc00191d7023e090c0d18ef70562078c06842b1a49a2832157c95f03e603dc365839112ee2804155c3351c0601c4153c1e305190a7e0af827f00710a7679686291ea90a6613080412aba099c0788031125d0a5e30b825f0bed001622a8004852b1304002428f88a60012145c45700090a2622e800480df01bc002428788c20012038c07100090a0e2f380048503108c0024277886e0012138c5ed000909be28584e28347142c0d1426d8a164652021c52d008509ae297804284cf14c402142638a66010a130c4750085097e23b804283330664021425d8a46010a12dc479008506760ce804284a715ac021424f8ad2010a125c4df008509262708042848b14e402142438a6a010a01fc2af007d0906360841a847734f400242398cca2102119c27f02c506ee0978196807f00fc0dd82cd04c21162082c105012108b6a878501008908ae8038685202508a62db8b38844f10340024225802e09ac58a421f8ad6138a10ec7830eee480c9e992ec8337066c021400980123d2201dc00900750536004814c8437002413b421780123c6203fc00900fd084e00484288203002408040b7801202da108c00905a5083e0048cbc8417002478142098012393a103c00921c1080e00495f48403002496841fd80124b8a0fcc00923b507d6004913483e700247a241eb80120f520ebc009242907560049604839f0024a0f41c78012231a0e1c00913d106fe00489fa8373002467d41b5801231220d9c0091a3906960048c16834300246494197801233620cac00917cd06460048ce0831f0024639417f801233b20b5c009157505a60048b0282cf0024593416580122b320b1c009174d05860048bae82bf00245f8415d801230120a7c0091799052e0048c0a8293002464c4143801233ca0a0c00918b504760048d2481cf002468840e5801230ca067c009177d03260048c3e814b00244a2409580122baa048c00915bd02060048b5480f30024596407780122e0a03ac00917f101860048b9880b700245a0405780122d9a025c009163100e60048b8e80570024587401b902a20cc8aa91ef0101004e09691428013016c015805700c204d401c827b0096004c00d8213187a01d400b895f2b8a002405a407580b6006c015805700c204d401c827b04264402031c1ad0015016e015806100ae04d401c827b00b6012c00985eb28d2208c3bb95ea8057015c0308135007209ec02d807710461ddc015832d2406018c2658c34805701dc411877700ae018409a803904f601d4067802a80eb01dc411877700ae018409a803904f6257c02d802905d214f41d3866b1b3a59da031c077104601843bb8057026a00e413d832d0192047c067802b050a08e41d3805b012a010c72d851f00ea) (q (ReplayFast.packedGroup 6 0x2ec34d827b0d26016c7cd83ab013e522202dc0330d261fec3cd80bb0d36006c02d81fd240e09c41d593b300e502ee01986930ff61e6c00d8281201a05cc1699143023e09ec759821503c2079c0c39379057602ec2fd41738066006c0b4c0ed029d006e349801a82a3098424b414d8d22051c0da84ff04ee356a0a2c27f02d5050e1c783b8822706c40ba80cf016f09fc04040a99f0e010413080a90bee17ec0a68037049204640ce80f10c9e36ac333947a8147480c16683628067042c30086950066028c101815d02be15344af80b7001e086c2228239130e257c05b8601019e080c78392030efa1f4c46b8112816f18040a780cf030202dc3c1879b03fa489a05bc601016e033c9768181057605cc30080b7029e07f462c94e8817712342d240a38bfe04d405182a302860aacadb818f00520ec415d92ed031e1e0c0c440339e0e00cc0a283a302a2051401985ff032e0a8c0b48217017603920a8d3ef0336002a0a2c0330c0205740688601019e057c0b2814500e900ce3008695006605940af820b0436135c27387d50efe59bc0d7408d8cba1a84303891b08c6098492c855322c900ce783808d032200cc0a8819b82ce066600b80ab815602ec02041918bfe050c0cb82ab02d2063cb37877703131e6c0d1922682a33c1c09c80330a760544048809503d601e41a88191031217dc2fd860505761aac2a9804a832309ec0fc943083130ec42d2899f043a0bf43cd82ac82ff45d414282c50569054678380ab028205fc2fd817308c604bc0c8909702a105fe78380ab025e13640bf8463032209ec2d2841f09d206243e5419186c61dd40c4d16124b206d20bfcf07015617dc3028151083e3d642d24151825e136427487cb0faa43b43bf835f036a18e4a5e414d88563d64a9341398a763e1c13085f70bf60b1405481390e56092c01b41398a7609240ce80f12242026c6d540ab9f0e59bc05d877504c247bc2fd82bb058a4dc40c380a9849a099c12480368067039c05a802b019207541a880390672481c019879b03121e0c13089692bc5023602c8667011a051c29d91eb039e07ac05580b5019200e414987750f32480c05492068157051c361812b025e069404088b30faa1e8c3bf920706c602a61d5827b07c248fa046c0591e0e002c0d9800902ce023400b84d70efa02ec3e9826109d224ec20f808f0492092c0d5408d80120ed203dc07b00fe02340548059026a03ac0558695043503ae57980588157004c0da40a980f606d403f808d025a01641a8917f22824e343be841f0fa6506426a808f808209842d2829926021262046c1b900f701fc02c808d011e002c03d813515e603240af80b50d261804111958c80f7023404780590a06199c0f9813d041204e4785825500f60fb4362941b0d3e08140918040811f023403f94b50216005a046c08d00b21b0c28293e0811b141404680590a764b5a046c08d048e1b0c02c91090a0a199c2b2944f07d2496c0fe9086811b141402c853b03e604f496b8d9105160a247a392f31e81020e01a826e80fb05940f1816a80b301642bc820680b3023c04680a30106450c08f8059038601f40f28297015206640a8807f0026002a054c08f0106028c004914280b3020c047808d02fe01f4349928300b206cc26d81e5052607ac34f405980fa023404780830d2606840bf928323de028c8a1811f226209ec02c82110d360c141d5866702c6020c34980a30bc656ec30285a50bee254c35f405981060d4405186650c2217e415d82c301d60e8474183ab030e07ac0b393bd0d720a0421a82051cc2487402c408f80fa023405581eb0106051c34980a30581023603e808d1dea02a2046c07d0d8a3c1c04683a3010606cca2183c128364f341ff854300fe4d8ca5a825300c6136c0b3814d238501f603e819b0106028c0a380d122821dec3ba877d0ed64584399895f2836150c0c881bb011e05ac025833504fe521c24082de832305a40db819080fb01f40cdc15d0466020c051913080fb020c0cd807d01db078c02b407d8146066c0418693226209ec10785a101da01f20cdc0830d26028c0a7819501da44c413d85a10bba56ec02d40ab8d8602ac34f40838192028c041826501c9020e0a3808281470aac2ff80a283330e9c0cc4151847a08c48b591a728c1028e05181470546080c783819702a20adc15781a3057201fc16c811f025e0b540f58199047a08c48d385f728c2097c8b54199886a498c0f3819b0332469c04e85f72586096c01b42d985b6065a15cc12d04463faa0a8c1970146080c89e82d9048a05a2051c5ff014605a415c82aa814717fc0cb82dd055e080c15583512846199c03f80a3042a08f411891a70bee17e4a3082bb062a054435f40a385ba0adc10182ab06a217fc17091550146061c21a811f05b50b8616e8203074e0aac1a884d9056e4504901811f04f607842d28187083e028c3e784e485bb0aac1a885ff032e508c1ed807e85b705d40c842d986a21a4c576812f02ea17fc0c842a38bfe05fa143c0412279048e99f82a31939001e00382891b7502ce6dd828b21663f4c28790ae800b0e4c1438e1b0166001485a40b3a0c21a641c980b32296514c896828921564b64208919d019a048a143d0610d320e4c059914b28a63c1c00282871c2644b49b58e1125b210448ce81238246125c02883eb1a9d) (ReplayFast.packedGroup 6 0x4884003c009072200248c08019000e034428040078032001c09e80490077361c02b8039a33a0a2479840198012006407e80390216011c086800a8073002400c80fd02162e5200cc0190216002401c80fd009200ec0058017076a45fc148877d009a1f4c27384d702de347c66e840b0082490c5fa4039801203f4003810b0016043458a4019801203f402480070032042c1f940198012017c8c0804f28a619e41d1827101fa012401d80070d92042c0058b29117a2c5400b88c3024a04c434780390c0e135c13b835107ee1ff42ff85990b2e2c0400c966102fe3e1c054808d0f7e50d40458c9d0aa6127485d405f801203f4097805a809f002407e80490076001c02f812f009e042c592840b1651017e00480fd00b7042c005404f801203f4024803b000e2b145658ac715920fc45674049a9f20022023c0d1000e3c8a01dc10b0012000c0038047162a00240038047000600eca7c8b251186552c13b8049206e09fc0fb8ac8809300240038003002e011c00594f9164a09dc32e84d706a209ec1ae87750fae50bca0d40478012000c005812f002e59bc3be87d309ce135c26a8291083e1b2432f8007025601340478cdc807700240018017000e002c55b812f2cde1df43e984e709ae2e5201cc6590cb605ba00fc4cb2ab1001e0048007048e08fc24440078012001c1d286c9080601d4027801f00120e9407e8a68803f01d40c28009000e007c01c859d28a500e6004815b074a1b242018075000e013c1fe831903524604024803902da483201cc00900ba44b4364949127be000401c8d8925f100e602f8ebf007201bc1449005214a3dfc85690a9095607b4188857b062500e66e68e111ade3694060804703da351200fc4890011001e0049181007656dc280800900ea00ec1d286c907fa007c04e869f00b607340ed817d00c2054c004837928a6017401c800680c310bc20a92fc803f002403a803b074a1b242018341059e0ff400f80612486016c0e4807724ba23142fb9125016501de004805d014e514a030d20d02f900ee00486c9074a0ff420191ad007600241d286c9080649c41fe8319068e53e49428447001201d48a3952f0d920e941fe83c1251652044af805b28f609b4059403b801253e400483a50d92100c942803a800f017403089b3000d007e004801f0d920e941fe8137251501d678d800880c34be402e405b80121b24083404b80e2012a02cc2771e65015e6c3828b1e65012e1388d948093514c004403b8896017200ac12d034e005201cc0090cc24ce4137913280674d3c323817c805702d4058832e803700248c083450715004e00b8b1522be347a007c2270b3a0112006c0d523050026007801b0012033c1d180a5001a0b3400993cd00f5006e00480c9001206d41658009001a0b34089400980661a4c1a8801b0d2e1dfc1af800d001e0344004401b801a00cc00d81f32285006e00d815b0066003434988350fa60d4401c802b015a2bb40254039801a0472015c02b05e206e200dc00d0d2600cc41991610036150c007805900720a1c158815b0d2e1dfc41a87d3079a073c6b685130056071c025818b031a461c8a493c1235e04c4204873b05ae028c13e816a8073003403e800d00661a4c34b877f06a2028c576829e8037506c007400d801e03ac0078013001a56dc09a829d025a01fc11f811f0285004e019803b0402428a006c01b0092003c06882010072004c06783350019004e01c803303c6057c0ae8013015a01d201cc0330072058c0408013015a018200dc2010066084a007c01b001e075c04a80b50066015c0a4868f012d015e02c80ff083e043c49f86910211006e007803300b6006c10086970efe028a00dc033001e006c13d80570b4a107c07f81450201015e02d800f0066080402b807903d6041202dc00f00ae016c349809080b7003c02b805908fa1a8400d80330d2e1e8c02d8165066e3e6c759814500e71a5c3bf920300e5016e02b800f00b207ac6c9810b02cd015e00d8033025e00a6851812f0c45006e007802b01921a4c00d80e700520ce401c40298d2600cc8858e850756002c1f382c9028d006e05a800f005600cc081400f801e016400d8033005201260a5814103c60582014c1f50282450c08f8149074e0a0410086970f460f6410a802903c1006e03580490036003c02c8281032e03940ca83b1074e441c3668057042a2c143cd920700ed015e1d881791e02061c08f812d262201fa024c01b001e016401980b5029e0694009807f2286047c14091070d9a4c44014c18726f20aec014401b803603b40d2401b80661a3c007833722160ec40ea80e5009a00cc347833722160ec405b868f03a21f4c01986970efe0442007c05b06a2006c0078201035200cc77c88330f3647bc04f8013009205240df814b01a63acc05f80928093016c019800f1df21e6c8988201106647bc8a1804906a2006c05d81e3282a015a05dc14f017e578c09d8744813f006c02d800f01ce02d4a0a815e8037016c019801a80b7003c09a81a5019e0cdc1008081001b09c4006400f8352016c0d2813501921a8401980cf013e1a44130800f0a9a24ec226814d0421027e19b847d0ff63e6c3cd8eb3016e01ca049c0ef02160a54189407383de206c3b592cb21f60b7c098830b01c2024c1dd878d0ded016e02d80332261016e019801b02d2)))) (q (q (ReplayFast.packedGroup 6 0x4a568143029a02f470782a5076200440674043a69e27ac0614033807a0324065844b00ba03ac8a3817d018a4aa43268033012612c40219661048a057403e4033800e00140458033038201a2075d52f00e6570402a8eab1235032e06c81b302cd032601e80c900ba08ec2258449223a057c0be40c9800e00f4002808b00e603240be822f0a7e1a7c0ec803d00e603240be822f0a7e546c02a943d08264c64b3083888193031406580c900f9032e32680730c8203260658f62818b01cc1c483870646053a053c03d000a029c01e80050b3a017203ec00702e201f2059c2a12959025e0d3879b29d6011a049c0b304c5024631695328107042c014404f82162f9201ec501000d003601e8b3f066e025a003c04f02f204dc00390bd28f6003406280c92b5d001e003818b0105001ead78137000e05bc08c80470a922e92003c0f3000e4f6c8584007812642fc07981370286421c07c80010122045c07586990b6a16e408d80f1035e152400340f1800204dc0a190870a863564165830920fa23ac2fa80d7217204746cd83850c5a03c41a7850c823704dc08cc0f90286589208bc13701f2050cb12804681f304dc08b40f381e63dd4090409180e60242079c44b031656ba049c5dd0125033e08580e6818b00344f940839c2e0a2414590a7088e42c203ec14f070500b608d81190c9d008601a8073005a4d5ca60803508920082016c0350042028c2244021804200d4018802d008a54bc03e808300e64c6406280ef0a764b7c080859d04f204740a5838c818b008401a802d01064c6402280c5019e16741638278818b020c06280cf8b42591c00740c580fa020c062809f019e01fc022841f0b3a409405c810b0305033e0108035005a4c6403983850712083406740c58106008401a8031005a3cfc98c9250810701f49ab80a32cc101f607e8133026e199c0418035006200b401080c505360dac03e81250222087c06d40c581060114a9780c502121674079817f05d60b1417b40f381060114084859d018a409404ec5dd0216000c00b8b3d013a1a4c0db40c583720322049c0730125030e08591a0810703cc0108031018a04dc03f813f0186020c01a802d037e0acc13780fd018e1134022952f013201040cf869f020a026c283810b044903160df80c7018a187c7ba8021006a00b498c8073006204c406181590719020e0108035005a4c6403981bf0062020c03e93fb225e09e2041c031010603cc1218138813304d404c809f01f105660ca8158837f028c0e640098bba06fc1458008839b031c01a8445283903ce01a80c7088a03cc0228021005a00c4a97803500e64c64327826f02a301040a841c980562c320e3c0ef25f616320e2c003169602042f28016800f001c5e44009845600220e1c007253d06fe6ea8008837708b40044005800a0022001c003001106e61a68008807b001c01e4023804600220dbc1d3001106d612c80088327064c00441b3800e0faa0d7c00725c906ae0039290834b001c7ce41a387020022099c133001106861208008833b001c0e24115822a00220cdccf10011065e2c98008832b2eac0044191800e37f20c7c00725250636003929c8317001c93f4189a18200220c3c00726550606003921e82f325ec0044175a36a00220b9c007244505ae825800882d3186c0044167857a00220b2c0071f01058ea87800882c3001c3b9415f800e095a0aec0072229053e003948a829b001c916414b9b8e00220a4c0070d59051e0038dde828b001c7114143800e222a0a0c8cd001104ee00388928273233c0044137a2320022098c0072bf90496ac08008823b001c9c14113a0d20022088d2390011043e003921a821b452c00441099b860022083cdbd0011041600383a8820713f400441018d0e002207fc681001103f6360800881df1b1c00440ed8cf60022075c6750011039e0038c9081cb001c60c40e1800e21f205ac007016903560038c7081a7001c5ad40d1800e2ab2067c00707950326003834a817f001c12a40bb800e295a05bc007140902c60038a5c815b001c53140a5800e297a051c5f10011027e0038344813b001c5b14097800e2d9204ac6850011024e346800881231a2c004408f800e2cc2046c0071465022e33f80088103001c5a2407f8726002203ec275057d01ee478800880f300ac55840778056282a03ac007021d01ce331800880b7577400486792b81013e862800880930024478813c808f011c0858ba8808f011c0358b84808f011c05c8b91173601241f78b428093001c0048047017223d45b488f1157a04e43b08b56808f59b400440298052002cae581df000e325409a8c07066e11f402381a90d2e3e6c3d18eb328ca01ca023c6010bfe301c09a8cee80532ca4015812f005227bc30085ff180e0664677402b80b6001c023813d009e002c12a802b0092049c037c5011e15012600380b50172483c3d087f9000e02d40248d831515013e0038009016a011c001806f111202e4545806b14ea013c3008a37051a04e41d89218809f001c00480b500062a2c347804f22e501be0038009000602d410c812700c22e447808b4a80b70024b36805a80c301c499d94ea80bf0024038804b1b0e1a146c84047808e2e1a027c007016a2a2c026c3b105190126004800300b5011e0048007016a0ce4085800b2cda2a0422f8c368033) (q (ReplayFast.packedGroup 6 0x4003801900021a3c0d3879b006d00661118f01044630dc2a4939f0d660ce400c403781225642000c037000200e401dc0072ce100e60038b910072002c11180608073001c5c8833901de00ea000c037000e00e4077815b000e000402381010672008c01dc27100e2056c706804b013e442409e40398072347c11180968073069c3cd8177012200a201bc007016a01d4a5a80e4806b188c8514033821601ac06a400183220002018c07f000100be07f8000805b03b40004027812a000200fc3390169007605a8009295d0046096808c801f000c019802b00f202d44b28ad68013555405a4007803e001c8938001003a001c08480730346170c99c8365020d001e0048007006203f4039809f030200448838245005a09b2004c00100fe0024001801d021216740dd4009800201fc00480b9003e007481240098002000c004807f031e0854003800f0312061400080070012085403f8003031e003c0c4801f003a03f4039802700a604b405a90251aa647e413d806d2749009e000800900fe000c0c78031003e0074012cd911e560aa4790401b80e23642007c031003e0074084800f025a006c033919b0b3a00bc022401b803a0274084400f8002000c018801f003a002c05a801b030e003c1ec836d0f4204443fc8878803702d400e81090bba03f403981c5034a2cdc34986010369003e0c38064801300c400e8eef000203f40398d9f00fe009a003c00100620074001807f017e001c1b68eef0002001c1b2800903420074022801d0b3a0422004c001000e0d940d0807f01720f1c1d5801f003a006c812818d008a107c004800f006e118c01a8261000201fc03b828d0172000c07e807327c604ac0128161141a43949e29206806f001c1e3818d092e00d6000807f00061ce2007c69d03850026000807f051a02e415d82e3081e08743cd8008800f000403f8003017e00c400f801d020e04440038321006a491c77780b9001e48f40c69024801f000403f8111020e001c01a9247003a000c05f8031011217d40398321003e066c2c38967125e003c1338eef01720104084803927be00da01cc0bf1ed628442658a08806f00740718108801f000400e8111000601fc01a9247017e00c47778001000603f403f807300ee0a34095810b1421001e0008035003e044403f9247003a000c092844b017e00c403985fb1dde02e4007800704c21ce2007c181001e409201ac001003e01cc1ac874f071900be00e802f021100c6000801d00e6042403f8de9234a0114017c1a30891007e000836b00e60074084810708d209d40888273006a00c4137825d0bf50076000800300fe1402008c001000601fc0c781b9031a0772004d20702c1001e00180fd005d001616580050172001c199813d013e350c0fd4007800a02d400380b904fe06c403a4007816a0014003827f06c61df43e994a100e9001e00380bf027a00140a2806e800f02d4001800701a2011c34786010251001e002827f06c61df43e980b5230e01d2002c161000a03dc19982cb0de6001c04f8f850bc6002400180bf00a606d41118d4a801303dc379840b23ad001e15380f6800b05040008869059606449b080a3022657e4a4b9393225a5072000c01f0002007407e8169000e05d4a97829b00e609d41ab803500720014874826f001206240a8819f0082123404d826b049e036a004c00502b6000407e8169021a001ca02801f233a167404f80110002027c00f80fd02d246747098e03001a09dc0d740078002007c07e8169233a001c0868003006e00ec02d87390012015a01dc001000600dc0868185003e03f40b4919d0b3a001ca5681b9013e0634087803b015e015c0748042807700040868003006e061400f859d295a06e408782d12a5e03f40b48039070605f41d5811f00aa1c0415d9548806f0004003801f021a007407e8169007216740398f63085a10ac1288389070a193c01b81e9078e09bc92882970082036c34f8099020900be0918110803b00740428089010e007c000810d000601cca8d859d035614fc6d6822f02ae052477b88a0803b00bc00e842f003f000407e805d02d2058a002c001000600f2000c001000e040c077807302d2001422580d7004e032a002c00101de05a400f800502d6001c081805d0b3a00fc0d6803b031603d201dc03b000900fe000816b00ba167400280ef02d2027c01dd661295900e601880731fad00ce0158b10800b00040b585dd000e040c05c8047000a007c07b807b013e04b45c680b5166e069430395e10fe9007e0008007020600140b5801f0066016c97788070b4900ce04f8d871e4e00e40068059035d007e0008007020603bc0d6813d007500160778168800300f400080a300090026029812d003d000605382370002398400080c701b2033401e8007006605b402b805d02e2054c002808b014e01cc0c5803f08fa549c7b180090c9e267c248826f04d61a7c0e582eb044100fea9780b303090046145903720f200fc8414009800a00240ad80110516386406088531add00468598ec10af6214a000c03d014e00cc02e81550aea00040a99527085a5984008837925fa047413782790082546c01b4011800e017421680732c46366c1ab8f631d56021c049400182aa01cca97808305a20614000837b06fa5014ac582a1266e02f418b805104fe0bdc035804e8003) (ReplayFast.packedGroup 5 0x7688b80b4803300bc000401380e2003e0c981431c7500260008007008e003c0518009016a2cdc5c686590c0e08d45a540098002028c0048031000e003c023868f017209ec0168027025a006430081a7011e2cfc2d2879b108a181c6f4803720be3d4459e8543032d003e007801300d62dea009c013000e011c01880b9000204b401a81a70bfe21140518b812baa2d22009c031017202d4069812d0bfe00d2007c00904f60594000802f08fa04d403c800f002602ac040400f806202e409a8079027a03dc004827b2a4e00040518007008e1a3c013801d034e1e6c01b800f0a76071c6c8828b1e8d007609a8079003300c405c812d0069003e55b88e5001617fc0cc8b7e8013001c023868f001200042ee800f016a2cdc30087fb0d2e202c3b681f0801f002402380310172003c38f8b38801f1a3c300958e80130004051800900f600c403c8027017203dc09e8f171b220a3c0b98f468013002409a818480130004013803101ee051c09e80bf1e1500060188001000e002400e80ef001e2a2c00c8073020202e41388023067204d429d85a10832475c06f8f2c803b00240038001001e2a2c44d8aa30032590c00e85ff14fe04d40548a17202a0a3200ec007000200240078019154602e419c801d295e04ec09a84cb14fd007600086930519006651f82a70171003e00080b90012168413d80fa8013002400080b5051a003c03a84d700f60584134400f81c202d400780bb026a02ac05b400f899602c2004c001011a180400380ad0d1e1a5c3bf80b904fe0282000c001025a0064007809f001200f405a8b4b268250c2007c01d000204b40938021026a4d04007402181de15e4035806315fd007600e8001025a02d4029815b00420ce407b813509962dea010c01d000204b405a805304460064347815b295e17fc01080f7026a2dea010c019000204b405a815b0b4209ec4b290dd026a30aa00ec001025a02d4029822300321a3c04f8009003a180401e8b368033000409680b5000e2e4419c815b23ae00ec09a8017813e00f2009c0d322120342000c001016a167c2d0841f04f63c5a000c001007e00e400c815b000e004c2cf85a12bf24d843a485010041004e00b81350025000601f80390032000434780410086005ea5a8016808717fc66e4041ab1e419413d81bc807f010401c800102b600d4300809f007e2cbc476803c807f0d4401f8228808301ec000804102b604f402f8ab31b6e2d32020c03926821c7a01fd14106724eb200ac219002900e60008039013e002401e8b3716964734a0a403d80e209c40c940398032002c01c807b00f100e60ad807104e201ec09e8d948033))) (q (ReplayFast.packedGroup 4 0x3c00a80b5001600340094015801201c400080a30bba003c19c8013002a2fbc0bd83511879005600080a3001e072409a806b19ad004e0048017001704b400380090092017a003c001014600240078031000e042c073800b00522a7c096868f002607ec0358b25180604d46754011a39a489a007c011002a04d4007807b0065005600380150062003c05a812f0012000401385a9027a0064303805f015900667a881432cc2009200ac0090002009c0078031016e058409e801a801f00c40048001004e17740088007002a16a400c8071003a01ec09e8d91025a407400f800e803b00240088015003201c400080270bba001c2d480830c0e0ce400740198032001c00e8a17151604d48838a7f048a17fc132401d809a225200ac0090b5206a4015812f0002009c018813d000e0ce401a8f2b028618847a8401380e20052008c00700620044004809f033a004c01e8a3e8027002413f860100261dec1ae863f1035004e00085dd0ed61b940ff40118012181c35085a9002200042ee802700620ce406e83b100260a32008c0010bba0074303868f00620084805801080430004013809f0b52008413d827f011a01c400d8e3b204a4bbcac540218002177401083f901190086000802700e2006c2038de4803b0024141801d016a181c34795611769) (q (ReplayFast.packedGroup 1 0x28c004800f001602945538339000a01ac53d8135051a1bcc0084005801e000c553868f0012029419c8001004e28ec30080050a7a0452005c0010146) (ReplayFast.packedGroup 0 0xc400380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40097 : (runProg 6 (evenMask 217) (s40097,get4 s40097 0) p40097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h44 h46 h56 h64 h68 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7442,(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z4734,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,Z5291,Z1657,Z1657⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6827 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4004 u100 100),(R Z7689 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u26 Z878 26),(R (R Z4859 u106 106) u107 107),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u40 Z1928 40),(R Z5616 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3115,Z6931,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z395 1),Z4211,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1132 7),Z5005,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5763 u106 106),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3382,Z7068,Z3382,Z3382⟩⟩,⟨⟨(R Z596 u68 68),(R Z4486 u100 100),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R u91 Z1386 91),(R Z5143 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2484,(R Z6734 u68 68),Z2484,Z2484⟩,⟨Z3589,(R Z7250 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z775,(R Z4757 u84 84),Z775,Z775⟩,⟨Z1713,(R (R Z5524 u93 93) u100 100),Z1713,Z1713⟩,⟨(R u56 (R u40 Z2881 40) 56),(R (R Z6852 u44 44) u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z293,Z4056,(R (R Z7737 u28 28) u44 44),Z293⟩,⟨(R Z966 u84 84),Z4887,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5656 u100 100),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3211,Z6969,Z3211,Z3211⟩⟩,⟨⟨(R u26 Z443 26),(R Z4371 u93 93),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u71 Z1171 71),Z5034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2330,(R Z5809 u107 107),Z2330,Z2330⟩,⟨Z3441,(R Z7103 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z647,Z4547,Z647,Z647⟩,⟨(R Z1472 u30 30),(R Z5170 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6752 u68 68),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3618,(R Z7297 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7548 u44 44),(R u1 Z39 1)⟩,⟨Z797,(R Z4813 u93 93),Z797,Z797⟩,⟨Z1790,(R (R Z5550 u93 93) u106 106),Z1790,Z1790⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4095,(R (R Z7765 u28 28) u44 44),(R u71 Z319 71)⟩,⟨(R Z1049 u53 53),(R Z4925 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5682 u100 100),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u126 Z3291 126),(R Z6994 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4414 u93 93),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1222,(R Z5071 u84 84),Z1222,Z1222⟩,⟨(R Z2396 u106 106),Z6031,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3488,(R Z7148 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z681,(R Z4594 u107 107),Z681,Z681⟩,⟨(R u91 Z1586 91),(R Z5235 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,(R Z6773 u68 68),Z2644,Z2644⟩,⟨Z3689,Z7336,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,Z7602,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z4836,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1837 40),(R (R Z5589 u100 100) u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z3046 121),Z6902,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4162 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R Z4978 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z5723 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7031 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z551,Z4443,Z551,Z551⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5119 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2430,(R Z6714 u68 68),Z2430,Z2430⟩,⟨Z3519,Z7191,Z3519,Z3519⟩⟩,⟨⟨Z701,Z4654,Z701,Z701⟩,⟨Z1637,(R Z5258 u106 106),Z1637,Z1637⟩,⟨(R u56 Z2672 56),(R (R Z6796 u28 28) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3735,(R Z7379 u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R Z7447 u28 28),(R u1 Z9 1)⟩,⟨(R u71 Z745 71),Z4740,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2832 56),(R Z6833 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4012 u106 106),(R Z7694 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4866 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1940 40),Z5625,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z3119 u122 122),(R Z6936 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4218 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R Z5013 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5772 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨Z609,(R Z4495 u100 100),Z609,Z609⟩,⟨(R u91 Z1391 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2493,(R Z6739 u68 68),Z2493,Z2493⟩,⟨Z3595,Z7262,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7502 u28 28),(R u65 Z27 65)⟩,⟨Z780,(R Z4761 u84 84),Z780,Z780⟩,⟨(R Z1735 u50 50),(R (R Z5531 u93 93) u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6861 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z298,Z4071,(R Z7745 u28 28),Z298⟩,⟨Z976,Z4903,Z976,Z976⟩,⟨(R u7 Z1992 7),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3234 u64 64),Z6976,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z453,(R Z4377 u93 93),Z453,Z453⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨Z2339,Z5821,Z2339,Z2339⟩,⟨Z3447,Z7121,Z3447,Z3447⟩⟩,⟨⟨Z652,(R Z4559 u106 106),Z652,Z652⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5177 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2613,(R Z6757 u68 68),Z2613,Z2613⟩,⟨Z3633,(R Z7303 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7581,(R u1 Z43 1)⟩,⟨Z801,(R (R Z4817 u93 93) u107 107),Z801,Z801⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5557 u93 93) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R Z7791 u44 44),(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),Z4930,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z2043 40),(R Z5691 u100 100),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u126 Z3303 126),Z7002,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z500,(R Z4419 u93 93),Z500,Z500⟩,⟨(R Z1232 u120 120),(R (R Z5104 u84 84) u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2407,(R Z6255 u28 28),Z2407,Z2407⟩,⟨Z3498,Z7155,Z3498,Z3498⟩⟩,⟨⟨Z685,(R Z4613 u107 107),Z685,Z685⟩,⟨(R u91 Z1598 91),Z5240,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R Z6780 u68 68),Z2648,Z2648⟩,⟨Z3696,Z7346,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z155,Z3976,Z7615,Z155⟩,⟨(R u1 Z827 1),(R (R Z4840 u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1895 u53 53),(R Z5596 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6911,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4171 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z4983,Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z5731,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4466,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 Z1370 91),(R Z5126 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2441,(R Z6718 u68 68),Z2441,Z2441⟩,⟨Z3530,Z7199,Z3530,Z3530⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨Z1642,(R (R Z5268 u106 106) u107 107),Z1642,Z1642⟩,⟨(R u56 Z2683 56),(R Z6807 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3750,Z7396,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7461,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4744,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5512 u93 93) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2862 117),(R (R Z6840 u28 28) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z268,Z4022,Z7705,Z268⟩,⟨(R Z938 u27 27),(R Z4871 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1968,Z5633,Z1968,Z1968⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6942 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5020 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u46 46),(R Z5788 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,Z7082,Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4510 u100 100),Z621,Z621⟩,⟨(R u91 Z1427 91),(R (R Z5156 u84 84) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2504 u104 104),(R (R Z6744 u44 44) u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3609,Z7275,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7518 u44 44),(R u65 Z31 65)⟩,⟨Z785,(R Z4770 u93 93),Z785,Z785⟩,⟨Z1765,(R Z5535 u93 93),Z1765,Z1765⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6870 u44 44) u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4083 u106 106),(R (R Z7750 u28 28) u44 44),(R u7 Z307 7)⟩,⟨Z983,(R (R Z4911 u84 84) u106 106),Z983,Z983⟩,⟨(R u7 Z1997 7),(R (R Z5670 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3255,(R Z6982 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4383 u93 93) u106 106),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u56 Z1191 56),(R Z5060 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2346 u125 125),Z5837,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R Z7129 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z663,(R Z4570 u106 106),Z663,Z663⟩,⟨Z1557,(R (R Z5223 u93 93) u100 100),Z1557,Z1557⟩,⟨Z2623,(R Z6762 u68 68),Z2623,Z2623⟩,⟨Z3645,(R Z7322 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u84 84),(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨Z805,(R Z4824 u93 93),Z805,Z805⟩,⟨Z1821,(R Z5565 u93 93),Z1821,Z1821⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4135 u84 84) u93 93),(R Z7813 u44 44),(R u71 Z328 71)⟩,⟨Z1082,(R Z4966 u93 93),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5707 u100 100),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3318,Z7013,Z3318,Z3318⟩⟩,⟨⟨(R Z519 u27 27),Z4427,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5108 u84 84) u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2412,(R Z6411 u28 28),Z2412,Z2412⟩,⟨Z3505,(R Z7169 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z690,Z4622,Z690,Z690⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5247 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6786 u68 68),Z2658,Z2658⟩,⟨Z3712,(R Z7354 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z161,(R Z3993 u93 93),Z7631,Z161⟩,⟨(R u65 Z845 65),(R Z4847 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5601,Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6919,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4186 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1116,(R (R Z4992 u100 100) u106 106),Z1116,Z1116⟩,⟨Z2206,Z5745,Z2206,Z2206⟩,⟨Z3355,Z7051,Z3355,Z3355⟩⟩,⟨⟨Z579,(R (R Z4475 u100 100) u106 106),Z579,Z579⟩,⟨(R u91 Z1375 91),(R (R Z5130 u84 84) u100 100),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2450 u107 107),(R Z6723 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3546,Z7220,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5275 u106 106),Z1649,Z1649⟩,⟨(R u114 Z2694 114),(R Z6812 u68 68),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3757,Z7416,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7483 u44 44),(R u1 Z18 1)⟩,⟨Z770,(R Z4751 u84 84),Z770,Z770⟩,⟨(R u65 Z1700 65),(R Z5520 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2866 117),(R (R Z6845 u28 28) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z288,Z4047,Z7716,Z288⟩,⟨(R Z943 u27 27),Z4878,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1975 u118 118),Z5652,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3202 126),(R Z6955 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4247,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5027 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2322,(R Z5795 u107 107),Z2322,Z2322⟩,⟨Z3430,(R Z7091 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z629,Z4523,Z629,Z629⟩,⟨Z1461,(R (R Z5163 u84 84) u107 107),Z1461,Z1461⟩,⟨(R u57 Z2522 57),(R Z6748 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,Z7290,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R (R Z7527 u28 28) u44 44),Z35⟩,⟨Z791,Z4776,Z791,Z791⟩,⟨Z1779,(R (R Z5543 u93 93) u106 106),Z1779,Z1779⟩,⟨(R u57 Z2941 57),(R (R Z6879 u44 44) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4088 u107 107),(R (R Z7755 u28 28) u44 44),(R u7 Z315 7)⟩,⟨(R Z996 u28 28),(R Z4916 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2021 71),(R (R Z5675 u100 100) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3259 u125 125),Z6989,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4391 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u56 Z1200 56),(R (R Z5064 u84 84) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u126 Z2384 126),(R Z5963 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,(R Z7136 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4586 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u27 27),(R Z5227 u93 93),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2633,(R Z6768 u68 68),Z2633,Z2633⟩,⟨Z3661,Z7332,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z3931,(R Z7594 u28 28),Z88⟩,⟨Z809,(R Z4828 u106 106),Z809,Z809⟩,⟨Z1828,(R Z5579 u93 93),Z1828,Z1828⟩,⟨(R u57 Z3029 57),(R Z6897 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4146 u84 84),Z7830,(R u71 Z332 71)⟩,⟨(R Z1098 u30 30),(R (R Z4970 u93 93) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5715 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7020,Z3323,Z3323⟩⟩,⟨⟨(R Z541 u107 107),(R Z4434 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5115 u84 84) u100 100),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2420,(R (R Z6555 u28 28) u44 44),Z2420,Z2420⟩,⟨Z3510,(R Z7178 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z695,Z4643,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5251 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u113 113),(R Z6791 u68 68),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3718,(R Z7359 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z166,Z3998,(R Z7645 u28 28),Z166⟩,⟨(R Z859 u113 113),Z4852,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u117 Z1914 117),(R Z5609 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3105,Z6925,Z3105,Z3105⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4203,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1126 u118 118),(R Z4997 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2212 u44 44),(R (R Z5756 u106 106) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩,⟨⟨Z588,(R (R Z4479 u100 100) u107 107),Z588,Z588⟩,⟨(R u91 Z1379 91),(R (R Z5137 u84 84) u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2454,(R Z6729 u68 68),Z2454,Z2454⟩,⟨Z3566,(R Z7238 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),Z4707,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1653,(R Z5283 u107 107),Z1653,Z1653⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6817 u68 68),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3762,Z7427,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7443,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z4737 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,Z5293,Z1658,Z1658⟩,⟨(R u62 Z2792 62),(R (R Z6829 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4006,(R Z7690 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z887 u50 50),(R Z4860 u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1931,(R Z5617 u107 107),Z1931,Z1931⟩,⟨Z3116,Z6932,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z396 1),(R Z4214 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5766 u106 106),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3384,Z7069,Z3384,Z3384⟩⟩,⟨⟨(R Z597 u68 68),(R Z4487 u100 100),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R u91 Z1388 91),(R Z5146 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2486,(R Z6735 u68 68),Z2486,Z2486⟩,⟨Z3591,(R (R Z7253 u28 28) u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,Z7494,(R u65 Z23 65)⟩,⟨Z777,(R (R Z4758 u84 84) u106 106),Z777,Z777⟩,⟨Z1714,(R (R Z5525 u93 93) u100 100),Z1714,Z1714⟩,⟨(R u56 Z2882 56),(R Z6853 u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z294,(R Z4065 u93 93),(R Z7741 u28 28),Z294⟩,⟨Z971,Z4888,Z971,Z971⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5658 u100 100),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3231,(R Z6972 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4374 u93 93) u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u71 Z1172 71),Z5035,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R Z5810 u107 107),Z2332,Z2332⟩,⟨Z3443,Z7104,Z3443,Z3443⟩⟩,⟨⟨(R Z649 u93 93),Z4551,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1541 126),(R Z5171 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6753 u68 68),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3619,Z7298,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7561 u44 44),(R u1 Z40 1)⟩,⟨Z798,(R (R Z4814 u93 93) u100 100),Z798,Z798⟩,⟨Z1791,(R (R Z5551 u93 93) u107 107),Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4096,(R Z7766 u28 28),(R u71 Z320 71)⟩,⟨(R u117 Z1053 117),Z4926,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5685 u100 100),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u126 Z3293 126),(R Z6995 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4415 u93 93),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1229 u84 84),(R Z5072 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2401,Z6127,Z2401,Z2401⟩,⟨Z3489,Z7149,Z3489,Z3489⟩⟩,⟨⟨Z682,(R Z4595 u107 107),Z682,Z682⟩,⟨Z1588,(R Z5237 u106 106),Z1588,Z1588⟩,⟨Z2645,(R (R Z6775 u44 44) u68 68),Z2645,Z2645⟩,⟨Z3690,Z7337,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,Z7605,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z821 1),Z4837,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1871,(R Z5590 u100 100),Z1871,Z1871⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6905,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4163 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1104,(R Z4979 u100 100),Z1104,Z1104⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5724 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3333,(R Z7033 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5120 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2431,(R Z6715 u68 68),Z2431,Z2431⟩,⟨Z3521,(R Z7192 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z702,Z4655,Z702,Z702⟩,⟨Z1638,(R Z5259 u107 107),Z1638,Z1638⟩,⟨(R u56 Z2673 56),(R Z6799 u68 68),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3737,(R Z7384 u44 44),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R (R Z7449 u28 28) u44 44),(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R Z4741 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),Z5312,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2833 56),(R (R Z6835 u44 44) u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4014 u107 107),(R Z7695 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,(R Z4867 u106 106),Z917,Z917⟩,⟨Z1955,Z5627,Z1955,Z1955⟩,⟨(R Z3120 u122 122),Z6937,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4219 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z5014 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R Z5773 u106 106),Z2295,Z2295⟩,⟨Z3390,(R Z7078 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z615,(R Z4496 u100 100),Z615,Z615⟩,⟨(R u91 Z1392 91),(R (R Z5150 u84 84) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2499,(R Z6740 u68 68),Z2499,Z2499⟩,⟨Z3596,Z7265,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7508 u44 44),(R u65 Z28 65)⟩,⟨Z782,(R Z4763 u84 84),Z782,Z782⟩,⟨(R u114 Z1744 114),(R (R Z5532 u93 93) u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R (R Z6865 u44 44) u68 68),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4074 u100 100),(R Z7746 u28 28),(R u7 Z302 7)⟩,⟨Z977,(R (R Z4907 u84 84) u93 93),Z977,Z977⟩,⟨(R u7 Z1993 7),(R (R Z5664 u100 100) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3235 u64 64),(R Z6978 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4379 u93 93),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1183,Z5049,Z1183,Z1183⟩,⟨(R Z2342 u125 125),Z5822,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3449,(R Z7124 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z653,(R Z4561 u106 106),Z653,Z653⟩,⟨Z1553,(R Z5185 u84 84),Z1553,Z1553⟩,⟨Z2616,(R Z6758 u68 68),Z2616,Z2616⟩,⟨Z3635,Z7313,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7584 u44 44),(R u1 Z44 1)⟩,⟨Z802,(R Z4818 u93 93),Z802,Z802⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5559 u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4115,Z7797,(R u71 Z325 71)⟩,⟨Z1076,Z4932,Z1076,Z1076⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5692 u100 100),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3306 126),Z7003,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4422 u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5105 u84 84) u93 93) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2408,Z6307,Z2408,Z2408⟩,⟨Z3500,Z7156,Z3500,Z3500⟩⟩,⟨⟨Z686,(R Z4614 u107 107),Z686,Z686⟩,⟨(R Z1603 u93 93),Z5242,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2649,(R Z6782 u68 68),Z2649,Z2649⟩,⟨Z3707,Z7347,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z156,(R Z3978 u84 84),Z7616,Z156⟩,⟨(R u1 Z828 1),(R Z4841 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1897 u53 53),(R Z5597 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,Z6914,Z3071,Z3071⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4172 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1110,Z4989,Z1110,Z1110⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5733,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7043 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z573,Z4467,Z573,Z573⟩,⟨(R u91 Z1372 91),(R (R Z5127 u84 84) u100 100),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2443,(R Z6719 u68 68),Z2443,Z2443⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),Z4670,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,(R Z5269 u106 106),Z1643,Z1643⟩,⟨(R u56 Z2684 56),(R (R Z6808 u28 28) u68 68),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3753,Z7404,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R Z7470 u44 44),(R u1 Z15 1)⟩,⟨Z754,Z4746,Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z5513 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2863 117),(R (R Z6841 u28 28) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z269,Z4030,(R Z7708 u44 44),Z269⟩,⟨Z940,(R Z4874 u107 107),Z940,Z940⟩,⟨(R (R Z1971 u104 104) u118 118),Z5636,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6945,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5021 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2318 u46 46),(R Z5789 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,Z7084,Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4515 u106 106),Z623,Z623⟩,⟨(R u91 Z1430 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2505 u104 104),(R Z6745 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3610,Z7276,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7520,(R u65 Z32 65)⟩,⟨Z787,Z4771,Z787,Z787⟩,⟨Z1767,(R Z5540 u93 93),Z1767,Z1767⟩,⟨(R u57 Z2938 57),(R Z6871 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4084 u106 106),(R Z7751 u28 28),(R u7 Z308 7)⟩,⟨Z986,(R (R Z4912 u84 84) u107 107),Z986,Z986⟩,⟨(R u71 Z2016 71),(R (R Z5671 u100 100) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3256,Z6985,Z3256,Z3256⟩⟩,⟨⟨Z462,(R (R Z4384 u93 93) u106 106),Z462,Z462⟩,⟨Z1193,(R (R Z5061 u84 84) u100 100),Z1193,Z1193⟩,⟨(R Z2347 u125 125),Z5845,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7130 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z673 u30 30),(R Z4571 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1562,(R Z5224 u93 93),Z1562,Z1562⟩,⟨Z2625,(R Z6764 u68 68),Z2625,Z2625⟩,⟨Z3647,Z7325,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨Z806,(R Z4825 u93 93),Z806,Z806⟩,⟨Z1822,(R Z5567 u93 93),Z1822,Z1822⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4138 u84 84),(R Z7819 u44 44),(R u71 Z329 71)⟩,⟨Z1083,(R (R Z4967 u93 93) u100 100),Z1083,Z1083⟩,⟨(R u40 Z2052 40),(R Z5709 u106 106),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨(R u91 Z522 91),(R Z4430 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5110 u84 84) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2413,(R Z6435 u44 44),Z2413,Z2413⟩,⟨Z3506,Z7170,Z3506,Z3506⟩⟩,⟨⟨Z691,Z4623,Z691,Z691⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5248 u100 100) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u113 113),(R Z6787 u68 68),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3713,(R Z7355 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z162,(R Z3994 u93 93),(R Z7633 u28 28),Z162⟩,⟨(R u65 Z849 65),(R Z4848 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z5606,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6920,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4187 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1119,(R (R Z4993 u100 100) u107 107),Z1119,Z1119⟩,⟨Z2207,Z5752,Z2207,Z2207⟩,⟨Z3357,Z7054,Z3357,Z3357⟩⟩,⟨⟨Z582,(R (R Z4476 u100 100) u106 106),Z582,Z582⟩,⟨(R u91 Z1376 91),(R (R Z5131 u84 84) u100 100),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2451,(R Z6724 u68 68),Z2451,Z2451⟩,⟨Z3550,(R Z7223 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,(R Z5276 u106 106),Z1650,Z1650⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z6814 u44 44) u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3758,(R Z7419 u44 44),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R Z7485 u44 44),(R u65 Z19 65)⟩,⟨Z771,(R (R Z4754 u84 84) u93 93),Z771,Z771⟩,⟨(R u65 Z1703 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2868,(R (R Z6846 u28 28) u68 68),Z2868,Z2868⟩⟩,⟨⟨Z289,Z4048,(R Z7727 u44 44),Z289⟩,⟨(R u91 Z954 91),Z4881,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5653 u100 100) u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 Z3203 126),Z6960,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5028 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2323,(R Z5797 u107 107),Z2323,Z2323⟩,⟨Z3433,Z7096,Z3433,Z3433⟩⟩,⟨⟨Z632,Z4526,Z632,Z632⟩,⟨(R Z1469 u30 30),(R (R Z5164 u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6749 u68 68),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3615,Z7293,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7528 u28 28),(R u1 Z36 1)⟩,⟨Z794,Z4779,Z794,Z794⟩,⟨Z1782,(R (R Z5544 u93 93) u106 106),Z1782,Z1782⟩,⟨(R u57 Z2942 57),(R (R Z6880 u44 44) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4091,(R Z7756 u28 28),(R u7 Z316 7)⟩,⟨Z1023,(R Z4919 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5678 u100 100) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3260 u125 125),Z6990,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4394 u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u56 Z1201 56),(R Z5065 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u126 Z2388 126),(R Z5971 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z7138,Z3471,Z3471⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4587 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1579 u27 27),(R Z5228 u93 93),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2634,(R (R Z6769 u28 28) u68 68),Z2634,Z2634⟩,⟨Z3663,(R Z7333 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u107 107),(R Z7595 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,Z4830,Z810,Z810⟩,⟨(R u40 Z1830 40),(R Z5586 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3030 57),Z6898,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4151 u84 84) u106 106),Z7831,(R u71 Z333 71)⟩,⟨Z1099,(R Z4971 u93 93),Z1099,Z1099⟩,⟨(R u57 Z2095 57),(R Z5716 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z7021,Z3325,Z3325⟩⟩,⟨⟨Z546,(R Z4435 u107 107),Z546,Z546⟩,⟨(R u26 Z1296 26),(R Z5116 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2423,(R Z6639 u44 44),Z2423,Z2423⟩,⟨Z3512,Z7181,Z3512,Z3512⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨Z1633,(R Z5253 u100 100),Z1633,Z1633⟩,⟨(R Z2665 u113 113),(R Z6793 u68 68),(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3719,Z7364,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z3999,(R Z7646 u28 28),Z194⟩,⟨Z864,Z4854,Z864,Z864⟩,⟨Z1919,(R Z5610 u106 106),Z1919,Z1919⟩,⟨Z3106,Z6926,Z3106,Z3106⟩⟩,⟨⟨Z387,(R Z4205 u100 100),Z387,Z387⟩,⟨(R Z1127 u118 118),(R Z5000 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2213 u44 44),(R (R Z5759 u106 106) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,Z7061,Z3375,Z3375⟩⟩,⟨⟨Z591,(R (R Z4480 u100 100) u107 107),Z591,Z591⟩,⟨(R u91 Z1381 91),(R (R Z5138 u84 84) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u40 Z2463 40),(R Z6731 u68 68),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3568,Z7241,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),Z4729,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R Z5284 u107 107),Z1654,Z1654⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z6819 u28 28) u68 68),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3763,Z7431,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7445 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4738,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨Z2825,(R Z6831 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u106 106),(R Z7691 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 Z897 114),(R Z4861 u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u40 Z1936 40),(R Z5620 u107 107),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z3117,Z6933,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R Z4215 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5011,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z5767 u106 106),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3385,(R Z7072 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z598 u68 68),(R Z4488 u100 100),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R u91 Z1389 91),(R Z5147 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2487,(R Z6737 u68 68),Z2487,Z2487⟩,⟨Z3593,(R Z7254 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7497 u44 44),(R u65 Z25 65)⟩,⟨Z778,(R (R Z4759 u84 84) u107 107),Z778,Z778⟩,⟨Z1723,(R (R Z5527 u93 93) u100 100),Z1723,Z1723⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6856 u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨Z295,(R Z4067 u93 93),(R Z7742 u28 28),Z295⟩,⟨Z973,Z4896,Z973,Z973⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5661 u100 100),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z3232 u64 64),Z6973,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4375 u93 93) u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u71 Z1174 71),Z5037,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,(R Z5816 u107 107),Z2334,Z2334⟩,⟨Z3445,(R Z7114 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4554 u106 106) u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5173 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z6754 u28 28) u68 68),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3620,Z7300,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨Z799,(R Z4815 u93 93),Z799,Z799⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5552 u93 93) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4103,(R Z7778 u44 44),(R u71 Z321 71)⟩,⟨(R u117 Z1056 117),(R Z4927 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 Z2041 40),(R Z5686 u100 100),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3294 126),(R (R Z6997 u28 28) u44 44),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z493,Z493⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5102 u84 84) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2402,(R Z6131 u28 28),Z2402,Z2402⟩,⟨Z3491,Z7152,Z3491,Z3491⟩⟩,⟨⟨Z683,(R Z4602 u107 107),Z683,Z683⟩,⟨Z1589,(R Z5238 u107 107),Z1589,Z1589⟩,⟨Z2646,(R Z6777 u68 68),Z2646,Z2646⟩,⟨Z3691,(R Z7339 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3974,Z7612,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),(R Z4838 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5591 u100 100),Z1893,Z1893⟩,⟨(R u121 Z3055 121),Z6908,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4164 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1105,(R Z4981 u106 106),Z1105,Z1105⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5725,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3335,Z7035,Z3335,Z3335⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4451,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 Z1368 91),(R Z5122 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2435,(R Z6716 u68 68),Z2435,Z2435⟩,⟨Z3524,Z7195,Z3524,Z3524⟩⟩,⟨⟨Z703,Z4666,Z703,Z703⟩,⟨Z1640,Z5261,Z1640,Z1640⟩,⟨Z2675,(R (R Z6802 u44 44) u68 68),Z2675,Z2675⟩,⟨Z3739,Z7386,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R Z7450 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z4742 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2834 56),(R Z6837 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z247,Z4019,Z7698,Z247⟩,⟨Z921,(R Z4868 u107 107),Z921,Z921⟩,⟨Z1957,Z5630,Z1957,Z1957⟩,⟨(R Z3121 u122 122),Z6939,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5016 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2306,(R Z5781 u106 106),Z2306,Z2306⟩,⟨Z3413,Z7079,Z3413,Z3413⟩⟩,⟨⟨Z618,(R Z4506 u100 100),Z618,Z618⟩,⟨(R u91 Z1393 91),(R (R Z5152 u84 84) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2501 u104 104),(R Z6741 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3606,Z7272,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7512 u28 28),(R u65 Z29 65)⟩,⟨Z783,(R Z4766 u84 84),Z783,Z783⟩,⟨(R u114 Z1757 114),(R (R Z5533 u93 93) u107 107),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z6866 u68 68),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4079,(R Z7747 u28 28),(R u7 Z304 7)⟩,⟨Z980,(R Z4908 u84 84),Z980,Z980⟩,⟨(R u7 Z1995 7),(R (R Z5665 u100 100) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3247,Z6979,Z3247,Z3247⟩⟩,⟨⟨(R u26 Z456 26),(R Z4380 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1187,Z5056,Z1187,Z1187⟩,⟨(R Z2344 u125 125),Z5830,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z7126,Z3451,Z3451⟩⟩,⟨⟨Z654,(R Z4562 u106 106),Z654,Z654⟩,⟨Z1555,(R Z5186 u84 84),Z1555,Z1555⟩,⟨Z2619,(R (R Z6760 u44 44) u68 68),Z2619,Z2619⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7586,(R u65 Z66 65)⟩,⟨Z803,(R Z4819 u93 93),Z803,Z803⟩,⟨(R Z1817 u107 107),(R Z5561 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4118,(R Z7799 u44 44),(R u71 Z326 71)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5700 u100 100),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3315 u120 120),Z7006,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z515,(R Z4423 u100 100),Z515,Z515⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5106 u84 84) u93 93) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2409,(R Z6311 u28 28),Z2409,Z2409⟩,⟨Z3501,Z7161,Z3501,Z3501⟩⟩,⟨⟨Z687,(R Z4618 u107 107),Z687,Z687⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2656,(R (R Z6783 u28 28) u68 68),Z2656,Z2656⟩,⟨Z3708,Z7350,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,(R Z3979 u84 84),(R Z7627 u44 44),Z159⟩,⟨(R u65 Z840 65),(R Z4842 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5598 u106 106),Z1899,Z1899⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6916,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4182 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,Z4990,Z1113,Z1113⟩,⟨Z2200,Z5736,Z2200,Z2200⟩,⟨Z3352,Z7046,Z3352,Z3352⟩⟩,⟨⟨Z576,(R Z4471 u100 100),Z576,Z576⟩,⟨(R u91 Z1373 91),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2448 u107 107),(R Z6720 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3534,Z7208,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),Z4671,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,(R Z5270 u106 106),Z1644,Z1644⟩,⟨(R u56 Z2685 56),(R Z6809 u68 68),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3754,Z7412,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7471,(R u1 Z16 1)⟩,⟨Z758,Z4749,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5514 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2864 117),(R (R Z6842 u28 28) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z270,Z4042,(R Z7714 u44 44),Z270⟩,⟨(R Z941 u27 27),(R Z4875 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5637,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 Z3181 62),(R Z6949 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4235,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5022 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2319 u46 46),(R Z5791 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,(R Z7085 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4518 u107 107),Z625,Z625⟩,⟨Z1439,(R (R Z5158 u84 84) u107 107),Z1439,Z1439⟩,⟨(R Z2506 u104 104),(R Z6746 u68 68),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3611,(R Z7279 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R Z7522 u28 28),(R u65 Z33 65)⟩,⟨Z788,(R Z4772 u100 100),Z788,Z788⟩,⟨Z1770,(R Z5541 u93 93),Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z6872 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4086 u107 107),(R Z7752 u28 28),(R u7 Z309 7)⟩,⟨Z989,(R Z4913 u84 84),Z989,Z989⟩,⟨(R u71 Z2018 71),(R (R Z5672 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩,⟨⟨Z467,(R (R Z4386 u93 93) u107 107),Z467,Z467⟩,⟨(R u56 Z1195 56),(R Z5062 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u126 Z2377 126),Z5868,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R (R Z7133 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4582 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1563,(R (R Z5225 u93 93) u106 106),Z1563,Z1563⟩,⟨Z2629,(R Z6766 u68 68),Z2629,Z2629⟩,⟨Z3649,Z7326,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3919 u93 93),(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨Z807,(R Z4826 u100 100),Z807,Z807⟩,⟨(R u40 Z1824 40),(R Z5570 u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4139 u84 84),(R Z7827 u44 44),(R u71 Z330 71)⟩,⟨Z1088,(R Z4968 u93 93),Z1088,Z1088⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨Z3321,(R Z7018 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z525 91),(R Z4431 u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5113 u84 84) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2415,(R Z6495 u28 28),Z2415,Z2415⟩,⟨Z3508,Z7172,Z3508,Z3508⟩⟩,⟨⟨Z692,Z4630,Z692,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5249 u100 100) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2661 u113 113),(R (R Z6789 u44 44) u68 68),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3715,(R Z7356 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,(R Z3995 u93 93),Z7637,Z163⟩,⟨(R u65 Z851 65),(R Z4849 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z5607,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3102,(R Z6922 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z363 71),(R Z4188 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),(R Z4994 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2209,(R (R Z5753 u106 106) u107 107),Z2209,Z2209⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨Z584,(R (R Z4477 u100 100) u107 107),Z584,Z584⟩,⟨(R u91 Z1377 91),(R (R Z5133 u84 84) u100 100),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2452 u107 107),(R (R Z6727 u44 44) u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,(R Z5278 u107 107),Z1651,Z1651⟩,⟨(R u117 Z2761 117),(R Z6815 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3759,Z7420,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,Z7488,(R u65 Z20 65)⟩,⟨Z772,(R Z4755 u84 84),Z772,Z772⟩,⟨(R Z1706 u113 113),(R (R (R Z5522 u93 93) u100 100) u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2869,(R (R Z6847 u28 28) u68 68),Z2869,Z2869⟩⟩,⟨⟨Z290,(R Z4051 u84 84),(R Z7734 u28 28),Z290⟩,⟨(R u91 Z958 91),Z4882,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R (R Z5654 u100 100) u107 107),Z1977,Z1977⟩,⟨(R u126 Z3209 126),(R Z6961 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z436,Z4251,Z436,Z436⟩,⟨(R u71 Z1167 71),Z5029,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2326,(R Z5800 u107 107),Z2326,Z2326⟩,⟨Z3434,(R Z7097 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z638,Z4527,Z638,Z638⟩,⟨(R Z1470 u30 30),(R Z5165 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u114 Z2602 114),(R Z6750 u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3616,Z7294,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7529 u28 28),(R u1 Z37 1)⟩,⟨Z795,Z4782,Z795,Z795⟩,⟨Z1787,(R (R Z5546 u93 93) u106 106),Z1787,Z1787⟩,⟨(R u57 Z2943 57),(R Z6881 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4093,(R (R Z7763 u28 28) u44 44),(R u7 Z317 7)⟩,⟨Z1044,(R Z4920 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R (R Z5679 u100 100) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3261 u125 125),Z6991,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4402 u93 93),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1203,(R Z5066 u84 84),Z1203,Z1203⟩,⟨(R u126 Z2390 126),(R (R Z5991 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩,⟨⟨Z679,(R Z4590 u107 107),Z679,Z679⟩,⟨(R u91 Z1584 91),(R Z5230 u93 93),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2635,(R Z6771 u68 68),Z2635,Z2635⟩,⟨Z3665,Z7334,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R Z7596 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4831,Z811,Z811⟩,⟨(R u40 Z1831 40),(R Z5587 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3032 57),Z6899,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R (R Z4154 u84 84) u107 107),(R Z7837 u44 44),Z334⟩,⟨(R Z1100 u30 30),(R Z4972 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2099 57),(R Z5718 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7024,Z3326,Z3326⟩⟩,⟨⟨Z547,Z4439,Z547,Z547⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5117 u84 84) u106 106),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2425,(R Z6695 u44 44),Z2425,Z2425⟩,⟨Z3515,Z7188,Z3515,Z3515⟩⟩,⟨⟨Z699,Z4646,Z699,Z699⟩,⟨Z1634,(R Z5256 u100 100),Z1634,Z1634⟩,⟨Z2666,(R Z6794 u68 68),Z2666,Z2666⟩,⟨Z3722,Z7370,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4000,(R (R Z7648 u28 28) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u26 Z866 26),Z4857,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1924,(R Z5612 u106 106),Z1924,Z1924⟩,⟨Z3107,(R Z6928 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R Z4206 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u118 118),(R Z5001 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2287,(R (R Z5760 u106 106) u107 107),Z2287,Z2287⟩,⟨Z3376,(R Z7064 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R Z593 u68 68),(R Z4482 u100 100),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u91 Z1384 91),(R Z5140 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6732 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7244 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),Z4730,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,Z5285,Z1655,Z1655⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6822 u68 68),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨Z3773,Z7437,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R Z7446 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z4739 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5297,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2830 56),(R Z6832 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4011 u106 106),(R (R Z7693 u28 28) u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 Z909 114),(R Z4863 u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u40 Z1937 40),(R Z5624 u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3118 u122 122),Z6935,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4216 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1139 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5769 u106 106),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3386,Z7073,Z3386,Z3386⟩⟩,⟨⟨Z599,(R Z4494 u100 100),Z599,Z599⟩,⟨(R u91 Z1390 91),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2490,(R (R Z6738 u28 28) u68 68),Z2490,Z2490⟩,⟨Z3594,Z7258,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7499,(R u65 Z26 65)⟩,⟨Z779,(R Z4760 u84 84),Z779,Z779⟩,⟨Z1734,(R (R Z5530 u93 93) u100 100),Z1734,Z1734⟩,⟨(R u56 Z2885 56),(R (R Z6859 u44 44) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z296,(R Z4068 u93 93),(R (R Z7744 u28 28) u44 44),Z296⟩,⟨Z974,Z4897,Z974,Z974⟩,⟨(R u7 Z1990 7),(R Z5662 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3233 u64 64),Z6975,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4376 u93 93) u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u71 Z1175 71),Z5040,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨Z3446,(R Z7118 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4555 u106 106) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1546 126),(R Z5176 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6756 u68 68),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3632,Z7301,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z800,(R (R Z4816 u93 93) u106 106),Z800,Z800⟩,⟨(R Z1814 u100 100),(R (R Z5554 u93 93) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6887,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z4113,Z7780,(R u71 Z322 71)⟩,⟨(R u117 Z1062 117),(R Z4928 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5688 u100 100),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3302 126),(R Z6998 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z497,(R Z4418 u93 93),Z497,Z497⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5103 u84 84) u93 93) u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2404,Z6175,Z2404,Z2404⟩,⟨Z3495,(R Z7154 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z684,(R Z4603 u107 107),Z684,Z684⟩,⟨(R u91 Z1597 91),Z5239,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R Z6779 u68 68),Z2647,Z2647⟩,⟨Z3692,Z7340,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3975,(R Z7614 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z825 1),(R (R Z4839 u100 100) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u53 53),(R Z5593 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6910,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4170 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,(R Z4982 u107 107),Z1107,Z1107⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5730,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z7036,Z3337,Z3337⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4462,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u91 Z1369 91),(R Z5125 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2437,(R Z6717 u68 68),Z2437,Z2437⟩,⟨Z3528,(R Z7198 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z704,Z4667,Z704,Z704⟩,⟨Z1641,Z5266,Z1641,Z1641⟩,⟨Z2676,(R Z6804 u68 68),Z2676,Z2676⟩,⟨Z3741,(R Z7392 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,Z7455,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4743,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R (R Z5511 u93 93) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2851 u53 53),(R (R Z6839 u28 28) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z267,Z4020,Z7703,Z267⟩,⟨Z924,(R Z4869 u107 107),Z924,Z924⟩,⟨Z1959,Z5631,Z1959,Z1959⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6940,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5019 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R Z5782 u106 106),Z2310,Z2310⟩,⟨Z3422,Z7080,Z3422,Z3422⟩⟩,⟨⟨Z620,(R Z4508 u100 100),Z620,Z620⟩,⟨(R u91 Z1426 91),(R (R Z5155 u84 84) u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2502 u104 104),(R Z6742 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3608,(R Z7274 u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7515,(R u65 Z30 65)⟩,⟨Z784,(R Z4767 u84 84),Z784,Z784⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5534 u93 93),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6867 u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4082 u106 106),(R Z7748 u28 28),(R u7 Z305 7)⟩,⟨Z982,(R (R Z4909 u84 84) u100 100),Z982,Z982⟩,⟨(R u7 Z1996 7),(R (R Z5667 u100 100) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3254,Z6981,Z3254,Z3254⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4382 u93 93) u106 106),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u56 Z1189 56),(R (R Z5059 u84 84) u93 93),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2345 u125 125),Z5831,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,(R Z7128 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z657,(R Z4564 u106 106),Z657,Z657⟩,⟨Z1556,(R Z5192 u84 84),Z1556,Z1556⟩,⟨Z2620,(R Z6761 u68 68),Z2620,Z2620⟩,⟨Z3644,Z7320,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R Z7588 u28 28),(R u65 Z67 65)⟩,⟨Z804,(R Z4821 u93 93),Z804,Z804⟩,⟨(R u40 Z1819 40),(R Z5564 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z6891 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4124 u84 84),Z7801,(R u71 Z327 71)⟩,⟨Z1079,Z4936,Z1079,Z1079⟩,⟨(R u40 Z2048 40),(R Z5701 u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3317,Z7009,Z3317,Z3317⟩⟩,⟨⟨(R Z518 u27 27),(R Z4424 u100 100),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1235,(R (R Z5107 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2411,(R Z6363 u28 28),Z2411,Z2411⟩,⟨Z3503,(R Z7167 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z689,(R Z4619 u107 107),Z689,Z689⟩,⟨Z1614,Z5246,Z1614,Z1614⟩,⟨Z2657,(R Z6785 u68 68),Z2657,Z2657⟩,⟨Z3710,Z7351,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z160,Z3983,Z7630,Z160⟩,⟨(R u65 Z843 65),(R Z4844 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1900 117),(R Z5599 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6918,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4183 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1114,(R Z4991 u100 100),Z1114,Z1114⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨Z3353,(R Z7049 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z578,(R (R Z4474 u100 100) u106 106),Z578,Z578⟩,⟨(R u91 Z1374 91),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2449 u107 107),(R (R Z6721 u28 28) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),Z4672,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R Z5272 u106 106),Z1646,Z1646⟩,⟨Z2686,(R Z6811 u68 68),Z2686,Z2686⟩,⟨Z3756,(R Z7413 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,Z7472,(R u1 Z17 1)⟩,⟨Z761,Z4750,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5519 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2865 117),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z287,Z4046,Z7715,Z287⟩,⟨(R Z942 u27 27),Z4876,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5645,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6952,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4246,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z5024 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2320 u46 46),(R Z5794 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,Z7088,Z3428,Z3428⟩⟩,⟨⟨Z626,(R Z4519 u107 107),Z626,Z626⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2521 57),(R Z6747 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z7287 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7524 u28 28),(R u65 Z34 65)⟩,⟨Z790,(R Z4774 u106 106),Z790,Z790⟩,⟨Z1773,(R (R (R Z5542 u93 93) u106 106) u107 107),Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R (R Z6878 u44 44) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4087 u107 107),(R Z7753 u28 28),(R u7 Z314 7)⟩,⟨(R Z992 u28 28),(R Z4914 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2019 71),(R (R Z5673 u100 100) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3258 u125 125),(R Z6988 u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z477,(R (R Z4387 u93 93) u107 107),Z477,Z477⟩,⟨(R u56 Z1197 56),(R (R Z5063 u84 84) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2382 126),(R Z5959 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R Z7134 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4583 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1574 u27 27),(R (R Z5226 u93 93) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2632,(R Z6767 u68 68),Z2632,Z2632⟩,⟨Z3651,Z7330,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R (R Z7593 u28 28) u44 44),(R u65 Z71 65)⟩,⟨Z808,Z4827,Z808,Z808⟩,⟨(R u40 Z1825 40),(R Z5571 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4142 u84 84) u100 100),(R Z7828 u44 44),(R u71 Z331 71)⟩,⟨(R Z1097 u30 30),(R (R Z4969 u93 93) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5712 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7019,Z3322,Z3322⟩⟩,⟨⟨(R u91 Z531 91),(R Z4432 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5114 u84 84) u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2418,(R Z6519 u44 44),Z2418,Z2418⟩,⟨Z3509,Z7176,Z3509,Z3509⟩⟩,⟨⟨Z693,Z4631,Z693,Z693⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5250 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2662 u113 113),(R Z6790 u68 68),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3716,(R (R Z7358 u28 28) u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R Z3996 u93 93),(R Z7639 u44 44),Z164⟩,⟨(R u65 Z854 65),Z4851,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),(R (R Z5608 u106 106) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3103,Z6923,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z368 71),(R Z4199 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),(R Z4995 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2210 u44 44),(R (R Z5754 u106 106) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,(R Z7058 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z585,(R (R Z4478 u100 100) u107 107),Z585,Z585⟩,⟨(R u91 Z1378 91),(R (R Z5136 u84 84) u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2453 u107 107),(R Z6728 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3564,Z7231,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),Z4706,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R Z5280 u107 107),Z1652,Z1652⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6816 u68 68),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3760,Z7421,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7490,(R u65 Z21 65)⟩,⟨Z774,(R (R Z4756 u84 84) u100 100),Z774,Z774⟩,⟨Z1712,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1712,Z1712⟩,⟨(R Z2876 u120 120),(R Z6849 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z291,Z4055,(R Z7735 u28 28),Z291⟩,⟨(R u91 Z961 91),Z4884,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5655 u100 100),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z6964,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z440,(R Z4370 u93 93),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5031,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2328,(R Z5801 u107 107),Z2328,Z2328⟩,⟨Z3437,Z7100,Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),Z4535,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1471 u30 30),(R Z5167 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6751 u68 68),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3617,Z7295,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R Z7530 u28 28),(R u1 Z38 1)⟩,⟨Z796,Z4783,Z796,Z796⟩,⟨Z1788,(R (R Z5549 u93 93) u106 106),Z1788,Z1788⟩,⟨(R u57 Z2944 57),(R Z6882 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4094,(R (R Z7764 u28 28) u44 44),(R u71 Z318 71)⟩,⟨(R Z1046 u53 53),(R Z4923 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 Z2031 40),(R Z5680 u100 100),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z3263 u125 125),(R Z6993 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4403 u93 93),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1210,(R Z5068 u84 84),Z1210,Z1210⟩,⟨(R u126 Z2394 126),(R (R Z6015 u44 44) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3475,Z7146,Z3475,Z3475⟩⟩,⟨⟨Z680,(R Z4591 u107 107),Z680,Z680⟩,⟨(R u91 Z1585 91),(R Z5233 u93 93),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2638,(R Z6772 u68 68),Z2638,Z2638⟩,⟨Z3670,Z7335,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,Z7598,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z4833,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R (R Z5588 u100 100) u106 106),Z1834,Z1834⟩,⟨(R u121 Z3045 121),Z6900,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4155 u84 84) u107 107),Z7852,(R u7 Z335 7)⟩,⟨(R Z1102 u30 30),(R Z4977 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5720 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,Z7026,Z3327,Z3327⟩⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5118 u84 84) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2426,(R Z6713 u68 68),Z2426,Z2426⟩,⟨Z3517,Z7189,Z3517,Z3517⟩⟩,⟨⟨Z700,Z4647,Z700,Z700⟩,⟨Z1635,(R Z5257 u100 100),Z1635,Z1635⟩,⟨(R u56 Z2671 56),(R Z6795 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3733,Z7377,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u100 100),(R Z7649 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u26 Z875 26),Z4858,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u40 Z1925 40),(R Z5615 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3114,Z6929,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z392 1),(R Z4208 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R Z5002 u106 106),Z1129,Z1129⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5761 u106 106),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3380,Z7066,Z3380,Z3380⟩⟩,⟨⟨(R Z594 u68 68),(R Z4483 u100 100),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u91 Z1385 91),(R Z5141 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2481,(R Z6733 u68 68),Z2481,Z2481⟩,⟨Z3570,(R Z7249 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z733 71),(R Z4733 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,Z5290,Z1656,Z1656⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6825 u44 44) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3784,(R Z7440 u44 44),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40097 ok40097)
