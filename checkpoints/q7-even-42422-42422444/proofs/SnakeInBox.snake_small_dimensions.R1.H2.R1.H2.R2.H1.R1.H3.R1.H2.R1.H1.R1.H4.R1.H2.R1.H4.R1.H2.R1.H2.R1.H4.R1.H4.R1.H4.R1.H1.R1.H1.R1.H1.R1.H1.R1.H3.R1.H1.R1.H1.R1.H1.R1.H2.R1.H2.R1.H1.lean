import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 837769590141796392) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 126452293746774) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007699) (lf 747678904554356756) (lf 1007699) (lf 1007699))) (node (node (lf 109960357789828) (lf 1138794) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403964941) (lf 900814489246040108) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 5460866824533992112136) (lf 6510223433) (lf 6510223433)) (node (lf 3227907) (lf 855766399552307222) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 704536) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 868438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 7453223270889304653832) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325))) (node (node (lf 10671579283) (lf 105563585773596) (lf 10671579283) (lf 10671579283)) (node (lf 96114251522628260181950494) (lf 1026922978078392378) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 108203214755541699262988326) (lf 7010429357724455305228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 8191327250706466537534) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138823) (lf 102263909990440) (lf 1138823) (lf 1138823)) (node (lf 56628003282983) (lf 105561572507688) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259986953) (lf 1103489669972656136) (lf 57729259986953) (lf 57729259986953)) (node (lf 958565) (lf 6494001592850987663380) (lf 958565) (lf 958565))) (node (node (lf 80999653353768227677749252) (lf 900825483422728203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 94566456573996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 6272559592575707807752) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 101165405175834) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 102260353220632) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1032298) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051105) (lf 7010528434717234380808) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162431) (lf 891803992664358950) (lf 3162431) (lf 3162431))) (node (node (lf 121506572181645) (lf 7379535384781250838556) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028272) (lf 9150593972437638709312) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498665) (lf 738667307118886924) (lf 57731273498665) (lf 57731273498665)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 136347495612456) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514207752328) (lf 81372115107860) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577781943) (lf 882786897804951572) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 126453166194790) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 828744803935240200) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 118759604551712) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 5772050456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 900819986669961270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 999900281473581064) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 101166881570864) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 900805695837372444) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1117002666804428872) (lf 13356277955) (lf 13356277955)) (node (lf 109412288167125515646877738) (lf 828759097855049740) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553))) (node (node (node (lf 319495) (lf 1106004) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 134702523777060) (lf 5436465227) (lf 5436465227)) (node (lf 1711434936395595868) (lf 999881586956828694) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7600842271574581133446) (lf 109955994943512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967087259) (lf 8191047997842755108872) (lf 14967087259) (lf 14967087259)) (node (lf 3227941) (lf 828755800930730020) (lf 3227941) (lf 3227941))) (node (node (lf 18143619751945) (lf 774704900767809564) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 7379562422871689527354) (lf 12685107357) (lf 12685107357)) (node (lf 130307497435301) (lf 891787499989942280) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 972886383511928902) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 11543085096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 1035951066443415636) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503584176538181550126) (lf 7231799298206673846292) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 900805696441352220) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 864793387331960872) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177416278150) (lf 1035951066711900256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023669) (lf 855765297221861396) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 1106046) (lf 106507) (lf 106507)) (node (lf 11068532859376786292748) (lf 1026915279752036396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839151123) (lf 6124949611188743929864) (lf 5839151123) (lf 5839151123)) (node (lf 3449251) (lf 972859988790345750) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 868376) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 126458870415456) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 8781388844198808289288) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 891813892429758502) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 900825484362317888) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805726941383) (lf 666609716033650700) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 972885277557784644) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 123151745089547) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1026930672914726952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 666609718919331852) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523817079) (lf 747678908983590932) (lf 8523817079) (lf 8523817079))) (node (node (lf 702640716170477700) (lf 1035937874518523976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 12214501430) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 7231790284410349322248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 747687700647411744) (lf 3244303) (lf 3244303))) (node (node (lf 10182728842672787832836) (lf 900825483422728216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 837769592020877366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555735073) (lf 8191120055436793167880) (lf 53332555735073) (lf 53332555735073)) (node (lf 3350935) (lf 8191327237512327004198) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 864776895999770652) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691421873) (lf 1035933475868033088) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738633) (lf 101164465258508) (lf 66527500738633) (lf 66527500738633)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 1008900883859898412) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 1117015860944044072) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328513094792527882) (lf 1103489670777962516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1693419988264583256) (lf 8191264177221939052564) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 8456585227) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 12483280954) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 7453160220494521352200) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293467) (lf 972881979022753824) (lf 3293467) (lf 3293467))) (node (node (lf 100615985488019) (lf 8456405016) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559963) (lf 900819988146356278) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 7453340364479616499720) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 882809992917844030) (lf 3391821) (lf 3391821))) (node (node (lf 14966579355) (lf 85769021194268) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 7315742765) (lf 101164465651724) (lf 7315742765) (lf 7315742765)) (lf 3375485))) (node (node (node (lf 1368199) (lf 704523) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 125355869110316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 1941725) (lf 828752501456273430) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 126450682626072) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 136352864600136) (lf 12953460909) (lf 12953460909)) (node (lf 14966939803) (lf 101164196823048) (lf 14966939803) (lf 14966939803)) (node (lf 3227943) (lf 7453277329477995986980) (lf 3227943) (lf 3227943))) (node (node (lf 10330573015638421454868) (lf 900805692213231644) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 864795044787617948) (lf 8412580091001303466042) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 74773770665992) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 972888582535184458) (lf 3490135) (lf 3490135))) (node (node (lf 2617548835) (lf 12214255656) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1035953265466703956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407076245678) (lf 675621314945531924) (lf 131407076245678) (lf 131407076245678)) (lf 2684551179)))) (node (node (node (node (lf 548883) (lf 1026906483658555403) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1035930175722176552) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 125352782151780) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 972858889278324756) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 1035927979182309430) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 1035922479141011500) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400632900) (lf 7305541231908302716936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 747682203089240090) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701855) (lf 7010510420318724866056) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 999900283486847014) (lf 3408183) (lf 3408183))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 105558888316992) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1108016365720846534) (lf 8781316788803793485836) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3228009) (lf 8781623064364780814404) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597587) (lf 136348770959400) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 123151745450024) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1103489670241091596) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800679) (lf 891813891221798932) (lf 8523800679) (lf 8523800679))) (node (node (lf 385041) (lf 126453166162006) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 12214681654) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 7969660047360073564168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 101166210138144) (lf 3195157) (lf 3195157))) (node (node (lf 10470203538) (lf 1116998268757737496) (lf 10470203538) (lf 10470203538)) (node (lf 136352328261814) (lf 9150422830154240180278) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944727638820388896) (lf 7305703361494888349704) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473729) (lf 792726999885283370) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 9150449837458353291292) (lf 2214846491) (lf 2214846491)) (node (lf 106115624304824) (lf 1026930672914825288) (lf 106115624304824) (lf 106115624304824)) (node (lf 13282128667113555558440) (lf 6493992581253686394892) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 125352782102568) (lf 57727649128457) (lf 57727649128457)) (node (lf 5033730061) (lf 1103472078725873686) (lf 5033730061) (lf 5033730061)) (node (lf 136905708437688) (lf 6125012669280108625942) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433739) (lf 900805692213133336) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 675614717875765256) (lf 66526963769369) (lf 66526963769369)) (node (lf 3473693) (lf 118754235842592) (lf 3473693) (lf 3473693))) (node (node (lf 100066162565254) (lf 1026943867054456856) (lf 100066162565254) (lf 100066162565254)) (node (lf 102816351084699) (lf 1026920777310175286) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930430971973) (lf 7453367386077380771848) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244369) (lf 999903583229689918) (lf 3244369) (lf 3244369))) (node (node (lf 999903581552459926) (lf 8412724189696705167388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235375299) (lf 1035937872572366920) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 909804097522712588) (lf 1941733) (lf 1941733)) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 15301640199) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 11543756844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 134703329247300) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 747680008495218710) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 94563771711512) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 15301640276) (lf 3959873587) (lf 3959873587)) (node (lf 122060556288154) (lf 972852292208558088) (lf 122060556288154) (lf 122060556288154)) (node (lf 3375401) (lf 101166076461092) (lf 3375401) (lf 3375401))) (node (node (lf 10404098780955983101962) (lf 85769020833820) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956091) (lf 8412616119798322495546) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 688168) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 136347898544212) (lf 56630687899719) (lf 56630687899719)) (node (lf 1949872) (lf 6272586620770541846548) (lf 1949872) (lf 1949872)) (lf 1105944)))) (node (node (node (node (lf 1138821) (lf 1105960) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1008911876090232872) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874311) (lf 1103463281693196296) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859763) (lf 7453223277486374420500) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1026922978950807610) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1026915280154820652) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 5534689829625983565832) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 891797393312579610) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 100064014286872) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 15435907174) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 7969741112153366380552) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 855775195645329446) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875817996) (lf 7379517370382741323804) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864796144030826654) (lf 1008911876090413120) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720617126) (lf 6272586616372495335436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391851) (lf 8191327255104513048646) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 8456405032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 1103464382010146836) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798647) (lf 7453340371076686266388) (lf 7986798647) (lf 7986798647))) (node (node (lf 647179) (lf 125351439925259) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 6051207670890045292552) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 972874282441244704) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 1008916274136809496) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 8265006136212335362102) (lf 16644571321) (lf 16644571321)) (node (lf 15101313240) (lf 882806691161735176) (lf 15101313240) (lf 15101313240)) (node (lf 3162439) (lf 8781505956480817807402) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 8265042150715703230492) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1008916274136924232) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 828753600296828940) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 136347898544168) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7315529741) (lf 134701180551200) (lf 7315529741) (lf 7315529741)) (node (lf 1040507) (lf 101165136347158) (lf 1040507) (lf 1040507))) (node (node (lf 1695879) (lf 1116978477548142616) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15034163400) (lf 7231817306008113594376) (lf 15034163400) (lf 15034163400)) (node (lf 3211553) (lf 7969741127546529169444) (lf 3211553) (lf 3211553))) (node (node (lf 48929945346069) (lf 1035953265466703896) (lf 48929945346069) (lf 48929945346069)) (node (lf 846779546229620890) (lf 8486511180285328752694) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280612) (lf 882780300735184904) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375445) (lf 107764488208452) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 8486529180390187106332) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778593349) (lf 126450683002964) (lf 6778593349) (lf 6778593349)) (node (lf 69826438324327) (lf 6124994653782087483412) (lf 69826438324327) (lf 69826438324327)) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 837764094462738476) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 16443179112) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 972878684648833046) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 12482723864) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1032276) (lf 12550824099) (lf 12550824099)) (node (lf 6510321749) (lf 6493992579054663139336) (lf 6510321749) (lf 6510321749)) (node (lf 3244331) (lf 972867686445547556) (lf 3244331) (lf 3244331))) (node (node (lf 102814874558611) (lf 7379472334386467536924) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 102263037788218) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 130854232637544) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1117015860944044118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 693635711844433940) (lf 974947) (lf 974947)) (lf 125351036649483))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 864791188308672552) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 8456585302) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811091) (lf 765693303332274196) (lf 811091) (lf 811091))) (node (node (lf 109960827576454) (lf 16644104312) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941055082509) (lf 900814490588217388) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 5534653800828964536328) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 7969876227838769135638) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 15033171992) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 16643981398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761885) (lf 738665111048454152) (lf 761885) (lf 761885)) (node (lf 3522861) (lf 792724800862027814) (lf 3522861) (lf 3522861))) (node (node (lf 12550660251) (lf 109961632350236) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405495) (lf 1035930177333149754) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 891820483728162884) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204359) (lf 105562444922920) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 109956800512040) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 134699302060040) (lf 48933703852101) (lf 48933703852101)) (node (lf 958549) (lf 828753600833699860) (lf 958549) (lf 958549))) (node (node (lf 86321394720901) (lf 1026926277485690944) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 102266795671606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 6493920521460625080328) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 972878684917268506) (lf 3260685) (lf 3260685))) (node (node (lf 46731190509587) (lf 1035930175722176536) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 16644030584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 7231889363602151653384) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 8781559997477323096102) (lf 3244351) (lf 3244351))) (node (node (lf 846763051944411276) (lf 8264979100320919928860) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028256) (lf 1008911878103760960) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755017) (lf 747674506507845644) (lf 66527500755017) (lf 66527500755017)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 94567328809004) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 8456421416) (lf 57727112241189) (lf 57727112241189)) (node (lf 118760746303624) (lf 1103472078591655956) (lf 118760746303624) (lf 118760746303624)) (node (lf 2039929) (lf 891794095449096212) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1117019160754192486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 7010438362724686807048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 122058139484192) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 123151745450008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751532957909018) (lf 900819986804178998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 101164197412872) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 999900284157935664) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 85767679016988) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 109959619199048) (lf 13624713411) (lf 13624713411)) (node (lf 1941613) (lf 792710507210866700) (lf 1941613) (lf 1941613)) (lf 3539321))) (node (node (node (lf 581639) (lf 688139) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 11543412780) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1103500666968145956) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 82470351667222) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 5771690008) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 125357748158536) (lf 11879702701) (lf 11879702701)) (node (lf 14832722075) (lf 738665108095631368) (lf 14832722075) (lf 14832722075)) (node (lf 3309861) (lf 828759099465662500) (lf 3309861) (lf 3309861))) (node (node (lf 48930482233365) (lf 10469310492) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559213) (lf 864793388674187322) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820260036) (lf 8781541966586139164680) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539285) (lf 108864000032838) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820304) (lf 1026915279751708712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125357748953282) (lf 123152416637012) (lf 125357748953282) (lf 125357748953282)) (node (lf 110621361574202983892762670) (lf 675621313334919188) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 85767544340491) (lf 286731) (lf 286731)) (node (lf 10773096719422698307588) (lf 900822184887795752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 1035951068054077536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007267) (lf 891794094777696276) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 1032203) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 94565114216492) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 3514795) (lf 972859989864153110) (lf 3514795) (lf 3514795))) (node (node (lf 3422773267) (lf 16643981336) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091751) (lf 15033253984) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 6272640657369000624136) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 8412616123096857378880) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941351) (lf 7969660049559096819724) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 107759119499332) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 125353654517800) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1035937872303685672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 134699569905676) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 7969786154746709934100) (lf 8121147495) (lf 8121147495))) (node (node (lf 774698310208405636) (lf 1117002667811340360) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 12214517814) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 792723697592205344) (lf 3260687) (lf 3260687))) (node (node (lf 83418980732527781374738436) (lf 105558753935384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 765686710423339016) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 972868785957175334) (lf 3375425) (lf 3375425))) (node (node (lf 8117414155484147122316) (lf 864776896133988380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 1116998269160849472) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738601) (lf 855760899175350284) (lf 66527500738601) (lf 66527500738601)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 123153758814248) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263322349706) (lf 134700107169812) (lf 113263322349706) (lf 113263322349706)) (node (lf 1693419988130267224) (lf 81370840432660) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433745) (lf 9329164394) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 675614716265152520) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326235) (lf 999903577189629984) (lf 3326235) (lf 3326235))) (node (node (lf 819742003734659206) (lf 123151745466392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 9150485880549023481910) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 8191210127429340741640) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 891817192172601406) (lf 3457357) (lf 3457357))) (node (node (lf 12819095703) (lf 1116978477548601372) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 8486529204579442917448) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 972878683977744396) (lf 893029) (lf 893029)) (lf 3391869))) (node (node (node (lf 1630343) (lf 1138774) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 126455380754476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 101166210834470) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 828753600967917590) (lf 1941693) (lf 1941693))) (node (node (lf 2214731785) (lf 136347495235608) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 13422805064) (lf 11879686289) (lf 11879686289)) (node (lf 14161633435) (lf 855758700152094728) (lf 14161633435) (lf 14161633435)) (node (lf 3260711) (lf 792723701350400036) (lf 3260711) (lf 3260711))) (node (node (lf 10330573015638421438472) (lf 1008892084880736284) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564735) (lf 8486367067296275890234) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 8191327221019652587528) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211615) (lf 111063023288394) (lf 3211615) (lf 3211615))) (node (node (lf 2885984291) (lf 12482723880) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 125352782102612) (lf 125357547602052) (lf 125357547602052)) (node (lf 1949932) (lf 693635708623208468) (lf 1949932) (lf 1949932)) (lf 94560952975371)))) (node (node (node (node (lf 548899) (lf 1026906486276390940) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 1116994970222805032) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 126452293779558) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 999880487445200916) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 100064887128118) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 7453115184498247565320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 765696601867157530) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 900819985864507416) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 15301689444) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913153249393488019486) (lf 7305658325498614562824) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424567) (lf 101166210678822) (lf 3424567) (lf 3424567))) (node (node (lf 51129237069837) (lf 10470015004) (lf 51129237069837) (lf 51129237069837)) (node (lf 864796144299327662) (lf 1008911876090396736) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1108016365720846502) (lf 828744804203675660) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309929) (lf 8781560015069509140550) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 9060728872) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 125351037141032) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 1103492968776024076) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800663) (lf 101165002522644) (lf 8523800663) (lf 8523800663))) (node (node (lf 647185) (lf 7114244107) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 8191020976244990836744) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227925) (lf 91264834125856) (lf 3227925) (lf 3227925))) (node (node (lf 10000416900) (lf 105561572507672) (lf 10000416900) (lf 10000416900)) (node (lf 136352328261814) (lf 7379562420672666271798) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709958095064) (lf 7969786148149640167432) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506497) (lf 972878685991010346) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 864776898818342940) (lf 2214846487) (lf 2214846487)) (node (lf 106115624304816) (lf 1035937872303784008) (lf 106115624304816) (lf 106115624304816)) (node (lf 13282196222757367775272) (lf 828752500785184780) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 12482723851) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 126450951569448) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7315529797) (lf 134702523662358) (lf 7315529797) (lf 7315529797)) (node (lf 1121531563521802424) (lf 7010456384819777716246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 85767544340504) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 693629111553441800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 6494001601647080685604) (lf 3490077) (lf 3490077))) (node (node (lf 819742003734659206) (lf 1035951066443415576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 1035927976699134006) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 59930430971941) (lf 882780299124572168) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260753) (lf 104465953521726) (lf 3260753) (lf 3260753))) (node (node (lf 35736342749209) (lf 8486511165991677591580) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 1117002667207360584) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 8191327223218675843084) (lf 1941677) (lf 1941677)) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 15301927012) (lf 40134926082057) (lf 40134926082057)) (node (lf 783720904639398026) (lf 7379517379178834346028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 16443179088) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529118) (lf 7969786155846221561878) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436088337) (lf 1035922479140667416) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 15435874388) (lf 12550856883) (lf 12550856883)) (node (lf 120960373571738) (lf 999873890375434248) (lf 120960373571738) (lf 120960373571738)) (node (lf 3408169) (lf 882795693897973796) (lf 3408169) (lf 3408169))) (node (node (lf 10404224882845128286218) (lf 1116978477548240924) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356211759) (lf 900822188511789114) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342687) (lf 118759604682840) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 704552) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1026943867054456918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1933488) (lf 7010456383720266088468) (lf 1933488) (lf 1933488)) (lf 1138712)))) (node (node (node (node (lf 1204357) (lf 327691) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1026926274868150312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1103472077786349576) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 738671708118220820) (lf 1728691) (lf 1728691))) (node (node (lf 1946296333) (lf 1035930178205564986) (lf 1946296333) (lf 1946296333)) (node (lf 130304007577741) (lf 1026915281496997932) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 5682263782215928414216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 972862187813208090) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 864793387331960856) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 136354877866086) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 8191102041038283653128) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 7969876236634862157862) (lf 3440955) (lf 3440955))) (node (node (lf 10478164980977407000588) (lf 8264961085922410414108) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 860289795624386718) (lf 1116998268757917760) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 972886378143219782) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 123151745466408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 1103466581033435156) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986667575) (lf 7305793440084505690132) (lf 7986667575) (lf 7986667575))) (node (node (lf 385031) (lf 1117018061242564708) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 12482936890) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 6124994647185017716744) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 104465953177632) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 1035937872303685656) (lf 30238247673875) (lf 30238247673875)) (node (lf 1531963) (lf 8412580088802280210486) (lf 1531963) (lf 1531963)) (node (lf 15101296856) (lf 891813890416492552) (lf 15101296856) (lf 15101296856)) (node (lf 3211591) (lf 909820590197129258) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 8412616103305648078876) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1026930672914841672) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609034) (lf 7010510422517748121612) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 12886040640) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479628) (lf 16443179040) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1007723) (lf 855766396733489174) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 85770362912792) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 12885934144) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644833497) (lf 7305604282303086018568) (lf 16644833497) (lf 16644833497)) (node (lf 3244321) (lf 8191102056431446442020) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 125352782102552) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 1026920779055136822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076771388835266596) (lf 7453376393276635529224) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 972885284000301124) (lf 3391829) (lf 3391829))) (node (node (lf 35736342700049) (lf 1026906485403975708) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 7114244180) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 6272568606372032331796) (lf 69826438324303) (lf 69826438324303)) (lf 3408255))) (node (node (node (lf 79791760605869320014209030) (lf 15436177510) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 8486340038001930223660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 134702925938750) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 101165136936982) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 12885426200) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 15033172054) (lf 12550824083) (lf 12550824083)) (node (lf 794717) (lf 828752500516749320) (lf 794717) (lf 794717)) (node (lf 3260715) (lf 999889284209819684) (lf 3260715) (lf 3260715))) (node (node (lf 10537361555) (lf 8486276978811053899804) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705591) (lf 102263037804602) (lf 69823216705591) (lf 69823216705591)) (node (lf 65427854647335) (lf 6272559594774731063308) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490145) (lf 7969876249829001691198) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 868392) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1035953265466703958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 7969687075554907602964) (lf 974931) (lf 974931)) (lf 126453166161944))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 900819985864507432) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8486529217773582450784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 792714901499150356) (lf 811059) (lf 811059))) (node (node (lf 109960827576452) (lf 16643981323) (lf 109960827576452) (lf 109960827576452)) (node (lf 11068262641749675245580) (lf 94563772039212) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 882787997316579350) (lf 3260675) (lf 3260675))) (node (node (lf 3422724115) (lf 15301640216) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 1032278) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843421) (lf 8191093033839028895752) (lf 1843421) (lf 1843421)) (node (lf 3178801) (lf 855785095410728998) (lf 3178801) (lf 3178801))) (node (node (lf 12550627475) (lf 10469670940) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 1116994970625966138) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 7969885260326791331908) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 109960223064104) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 109956934729768) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 666609718516678668) (lf 57729796874309) (lf 57729796874309)) (node (lf 2040053) (lf 7010510426915794632724) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 1035933476740448320) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 828743704423596040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 101165405372442) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 102261695397912) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7379535399074901999670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 7305676339897124077576) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 972868784883367974) (lf 3277119) (lf 3277119))) (node (node (lf 990878240020267148) (lf 837755299711893532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047604256) (lf 8486529200181396406336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500754985) (lf 765688905285763084) (lf 66527500754985) (lf 66527500754985)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 94567328825388) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1026943867054456872) (lf 26940786663433) (lf 26940786663433)) (node (lf 118760746287240) (lf 134702523645972) (lf 118760746287240) (lf 118760746287240)) (node (lf 13872496543863466164312) (lf 891794097059708948) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187979) (lf 126453166358630) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 12483117114) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 7231799291609604079624) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 12348882976) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279848181766) (lf 126450682986520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11585104751532957843482) (lf 8265042165009354391606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504023779) (lf 7231979435594699227144) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 101166881767472) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 1008892084881096732) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8412724213885960978504) (lf 14161584323) (lf 14161584323)) (node (lf 7315742821) (lf 882806691430170636) (lf 7315742821) (lf 7315742821)) (lf 3187075))) (node (node (node (lf 1122439) (lf 1138772) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 11543429164) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 134701181108260) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 6125057705276382412822) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 123151745089560) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 126457259802696) (lf 12953460911) (lf 12953460911)) (node (lf 14967005387) (lf 747672307484590088) (lf 14967005387) (lf 14967005387)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 819740897712603164) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 864793388808405050) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820260004) (lf 8191264170624869285896) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359063) (lf 1071965575314260038) (lf 3359063) (lf 3359063))) (node (node (lf 87046201075363972919787536) (lf 1035922479140667432) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 109964384813188) (lf 1117015860944044116) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911055) (lf 7969669061156398088212) (lf 16040911055) (lf 16040911055)) (lf 85771235328024)))) (node (node (node (node (lf 548875) (lf 85771235786780) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 102260219002920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1035953265735155812) (lf 1646665) (lf 1646665)) (node (lf 2007251) (lf 909808493555613716) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 1138814) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1116987273641623596) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 3547567) (lf 8781623039076013375510) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 1032216) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 6494001586253917896712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326257) (lf 101166210482214) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 8486403099391829803072) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 8191327254005001420868) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 109959619084328) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259970569) (lf 1103472078054785036) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147479) (lf 792714905257377812) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907479523466) (lf 1117002668079775816) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 7453151213295266594824) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 90166933094432) (lf 3293455) (lf 3293455))) (node (node (lf 85771907383428) (lf 105558888153112) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 8412553067204515938358) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600517712) (lf 828759097586614280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 999890383721447462) (lf 3408193) (lf 3408193))) (node (node (lf 990895282651824268) (lf 8265006121918684200988) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557171377) (lf 109956934828104) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139051561) (lf 891789696731185164) (lf 57731139051561) (lf 57731139051561)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 94567329153068) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 1035953265466703912) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436432453) (lf 972858891627593748) (lf 5436432453) (lf 5436432453)) (node (lf 136905775325369) (lf 972858890352525332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 85764591550488) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 12885590080) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 7969669054559328321544) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 104460584468512) (lf 3391773) (lf 3391773))) (node (node (lf 86871553228934) (lf 125351037157400) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 900819989488533558) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 8781505937789120135176) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 104465953325118) (lf 3490125) (lf 3490125))) (node (node (lf 14966579351) (lf 85770363371548) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 7315693613) (lf 101164465848332) (lf 7315693613) (lf 7315693613)) (lf 3416479))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 11543593004) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 134701315325990) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 7010510428015306260502) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 8456044568) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 704596) (lf 12953460881) (lf 12953460881)) (node (lf 122060556353738) (lf 891787497707929608) (lf 122060556353738) (lf 122060556353738)) (node (lf 3309863) (lf 855785095276511268) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1026906483658653724) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 9150449853951027707962) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 972852293282758664) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 118759604551760) (lf 3244383) (lf 3244383))) (node (node (lf 2886000675) (lf 12885426216) (lf 2886000675) (lf 2886000675)) (node (lf 125357748953220) (lf 126452293746772) (lf 125357748953220) (lf 125357748953220)) (node (lf 15973843120) (lf 6051225691885624573972) (lf 15973843120) (lf 15973843120)) (lf 94567328481304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769020735499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 102263037575208) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 1117019159881777254) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 81370840039444) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 100064014286859) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 1008900881645305900) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726246480931749908) (lf 8190984947447971807240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227913) (lf 792718200034033690) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 100061195714584) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 136354743648356) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382309134366) (lf 7453232278088559411208) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 1116998268757901376) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1071983720075411622) (lf 6051225687487578062860) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342697) (lf 972886377069412422) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7158066364012550996100) (lf 8456044555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 126450682986536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 134699570298892) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800631) (lf 972878684514615316) (lf 8523800631) (lf 8523800631))) (node (node (lf 253963) (lf 123152416636939) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 12214845494) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 666607518621007880) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 91266444738592) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 109956800512024) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 864791189650931766) (lf 16644513974) (lf 16644513974)) (node (lf 123709958095064) (lf 792708308187611144) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 101166479114282) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 900805693018800156) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 1117002666804412488) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196222757233557544) (lf 738667311682322444) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 13221601413) (lf 13221601413)) (node (lf 10920940888539839889416) (lf 126452293746728) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436383245) (lf 134700241584150) (lf 5436383245) (lf 5436383245)) (node (lf 1121531563521802424) (lf 8191048005539336503318) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 85767678558232) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930377) (lf 6272586614173472079880) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522845) (lf 828753601907441700) (lf 3522845) (lf 3522845))) (node (node (lf 18143619768341) (lf 1117015860944044056) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221082) (lf 100064014532662) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731139018789) (lf 7969876220142187741192) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293521) (lf 891820490707484740) (lf 3293521) (lf 3293521))) (node (node (lf 35736342732825) (lf 9150593952646429409308) (lf 35736342732825) (lf 35736342732825)) (node (lf 5704818755) (lf 123151745466452) (lf 5704818755) (lf 5704818755)) (node (lf 15906676909) (lf 5682272796012252938260) (lf 15906676909) (lf 15906676909)) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 15301640203) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837765199746654346) (lf 8264961094718503436332) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 134704671424600) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 882806692101259286) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 1116987273641295896) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 868436) (lf 12282388643) (lf 12282388643)) (node (lf 122059885199514) (lf 74773770272776) (lf 122059885199514) (lf 122059885199514)) (node (lf 3457321) (lf 90166933454884) (lf 3457321) (lf 3457321))) (node (node (lf 10404224882845061103626) (lf 85770363011100) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 102260353433658) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808365639) (lf 666609712812425228) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375457) (lf 1071975470918910040) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 15033172008) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1035951066443415638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958563) (lf 7305604288900155785236) (lf 958563) (lf 958563)) (lf 109960223064088)))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1035933474257109032) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 134702523547656) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108019663920054450) (lf 7969732111551181389844) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1946263557) (lf 102261695397899) (lf 1946263557) (lf 1946263557)) (node (lf 6936768500368374268044) (lf 1035922479409578028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 666607513789169672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 6493992588950267789338) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 900822184887795736) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 15436071014) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 747672311913824264) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 7453376409769309945894) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 819740902544556060) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 105561572687936) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 7305604284502109274124) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 118754235842640) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 11543863340) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 125351037157416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 693635714730115092) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130791) (lf 7453367392674450538516) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 125352782102539) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 12482953274) (lf 7449600047) (lf 7449600047)) (node (lf 48934106505241) (lf 6272568599774962565128) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 107764488110112) (lf 3326231) (lf 3326231))) (node (node (lf 30238650343447) (lf 1117002666804314136) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 8486367065097252634678) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 101164197216264) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 855785096081817648) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 8486403079600620503068) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1035937872303800392) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609002) (lf 747674510937079820) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 102266124582956) (lf 58827026571307) (lf 58827026571307)) (node (lf 12249124504285399777292) (lf 134703328296992) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1007675) (lf 82468741054486) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 327704) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 13422461000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16644776136) (lf 7453178234893030866952) (lf 16644776136) (lf 16644776136)) (node (lf 3277089) (lf 747687705076613156) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233367) (lf 126452293746712) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559227) (lf 1035927978309894198) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076773038304034852) (lf 891787498379329544) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424597) (lf 107764488405060) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 1035913684658733084) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778691653) (lf 136347495612500) (lf 6778691653) (lf 6778691653)) (node (lf 13503516619794991923246) (lf 828744804740546580) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441023))) (node (node (node (lf 79174032212100) (lf 868359) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 837764095804915756) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 134703328395332) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 7305766419586253045782) (lf 3195139) (lf 3195139))) (node (node (lf 96766755176584) (lf 13422362648) (lf 96766755176584) (lf 96766755176584)) (node (lf 1499191) (lf 15301640278) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 7010501413119470108680) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 828755801064947750) (lf 3309867) (lf 3309867))) (node (node (lf 12550643867) (lf 100066027552796) (lf 12550643867) (lf 12550643867)) (node (lf 96111964126363120197550110) (lf 8486529196882861523002) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 972881979022901310) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 16643981352) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 125352782102614) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 693635713455046676) (lf 974899) (lf 974899)) (lf 9329164312))))) (node (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 100064014286888) (lf 55528088969251) (lf 55528088969251)) (node (lf 1035937878814244998) (lf 1026943868799320160) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 111830139851395718072385586) (lf 101165002129428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1138699) (lf 16644137080) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1008900880974118956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 630578716770140168) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7969885235038023893014) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 15435874328) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091763) (lf 125359358771296) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810589) (lf 738665112659066888) (lf 1810589) (lf 1810589)) (node (lf 3211569) (lf 882806693175001126) (lf 3211569) (lf 3211569))) (node (node (lf 6862900449933387776138) (lf 10469687324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 900825484228100160) (lf 106115691405471) (lf 106115691405471)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 891820485338775620) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 109960491499560) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1008916274136809512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 1103463281961631756) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 7969741118750436147220) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 109960223178824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 109963377180726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 7010429355525432049672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 8191210137324945391642) (lf 3211535) (lf 3211535))) (node (node (lf 46731190509573) (lf 102263037575192) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 837769591886659638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 7453250292487068925960) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 91266445082662) (lf 3309887) (lf 3309887))) (node (node (lf 990895282651873428) (lf 837755301054070812) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926222913568) (lf 1026926276613275712) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273269289) (lf 792710503452639244) (lf 57731273269289) (lf 57731273269289)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 1008900880973791243) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 1035951066443415592) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583272) (lf 909808493958610964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187975) (lf 136348770959466) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 7305586267904576503816) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 104458973855776) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 136347495596056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559979) (lf 8412616117599299239990) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789635) (lf 7305766411889671651336) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 891809490222497840) (lf 3342667) (lf 3342667))) (node (node (lf 12819095707) (lf 1035913683047972892) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8486511190180933402696) (lf 15235326147) (lf 15235326147)) (node (lf 893035) (lf 909828289194442764) (lf 893035) (lf 893035)) (lf 3219847))) (node (node (node (lf 1237127) (lf 1106006) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 123156845821996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 101166210785318) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 6493992586751244533782) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 125351036780568) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 13422641224) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005339) (lf 792708304429383688) (lf 14967005339) (lf 14967005339)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233353) (lf 864776894657396764) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684992669) (lf 8265006138411358617658) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 972852292208951304) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408215) (lf 111063023091786) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 94565113888808) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 123153758814292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911023) (lf 8191029990041315360788) (lf 16040911023) (lf 16040911023)) (lf 9060024344)))) (node (node (node (node (lf 286739) (lf 85767678558219) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1026922976333217832) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 1035953267077333092) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007219) (lf 81369229426708) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 900819990092513334) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1008900880974135340) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7010393326728413020168) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 738675003700281370) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 837769590141796376) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 15033417824) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001951) (lf 828753600028393480) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 972878685722574886) (lf 3359031) (lf 3359031))) (node (node (lf 51129505521691) (lf 10469851164) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911309471) (lf 900825487046672448) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 666609717644263436) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 972885278631592004) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 136348502523944) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 5772050472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 134702523580428) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147447) (lf 882806691967041556) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907278172292) (lf 125351037141003) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 666607517010395144) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 792724797103849504) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 1035933474257109016) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 8486340043499488362550) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738600517664) (lf 7010555456314998652936) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440961) (lf 828759099868315690) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 8486367050803601473564) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 1008916274136907848) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500509225) (lf 972854491231813644) (lf 66527500509225) (lf 66527500509225)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 125351439925288) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436432397) (lf 134700107366420) (lf 5436432397) (lf 5436432397)) (node (lf 136905708437720) (lf 693636808134836246) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302667) (lf 10469212184) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 12885606464) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 8191029983444245594120) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 107759119400992) (lf 3440925) (lf 3440925))) (node (node (lf 100065692762246) (lf 136347495612440) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 1008906378532257846) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 972881985465417790) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 1026906483659030556) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1026930674659786824) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 855760901994168332) (lf 892973) (lf 892973)) (lf 3441021))) (node (node (node (lf 40133852209157) (lf 15033524320) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431523) (lf 136350985551916) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 134702926594110) (lf 6375989319) (lf 6375989319)) (node (lf 134156258083004) (lf 7969741119849947774998) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 5435957257) (lf 11543085080) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 15033172052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060556353690) (lf 74772159660040) (lf 122060556353690) (lf 122060556353690)) (node (lf 3326247) (lf 882806693040783396) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 1035913683047612444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 900822185693216826) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 999873891047030792) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 12348883024) (lf 3277151) (lf 3277151))) (node (node (lf 3422871587) (lf 13422362664) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 8456585300) (lf 1630279) (lf 1630279)) (node (lf 15973843120) (lf 6125012668180596998164) (lf 15973843120) (lf 15973843120)) (lf 196615)))) (node (node (node (node (lf 1106053) (lf 94567328481320) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 900825483422728232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 136347898544234) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859795) (lf 7231862348601457147924) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 900822189384204346) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 8486529189186280128556) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400518164) (lf 630578721601978376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260681) (lf 855768595756744730) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 1116992771199516696) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 15301853284) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 747672310303211528) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 7969849215037097885734) (lf 3359035) (lf 3359035))) (node (node (lf 85837127537679366701088780) (lf 7084369465202851627036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 864796144299262110) (lf 105561572671552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108012517094375590) (lf 6125012663782550487052) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359083) (lf 108858631127110) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 9329164328) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 136347495596072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 1103503963892465676) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 101165002719252) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 1117015860944044039) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 675614713043927048) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 101166881308704) (lf 3227927) (lf 3227927))) (node (node (lf 10470203524) (lf 109956934729752) (lf 10470203524) (lf 10470203524)) (node (lf 136352328261814) (lf 864791189785149494) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101313244) (lf 855785093397463048) (lf 15101313244) (lf 15101313244)) (node (lf 3547567) (lf 855777393057972266) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 900805693153017884) (lf 6375612447) (lf 6375612447)) (node (lf 106115490054320) (lf 109959619182664) (lf 106115490054320) (lf 106115490054320)) (node (lf 59930564976683) (lf 6494001588452941152268) (lf 59930564976683) (lf 59930564976683)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331929608) (lf 8456585256) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6241787917) (lf 134702523695130) (lf 6241787917) (lf 6241787917)) (node (lf 136905573990584) (lf 747680004065984534) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433735) (lf 1035913683047514136) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 12885770304) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007624) (lf 7010456377123196321800) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178785) (lf 747687703466000420) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 123153758814232) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844155546) (lf 100064014549046) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304280644) (lf 8191237149027105013768) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342673) (lf 909834889216999492) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 1008892086894460956) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704851525) (lf 125351037157460) (lf 5704851525) (lf 5704851525)) (node (lf 1957999) (lf 675621310113693716) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 15301959780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 7379535393577343860780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 118759604838488) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902398014) (lf 101165136740374) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731940489) (lf 12214255640) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 16643981396) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 8191327236412815376420) (lf 3195179) (lf 3195179))) (node (node (lf 10671595675) (lf 94568469331996) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956063) (lf 102261695610938) (lf 69823350956063) (lf 69823350956063)) (node (lf 56631493189671) (lf 6051198665889813790732) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408225) (lf 122058139566174) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 123152416637014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007735) (lf 7453178241490100633620) (lf 1007735) (lf 1007735)) (lf 9060384792)))) (node (node (node (node (lf 1597573) (lf 100059182333963) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 855758703843328008) (lf 48933166964745) (lf 48933166964745)) (node (lf 991349) (lf 6272640663966070390804) (lf 991349) (lf 991349))) (node (node (lf 3020136461) (lf 102263910383674) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641470535) (lf 6124985639985762959368) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 102260219002904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 16643981418) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690051161) (lf 8781397851398063046664) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506491) (lf 7969885243834116915238) (lf 3506491) (lf 3506491))) (node (node (lf 103914386137229) (lf 7084387479601361141788) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273498697) (lf 7969687071156861091852) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506539) (lf 999917871512141912) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 837764098019508268) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 126450683002920) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746303684) (lf 134700106776596) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712130743) (lf 882786896194338836) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 125353654730852) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 123157785346106) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 6493929528659879837704) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 12348686368) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 109959619084312) (lf 47832447000599) (lf 47832447000599)) (node (lf 32439015923739) (lf 9150449851752004452406) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 972878683709308936) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 891813893100847152) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 9150485866255372320796) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 109958277021768) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261412394) (lf 828755799320117260) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473785))) (node (node (node (lf 188423) (lf 13422362635) (lf 188423) (lf 188423)) (node (lf 58826892337187) (lf 105564659515436) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695823) (lf 16442523680) (lf 1695823) (lf 1695823)) (node (lf 893021) (lf 972859988789952534) (lf 893021) (lf 893021))) (node (node (lf 1695919) (lf 105557411561496) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 13422477384) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007624) (lf 693629114774667272) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326241) (lf 6494019616045590200356) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346057) (lf 8456585240) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107373) (lf 1116992771602710582) (lf 12685107373) (lf 12685107373)) (node (lf 125909316706469) (lf 7969885227341442498568) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 108863999836230) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 85770363551772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 1026943867054456916) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503584176538449985582) (lf 7010438369321756573716) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473791))) (node (node (node (lf 900799099506311300) (lf 868363) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 134703328591940) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 8191210135125922136086) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 688152) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 15435874390) (lf 34638307581975) (lf 34638307581975)) (node (lf 761941) (lf 7305649318299359805448) (lf 761941) (lf 761941)) (node (lf 3391789) (lf 765703203097755686) (lf 3391789) (lf 3391789))) (node (node (lf 102815008776339) (lf 102265050841116) (lf 102815008776339) (lf 102815008776339)) (node (lf 96114251527134608588390430) (lf 1026922976736215098) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 108203214782563847118798886) (lf 828743704692031500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 999903577189777470) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 1032232) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1117019159478976598) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007715) (lf 738671705165398036) (lf 1007715) (lf 1007715)) (lf 85771235426332))))))
set_option maxRecDepth 524288 in
private def p31048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174061805d0d521ed435b90e50281442639c8690a20f1b0c39d5105877e43a2372c6e50185440e159903a9f73140c7dc47c78e761d163e38744a203025415f80e08d4b017406186a50f8a1a4403c800521bd43fe17580e0a0db030c8368142a1fb0c6c1cd4fbf9f7e120a87dc06905820382867c2cf219d43e603d908503c943de17f86ec8d5b030c35687710f4e1782879c46100ba0efc87950f580ba43ce20d83f4a1e3030c354869500f11abe35780c2a1df19c41c050ed80ba056c0a150eb873a0bba874c5b9089102a606480cf0151439e1b681dea1cb0bf411a50e38a4e3ef2341c05d0d0542960ad90a4a1c31a9406150df843a08a23d7c7cd0f5e181a500c3711401437628e8482a1b7015c09650d980ba090401e8074a1af0ba41d950d5867a0df2869c6950e1143460ad80eb048a0ab437650cf8b1a17a2866c05d007e10b403b50cb873e0b7a839c5270905412e33885e08ddb017482a87710dda089c00780052095415602e86990d7641ca372c6e504591c963d287248cfb005406190550cf91bf63b886fca0af025482b50c9821a4312863c2c50bd1053e033814ea18b019c0e6814ca18707d415150c1821a40fa3a1c7290e8542fe0fa82128d4f1a9c0614fbd8186120c7de86a4a17b0b142f5469380760174075818b00ee1a4c09450bba1420e9a85cc30b0765417e0f9905ea16f190c19a414b80ce072c0a550b380ba039485950b58c860ce2859c0a100ee1a5435050b182120502133c33d04cd40be034902ea15f071c1618396a15b023413350918c3e4242855c2d7074d42a61b883a0a14f1f6c38cc7cd0e31429602e80eb0366077c0a0906f0db53f8e032804b1fc5428e07c829905dd41de04880f9053241da850c7bb0e5d427e4848af5213b04944c7509b858208d284cc647212f19843dc87cd0f951bd63d586f4a12b032406a9070a127019c086814e8d171a2c3b0502f858240ba3bcc7790a5d42463148646a01b175c2f64717a01a1c5a3ddc7bd0f75423e35680c2a11b1da43be87e08eb71f343ad472b87421cac38b46778c66143433b47d785e20dec1a146b18fb21f5c80f46938d621f1c349503f80ce072c81f508b8f6a1ba2844c1cb210f0c340a850858db61a563da869482a3019c0a8508380be030c83681468e0f1f6438b40ab812202aa37bc6f70e0e0b6a34fc7c70d3d420681b82da9f73181c3308fb90f5941fe3478676a0fb187c347901ea0ef014c053506b8dce419e3e386f68dcb41ac374468780c241da33dc6e50dda19ec34386910e82419a39ec6a901851a0e06186a50d5219ec34186910e7a419e8338078a0f7030c1fa86a920f31ed439e507783da08a283ac3bf09420fea839c07500060502383c7c70e0d41c6025807ca0d341a4061506f8f6a1ada836c6b720d71ed435450698d563f4c0a0470b8d0e1c2a833c00707e941962ec8a6a8d6b1f1435a467f80be19fa831c05f007a03ac0ad906180ea40d606190350d21417e1668069061608d2363c7a50d8d417604880a8a08f411c372505b8372050282cc7c50dc91b0e3e386c2a0af07d413b47398f8a1ce282ac7c70d4d414e36b81e0a0a30324177467f8212030c353867f0d8605c2827c0f700f94136086814a8d731ae43d286eaa097050403a90498d6a411e3e28690a08b1b643e386b0a0871a1c37650418fb61e663e68798a07f0c340a5421d8dda030c34386ac842b085400e821ca07b10f4040503b83da089a81cc2d9206f030c38290358f8a1a92819c0c901960e6a818c069059a40be0f9823481030194040502d8a1614da815c6290cea3eac322502980d60f042035027803e409601982129f5b18c433a868f8fae1a3c3e4c7c90cc10e563148fac87270e5406d83928e2b03741cb468d8d1a1c52811c1fd03fe1872345c68b0f81408627e81d70a5d407e31490068d131eec344872f0741407631b83f10949406e06f851aa03318fc312832d0ca5405e804852ea02b07e401a472b8d1e1caa809c1f500a6085a808c6350ced403e0ee83a2a01b1a3c39583a2a0171cac387c7d90e1d40263ad87cd0eed401e32c86768c93187c3245005827e0c0a3d8c7b10c0d1d763de875ca00701cc25e8ccca0030eac2f8464f8c4a193a7ffc6890e260c0a7fec4a51ff71d643b2c7d90ec93fe61aa835705f209ca7fbc2ed05ca03827fac3650cdd3fce16482709fe30b1c1394fef8a5a1de63dd87bd0ef13fb631184af090e12427f5c01b00620f927f4c05907d93f9e1aa8359012a07d41648272852307d414882709fcb01947f1c0fb00f93f867f08d670832357a7f0cfd71ad210746ae4fdf825a00bc10c4fdd85b61b943e287049fb70d7c1ac47218f8a1c827ecc3630cdd3f5e21784171ac1100e03584029fab1cfc7e9c7a50d713f4606980d900693f3e33087830f7a1f3a0fcc1f703f218727e6c06b08ea100a7e5c06b0c9e18f42054fc98bd617cc1628fc788fe038232ac63d0ca93f16032807c8caf135432b4fc38c4a195a7e0c06501f601fa7dfc7391f7b1f143a74fbb8cc20e843e587cd0e593ee63ec87c89f6f0b2c13a4fb58c3e191c2ac8fb38f721e063e687809f63198438087ab0fa13ebe2c68fa09f5b191c33a8fab8f6e3ea63ec87d69f4f187c31684bf0c913e9630f862f0c913e8e32e82f106da0d027d0c1fb058e08f2322c61f0c89) (ReplayFast.packedGroup 6 0x465e047846d0ef9465600d82129d4f0f0421b84029cff015482e4e559caa06e473f4e559caa394c0e08ea69cab06fc0dd81c31ca939fe0de81bb1cfd464e1df842123230fd4884d10900f1463e02f84a108d63f540a3518d8082017c073918d0f9a1ad434e518d832a02821bec2af073e0df28c5c6270431462601f80ed04a210b403c5187855e0e7c847872706f9461628481aca30700fc20a83f52303442403b517f838a04540c3517d8ade177234fc0a10d3e07828bdc1bf05fe05028bcc055015545de2c185890c3945d633585eaa2e7413c0d1517189aa0ce21e5c3cd07961872823d047045142c617f90b10d72089a8b7c3c707c945b60f490d9208e089a8b5c4650ef945a6017812ca2cf0eb43375165886201dc8b1c69b0eae120a8b0c0510155457e0e582c307560c341c8515d872e0e641b09156a25f0acc0f6808d00c21cf4847908b0dfa44ba8adc2c505dd456615b873ca2ab03e40299154a2af0bcc1ac4387870e03828aac2990155454e0e78fc6a2a315b420246d9829a00c4201469f8d3e1b628a7c22900260fd28a6c31d062e18728a5c47b0815452615685710bb93f1e1688fc6a28f11ec2045145839641f28a1d08503c145061e0913f88f6100a89ec52b03c144ee1e08402a2730f041f251378c4a19ba89ac66b0be53f7615685711fba08a2829c4a1028d123e3be90528257123c09551338782102a898c025042544be113826b05fa0cec1c8512d8e160b7a895c56d0815445e029905ca22b01347e251058ae643e61dd83f4a1eb012482e50ed85a20a8623e80e0853b0a84335829ca1d30b441cc50e19f9e156a303c7690c0d437e0e58150a1a31ad482d50cb8cc21cd41d143c7878e0f1430e46f7837a1df2370c0752092416a134c2ab04f607ac37b82688417082c37086f8a167012c7e2507f821a42540a6507d821a053283ac15b20b50ca602980aa86430c8430a83288d5301a4354504b88e6412a33fc1bd0cfd41ce02e90f8a0e3018486f46e580c21b92831c65920fd19ee031867aa05706cc831501180c2445a133c08d04cd3f7e23290729faf0abc8654fcb811e43a23ecc08f220911ae23590748d27040c34947d78cb241f23eac08921650e5632c83948fa718947e547d180ae3f7a3e6c1b322291f2e0d990ec8f8b06cc86847bd88c643d23dac65d0fad1ec632c902a8f57196480847a988623f5a32bc6250cad01e602e807880eb017403a407780ba01da03dc05d00f516fe32d85be8b83196c2e045bd8cb616f22ddc65b0b75156e310855a82df022c0b7422780c2089a134c08d04d105c6045817082eb022c0ba43f780c60fda1fac06307e9028604480a087e7018c1f943fb80c60fea1fcc06307f105ce045817284570184115422f80c208ba114c061045108b6030822c828f017c0a3414380be050a0a2c05f0289050602f8140892f188c24b44958c461252249c623092509ae046826a8893023c22446478c3e191a339c6590ce50d0632e8340868b19741a243438cba0d0a325c61f0c95124631184908ceb196433a455d8c4215722abc6210aad156631085588f4f019c83847a58f7a1ec23c6c7bd0f191c4e3de87128f071ef43c147a18f9a1f2a3a4c7cd0e911bfe3e686fe8d9b1f3436646818f6a1a023c8c7b50f211b863da86e08d671ed4359477d8f8a438233cc7c50cf11cde3e287a08e6b1cdc39a47038e6e1c0a36ac7370da91afe39b86be8ef71df43bd47698efa1da23b0c77d0ec11d363be874c8da71df4369479d8f561e723c7c7ab0f1d1d2e3d5874a8f0b1eac3c246858fb21a123cbc7d90f2d1e2e3ec878a8e531ca43d447958e521e523b9c7290ee51d5e39487568ee31dc43d347938ee21e4a371c7710dc51dbe3d2876e8dbb1e9436e46618faa19823e7c7d30cc11f2e3e586608f671f4433047ad8f9e1982303c7b30c0d1a163d68606802b1a1400a46818d02005233cc679002944a619e81bb056a0df2881c0612205416e084805f20b5447e0d8911ea13701a484d46778cb219da7f8c0951fe13fce04a8ff28cab189432a4291812a0a42057c091015d159631385649f5f01a47d7423580d208d2225c097089508f6034823c847301a411c423780d208da11dc069047509de04a827684e302541384273812a09ca13ac09504e91016035840482a7019c0a9408380ca020a053c091014d02b604880ac829b019c0a645638c4e158a2b5c6270ad5159e31385668ad3189c2b4407f80ca01fa328c6250ca1194e3128652830f024c0c3440780d6101a204c06b0811449e31e864e9f9b0f247e64fc1809a3f027d0c0691f41449636d81dea247059c0f05121995a0644649504d80ce413288fc08b0206062c0b750f98a5610c487c47018f561c020d2c363053d068e0d2866d0345447611f82daa16306ec03082ff2161446e1cf82dca2330144096440b80d6102a86ad06f0e4540ee82a87278ee21c9a374c2b900c206ec86a86e92075445e15c81bb067a40ec1c086e98dd21ed439147478e521d1a360c7c50d81445608081550281444e01883eaa22307cc10c510f83e6085a83dc41920f5433e23e90ce9f6f02547db510d859617a2355c065009a01fa061c6ab0185413e0248065209d442e0268fe4a1cb01247f2499f81f601f6012801d00f926564ca8375133d021602780848d6f0384014814c8d53)) (q (ReplayFast.packedGroup 6 0x321c64e8c81031a326a643d2e9190e064466952e9832a062c64252e7a5ba34ea972c06b00ca32d420c8caaa5c71d6c3bb92e189f214ba8c8c013000a464296fc5d10ac515762e6855c827b0d8c17483b6827704f409d867ca5bb106c2138f54a5b71a4439c83f2a5b318fc1968650a5af055467a52d58baa19ba969c4870921460e1dd91829ccb057c73252d19a7e057466052cf82aa3302966d2cd02b605846ee52cd9c0e055c72c4e61845e1ae40a34e13999605546574de78046005c0994cf38fe2036406a851b19e6035406c851b0046005c099806700ca379c66781551965379e0338e1302c2379a679c06700ca33cc7308e138046005c0ab815b0266384a965c3a125931cd43f15259847e34d2766c2ff1d99378e0ad81611bc521ce2b98c9e90c321843f8483990e620e276bc5070cdd38b6034806524b1328e7168ca304923882681ced70492340a963c24504823b8a962c2411ad14b0e2a28596a317199c8c552c19f8a007411a52bf8d2e1cfc20d83f3000e01da1bec1b506f94af615690708cf719ec114500ba0160e8a95dc27704e64ae617992b786be0d5295ac1c502994ace28381aca56307a4957c2bb04514a76024929ca07b013c81e52ad88fa101287ec2cd21f94aae06680cb0bd14aa68118234a1df070c15e90eea54f06e40848146a54b017c0e0908ea5470acc11752a180b20faa94fc11902a54a7607b807ea4b7496c2ee529ba362192a397c75d0e5d4a6623c83d108954a5e3d9879d0b754a560a6832aa3df0d748f75293920a262c0928af090c32004092886090e721cc10488188d6f019c35b529186ba19ba943c5cb250d4a3e0258080a51b0f6c945c5410aad4a262848536a50f0f642d48556a50b16ec8208672a50718a432252818cd619a40d49161a2c2069a93fc5450ac549f62b2856300b6475a93dc3df07c200d2889c01b222549e62e6820905ae0a2a93bc375074549d602a80aea4e73bf478585b91e29411e8238078a4e31404092925c9b7f0a0c6df455d84121572937c507035149b631e8650a4d700ac11a526981a6033c04b80930c26146c27a5267a40e14ba932c7610921498e09981aaa4c313fc8d1525f8bae19d2928c36301220254174925090a30d94048809310a1496e3b8908ea48f37fc0c68d7690ef207410488769b4b15042ac4d99812a36646d2818d0322380a6d2cd99012202546bd818b1b49214628481a88ffb495c80287fd10a1401640287f3024a21923fec865100a1ff442a4ffb8c7640123fec029003204b406880cf012e024c92d84f109e6142c242839b1ff61ff41bd92469ff73fec435525b80520064096850524b621ba92ec4870966124a92dc0d1005608d406280191f8a20743f981d724b3380464e82491c293fee280863b027e12cc09284a71ff6124a92bc09100520064049813303454956067802902a5494e04880931d2237bc0ca8d96a317462c15252518ba60a8a749c79d0e3937c63d987850aad366604880950126366474981951be1493e3ce85bca32711a48c9524d803200ac10c51ada35a16f2925c65d0f41492641e85c911011c1e32e8706a48f02440498d9b9b56366a920c62f248d36ae9208e09032236aa7ffcfff0fb9366e6cd8e968d1b1a34181524786061924346c68d0f8549163458492a37746ec3d65243a3a612426cdcdf3032a366a920c18b031a36026d7c1911b5d48fe16381fb046d48f6216824f0aaa28a291dd0cd247341240a05237858248ba91aca3307b2288a7d6c6590b9217647d647078b9209843e48707068148ce10082030c3948c604682ab211d48be0f982368f8f11a41df83fb0f8e1122916c10920d948ae1288f12a4530ae40e1873ca44f03e414780aaa44b071c1a78186a44718c433a52219eb6109c7b6521f88fa102290ec2bf04e5486e15f828d03ea09c2358c6b10f6d48667d98646a42f15042ad5215889e484e2268d82a30346041f952119b16057c6b8510988c6106c88483f884d316e4134520f8862109c741520d80ae04ca905c1b9021205ba904c2c305dd481e3bd87ce825701140955205812a0b240705203859a08d2900c101021235ca836c05f20d947fe02d8034a15b07ac13f90aca3fb152c8fdc6410c3947e6238856f07e947de06f80cd046e007403f51f5838a04540a951df88ea477a8f9c1c7069e0b241c851f1869e3fca14dc29b01f202aa8f7c38305e60d4a803c37b1f4a3eac80351ed85860e6a8f5cfa90ce547a629f8558a3cf121c2568492a3cb1e2c3bf51e38a1a19dc29791e18ef61f8209bc63f0ca104c609b801b0261477e1e48404a3bb17442f951db8ba219ba8ecc62507db0d9c2e9866e87c70f8c00f83eca3af0f0c1f251d58c9e18442b251d38ec21f3a8e8c5c30f9d473e2e291a4a39b1d6c3c085570c0612428e5c4ff07ba11728e4c371068916fe3e487970b7d471e3ae8490a38b1ecc3ce85c0a387185c2b2856300b60f141f251c18a16407a8dfc50702fa13ba8dec7610f8219228ddc75d092546e63148648a36f15242a38034a34313f48d051b58c2613b287fc2e321fd46ce1af866ea36342841d151af8962468a8d6c79d0f6546ae84b8644a3530ba42f751a783ea09ca8d2c08f011a466a8d1d0970c9146860458089233f07640cc519d8f7619228cdc5410b814666030874120f2410c39e800b0451) (ReplayFast.packedGroup 6 0x4ea49cc93df15a62b3c56b83dd2336121c99991c6a7bf4e5c9f493df27dd4fc62d58962a7bf188c9bd93df27d94fbe58985ab13f54fb62e3938b13162c1c57e8b1703b24fae2869266a7d34e5c31193df27d22c4c59085cb27454fa62e3938b27462c5a9f3c5c70b7d4f961e7844aa7c70f249f0c475089547162e391c4a7bf130c2588bf727162fca9cbcb15272e2c7a9eec43f009e110a9d4c50702fa4ea29edc65b0a8217147e78558a52f196c2a085c5252d4f662d785a314994f5e3c19216a3c3478429653d5a3c240829e9c0dd073146760ea93ce915718a48ce48838c3e188458a484f83e222aa400c801111221b442b8883109e4f460ec93cf86ea46c29bcc62d26f14f360e38396a6374c6c1d353cb8062007c09950bba17619225ebc4b717ad466e2e2919aa79316ac52b53c7867231829e2c63506ea19d29e1c7610f0d4f061e883c30ac5080e10181f50ac94e9632c93a4a77f12c458053bd8a8a3d0e31e85909d6f3d0475b85271e85400e09f9002a777150c8e244a589221294207852c8f5312bc57d45998b321ea29dccfc5088148869108d3ea76f007c10c53b588f217ba9d9c4c3092d0b9e17382a68d631ac432453b187e215f29d7c62d16094eb61ed8feca757135429953a989de18348d951b1a3623e929d3c61f0c462bda9d2c7a10f7242428e2c65b23894e8e32c87a127431ee4941485d83e221725e6c4c109862f329cfc6291f694e763ad87990922180c2e0539b8a1a2c02404c1f110114e665788af5272f18849c55395898212b456f539383ba233a9c8c2cb0bd94e3e0fd82c704ed4e360878134a38f471c3cd50a786f61ed48538674a717196c2e2854123894e2632c862923454e1e84b864aa70b18a43178ab4a7072c542e28b1ea703197432d8ac4a6ff16ac4f645bf8cb616fa9bec4c109862ba29bdc6590cb62c829bcc4b723454dde26184c51215401e31a90068d3f039c34f507381de41ca9a0c0ef2681462e331918aa57f03bc95f537581ea0b7a914c0612451448e0759122a21303bc884518f8382463a8bec47122f942c615c90b09fbb091c7ee4daf8b8a36ba7e3c0911f8d4dce16092c0a5ef108497b5367837a05d2946c5c52519099e15a82669fbf03cc7ef4fd781e23f5a3ecc4690fb111ae031846a8d27058434947d580721f521cac61f07294d3e283936683fb07f49a752178b8a485a87ec1cb21f94ad608a92b4a6e30dd43d550e9839e43a28f3c4f923cd1f3602f87cc85230b24148536f8ba64db49b780cd26ca02b29b7c5d326da112c9b2801f015d4db69af80ab26d7007400f936984e6037c225536782fa13c29b2c66b0cd24d8e0be936189de186c1ac535f81960334139803308954d7623f82cb01c14d6e23d8ea68d171a2c7d3535983e608d28d2c2f306451e7e2e1887f0ba221d48d2879f0e9a023c044935b26b211729adc4ff10c54d661ee8862a6af168410485cd23d14d56160823aa6a7168410485cd04ab09548f486f38f021bca9a8c02f003608629a7c309047146460f9823884574644115534d8c32165a9a5c15b25e54d26076867aa68f186c1935345a09201da1fbc3bb07ed19ee8c8867aa54707b49514e9b9ed63de42dc8f349b5f0f7490b4d9f9b3e36bc74d5343a59a34fa60ac6370c5a18cc60a530188364c4a7f0c6410a8a16422ccc5991fc13f9e1ac828d1fcd1ea62cc8d690f5235b22ccd3010b313f1e03280f71f8d4d06218852b090543d607b90f4a67f18741e3933d8a9a00d299dc39b07324ce61ae83589fe307ec7f8533792c625dc104898aa66b174c17743ed8a120fb2999d333172612c45d05333895a12dc5ca5331858208da997c2af01ea3ef2996c4b3097212fc5f2532b810602040669317803e100a972c5cb0aad4abe2bc92ae83e307c498b8415083610849728f8aa62f4b9498b5329881a1372993c6731f56192297dc1e925f5481e903853085230d1c1485325836603c48365323842615a2990c2fd23e54c7e1d58398a63b1d6c2484d9f832a062c6cf531b8ef61cca98cc4a102854c4e9898427085a3e5a3fbc2970fed44c60638017015507c620681f12262109c219806b004e005c1f28f86a26307c4035840d004e005c7cb842d07ca3e0a3fbc017226107c6032806b03e2019c66387f702aa33b23fbc7f7081a01ac0328027002e0f941eb8d4ea62f01ac0329319262e353a98cd2f71ab2103c6b453179aba10946b05315884a357297bc41925ed1f1617f87c4a6273e0c2198f86a623174493f530f84c23e8a986c62d0c914c2e0768245055a1df48368691000601d2984c50b0a694c1e0f69070a60b008c00b836702594c0e15990aca603107c210841b1f391a1e1598686a2db09048b652ff8d62424297ed08b0451351e1c88d46a5f708fc95e52f982ba06cc0f24de782fa0bcc1aa41f19bce07c2972c40d004e005c1f245998b3210c42198f9a8b333e5421a8f9683e301ac03281f11956390c2198e4483e307c420d859883e301949728cae83df07c40f78684a5ef104c6a952f58a8217142ac52598a8a159268ed2591a394bce15c90f68b33108472545958b3218442ca52f1836635c274cc1b31d2136b620a8f589b3b367474c81911b5936760ca818b1b394bbe35a8140a3b7189c8ed52ed86e2407a975c361072d4ba606c8027089548b60dc922c99a7))) (q (q (ReplayFast.packedGroup 6 0x4e6632093e30ba616442ca83d10466112c06682ef0be14e2e2e985d114d215042e1853d14d616ec3cd878325ca16844f0537f89862c22863c5430bb24ec25efd3e7074d2f5e5eb8bdea17b42f42f94769a18e17ca252c77b0ed21d8431984870a1a12929b6c2f326d3190419353638e6a42aa93bc63f09b2193a921c4b1098e2ee235fc623248505ae3b186bf02d505a609f87630d7e05a292fd37f15b541960ec81d5120514f68328a7088b7135432743a58c564fca091c53d17e60e9409184ff13090e96281812382462bd41d2845b0246497a931c053015d497e2238af10c42501a7d6c5d71e870b4c2f841238a7a2fcc1d281230c464f8c223937b132625dc4c785c71e860f5422584790b7e21c44c64f43931e4dec223898b0e9b0f742e386230f9e1eb49c5874d0f06117413f8dae97e7141c1b0936282470e94091844726f6116c99148718f661e7409345bfa4b216542f88fe1205d082e105844a89c712c42618bf282470e94091845ba7460f56019801f24ed082e06f80cd2751049e2a185d90b75048e29e93e3074a111c09181270cda138c1ab835906d6186417985c70c46501c105425d8bae17647a18a6a8417196c58b8b1514d22abc7d686350f422c443ed925f1e85049e09183a50b8e196c31184470f9e1d34093835d226e2c5453783dd013e1172093c5c70cb6111c9b4862315a62c545349137013e198436a921702da45d4277847927c9048e29e93e3074a0cec22381230cda138c1ab835906d6185430c85c7024e07ae31181eb2715049e32d8623162e29a431487a11f5a1f6c58881270ce9048e29e83a50676111c2df926306ba4a449b0860f02da0d4c1b581230b8e07aa093c5d70b21048e04685c70cb6188c58b8a6910e218a412e825f013e418c33087cf0f421b543a687db0332066c22e845b0cea06dc079812702460f54233867c83d70f742a0865b0c461f3c3d692970e9a1e0c15b845d1b5e4b9404f809d03d642b42d5820aa4c7196c2e39263088e4da63119406a4c7188c5698a69013e198436a921702da13bc1e793a2a42f467c29b8b068b7f171c32d8623271616fc3308a690bae1c0c04f91c7051114f629e92630a06485a8e2d36926d64db48e2526389fe14f290bc3a526d24dac9b689850a0e471229ec447074a096c9b4921727320e949b492171fe2096c9f1844724c64ed49df853d131d4f9e16985f2a77f141c0be92910c1a13ba9dac3a526d2485c7f8825b27c6111c9da53bb86ba0bcc1c183549533172c2e78a98a76b4dec991862327ce4e2c2eb85952775498e1d293b4a38b0d840be92628a7b188c9f391c52716175c29e898b2776141c0be859b0c2613ba9dad35f276a112c019939184e60afc9c853b581be4ea617793b4a647188c99153a3889611e42f55369805e00c49b4532394da2c4c2e783dd013e1f3c3a6845ca42f4dac90b803324ef0f441e19322a42f112c1018fd0874b0e949d493df138b13fc28184fb1389471e16985ee874b0d7c9d491c7074a44dc271835706b2186417c82f3242e4fc49f68398a42f032406e844b003e0f0c82e82a50ac60862400c1d921950e964008af5275220044c28801238e4fb49f184470cb62b349d38af90b8e19841d28aef27ee1824305862715e24a5c2eb85d90b222bca1d2c73503b20e94179927715512006400921716164fdc313862316262c7c59093bf0b964fbc9d15217a42e4f7e2828536a42f200432d8623161a2c3c31485c72346455e2588afa90034ea48e393ed0a3a485c400898f27da2b5c58f81d909860d7c3138b21279e46cc55884e322ad20068e393a927da147440093df13014fc606580df05c6112c151801f20b94f7e4c884c3132618a432487b71f524fc44be837527bd4fc61af82f306a60dac9efc677130d20068e3921710022b6456d85c70c52130c32d862323454dfe2ec8ad49003188c9d488010cb62c8c2e386610f920e947d482f905e60bec9fc8ab3163617649e248018986076432d86230b8e19843d092070f7212047d283a505f20bcc17d880127f62a9a1d2c6d50e6a07641af8fdb06a605b41b5919f074a026416982a2a42f471c223937f16160d7c32d8623160e171490b537fa6fe2c7c261862326f62c4c9ef8b20a6ff471c223937f06be196c3118b152706485e3e787b307ba1d343c2845d27fe485a9bfd1c72752130c9bf898b132615041ee93f128054dfe261940915b62b4c2a083dd26fe500aa04c1d90986188c1af84472812138c8d9860f06a60dac32d86230b8e19842f9873505a60e92a04c35706b20dac17991b1155e501e94b94058bae17aaa01d2e51f664a0aa00c761092d4ffe10293fd81320a929d0d1cd2741471e8e385f3051a159494c85eaa7f7025c93d85630ad60f441088034a7f315142b2856304220f0c7e8844aa7ef14148d953f5891a061427751c7a7da471a9f9c59d0c8d4fb617485f2a7772c4c58885c727754b8e28692e323cd4e5e8e98496a38f096c9d4835f088e4e648e391370a0a188c9bd939716162c4c4c78ad716422c040ec84ad27d314342e59266a72f188c9c58ad3160e2bf425693eca38f111c12d939927c64e5c8e3850523661824305862326f64fa45898b01277e121c1ee85cb24854fa631185c7271616fc58b85d70bb2164458853df8c52172c8d1533385e647f28e3c44704b6) (ReplayFast.packedGroup 6 0x132c496492b972212fc495493d976a24f426484b317812e6e5cd84b3126151ae57384bb1601250626384d312812e1e5c384bb17212ed65ee8947097a2ed249ec93d095e253aa34cb89166604fc494546788864f747e2546582fa13caa31c3390641518606580c90731517e284853aa8bb04fc73c545b8c82164a8dfc37507411a263448fa49f0346fc7c05427865e19428dfc2fb0c363fe4284836102fa46fc2798517284d516626a853a9f0305f47c054578c7e116a7c0cff906c214247c0508d8c6642343395455a87e0a2aa29d2c90ce9514631e845aa89f0f642d6855ca89b142c94453798c3e4de299ec54b2679512e2d58a4aa11b423425354498eae1b7a6d2c5c5041236923a5c5410b8a1d2aa23c75b10e11ac631486b0915719dc45587dc950b12dc2618a84a88b16ac4ff474b8b561d2aa21c6ff0e5936be1ee825d1b5d3ece2ce85ab148d36962d586451f663692a20d3c31b5d508e0ab8e72a80715042de4ff9a846141c0be8361237e13cc7fc9402a39b196c8e6543f8e061e229a9c22326a5493e3d98541249d50f6111857e9f033e049df42a180d60a8254cc5c7153150ee2f99439a2161102a1bc3cb08154f6e31093da9f9f196c3118fcf1b5d50d60d381a92867014409952a9859e4aa25dcc5631273016c10944b5896a2eb425c89348f531ea45dc84b3127150c63248fab0ce950be08c814ea85b1cb4855542b82aa14baa14c61f27114d8e3d088718fb621c2933c1dd26c61982267c1dd24cd12d625a84cf1281509e225801f0266069a438c6330a1a21c2a11c17d0a0e0d84a115425a4f6158a812c05b204a0f927c0c01d005e3e02a11c61b091a4efc00e8f80a843033428d4c178cb2196c60b541f88ee112aa0ec3d71fd9506e1678234a83315142b351af8c5a46baa0bc5d124b150562e8856aa8270f4c9884fef9fde1922545c5cf0b8e2a2aa08c5c70b9e29b2a07c01d00660f928fdc6270a8a47eaa06c4fb175d1e0e2858782952b171c2e78a94976750345d94be38b8e2f8aa06c5a30b4a288a5d9cbb30b5e28d25f3c62f0c562d4a4a4cbe709a225227c0c1331f01502e16b83a09ff3033c7fc47f583e21fd29d9c09300423df29bec4f92765490e17c835297cb2f949be8ec7128e4cb45ee4be597ca490ca054be597aa2f9425d8baea8172f242578bf8a81318a4317862b16b9501e0a68320a80711dc28d5401a802240c25f8afaa80313449c3c4b712013e061b081a69eff187c9c34f7d86aa0d5c04a82f89d97024c04a83569d8f134425b84cd126d252e4a584bf09a62ee24a5c9390976252a292c5251efe14ac76545258a4a148c7634ec99d923df42938f8085f30be417d80348357024c04881aaa7ff0f0c2254aa18b8e173c5504a9f8b8e173c54f53fb8ba244da965d2cb0ce94a561c182f325294fe62cb859327eb11f42014ff981b6073c7fc53f38f421cb41d352e3895a4b8a99fc03505f24cfa810c50d20414fc60eb9266a367174c8d953ef858217b29f3c5ab13f14f962e98562a77f0d641aa82c904e54ed630f91a2a76316a450b53ab8c5618b460051ab8c3e46aa9d4c42f085210747c153998ef219229c5c5ab12e94dce10489f4a6df140c27d89d493a313ec4e8536b8a0625aa4e8c50313a14d86281898a87ab17441ea533385ae3eea991c5d10bd54ba631282f30c7e18728d4c5d323514a5e179835aa433171490c928aa083049c8208782a51b17343d0526587b64a349328786a42f174c2f551cd9f9e4a2a8e2c4ab0d7d166e11a859a90e3501433947df8b960f7435f47838bb218c4339474d87ba47323a5c2091f691176092890c83d712846c641238246174c8e281eb14c64dec4c28af90a06027c2e88af10c422bd49f185c3088e1ecc94b874b0bae176422e8af307a60f6456e85f10b2a4ea4220853d81f64dca0f5c1230ba6111c8e281eb131e17442e9850126f64c8a275c7930e810976a00878683d7196c09185d3238a4f8c2e8936f0cd619a42e1844703d6097427593b10a7916ee00e909a8a7b0bf44c5809f0a7a08544fb8131252635dc6c7824f049a090c6408d7d1af20bb49b9453d89fe2c5c3118ad30f921f3c7d486d3278a175c90b816d0b2a3fc49b044eb8a7a196c31185d10b862c5c58884ff10e109760f5865b02461744223825d09d64ec455744eb83d6196c09185d3238a111c9d884ea8a7b13fc32d874c89d7198c2e992e90cd24fd427585d11316027c29e44eb8c82025c9dd91ef09d64dac9199333006914f62e884ff05e6188c97485d30cd619a42e18ad30f9e1b4c90b816d27324d841aa847926be0e3c902425da76a07ae09185d3238a4f8c2e885c3088e29a4538938b12ee150427f83dd05fa18d429e81eb14de449c25588ef024a125c3af879d0b76175c12e85f10b2a153484d41eb8246174c223833b0b8617444bb81eb14d114f62e985d114d2150453885c30a7a29ac2dd879b0f3a1e0c3ef92e50b3e16745308a6f2756299c53293658a1a19ca8e2c669238a4d920f5c4ff03d54ed632d81230ba2111c9df844702464ed432d85c30a8616ec3ce862309fe1eca9dac5d127694eae33493aaa76b196c9da85d9277f4ec458853b58cb62c5c9d8c4ff0e994e2e2e885d30cc6111c5348a5b07ba0bcc9c58641275211e494c844b079e18729d4d3e30ba616549cc8ff123dd)) (q (ReplayFast.packedGroup 6 0x3c742b78f229f2715cc2b88f929c17382c6c2554daa9635e2708c01f00fd37ee6c58dfb031a3842705ce0b031a37d2aa5cdef031a3802aa4c2091629551e557820914b5204e409884b04fe3662935d26b01c136f61228dbcaa6b00f4a9a554584a201eaaa1c03d00ed4b46968816702b639e2739d54302ce056c7395543997e05746995541847608dc1899022aa7f04240b8553d86ca06a2a9dd23304e154e60d9815b29fd37a60ad8de885b3434c16c553785720ad470f4e53836a394aa9ac24b00e954ce01c807691eb027c47a434385e20d0aa98c1cd02a154be3858fd6a06f0ac481b9374a27b05546bf49d385560b7a4d7c04d04324f9410948d793a6235c0ee89ae9d9303cc89e45258a4a3b22a96c1fb058e08d2a95d359009a032c7e255298476036c0a85527809604ca5d1c151029e032400d807e93af11d41e4840a935746641fa8957801a004c838492d8a1a24b40ee81d911a924b649681d71355236e46d8ba31266075c4d948db91b6275c0ea895691b707740ec88daaa4b17242ee55238786507a0d2c5d303495486167823aaa3f08c410948ab896e22aaa8ec501024a125a339c62b0bb219caa8dc61709de13cc1e8941e8ec71d8c5efc73517bd05ae0b584968ed7144c0b886c30ed553de2a087850f3a53dc2ac50d786c6435aa8cc05b293d493e310924ea9eb12c4a7a91b8aa2f15e42b88f62a6930ab49a4404784da3fe200ac3bd008e0052878c05d21e1545604a8091053a205aa89c469077e0fcaa88c103036205c2a87c1b90285414e0e09052aa1b141c89b550b81da01e2a78c36b29e13ffe3198fff0ced54260be861b06a94b2696483a2aa0f3dcc7b085731e1d541627d87a08913040424484a6aa070dac930550186c20d52679d1b31ff12226178830090cf21b44338cf30a1a2222a7fc0eb03be421403b54fd882a3e2a9ccc4f909864e6296bc15725ad49169228644a9f712843e554f985e20db418054f7a806081412d829ea9eb1ee4a79c75b25a553c6035806900ce53be32094d50c320caa95dc2cb24664aeaa68c58d28614dd61589374a57f055495f54658a0e5192a01c5c528054a2e2e2928a9f8f073c7e353ab8a0e4eaaa4cc5d529a104ee02f813aa0970af4825506980be41a28c3c1b5230d19fe045867ea57f06cca4c5181884e00fc03b47cb82b64afc20d8fd30f9600440019180a02b013480a54eda98a3fe2946c621251953ae3119396a83b13fca0e54e983b213f429747698ed217aa170c2a7054a0b8413b42e7814a0b9aa73c05500b2068aa72c093012e13ca7cccf9f1f3210846b554e3861e1872a70c6130c2a047a9d9c3610126025406780d122ba4ecaa6fc0f7015553761b89062a91f523c2b554db8c32184419254d98b1618728c2c3652309243e1b8890ea9af073c1cb540d89fe5032a6ac6410b2d534e27d9378a9a315241078564a9474e3ca518592a99f080c13b54a38bce09daa50d4a317570d9ca504b5f96be2eaa60ac5492951300660a8c00a99b0a9415382e304ed532e1308286971b16945c64b87970e12c42638b88a9932ecc967c4cb098e23f279acef11b9a09fc79a52cda59a33a49678ca4a98f17442f594ab0be553161b08386a98727c41eb89ee9f1b13fc5314f7b812602541ac4f2f86e2502a770cf8d1ef536fe7978dbf1dc1530695585f0a93f025ca4f54bf839e0d52a51d4a323b952f61b88342941b13fc50654bb809a02027c8c0c501a20bba7c6cf8d0ce23e42a5cc36d156952de57585af0b4629529d5c17b275552d615f8274a947528c2e89025295617aaa59c51b09e152c61ea844aa94f037ca5353898c3e4e22812c5d12622409492c54af809e0202a3fc2d704b1414606d9050a41351fc90454ada64652ae955915aa95317442b254a7819a0bba5dcc61903ee2ee28cac02f2329529602d8562a9470d94a50c5d10c4e3b5aa4fc3c300695276a4a8e111962056c6f2549b80121df2a4cc1010285525e17482a6a92b33c466681611cbd33c60aa815719e1524e19a813ca9230eac8ee548f87ca151c2b2548d859209da9c4d4112711522e1668236a9130b442f4548789f62c3a916c4a124592d7e5c2836d16bd0e8e1b883a2a80f141ca0354859e9e3dc43388f74a80f12340bd9407283e13caa03c507280e13bc225817b1fa14b1e0bb84ee9d8f2d045a284c316951a36314868d23712cfe32094770c392cc65988b3e94130dc45924a03807601da500ca091402280a696cd2d19f64b1c76a494b9d8e252aa41c3272903046430e547f819603241cb547d883210cc69d51a38c3e50248d1547785ea51f2696d4771a5951f617b8034a8f717a42f84a0986ea0dec5045431859e08da993c62928614c2e314932696db01849854a578b4a295a59fcb6d06f62cfaa3ccf4d0a563aea92fd25f15ad51de125823f1a1d51d63278fc30c7e0cba5cac92b172951ce6a18f45048a3c4aa38c5a313dd51be30d832296530dc41ba8b28a72b130c593492786da249a25ad395096934b678092c71a592d8e02c8132966b2d8c1bd8b3496630dd41b88b30a8db142489b41138222044c30e4bb5976a3c041248d2ca80f141c27653ab891a13ba930c339280d30063158c009783191c84893aa976b091c1288d0e9737187c2589260870f14243374385870a0e1a5cacb9b172924ae49584b11256) (ReplayFast.packedGroup 6 0x11ac30a86511185064e04d826301a603444439427032617a423588c6905736747054823812202542ea8822904f477404d446b81a2034c2f4802b047a358c2b9846a90470d7c15148218c2a4d32409c0910126068c04b8e191c7a15544098d868aa7024490a8552902f35dc2aa8d828aa702442a947ff812e024c30987c724d11fee28d87c78a0a13ca2a9cd8908a238fa04dc263013514562ec8f3884c7031400c8fc48137098c04d80d1019e14542a988c3118a226c96c8397114a0dc40688019005608dc41682191a22090c67e45538a2a098c04d88270ae61f1c2d0883101a2033c01592d9072e08dc41b88210aa634423e3c0d1019e00ac45d88bf11324b641cb88a306e208dc688451584c6026c41380d100320254015809305e63f6c10d887b0ae614544258877046e33da28ac5a11039098e04d8827019e00a400c802b08d615cc44887fb02a620b410c8263027e090c65c446b81a2034c2f480d1005608f404b8d15012a11ac68f856f1181098e2b988b083271854068802b047a033c04a809326760d6c0c988931182232c44f857306f634420c9d25501a200ac11e80d3012a17a40c9826308d615cc44888c506f6226a235cd0b0b72347a131cd210b7235320c9c0d1005608f404b8d491992345478e82ff1121026e04d80970126064c27a86130c2e186c2cb8ced0ca2221a0c9c09b013a025c049850509e6184c30b861b0b2e33b4ac38651117620c42d688ac827706340f0409b8ada209c04b8091010e025404988870326495409d82631caa026c6418cbd199e332415a846f077e332c1f3c06301d241ea132d07907e9098e0c992550276034c067826304ca146c04a80971a4e0244645802d003251441f484511a45099604b8091005a0064049833d190a337404e945107d2114466c426381a6033c28d8097005a006404a809328a214141f484f30c364bdc1ad88968137064c92a813b0ada024401480950126026c64a8ce11a520cf415a82630e76419c36190ad241634140c4819121b632ca131c0971aca0efc234802d00320fd4206841307ce355a04dc56d012e00b400c8095012611bc250809b19ba349c19e82b504c60fec1fc83bb081a0fa46a842638126025c66e80951a4e0244649873b20ce1b0c856920b1a0206243e89120813715b4048809308d61cec36182630136321419e810926cd098e235873f0ede3f4c250846f037e02540498cd502124a9c648837b0a29026e2b6846b20f211bc0df8063010e024c15a809b0e7a03a466f413b8ada025c0488087012a024c6478d4919ae348409d8cc30136352a09dc0971a920244647802d00320274a2883e908a2351204ec0d3019e146a04dc1b902120efc23484a1231e11ac3e3873b0e7e1b0c7e9936702e2050c13182650136027409d41938c7a19440498095252e4b640c9888d10aa154e1b8885a8327006401582190126025494b8091191e335c6908c1f19fa09fc2a981931041154e04a8d210122323c67e827f05fa034406280290032090c1268d111a5e0c44177933519860a94675918d06ce04b4653419381a2031404880951056208c40b95150aa60b4c99a9563054a064c1b387fe9a4b1ff466dc0950126336a689c09501260d7c1ab4cdb86ba0d5a648c0950126335465e8d2908d6441c9b34827904e324466d4ced81a2033c04a809306164cea66dc8bb2b0e562445683d91a9d32460498cdb0122324406880c5003202540158d1325b2086467f8d25053a4cd41528ced06ce06344024d258122324404a8d2504fe3e4440b824d1a61344e31e856d01a202540158093046a165c30c8d1326721ff2689c0d1005608d468980191ab6025469282431a8e41ac3434d47812a34940f6809319b6024464880d1019e09fc98182670676351a413d5832b0216842cf9587104d56060688019005656044155589805a00641f55587805a0064ac2c3eb0881358e6b185711a25560e41680d1003200acac0c2371a26090c6adc21919fd231e04a8d25012e356c6b185b9118e4ef4460557f8ba644daabec65b0b8e140c3d049a9972613f44d4557b86be55ec1379242aaf700d40c28f7c934713ec28189a2aaf30a94abbc0f920b9514e1b89453074555d627e87a0aae719a42f5543f87ba4a2a2adc5cd051650fc2ad557187ba2bda9bbc62526ee2bb2869d0d305bd4dde9bb8afaaadf27d4583820914cd55b60be93baaad714fc6f8556981de46028e6c5c523992f365e28bcd176125165f084d1128906ae09086650cce06ac80255678bce17b281bc0f5206d50f6320832a8c7318e4a1e5565aa424d542f655638cba3eeaab0c20925e9557e0898034a9070c8c19381cb29060532a5fc5d50ac94e861eb84ff0b9616a49d04f03839252fa444c223111134767818d1d1a0d3c0e781824504823baa781cedd04963c0a663c05d00be018c66341e38a4e078aaaec05d01da0aac061555b8cd219ac0d45559806600ac012801d06c2490a16cd53504960b62a6fc04929bd3ff696984871ff9555e1bd82f10681555631188feaaa7199c33281a69b2f06540c58d96a8df0ae41164b6b8c2651ba59ecba916d60dec59e555181ca01e2a7cc2cb04ed3e8e31c822329f11cae7d1836d0e55553eaa78ef11e8a08fc789554faa9e09341218f00aa9f3b8c1238ed49f270f649724f238c4614043d04f1d9f26)))) (q (q (q (ReplayFast.packedGroup 6 0x314c0878c571126189c9a88c61005e199433382e305d2316c0ad8609026206a4147915c90cb224c1f4810d18a621940ad8c5a90cb0fa4086810f18ae189c9a88c61112600bc332860d05c618240e784ee8c13314c304860f064a31bc11a8c69048207a485843e9804600a401786090c1e189430682eb05c60ba419c8865115a047c62983e901c2071c1928c6f046a23dc17f8c6887d3224c17486250672189c9a88c610062006c45283e918e248f463c48ad90ca189417483391146045462b8c5b2aa6062c467486591260ba43128864914b224c03680310036189c2e9958508fa17aa451c6250672311244fc0ef22c921ee43d93769127006c17582e9112521ee312887b095a12dc57b487b8c4a21ec577489b88fa102a44ccbff0b5628fa44bc4b11775224e7e2888c90f712c4586487790f621dc206862707c631f243dc62505d20ce443d842d18f12246239902a90f70ba443d888d8c4a0ce460e48878066007c8c548818672316a43dc40d0fd921de2068877084a109c3f68c2290ef103431383e3081a31fc21987ed184121ce09888658672316c0b08c4490b7216c7788f130482350a42dc85b0492090c67d485b9daa093c68748559fb6071c1a9484d909a215464682471911215612482511b6d21366e18dbd192d212e5da94729093243c488445d88ba264a418cbb90429204e4188812908b20f4421cea90492338a420ce631d9a3ad241ec24f0486339241bc37106ea2caa418c83103ba075c4b34831943207544b5481391ca237c0ec88cc8437328c10d8cb5048a38a2406c11b030d086e10d8247193d11ae68e881308d6203468e881308d633e2416c3751411208e5aa8b7906da2e5a40ecb7b16ae0db45ce48139a3a093412782431a1920361238cf68d47077498d852e82df04240ad80eb007206340b780a104f243ac852416f82121a8434e86a320de1b0436e905b21ce05ba403c41b081e3562402c7ed0be5200607d80848fe710947ca47ed81f6020a2a9d27d07c5124e02c810d02650cce30f8fba850318b45cd4263890e12c424940218122024c0108263034500862a98021100a4014140885b24a21fcc01088650996223492494288503098c6cc88650fe6190c30f8091012a024c1ce81d51882381c6ba83330fda215494b882706d620f414090ca8fdb07541ce82631b320cec13180d1019e024404981251bd60cf41cb8d9a8fcb367c6fd45538122024c13181a3100d098e01480190265008601088868137034c0678097012652ca010c09b01a600b4010840a843709241288e208043026c0698021012200b40148019012a00ac049855325b249b43f287d30ffa0d647be8ea7026618641d581a304c6086a2a9c553100202440148019012604cc0d187ed100f140c27f880c8fdb216c4098019005204cc0488093034640143f680910126068c32e8c3d185231040c68806902702440498019005204cc0d190050122024c0d1809710de201444081d91b3216dc70647ed8122024c00c80290266068c802886b10de21948f3862323a5154e2a988010122024c00c80290266068c802863d0fda209ca1347ed909a2104424884510861fb40ee92e28aa7026c069809100520064015809304f2154c2c191271d4e04cc0d1821ba00a4b7c10d455384f2200404d8ff901a600a400c802b224e3a9c09690052646086e10d85531025200604d80d3005a221c20194510815145613085148f2b185430c85908b6b00e42da95510f2a1a6a3ffc4fd10011f961ae87fc84bf1084989409b813602440148019012a024c44387ff0c7e2074124825f105a194492b812d1046215441890051c3e5534700833d0fca38940ad830d1bb120c60498e9124a637bc0b087e4904700640149257025a034441680970122021c0158093046e0c44185856d200a215441188311ae637dc6f98df91bea375423483bf037e0ad41f3483190460cf44184823812a366470188231bb520c60488dab1c12377c411c15b0fc9097e40e824f04a21ffc31f882301a2031400c80950056024c328825f106e0bbc10988311d3a3b7c185833d1dc920de1288091005200640498367025a20dc14b885b0fe620140ea8e051b4e064474a4837906e216a41fd2471bd920de00c8029025a093c04880930fe620140ea867d9b423a3c0c88dfe84bf097c413885484bf093c128805d01a2031404b8091010e006404a802b01260bbc10988311d3a3b9c6d88edf1dd20c441858469077e039401c8e67252e3b9444f81b9021220fc15a825f0cf91ffe3ff8823065d20c606880c5003200ac177821308d51ffe3ff865090474b643fe8021019e034c06280d125b249ac00c80950056024c66d933b0c2a19441d5826304262074235c24904a2093c76942638122006404a802b053a208c10c409b8136098c92b846a905b0bcc7bd446b90f60064014812d0056034411b846b1009209e04a809305e63f6a235c0910126321c439882a832706446d1409b8136064c13188870a8a5354320856d012e024404380290032025404986510616495c0999005194e32046508cab195a326c65781bb056a11a41df83e68327026c0c980d301a2033c01080c524d64b0c31e88868327209c04d819301a2031400c80950056024c17785d11a4a1ff41d48359042618642b24193904e098c04a809303261ff46898fdb0756) (ReplayFast.packedGroup 6 0xadc6c08d910b0a162c6428d7102b612840a08d8d05fa43a428d839d0a3a0792642c31b02a6320e08b948098ff0174815877d1ae206c40da8d731b020c6c8fa4c7d9aea3624066803d1b1e10cc5bc856d040a1a6434d87930eae363c12784330b624d0440b8ea71b1531c66c48c7d01c603ec6408d891aea31c46bc80cb1906361463f8236990735d407d8c8102b6362407180cd0192106c3e584a12a86363434d875721ba146a63fc033019a102a63ec46108c631ce6c389d71b0931c6046815b03660acc120916d20564bcc17e846508ce35fc6c08d8d1b2231be1d590e898bb056c5cb4c5b89422e5a62bc2d301fa30f46b890871afd314e23290e29897119c6c44c49869e4e3a61ec0fb1afa23946c78247049a35e461bcd7f20be35da472cd751b1203ec21d8d8b02ba14ac4728c358be619a429d4c338042363a618c06501f60382617c1b5055e1df2616c08d056a1cf2615c3c723fd30866bf83111ae1307e1fa91f90ada15cc6c88d7900fa50c260ec1b3036235c495a8d7297ff103c6c1804f081a02025dac3f5173715cc6c74911838206f44888d70972f054c6b84b8388ce36422b3c1f31aee01f40ffc1ff03f635ec10280cd01f635f414e827b170610e46c78567102e09344f14b838066100a5bdc403019a01fa0f5d15303d52de6077807889d713ac1fa4b6981ea120a5b3c27b22392d7e1888d7e89d713ac2d845bb8b7601fa5aec30b1afd0ef61df83bd1b0a360c21c808496af0d2c1488fe6967b02349834b3b9af62ce68f98d729663091c6c74b2f9b023f5c6ba4b2d81e206dc13a4b2b88c6362250cc0f11ae913862708d7b0d0e1bbc39485dd0b7228262748d8689c311ec0e78065184e0b24902834f09ce35d40d98d7122fe47d4270831d119a54ea4b5c1b71ae9259e0d88d7484eb15c41238933011a022c0058d7b1ae63f741a782c904f209d2499c2ad00c241c497d908103ce07b46bb82791af60a448f88ff306964efa432c571124e21923e2cd7501fa06d48a98d808b0736242b682ad124e008403682d3184e1a94231846708ca36146c88d8d00d635d407e91531b021f146b881cd0b063f32493c0010016411a3d1c08f08c21a922c1c3fd0042091c2c1856d00d61e8c17e946f20b21a4403c8037029a046459f47c99f9a361a3d1c153253e045c8bb47379ae2484487b470d85ba363a1bbd23f1af50b76231806308321c341bb9375048e09346bf8d791aee417c6ba8d81036a0b748fc83b9001a0efc9978d870a4e249a16ec70d06ee4dd41268d771afe35d41238d7920be36040da80f505620b7413c846300c641e439e808d0e6d0dde1bb8247049a35fc6bc8d7720be35d4287c39f1b010dde386856f08320ac407a846300c6309461482db0a1e0fd43a090790f261dc43a885b10b6645f42f09525090613ec94687c90fb61e5c8e7873d06ee144480f450f856203d438682db0ade10642318063001a143c1fc874120f21e4c3b887510e7a16cc2f0952509060ddc28884fb0fad143e00682b101ea1c3416d856f0832118c0318c2512661d443d1873d09061784a9284fb0a1e18cc1bb906292670eec6c18013000e0ac407a870d05b609e42b784190d2a422c3c88079045216c46408d790a9e013c8878d7704f61cde7f88d7a8e1b15bc20c82b101ea118c38487050e1a41e439b875723f20fe42f0848307720efc2868d87124f507c6c6491988e24a646c84911a3ea35ca487c1af02a1237e6c78243221635da466c367014a06b220ac4151aaa106c7c44415881e10546b348cb967a2e0c1b68b5c918f2d6c5d3836d170123164628b3b06f62da2462c37506e22cb2461cb3d06ea0dc459748c19092249c49948499092246245fcec119d2057c72c48bb96622d7a41bc8bb06e220dc1ba939491772cd42618b3906f62d9a458c15f02ca059c6eb485586be2152456c8ef12ee049453148a38a0e4b1a449c8931c8e11446c4489388aa22362268d86910f056c0a2487b806607fca5483ea86e703cc02f815d0a5610bc24187510e9e1d4c837877d0dba416c1b992f887d30fa4174888d05d2221c3328625067231d429d887a910f224c827903d110e30bc22a8c729127189419c4881836612740a2487788c614ac20b848290e7007c20243e98c4a0ba419c83e88d43007482e43e990ee199429d83e90d4250cc174862518b6228c44088770a3a19941758537218a314c0d9932902c203ac31395430d2e1b740f0818910e64a4a43bc87b18ea189426d48739cfe31c42aa8c788d430ba444988770d420ba413c87d50312189419c88ac8d4322c40778877110200f431282e904f20ce4449887301421a8434a8079049e31e2439c625031221ca456c131115a228a458c62505d20ce463948ad832a316a443c625110d224e3128339185d221e19c8c7091030b8c174888101d6039462c90a31855220643b888107d20ba413c88ad114a221c62e8c3111261f540c4819521b63122443c28d110e189c02d83ea826b016409a4881910222b61748299114b18949e3488185d2220401f83e9114a30d46168427051a224c44380770d361d5c7ef8c37283e113461948a587d20ba413c88770c4a4f1c44987d50312065486d84551895224e0b0920d11452206312888090cb0aec12486a487d31894174833907d1182651184c3144d0fa643283e9021a)) (q (ReplayFast.packedGroup 6 0x7464eb8d86828b06bc0e581c7039e35c490093191b1902c60e581c71aea0b646b8407d80fa036c6508d7e80fb07440a28d9100fa03246c780b11b0a15bc27540b1816205146b8805f01b6159c11b83730c82161c6be8d7f1b220ac46ba80f105fa01f40d78c2706160c246c0861d073e3f5c3828721232e0dfc6c38671110d07ae5ae8d80828b35c403e80c901b607ac11b814529a215b46c284eb106b330c64044eb9b1e3f14041804d009e10346c188170776362423184ea83d7032400e8fc503a335d46b88c8100fa03ac0ad88351b2205140f98d77007a01d434886b503a206bc0e381eb2402050a41acc8102b603ac03e81af189620d466a8001000600f48348d7705620adc0e88d7d197235ea66ac15b00fa20d407581af19aa01d4004923899ab335402e807d035e03ac41a86e120c235cc15e81c71b01107606e80c908760fde98b807e8163032406d92c080fb01f46b880c901b602c46408fc5003a2d7c11a40b180fa35c406d8d7f19b20c449ac407d87ee01f46408cc301610fde06480db046a00740f98fc519b2320203ec07d019208c409c8d8f06e635f412691151aed01f606480db00fa08da058cd8f1902036c1278d771afe4d64188830b0161051606d82371b1e53446c2823505fa15b40d780c907ee1074640842119b636342378b5f1ae212844488fd50289336e0e681cf016335c40588d74883b363c7e2903d009a506440b88e687ef53446c280db046e363c6c5841d046a0bf42b680c919b633746c681cd1ae235d4058849d11023f1435e804f0e860fdc6c14cdda9a2361424c88e299b7362c0e581cf1ae2363424d88e299b335dc1278d8e99af362c0b38d7499ab363c6bf8c4b01b633546bc8cc31ae232861888ca099ab092415d81af1aea03ac43284331b11330e0ad8d74912312841fc483585fa032406d82352a5a07cc6bd8d77011a0adc41a889100fa320241ac2fd01b608d400e80c91f8a0742341c00d1af60fec2b6923e83a3363c058cc8101d6036c0588d9103a220d41278d7726b248dc66182fd0ada361421086831b1a07246b990750d7a3f4c3a1869700ee001c3de8d88906b07440588d91190203ac6c081af01b60174613883505fa40bc6bb803d2a4208d4a9680750ada162c2c68d7b0d2a408c6c28c2d232611bc6c3888789ca363241ac0b11b22320407581af01ba20d46bb803d0dc201d46b9869103921ad46c688870942126c6c28d8b0b1a3a9c4eb8cc99b06361c2268d88906b02c46c88c8101d6330c6c284210d0601ec6c6869103921ad416cd0751ae5074664080eb1b0206bc06d8d7d055e0e7c12881d105fa44b482a41d1990236041cf82af01d64d646bb82d904f209ec6bd81fb04e502c664080eb1b0206bc06d80b103a235cc0e48d8d0ce220d46be825119923f5c17e870926b21a54a9a8d76906b320407581d11ae607246c68473016206bc06d80d5019e01746138835049e35dc6bf81f326b21a0c91b82fd06260c246c285870c3a04746158d83219a48eca4d8690906b3634239883505fa40bc6bb8ccfa056332ea96808d1af520d66c08d8d0ce211cc07581af20aa1dc4825856d246e20d48158d76999303ac1cf825120760dfa661c0db0b1a48ba341c0eb094211bc3e58d8883a302c40d78c81011607446c2856f08e210843418cc3049e07cc6bb41d1827205b40e8808b016203746408c27199200cc0f98d770816093c2c7902b204611b42728d86999302c46408c4b1987042404581af01b61aa2058c0db190202c415b82bd056235ec6c08d7d03f6072c0e38d751ae235cc0ad8cb91aee00f412786e1197b0bf411a4cb9a05e0e3c90d4c9580d60084070920505520b341618d7b1af235f40f68c9504521bbc3949149196716e4288d3e31b0d03be15d824908be11ec23a85e11b1a36246c3843301de1e8c2888482995b03bc8784891839e35d44488d8c98e33f1464041eb83f635ec0f98d7700560094638858d183a07ac6c24c7183f635ec0f98d77006600ac012889b1b0a12846c6915318e203f2655c1fb1af607cc6bb80330056009415b8d91183e454c6c684a11b0a328e2c6889a983f0adc6c882ab1afa3074638422b884209242b9822a92a354b46bd47f988ee36321b9c0fb058208dc1b98fc48edf21dc3ab86bc86e735c46ba8c871b1e007c026804f102e50646bf830b1b02360c6c78d89084a35d407d82c101060dcc21d8d8508c60eec60f873f0ede224ca0f8d8d0a4e128428943739b1235d46c7802100d2362c21f852b02ba16341ff89510ff23644070853908ce07241b98d72994308d4017814e99372de41278d771afe0c448174c97881a10b420283c11b05325601085730ae236148768d90992715b4648cd89058e35ec04682c11afa0b3c6c8805f055203d423386af0d4e1ca436185dd0bc216e43388d871b1a13a46b99201191b0cf40ba4c8b837e017c17f8c890e7a420c845800f045d3226004800b1cc1321e0d981b518fb35c418d8d80983b02342c68d8500c6363c07180cd0192032c0628c7d190230c46c48d751afa118c155827b049a30748404c7d8b1a36146c780e3007a1084127807918fa1a4263fc27b05b531f66c48c7d08c6119c6c2858d1b2131f66ba8d8901c6033406486b50e7200f42b6808d184e31f46c2841b22121ef45bc80110d2e1b7463f80bd056a) (ReplayFast.packedGroup 6 0x51e6198146863f02dc15480ff005e2ed423e847f08f236246c28d8d1b0e1cec11e82fd186e0c7c6b884a120a630ce7ea9512863f00bc05b82a90e7608f4613811502320c7c18d8d81257630ca61bc41b17fe320239dcbb508fa361423c8d87077e11fc6c68d89016e030407f80310036008c0148c270ada363c20c83f50e761b0c61b833b05f24d9c1a3811d1ae530de5da856d08f2361c23f8d8d08fa361405b82a901fe00bc00782771af60ad46c0839b21fa0bf460ed18f1ae12ed605b82a9004600a4017800f01c22ed413b8d7b056a360411b8c1d186d2ed601482a9004602dc018801b005e309c17c848d0d0308dc1a3c58529b102ee95b8ff106b502de1548023005200bc0078d79055a0acc6be8d7b016e43fc13940b79af20acc6bd82a9005e09dc15d8d9108f2361c23e8d85077e11fc6c680231b120acc6bd82ad1afa0ae46c080c1017602dc07f8031003600a419d82f9069e0d1c6b993670d8a41e47f38d7703d21a0401e8c8117fe2ed265cc14d1ae11ca60db8c5281df15c415d824904521bbc3ab872901dd2e5e017800f172e119c0e8856d0066017c6508cb91af207ec6bd808d056e423c3b885dd0b724f846c34cb9994207440f3802b001e0aec65c808d011e35ec6c382bf03ea11d46bb8c31190209046ba822902b6416434890d899730aec02f846703a2079c007873d211608bc17f8d7f1b020b0c98f4ca1836635d2619c2b51af500260df869500be07446168d7b0d221ce409c800900221df415c82af1af235f46198c81247e15b42c687bd1b0930ce0fd83732a590dde0df805f03a2056c0038ca10d221a5439c86b5028200240088c331b22433c6c284630f7a30b42b6837699430744645c0770866363a003c1bf00be07440008007000600f40a08d770d7a41bc91b87430ada1ef46c2858d1b2230ce23382bd0e79205e007814c8f8b0914a8547919b0a1e442b78d8e8f2336141dd8463081a16261fa90790ea23f7a2b3cd831b0a0eec2318063012e10340e8800f08ee159c6c88d750882019407d8c3121f644041618d791af636042bc81b504ca30b22b3c477001e0b1461884408a1f074428788771b09143e20684e51fbe3632272c3c9081a14ac2558c27088a2da42338d912532143c2728d77113616240fc89ae8a1f01ac1698d8f0042159c3e2850e8acf363c1268021040a1034035800f0872360c40b85671b02315c8a945679fae1c243c885b10ada159a287c2d3190203f4125816722a6143c83947cb88fa003c1628c3318611f2615680f103d208a482187cb1b1a1194952808f0f911f2e7e6935b04411a961688511801e4c7a20ec0eb07ef059c03b42d9811a09ec84041afa27e0f241e08cc8828b003c15482b1186235f2058c7ed1af9003e0588c81001e10340a28d8501ba03241fb40b1801e36240a28d8501ba10c42138cb91b1501f621d8fcc801f362400781451b0a1184288400f9b1207440d780b11aea0b64640800f1b02072c0e381cf1ae248046c6807d083a362c24d81430f961af220ec2d91902051420e8d8480fb1a946c481d1028a361403e8d79035e03240ae8d8b08761aac3f68d7725f635f2007cd8903a202c416c8c810d4a35d403e8d7900c206bc15c800f1ae207346298d8c801f01f46bc80611b12074435281af05721cf484581451b0a0bfc117800f083a41a4440c15d1b151a966c481d1028a361403e8d7901ba023c04580b71b0e35cc1e481c5038e07246b88d811b1a322c24d84030876362a16ccd751b12074403e8d7905b2022c00080091ae607140e38d711b02056c9a2917a85b335d46c481d1016201f46bc81af1b1e092416c86a51b1a0ae46c08cdb00f61a6c3e5c7571fbd1c861248d8e83a303cc6ba40b18ada05146c280b11902074421c8d83028a36142b3c9d7112508960fa828d04e507460a28d8501ba1022058c56d028a36146c480dd0162074420291df0782088690a8d86816301f46bc82b9044a08846c08cdb19ba02c20e8c56d00fa35e40e88d8b19ae363c1248ca100021c820e8c1451b0a01f46bc81af086e363c6c18249007e43c404781d0828b362403e8d7900c206bc0a28d71039607140e68d811ae636346ba82b9011603cc2b38c810836314a2b3cce11b1205146b881c51ae6022c0d7807d1af201846ba80f30396360415c81cd1b1a103462941459b12118c03e8d7900c206bc0a28d8b1aea03cc2b384a11b1a073c0e48d811ae6480415c82ff01161cf4834907902b63204670876f881a10f46c791051b05159e6c48d7501e6118c03e8d7900c206bc06487cb1902159c6c081c71ae6022c3b788810e7a41e41fc840d010522063b78d891aea159c6c081cf1b1a149c23180f300fa35e41568d7d110210347df83f8910336246ba846301e61f2c3f68c808edf01f45cd8d788acf36246ba846301e601f46bc82b91736322a0a2cd751b1203cc3b7815d00fa35e444081450acd3386064808299bf03ac6ba4cdda09201ea66dc1cb19ab35d40ad8d7099733a9c6c14ca180fa35e412482d91b1a10d403d86910d2a1ad49148d810396071c6b88d7309364804a87472199ae01f46bc8061035e41840458d73038a071c390486584920aec4324887a46609da16cc07d1af206bc0e681cf1ae20b646c047218e6e36022b3c2ff1b0113ae13b837f867605d216cd34b1ae9))) (q (q (ReplayFast.packedGroup 6 0x176c2758c8086b736240e880711ae2017c22f847b1b1a070405b84751b0e023c3be869104ce00c409f849b080e362c21b843b1b064604640426780e235c405b80ff0062099c22f847b08ea36346c38d890382023c0e890830936362c1ad8407086e484a1adc26708f636340388d7108be07046c481d101fe02dc23a8d87011e420c02f86af0eae423c3b8847d1b22033400d856d07fe01fc6408d8f0866120c28685e084cf00c42018071081a1bac7e986970a1e320435d8d7904ce35f42f19211086e0d6c6c145e3943255146c7431f88ce0c7c6c84267805e099c16085e28d77143c64086eb1fa61a5c35d9043081a02dc37d86f91afa02cc133450f8dd61af43ab8439087635d46c48d831b16224c2878d7d04ce1f2c5c146f9881a02dc39086f900f11bee12287c50df3001411346eb80e235c465080711ae203fc0a085db10691b262c685f08d73092449386e48bb710ec4408d7484cf01c46b8805f016e00c413382c105860afc6bc8d811af606fc04686eb19ae1cf21c0c6b92545099e0388d71016e03fc0118029001e038461880e31b1232046ba815b036605048348fd300021a5c64540c3811a01c46b880b701fe00a4017800f037e099c6be83811af20b040618c31190235d40ad85db20d2178e6258d910b1a08da2edc2c1005e32f2061c2671afa0e046bc82c100e235c40df808d00be02dc017845f08f611d423e80c3211e36346c38d910e4a1dc42dc90ef0ce20bf42f1856d04790e060388d71037e023402f80b705fe0e0422f847b08fa030c6c68d910e4a43ba1c0c0711ae20bfc0f682671afa06fc046805f016e00c401486eb0df21c8c39e826b0702176c6c882c50f9632042c7cd751b1e056c66e86ec84cf01c46b881bf00be00c41338d7905fe1b2422f847b08fa48c46c687271b21099e1338d73023a046c0388d71037e017c0178c270b1e1bec06f845f08f611f411e92311b1a364417e87278e4e43ba37dcc2704ce35cc08d811d0b1e1fea375d08b22564a8a133c0ff00e235c40df826702e91b26205856d25461bac392837d1ae916de17e823884cf01c46b881bf011a017c05b86c7018604641338d7886b746246c7426788be00c4205858d03d7312c6c841198d921c9c37e86c5211607b417f8267044e0b5c8944071823201c46c882cf1af207ac1658d7b0036032c1628d7d061a440c17e8bb4861b091463841eb823201c46c881151ae60b446c082cb1af60cf418680ff0b6e1b9a038c11903d635f415f82c11af635e437d86e700e215b434388df0e423202038c6fb0dce04640f58d7d058235e403081151ae60b0c6c082bf1af60cf40f6811706b60c3404580b718e61a9c4328d850af24abc46f8c8100e2248a432c11901be1fee018840a8df704546b9811903d635f41618d81057e35ec19e830d01fe16de361817483d707ac6bc8d7f06222ed20f5cb3103d515de3868d8889d721946c7449f80f6103420141eb9896018450c830d023204546b9808b016e423c3859043165e037c06582c91af607b495781eb1b090c3608a89671ae507ae0078c951b1d04666ba890f1b22312c08a8d730362046424f80290046003c18680e101c607ac6bc8061011602dc07f802f01861b1c59e84eb1af504662bb8d85023215ee6c3856d13ad15de4878d91093e00a4011800f061a038407186fb1b0207ac6bc81151ae602dc2bc84710af504662db8d85121e36442368447093e00a4011800f061a038407186fb1b0207ac6bc81151ae6046405b80ff0062102c2b685770ff636322dbc90f1b2207ac6bc85790b6d243e18686fb1b02046408b8031184e52242b691771b0a16dc2258d868b6f127c0148023001e0c3407080e30df636040f58d79022a35cc05b84690af7259c04586e505fa437a2bbc061011606f437280c305fa1b1c1cd833b26cd127e014830d03d611266bc833f99ba363a186c6fb1b0207ac6bc8115022e033466b830d067e2cc46be8d7f22be0eac7ed82ee867f045408c833f1b0a11ec23a84f4867f36240f58d7919ae0c346bd81ed08be018408a8d73011602dc07f8c251852243c6c8847f08f236346c381bd186e0efc061873d0d5e41c436390790e8e15dc2bd936702e2544c224833f093e16dc7dc490f83da117c08a8d73016e006c95785790dde2cf43a181bd191a36341df84771b0d0c3637d8d8116be35fc186890e96bf2d7c23b802f024609da646c45f019a0fd43de8c8c96bf04546b9808b016e117c0f58d7900c2030c3638b5f1b221cf483c80cd01fe006c0178d8704ee0cec9b38d8d08f636146c48579077e43cc1fa8c8d9902103403f4b5f81fe00bc23f8ca31b191bee37d86c7022a35cc1b58117005e2d7c0dd80ff191933760078247049235f46188c808df71bec66b81151ae606ec0f58d7900c2022c08c8117016e309c0618d8908c611846c28d8722ee275a66dc4651b111bee37d8cd783a236225afcb5f1af533262b88d8e98e711c42368c728df7364408a8d7303760dac0f58d7900c2022c08b80b701fe00bc5af8d7b03da0cf437d826b0b72361c66b8cc90185335e018845f08951bee07f86fb19931b1c0ba4b5f84ee4adc13941eb96be07aa2c7c5870b1e1872651d36718670cec13b4bb5801e054239dc02f046d0c7e0188ca283d700bc11a40b7816e0aa40178235016e0c7c6c882bd03d5) (ReplayFast.packedGroup 6 0x1c46b8805f016e15e40f7873d0dca41e48458b31045e35f400981e907ea35dc6c4841b221632020f5c1191b1a030c6b981eb043a35f406582591af201c46b8805f016e006c39e908b045a36441658d7b061a440a116c0b31b0a02dc2bc8b310459087612c8d79016636140388d7100be02dc16282bf1b2235ec2bc808d043a4a8a12cc1191b1a09641638d7b059e364404680b7058235f450c80711ae2017c1668d81037e1abc3a380c31ae602cc6c284e90fb2361a12ccd8900e235c412c833b1b22099c41a433b818635cc08e811b005e309c34042599b12335c0618d73023a046c0388d71016e03fc0178c2704b232046ba81b304ce36441a38175047a0bf4834426781663614038802f046a363c1b982dd1af909660388d7119ae02dc07f802f03de1aa40df8d81005e0b7a0f7c1191b1a030c6b981eb811e282208cc02f023235e40f582cd197a04646bc81eb00e235c40e080b31b0a12840618d73016e03fc66b9083011a31246bd41eb9b0202cc6c280ff00e235c40f590530d7a1d0c83781191af20704250805f016e335c8418c2d0d0507ae08c8d7905fa01c46b881c1005e08e46498234823301c46b881eb05fe04646c041eb816636140f58d910af201c46b881c1094202dc07f8cd71912420a08cc1191afa02cc6c281eb1b2215e40f7800f05fa4c7c6bf41ef816636140388d7101fe0afc1618d7b1b020bfc1c0905283d704646be82c502ea07ac6ba4175818635cc017808d02ea35ea0f5c1191afa335c0388d71038202cc6c284a1016e03fc8369083227a0bf417f86a51b0104660388d71038202cc6c284a100be02dc07f801b143207ac6408d75023236440f7906d0d5e05743a18d8b0ede02020f7c02f011a35ec0f794f8823328640388d71038202cc6c284a1016e15e4598811883df030c6b980b31b0a01c46b880ff06760d3c6c082ff20a643541be41eb943201c46b881c10166361425080b7048a2e6c08c4175830a09da08cd19912ae0fea061c1ef03d6030c038816d29c202cc6c2811908d2361c48c8596823305d46c081ef1afa04640078a1900e235c40dc808b00be02dc07f86a70d86096417e837f0735096604580c31af201c46b881b903de35f450c81eb0ada02dc59886e482eb07bc6be80c31af201c46b882ff02e907be0f78d91018635e40388d710372022c0598d85016e03fc014800f058a335c12c8c31190235d46c4815b08c635fc91690691b1a0bf417f8c6f1b0109660f78d9100e235c40dc808b0166361402f80b708be11e423f86af1b0e36346c4874304cd07ae0f78d9100e235c40dc808b0166361402f80b71afa286412c86af0e8607ac23c847f1b0e36346c48267877e128461b83f283d7003c0f78d911afa0464014802303d509666be811903de36440118029001e117c0f5d2ab01c105d608c8a19005e0d6c13381eb186635ea08cc1ef1b22030c6bc80711ae206e405b80ff05a20b2c6c08d7b067a04640ba41ef816636141c881ef018635e40388d710586360417f8cd704b107be66b80b31b0a07bc1c8c5771af907be0388d71018635e412c8d7f05fe36040f7851084b302cc6c2847100e235c40dc80b70116017c3578743211e410c0618d790af203fc83486e5045e2cc400981e91afa0fd46bb840d00e63f0464041ef8166361423880c31af215e4038816d1ae206e4045805f016e03fc6128c2905fa0bdc08f848519ae423c357906921061b94821874309462cc4117801303d207bc1fa86f11b1201cc20c8258818700bc061839114324cc46be439181860d6c0178391058e0b341608d7b1b0235f42db82668723030c39d435b81662cac6c242df96ba08d20f5c0711ae2022c02f81ea84cf01c46b8808b00be0cf40f5d1871ae9030e03880b302da030c16785850062006c0118029005e309c2468b3f0469030ea7087950b22185c08f40b380e235c465080c31af207ac640872100e235c413382ff1b0202dc1ad856d016607ac64084eb05fa003c6bf82df1afa0eac1c88d8903a22cf46bd91f31ae6022c83881e916ae35da16fc0b7143202cc1ad856d03d632041228b3d1af601c46b8826705fe360417e893305be022c1ce8b3885bf286449982df00164bf438444eb85860b246be8d7b1432091459e40c383d63204059826705fa01c46b8805f005e426ca9682351b1e35f46bd82cd143209446c081bf018648c41b6870b13a507ae1ad856d04ce0bf40388d71005e35d40d984eb03d63602275c4eb00e235c46ba81b301660d6c0118029001e0ffc61e8d891b1e03840e882d105860b346c88d7d04ea35e2275c03100362dea24fc0cd080502ce24f80b31b01127e05f835b0ada099c17e80711ae200bc0f5c2ff1af2324411a40b38166320422f80711ae2008c014800f093e038416881ea893f30f40d7831f9b1211946c640b380e235c418f8cc301650c7e22f826705fa00a4017800f063e032c6c78251049235f487d8d78863f08d43908d7881670c7c059845f0062127a18fc06d08be099c17e80711ae21a4482c8d8908ce11946c88d8d063e35e46c782ff049213ac6c08d7f18de03f2275c35b0ada099c0388d710046003c17f86871b0248146bd435b8062102c13382fd00e235c405b80ff006200bc06f845f08f611d423e823d1b1a361c6c48d911af2070404781d106b641b42038d71081a)) (q (ReplayFast.packedGroup 6 0x2da43aa870b1fae32146c0400d817235e46c780fb1afa36240308d850832118c071807d0ada018c6ba8065002606cc0ff8b690ea21d543a790790e160fd416c83f91fae00341df8d831b021df46c3804f1956527a0ffcd89019a35d4007851d0a4e146c6c640b980c236146c78d890832118c07d8d7d01c60334065807d0ada00846ba8cdd055a087405c407d80c236146c780211aea01f46bc857303fe032c06680e301f633746be8d8901720ab42318419043b0b7c97889aa83ff01846c28d8f00fa35e42b9807f1b2200846ba8065001e02c46be82c5067636240708d8708c6106423f83bf0b123632058cd7900c2363c0108065001e091c05880e1057e3622058cd8f048e01846c2857300fe36446ba82cb05a235ec6c080b10d0d06be0278fc480fb01fc6c88d75059e548491f9431245e321c6bd801d1aee3f1404680611b0a018c6c780e301f635f46c482ab04f60934231908080c3018403f8d911b12087444d40619b1e01fc6c887cb1afa36240108065002615b42c68d79055a091c0308709211608a40f381e91aee01340ff406184d235ec03f8d910f9635f46c7858d1af2091c156856d00c2362450c8d75001e3f5c0d782db1b0235c413c8c5704ea35dc3e48d8b0a5601f213ac04d217d09a603f8d910f9635f46c7858d1af2091c156856d00c228646ba868721161c247eb8b67035e36046bb8d71009a30f4040406180fe36443e58d7d08fa363c0108d7500ca003c07082a9059e0b2c1688d791af6360412381ed00c215b411480b1a1161c247eb40619aea01fc6c882d11b0206d41658d7b011a1f2c6be8d8f059e35e41238061055228646c48fd70e0a1df42308d870792226a03fcd8f0042019400980b10ae215bc6bc8d851b1201fc6bb804d03e607fe10e803480ff363c058856f1b0a15c46bc856d00fe032c0ff823680ff363c058856d0ade36146c4846703a215c46bc923f1af60adc0108d75001e01fc20684390876360c6c5852b0906224c3aa84750e1643ec6be824d18fd01fe03f91f710e502c60588d88828b0ac439e40b184d236146c782dd1afa1fb40588d8b04d236146c782dd1afa35d421e8d830f2236342b3888c816302c443c82691b0a363c20c81d108e2018c0108d7510ee1d443ab907907ea0fe41df84991b0e36341868477028a1aba058c2691b0a363c16e8d7d01f610640e884710bae00846ba800f0b2a43ec05882751b0610f46c588770ea241e41fa83f9077e12643fc8d8684eb09a46c285d70b2a02c46c78021001e0b746be80fb21f635d43c88d8d08ee2232058cd8f05ba02c2134c269019a11d46c48d8704ea175c1348d891f5a0cf46ba847b1b1a149c23a835b280a174c2e88a93180a302410485411126156a19ecd7508f636346c48527067a291c1add5730a6d0cf623a8d871b12033413ac3ff010a4852134cd8f00420194009826904ea35f4123824d1af235dc02681f3006a0f041e689ae84eb09a46c78021001e03ec87d88df1af109a66c78021001e09a46bc8fad1afa03ec87d42699b1e00840a28d7504d236340db82751b020d6c6be8a19067a3f5a1adc2691b1a35d40db84731b1e00840a28065001e03ec8808d7b19ae2cf213ac4731b1e00846ba800f165a35f41618c3084d3363c01081451aea09a405f81b5036236042708d7284d3363c01081451aea09a46be8a19067a3f5c6c08c4b04e90cf60308d8f0042019400987090e0a422c8cb82292562361c0f38d770792013401a42699b1e00840a28065001e03ec8808c311af60b0c6c0833d05fe09a219ec6870dce1d1407d835b06e6404419e43738d0e1b9c83381ed06e232cc135435b8dd20cf66b984e91b0e11b41de8fca835f35d40098fd71b0240fc6bf40b9855a118c20c857316d21d4483c908b229d01f603e8d7503660ab40308d8f14320084032842f18a636340d788e5087202e423384611b22361c8a984e51b0254bc3aa40b9855a01847de407d855a363c04780b90016361c1e4847500fa362c2178b690ea2422c895822880fb023c03e8d86867711e41628c30861b35d40db81b11b1a13a46b942df9aea004c29390c51b190b66231840f21f10b1e6ba846308fe36345ff852716d10afe6c28d79055a074422f870d1b2211fc6c68c3712d62e6c4d54269816635c2133cd9108fe363403181d108be07cc0fd8d771af60aac16c822f122109666be8a1908fa11d46c88d87046e07cc0fd8d771af60934134422f8382070c63e422d88f6102c10ec3c1079208820f7c15b184107ae9aa8d751b1205d66bf82fd06220c2c6b883771b01054e12282ad1432004c0078695211601ec37d921105fa054a08cc245055a28642b687a31b0e160c6c740c39ae206fc39b40b799be3202059c013102d01c616082de802702cc6c280c31ae6004c237846914123632009ccd700e235c465082591af202cc6c281751b02004c16182c905a235f46bd8d91011a07b42bc8b312579004e0f782591af2004c6bf82fd02ea36040598d85001e2e6c05b8b31263e35f205bc2591af2030c6b980711ae2017c05b802f167a41c46bd81e9069e47c48f98d77243609e41ce90391af9004e0598d8504b235e408c80131b1905d60598d8500e235c412c8d790232363417f801383d6004c6c8817508fe2e6c05b82591af200a419f86e4802709646bc80b31b0a) (q (ReplayFast.packedGroup 6 0x1ec114840d07e215b42048d84816b02cc6b8807901c60034640808d011602d46bd8d7326421bb2037c0b1001602cc6b8807901c600346408d7503661bb46bf82fd075601bc046808b167501be0598d7100f235d40d98d8901c603340068c8100ba1df48308691007e01ec077806f1b0502c603c80cd0196031419f406f8836362c7538d84801702cc6b8807901c600346408d81037e35d40ad800b02a635e2005c0b31ae20034640800b1afa35d4058902f1aee333c030c00d190240bc66c400b81620034640800b049609140f68d7703e635e2005c07901c60034640805d016635c46c081bf00161cf4845877d0d2202c406681191b0601846bc82ff25e61b9437d8d890ada01bc03f91331b090186058800d1902018401e8d7703d707cc03c80cb0469018605880b31ae236040df800d1902017403c80e30016004c007806120c104660068c81007e07aa005c0b11b0202cc6b8807901960234000800b1af604646bb81f503da07ac348905903de4d646bc41ef85fe089a0f6c079019600346408245046a35e20f5c07901c600346408013001e018403a4119816202cc6b88d81001a320412581191af20bfc40f4119999602c608c8d791b1201e400680b101f907a60f98c2a816300340588c80823302cc6b88d81037e01e4071800d190204640a9c72125e504660598d71001a20d2077c43102ce01ea061c4b709862e4203cc079012f02cc6508d7080f3362404b81e91b0a01e40778d79055a003464082451432030c6c1803f084e43c4493808f0af5030e08c8d7b012a025c0f48d8500d601e40778d79055a003464082451432017400783c101861cf40478d8708ea03841658d9102a615b449381d1881a3f320a9c0ef1af2332443c40c383d236140a9840302a6025c0f48d85001a320403c80ef1af2091450c84751b0e023c203856d018624cc6c041199b12025c0f48d8500f203bc6bc82ad001a32041228a1900ba003c04681ed167a48c439e856d0dfa1dc434a81191b060f040a991df255a10146c38d9101be16e481b826b0bbe0e741b8912f1b01054e0068c8100f203bc6bc82451b121a5408c8d8303d23614206843702a5046601f842716f1030e04b807901de35e4156800d1902091450c8013001e074437240979b12336c6c6807901de35e41568a19001a320412280b30232030c6c081e91b0a01ac23384611b22361c04b915282330c7c0f48d8526b6360c6c4800d190202fc0f48d8500f203bc6bc8461084e361c08c89d683d3362403c80ef1af20ab40068c81048a286420d8463173619ea0e8c2ff197103be07782cf1e8601e2077cd8900d201e4169800d1902003c6c7802104a210cc07080ef04b2361416e8d9104ce11fc23c823d1b1a361c17e822f184212840a3951300061d0c34d807e81df363c03c82d301de1b246c240ef8ada0034640843300f20b746c8847f08f236346c390f320f21d447ef8d7480f335f403c8d8e816f54b481782a4816305d46ba407f88362de203ec24103d200f45bc820d0dc61a6203cc00d190201e42b680ef00f2008400785710ae636446c282c5054101e60068c8100f201a46bc824900ce35c40068c8119861f9a03cc021001a3204009800f184e01e4124824f1af235dc6bf90fb205e07cc189845f0612337c6158d8300fa36148c181ef1ae901f66c18475112501e603e8d9100420034640800f00fe01e46bc8595057602c488080e11af602dc161808d0d0e360484581d1016635c40df82ff18961ae20e8c00d190210b421a8d831b164d6c62592291b1901e603f807d1b22008400790fb03d636143ca8d89001a320421080210026309c0e880791aee40bc0f986411856360c16c803f0e861a6c5bc41eb88be004c23d840107fe36246c681eb006e3f441188b9683d700346408d89086607445bc86990d361e4c3ab85b30906190c28e852309be362a03fc00d190201fc077c1eb1af102e6811823680f300346408421007a117c009800f232601e46c3869108ee1ce46c683f91122308462d407f80fa36440068c81001e0aec05891011af602dc34390590d2202e46c2847100fd02e60068c81192e0034640807b00f200fc0598d8324220f0421b840481630aec0068c8108be335c03f8d8508f611d46c48d8d1b0e10cc3d180ef037a070c0f68d731b0235ec1a7921b03d235da03fc4210cf501f6010800d1902003c1628d8901c2074422f847d08f211fc6c28d871b1a43cc047874120f2410c03e807f232600f46bb92371af248a43438d811af6486c148834f06963f9a03fc00d190209241278d79246e35da03ec0211b12003464084791b0e11f46c290f30e861a6c3a0904308fe363422f843303a201f46bc858b00fe326c66a807680ff00346408013184e000c01f803d1b0635dc81781f318560bf418c8c1c80fb00346408013001e0924115807b05fa018662e8d74801b003c0328d8f004201fc6c8807d001a01846be82c50bca0382030cd89001a01f42b680611b0a01fc6c88d8f004201940078463083202c416780e108f20b1c6c38751077e0992006c07d00fe36446c7802100ca004c61380cb01f635f46c480b91af2162c006824d1aee35fc026935903e60c2401a834718560f3c110400d80fa01fc6c880b91af2162c2c28d8f01f635f46c480611b0a10642318d75001e309c0068d7105be) (ReplayFast.packedGroup 6 0x4a1a0e9cb2103a6263c0ea856715ce160e5808af5283a1cbc1d141d38ada4dec2b38ae703a62c7c89384ab16022bd424383d709fe1afc2bdc5c30a4350440edc3672a19074e590837115ce21f443f862909a61ac499394a10c9211cc58987c30b521cd494d90a903b6074c158925a896b263c590862926f6140c2878b2109462b5c2ac8ac5131e2c042908908894714142b38ae7096a128c2d789fa896b159ca3544a3896a263c590937b0946187c94187bb0a061eb4a0885cb1fb2189c58944b5896a4a222b3c4b51602242457a8567163e4a244c785778a02049434582628a6714142994567896a135429c455b896e2c022acc35f0ba6089c1f485578a0a19ba290c1d51f4e138685083a2896b12d42f585d709c22c7c57a8b0109622c7c285930b1641143ea0893b489c312d42858b0109c2135457a8ae70a1e17ac59085d70a2214843ac93ad1fda504c58945218c6647aa288c4ff15e9143e58084e115ea121c26a8ae70956142c58c901d0ece1d6ca0e44e1a24e12d427044eb8b4e27ea272c5a704463c8225dc4bb264513862f584bb88fe1da225ac6690ba2174c5898a6d1602128c58f945915ce2bd427f93ad0ebe1e14a2789fa89472c0459085d116262bd41ee84ff29e907ae0f58f9483db0d8c0f644758a8617642bf428b813e140c7d8828a88e3173caba446d889212ec4a04449889212fc2658bac889324d42588936880312d43d48baf128612f45ea43fba8f23d3a182c223027e0c121fcc0591fd604ca1e7c3931e9d0f2e7588e6b02b6343a1dec53f04590e5e30f90988723197417887ae87030dc4a1491b90d621f0c290873507450dfe25680b086fb0dc433b43739fee003219fc2150432174c861433d88fe0b4428381cf067e0dcc1b281ad06fa0cf40498ff7021e549c07e437d86e60b440e78507067e0d940d68017021e04ca1bbc4bf114d0dce16881cf0a0e0cfc0be8396868306cc0f0433f835254f4975433d839e0b4423f9153240a024c8ae85072a790cee30c82f705ea49ec96f4329830e07242764099813209f46df431f95c60c4e1ee8adc861b48d418683d714510c361ee923485bf26345798125120d080e2e8820285bb0db41bd8b8e8257058c764904502550b6e03f846325b50b660b6850b09e90b1e3d685ff0aad0afe2de8e9306810aee886948906a50ade1e58406855b236c76042a596522cda150c4c323550a4614882a119ce090475742a1849608fc67242919d56338c1228ea884eb174c940426ba8aa1562134c65d2769099e2e2924e84cb0994133884304d2149c68142699db609246824267907a093c1218d1b0a4e345a132c2651d5a3bec2938ef484cb099413382411d6a149c796426799ea149c6b74265a58a3c9a12cd3bb23de0e0c08a923f065508be2e993ec845b0f74972422b86ce069a112c501044908a695a8ff12879089e2e985f2844b04948dd4221824a26220ffd32d03fe132c2688bd4843b4dfc4a2420d8cd60eba0ffd32d17f24cb42628bdc83f707ec4aa8947095a253a0afd34302be37740b28cc082bf057c0ac8ca483f74e1c8ab894283df0d941d841ed85d20eba0f5c415084e357a0f4d2b5064905d603481e882a74b4445f41458606126c3d5411986f60bc409f84bf0d1903be1309556818316ac51d40bf896202c205ac36b264d02ce05581a28163121c1ee84ff0921025e88585f280f3512c6034071839e146a037c6190c220c8a030c131259900de07c8328802703c40a2400f909223041ba837b123500361b283b2801703cc8b5400983e648dc10a89392621001e02a949e800b03aca7d4003800e0bf40078d79016635c40018079000a40bc6bb8c1f12a100160068004800f003c6bc80b31ae200346408d7502b6000c03c80e30026001c6be82ab055e002c6bd8d811b0a363c0fd84212a8a01bc34890d11ae5001e0078d79000602cc6b88079000e36040048d7b183e35dc0f980708013001c6c0800f1af201840598d71001a32046ba815b00f2038c00981fb00de35cc3708037007a35dc1468212800f01e46c4800f1af201840598d71001a32046ba815b0006030405e80e3057a001c6c880750d220024977406fa44a47c428388cc801f02cc6b8800d190235d40ad807901c601bc6bb90d90d361d5c0018d89018203340078d8f08663f7c2418d8d0a3a146a037c003055a35f41598d7b00f2032c112406180f2033406580c5089235d4001800d190201bc6c082af1afa36240ba80608017000c1578d81055635ec1588d91055a35e45ae8fae80070034001800581fa01e2001c00b000602fc0598d7100f2038c06680cb018a00346408c4b1b1235d46c88465000a056c6c68d791afe31bc6c0833f25e5002e00180bf016635c403c80e3019a032c062800d19020bf4005858f1af1002e6c480059656361423284671b1a36442c6822c8007002c0028d79000601be5ae800d190240c466c4003816635c40068c81198602cc6b88ca1001600146bc806f016635c403c80e3001a320402e9061000600f48348d7705fa07aa037c08d011635ec6248d72800b02cc6b8800d1902330c058807901c601bc6be80b5073a434c058807901c600346408075012e000400240b58162002c0598d71016a3284002c06f1afa02c40598d7100f2038c066800d190201743be873d20c22db4348908b000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f441f47038cc617aa18fc31f07ae2bc233ec67d032a062c6ca46b98e061ae213dc27b1b65127e1e08439093d1fce20987f2906b3e3c7cd840f1f3907fe1af8352828f12840a341fb83fe07ea2b0c61d091b12342458034843301347e280cb245e15840f982190b0a26ba10cc8352a5601347e280cb043248ba41ac04d1f8a032c917856103e6161c4d74561906a158404b48438962130c51d421983e63f8410c483d88ce120a41ac04d222104d686d81350ad1014e0298218903f13ec9b548178cb219745c241b9902e06c40dc8e56902f3a64728480d901a06e40d981bf1d2d203640681b10376396a406ce531c9d201e23c844a8ff702549ae46f781161bda1a6c1c7069a2032391c41b26911c163918705134d1fe61ae83528fcf3e947d593c48fb33bbc1218f068f970194025955e8f93552450947c5841229c23d7c50309fe26d23d5c04f07d51ea67bc95171e251e8e58284b115f117be23f85ee8f2351dca714075807603ac0b080748e7b0234155873c8ef30754a2947258baa1c94a4c927a84d7173416b820904d5097627f83dd04ba08b23b7c6150c32164a3b3c66b282e1d6614b85f28e9b0d9c4c847478b3e14fc7c947178c4247321a1c36d0e2e0d0a3a2c82d16e51cee39d8ae50b5e27e23a1d38b13b51d062a186388e771694a38473782ba3262392c7250ac51cbe22e8af88e4f1c9c2d585af17151c9e9d88a1a8e4b46dc108856a8e472654382c70513660dec4cb472191f2049455d470d921626440928af68e1352e456445559cf639a42aa8e7486870db41a1470586e20db44ce46fd9f52488a37dce150df34b5c73146f19352140427c89ac85ef186417b94248ddb2c1c4c581d915a5138627091b88dd70ae415a8efc8dd30dc435846e7918a231a372c6150c1e186c443414b822e052a371c6190c2a186c91994a28dc30ca427946c986f619da09dc1b10275160e2e5858288eb18c423a44a5895e129212cc2f704b11b0e07988768d7b18cc9b246bb8832201a35cc5c929951ace046955c81db03b4aa2468b805e1a2a173c36505cd1ab627e919e8c170914915434987520d2215bc60b056d1aa614990128b7703ec2dd46a781ca54ca0d2c2e903491a9601c95508bff062ca88402d805a17fa2efc6430bbd176e2e985da8d47019480a42e186c60b82346c5cb1f9d1a2e00d94068d0f13fc6d7467182b233c22ffc0192765177e3148c008bb70d8ca4b446d88da24f22dfc5d10b7d16de2d493d88af70d747be413b81ce04ea2adc613268d107e0e186710d5910562e885e507fe16fa0f5c1eb082a107c20b84111aa507ae0f5855b0856108c6ae455b9f0610c46a741eb83d63e12298d2e71ebd0ade3088619056d1446166823a86930d2485741d383a62c2c590939b0a622c7c0e98b0b0ab62c042888531163e15ec0e985b9161515ee2db8ad703a61a3458545318bfe18940e98b0b09f62bd458084870a62176c2bd8b1307ba1a1c35f457b83a62c2c4848b0109f617fc2db8ad723ba0b4c2ef86a28a63074c58585b715ae14c448481dd16022bd427d85ff0b86114c353453195ea074c58584fb0bfe16dc56b857b131e076429887770eb62424580812523cd15ee345857b0d491a9e3b192d28d4b2bd431181d3161613ec2ff85b715ae481c346c1dd12111a2e31281d30d0f4e04341c50719e5178e1b6858a8bb7074c2db890915ae2c2c4c781d90bfe2c0457a8131090e049462082248b6f2c843418ab10c6a178c2eb81d31616176c4c78b01121216dc28693d526c91a0e1178b2125b22c7c314861f0bc6175c0e98b0b26f6176c4c78a6d08e21f6c9b28b008d0308dc91b85490ac9178e2f19323162519ee17691dc8bc7178c2ffc5b71601178e31085db131e14440e98b0b26f62c8448481d727d22c022edc1d31616176c58085df8a1a2c822edcb010b6e176c1b585df163e1ac459045df845e177c4fd45e1827e163a2efc1d31ff22b149c08a6d0bb60dac2888b0b164218cc33b87db0fba4a3438992d916262ac48ee8889075649b458c45db86ca074c58590d707623fe456285db065a2ac4484813f0b1e2c822edc1d30b6e435c7fc93810a222c7c316850e8b731de4986452d8ba60ba419f949684af18f49de92c324b20b3c9ac41298b4a088c12b4045890e18b426184f90c924e643dc87b70f821d6c3b2877b04c64b4c25384890a5a01140d98155025203cc35991248b6f074c58584b91211163e1bd82f11ffd129627c84a48b1b077426292e08b170bc47fd458983aa0e8a2c1c4ff0e99089631182248acf049492245218c3e4e92269c62725a912d625f945c83a7242457a8b210ace2b9c26481d3163e4e8425a94a11625074e2b38ae7099213fc1eb862326f6074c2698625298a263c0929397282213ae28291b289a7159c57385c30ba2174c58983d915ea13fc26494eb1f0242720e9c1d31589128e2e98fd883a7074c56b84a3163e2c8496c8ab106f6074c56b84a3163e159c57392d916022ac41788ffb09d61c420e9cb210ace2b9c0e984d3131e07542c144eb8eb6507457a44d38ace2b9c26984bd1601134e58c84d3163e159c57384eb16324dec2b38ae70b1217445808af5090e0f5c27f85210d7d16262b38ae71626188429f85cb1f261e1428887b289a72c842b38ae70b46134c94184b50f7252843c08b130a7e) (ReplayFast.packedGroup 6 0x28342d58ac08fef4144034864306721874192920909ce4efa279c5eb0c860ce433486410b2a1dbc2c9832727c6185c95a84f28f6b39dc0ad8d3c8e230ce419281e9839a01a205dc2f3234a07a405d44738e221ed42d584728f6b28942588a2288db190c23684dd0f691fd61f490508faf13fc3d047b587c6190c19c8f5b061a16ac2d78ae28f13190c3888bcd0b5618223a2c3a105a630d2388c5af0b52131c51945678ace23fc25f8aec8acf12c426589008aa3074c2e3937b160a0a0457c45358bca0ffc2ca44e195d616a458b44498c5a4ed42a894f4808b143402243918b9e0a2a181d2b506550c0632c865b18210b7632d8b7e856704343f242698a1a12dc985418f8996159a0a2c7b71f521ee43cc93710a162fcc9a7825b088e466c0e94119866a1b2206cc18f154e046406c874504d211cc3d782f106f618bc30f82b305ba1c443ed814517590b762e5924a856712c456f426996e22dbc28085cb0fea148206cc18f154e036408c91b90f6e3ea41598ab905ba236c13487f709fa2eba134c62f04d10b768dc87b90e321ed40b682f10f6e1c3c317837b0602087c803850b0c3e2b8c28284f109de3f3424286130c2e0e442cb853f0a822f42159d1b90f7226ec4d0837b264e175c8d489b526f625e427f928c831f2a9c08c8bcf138218bc9bd85cb0a0611241cb40d98232063c15980d917ca0b742398b8709564dec2e587af060511ce44b8bb08607187c3d08fbb0fae1f6c169850b278a14d42eb86690bd903660c780d9176d0ace0c787891681063e08c89110c5e0b7441991b90d624c9c3dc87b70f8611cc38c875b0e1e1cd448982f10f6a555c1818301011604241599469279e42a427088d1126a4c940c7818b04c513869e781d509c1244e5b089a1233a2472419c9c1171e20cc49f4911969a2d1c5928999168218a428082698b9609a2364c06503de47b40e79288889316ac516411982322f9408c844915d62ae48dc87b71f522b843648ade91b72f143648bba905b1714a7b4449823211249bd8b4d168e2d047638b45237213e43dc882d06d64a3486b8a72905b20b45a6411991b62bac55c88fd02322b7a46dc449169a2d1c4898b490c5224441b588db1121244686b8a730e962812448d44d0d6119fe12d81a488932a9c55c82dd15d611244948119171111260c4844909c30bc47d290070fce138492087b90f8611cc38c87352aae52f485482ab0cfd20b65a288ab168519fe078867e8e8b22444da42dd8e8a2ccc3a282dd16c11d163a2836d105a2d32487c6211be124262e6926691cb16945e548df8b962b8a46dcb4b097e2d0a466c4ab28bd1e5e3bf87972805231e6e68f6f118b11547ae429b835a015414d48c184122b8a228c4511182113c2268dc491833d5c22a8dc688a337247b384511eb111262248ae8917f39cc75c458b86da0774805858a91534f5c38d48a7978e12dc5de4893a3ea069a0a3c1c10202051a112c487044922464df84b1136d223e31683968ff703e40564017802e1fea2b0c0170ac1123600b848c8e4b005c392457b802e15ea3c8c0170f210bde00b82f68677005c19d488d802e4cf21b9c01706e5001e00b80069113005ca8c4887802e55ea440c017167d21fe00b91b690ef005c9214385802e0e12436c01728ed0be600b82f890cf005c7be4861802e4cfa42ec01724f5215e00b9204909f005c87f4845802e454a41cc0171fed20be00b8fc881c3005c0704035802e00d240cc12511f920260ea83a68fef140427c89b88bf71afc2fd93b48feb16ac50546b98d724bd23c4c4b116851ae635c87888fe3471489346f98b56167451543778c560e5a10bc3612a12519206cc4b11785035617d812c816308b49e180b080d708c4a2d406999060532033c5f70c02491200bc017103101961b283b6802f005c42e40279dee35ac1208f28804b33a46a085271a79008e27e8fee802f219c033822f002e009403286690046084c06c94170ed1008e03285092262005c01383eb004a085c011812f10c220e470b8e1b08aa000a032c06700d601a40328027002e009410980d510b611041d691db07d5035e1f680aa81ab01940358441004e005c8ee83ea818f508c7154067804a005c03380d500d2019406380d705de084c235406790ce019c11383e90ba60e1c3f880d50046005c09788611c59019e3f8822701aa0ddc034806700ca4c143fb8e2d108a1be23f8c3770fe2215c0ea81dd10da1fd433683671012516419c47f590ae0ddc0ee886d03aa089c1f485d30fe20e1c404917110ed0dde43387f506ee135443b482586c2379a0f8c46307e503560f8882510ce21fc06a84d5105d20ce0ea91b086ef0ce43f840d581aa220441980d503e221dc42787f511520ddc034806b0b2a175c0f888570fce4c9ca78888e910307c489388771151035641980d701aa2204327863f073207c442b806b00d2019c43b87f5111e229c1ba813f1cda39f42b98e80910320bc43fd0b50fe116e625b85b890ef01ac03284428fe321dc3f8487d836e078243bc06700ca008c00b8133259921ce8bf811523ea071494a47958c3a0d44a9d46bb8d7635a4a7e8f968dcb186430a861b0b2e4aa43ca42c985921b9235dd3010d763582432c2f1155921262a481f30ac920fe5428a8f09622a1a002cf771ec611bc7b18ec51ede39ec0028d428cfb)) (q (ReplayFast.packedGroup 6 0x452c22043e7a21a47ba134c3e70bae04e413443e7827202b48d4835b0cb218a42f585c31ff2152c388834709a24ed2056c6e3027202b42eb822f06b616dc944945f0a160f9a2dbc35b0e221eac4c585b70ddf132c5f485a5146516de28186290cb24ed42e78a6886b716dc37740ad8dc608bc01085eb0be20bb41ad80ad25020724140c517107102b609c85f10bd64e0417685c3045e04c405687110df24a4c14080031316027c54446e382721b8c2eb826885bb197416e47cb9f66534c20f42698f963ecc2db8269083d1f2e37786f904d20d1e1a38a448f57239c2d289588f131c4458885a513ed1c462ce93e68df328f42d28bfa8ddf29442d28c0e8dc704e42f585c327021b8c37784fb160d1bbe27d8fb28dc71fdca0093b48b6f16742d58a54883f190c2ce8898868f1694602417786ca141c0bb841e856b16dc37c85b711ca28a2106c20d0bd907ae5408bbf144a36945dd4139827207ac1a3822f02620d949448509056a03240e4841fa2c254f215ac13903d60d1c098945f09564a24285864327960ad41b5841f0d62138220fd3cb02624a24010841f107217c434594330679107e01080cd08f620bc388810f04e90ad6a2f9289004200341b98fe308f60ad426e42298a3214da0f5c13904520d1c09c93810242187c1178a9903d6138431487890c921ee43dd875b0f5616bc2d4830d148a4df451941eb868e07ac84a864309b61b8c889844483d704e437784e1068e4a3c1178a992702190c30f802109be252c8dc87bb1fd204c420f85f110721eac2d781eb24420c3423d83ab1dc11eaea0687ac883f175c2f2841f264d1c465b1952708811bbe09c83470c8604c426d86e30036043c8898445209e3f14aad82ed0be51b8e5b195270889164601088392ace0382114c591045111768d485d7264e0dac86b422985e60e0c9dd822923dd107e1b58372868f04e420f8897095608bc10a8643004213741a3843b07fe4f7c2858519107217c42eb90cf261611ac4ff43478272107c44b864309ba12ac1a3822f00421104827918527be142c28c8517107217c42eb930b06361174001944513b6027c54d40798c8607ec03c441f827208bc320841f277647bc0c28ff10ddd107e09c822f1532190c0fd841f09c250a4a0685af0b521ade27f8a32883f190c0fd81390d6e0d1c1178a99088a413c20f83ef86ca4aca1a3c347112e04e41a3903d07dd0ff61fe85ab285227fa1fed429162d0fbe320802127be146428b88390be2154489a83b3076e211418380fd078e01541f54347827208bc35b83470a160f8c1e986430fee07ec245917928ce0fbc1fe83ff08720fac28d81cd039252743f294e711a623544e28ffc89170324a1043478d6e444c1f181390c8200841a383fd07fe10e41f5805509161bbc371838b071220e407e80e08ddf4eec0c192948dc704e435b834707c60ffc24583fd07d64f8c32181fb045e2a6437192b529ce107a371c6410656186c27684f700f1122e09c93e30c8607ec1178a990042433c7f885f10bd647bc41c866909e205dc20fc9c500f10d1e88983e30c82008422193dd0f563f14446848b0786032417694d5083e053418a83468d6f190c26d4347a26a53bc1d78309068d14b61b1852c8b230e0c86b45878b5e16a44fb45858c86137a2a5c9d10b56207a03cd381285201e49bc883289a3134425b894d0b56238a279c64106460c9411981490d6d138e47685ab12b512a6010884f044d11b699a882e88cf53cc3ed4347868e17c220fc4ed0cca187218dca390b562faa060c0c1037e16ac5eb41bf945e12dc51840c189c612c426180c0827311b4320864309e604e42f283ff0a6a164426d854a827304e4279846d0c86008418d81fb09b6107c18c83091cf2146c06481c91d46022c0848f6d28ce0c2476080f3062a3d3c18c8e79037e0bf41fe90cf10da3dd423382bd20d2054c0aa804b1c69107e279864309b607ec18d813908da152c19c8c7500e2190438843e789564c2a18dc13909e6190c038851b039a518a15ad2a1088104e6279846d0c82190c26d81390bca0ffc29a854b0b2104e63fb84f30c8607ec32487c30e6a1edc3b284db06723dc47b6846518ea11b42b68021095204e417986e306320c547998e791e9e023415a805f037e0c6c867844327ba3d84827886d1b960ee41f3431b9e9e3dc47b684650be23dd4a4282d3083e1ba407983a6827331d43208139219e10fc9ee83c707d504e63208c750a96187424282311eda3dc420682fd004216441f783fd02720c6c73c8ec11fbe1d4483787cd1c6a044c3e58b630889152e2c3858508864f747f285f0895313cc32184db067207ec7b68c751ee211b420686410ada0bf478784a929060bcc3718f3325461bbc3ab8fdf1d8112a632086170c32152c19392b5089613d21c7c38d071d04e63fb8641064a521409c84a910650e3e1c780e0868f0d1c2a8c6630be513ce27985d727be142c44b84ab2616154244bc5050a751fde31488968dd328842d58ba689e711b42f585d30be2529c82886690c82190c010833909e608cc618853b0a6e12ac28586e90b2211042a591132542053496694db06d61ac448646e98bd619a438185d30be213cc29b850b0a7612ac11885c322ea19042c387f705e61ba44f685ab15a51ba63748550912f18b4419cbfd0b56290a374c6e92852) (ReplayFast.packedGroup 6 0x13cc1b581cf07da14e403084ab264e2432191c9750b4a277212cc0ad0ba2008c0a385eb217a17cc12c82ef2556174493f8641282e0f841098849258610dc44b4259815a174401181470bd619ec19184d108fa0e2c7e2841f08820f7c12c441f815a174401181470bd60c8c268847f217a14e429b84f70956469c8f785b684b302b401181470ba217ac33d832309a211fc2b2841f0c2209642c284ab0a6e13dc2db438b8ba217cc00d83e12872107a114c50504510c8e33d85d10be6008419d86270c82505c20a859107160024191850522cd134e23f853689a317443b44147815a008c2e881470be60acc01180ad0ba217ac2eb81470c86134ca5b8bb309a252642a9856b1fd61da406e94c92a064c9a268c0ad0ba204f426884cb0a96435a269c0ad23ba02b4a0b82b3852e14142694147815a528481282b3296e53240a342b38f5e16bc2d1850312dd051e32c85df0a1d00de95a82b2804700dc0a380ad004616742ef84970c86136c19c8c77068e008428786098e4a16e6018868a8b3b051c01180ad004216749dd8ff902f21c922cec22f006e177c1a384970b3916161569466868f13ec27f858485c3302c2d28a4a83db1da42f5847d28cd051e01b8643015a136c1a3867b05c2445c0f6822f256a190c26d8497026227143f289630b4a051ca1489dc83db00dc32184db068e08bc01b864309b60d1c17080ad0046125c81381ed0c224b7c1f090bf23de27142db4347892e190c1a342e1815a17442b28611004615ac20f8c15006e125c4e2867b04b239fc17085b68aa708dca1893ee883f1744010856b182a21720f6c0210676174420f949103d9125e24b8553096e161224bc4c309622fd42d28a3a88af19243dc875b092e0c5422b45b78bbe16769c0850e8b0b2f842d28a308aa72f642d28a2e88af50a457c423197da169451c4037815a008c2e8927f0c820f842a280210676189c32184570462174420a94170cf60d942c8838b001a435c01b9195241a4aca22bc0ad0046174493f864107c21514010833b0c4e190c22b82318672520c118856088af02b401185d1082a190c010833b0cf616441c590d703f6174493f91fb0cf639fc09883e1282e19041098849258650f421b88730fca264c24289c50ba249fc1e98456846719042f382330b2513f621c82192585133626191568187030c5cc84b11725120654a84c31515115e8dc94290f724c7454543158b8e074a156c89b0bd5057e46b81d503b2254a0a3c5cf12f5008e0a380ad294252dc0af82ad0c52192401187c109021dec22b85a5178e2ef418a89bc88af25a45128315144d0ab615686090b4a229a156c4cd0559008e31485af0b460ab422b8a3f12de1434011448da83e048a240cb8d142d057e2c280ad0ba213f40a384d1296e190ca508be502be152c098949d21ae08340a6801b232a523a106c0dd0ed1057e09e8481281e24e42408feb281e02b4a50814709a216140af85d10aca1864308820d07160532240c0ad2942051c268858502be17442b194150c3218442a4820d071604f4246415f8ba213f4098815e88af1204156441f8042107c96f805b10da115c195441f8ba2186420f454b86d60eac806932686b718641ad43198c320c6228acd3f1c6a058476044fda97652bc2b544d189a216942d7893a89a323842d188e8841b0c8c11b943105ca0832246d1950299115e2e88849286246a4109441f8a920caca1892370bd90d6e30881ec868f0ce4192c1311c6a3b0416f85a510250c665dc856483db0c9c0f68324862b1434a7442cb85825502156c5af0b46291a0f6c8492915051e32180ad0ba2528498894171296137c0f6805b0a8a190417e855307ca470c7f58081078204bc9618fe123f6175c1848319055a3d847b48d3f1c6a39e49858421028d07b6988941700b619042e883e523860f0496191fb062a0c240f68bb8856b49d4a6f844484d3172ca824139891a13d2056c139083e1eac377841f068e169409c82b506b618a405682690f56115c4ec82cb0a1214dc28584d10d61115e2d2845703aa42ec2658be888af0b4c16b8227152d0d1e09c80ad083e1eac1ad82b50596115c1a394c50b861bbc31486590d6e4ed222bc7ab04d20d6c4b681d50dde140c31490bb28520b4c2e185f2883f04e438843478e0615441f494aa856b0b2c09c835b083e0d1c22b85a5056a13f45fd42b5827202b420f826908ae16941a3835b056a276222bc139083e0d1c1ad82cb08ae1be427ec8ab09a30dac412445782720d6c20f8347015a09a44b682b589fa07641a382b50b721be220fc13906b619642e587ca85970b2c09c80ad0bae1b8c1ad8629083e1eac22b85a5174a2df41b88779264e23344ec44578c52283c50d83710cea4c9c3f184ab07cd107e2ce85ab142223a450e8371264e132c51a43e78e6a1d12165c139015a17ac2f885c30ba652d4169861f06b64e0490483e7083e16945d28b7d181a0b2c54b441f941e286c5268a4f13c60dc428a43e78c3e16742d58a11143a294c4f282cb86e242a47dd82610e5a3cdc37f845705110ad615a83470a1a1be215acfb30a1a107a134cba50b4a286a056c0ad23de04e415a923f04d21344165822f07ce037423f847904e600bc28291b525290f9e09c8269015a47bc15a83e709a308bc2f585f10cd20b941768273003a00cc7e2853707d6))) (q (q (ReplayFast.packedGroup 6 0x266169809881e303c4617400b836e002a0f1c1b703c500560478014890313fc346445d9a26221a22bcecb10ed11268498892887f23bc98788f887fb4e4c4c443cf879e12c42658920879f247c25f8b748737055c7454373a7023dfa1b6c4ab0a7607ea192c4db1ee5063e03c865d0bee180432d89a516ee063c492431b86f62af2118c4ff15e5036627f83728183140c27f89c8816f06343ea4079816e01e406c80210c120302113c37513d1030605b82270956517c060422780f2089c16982310bae08bc18d836d264e112434486e8863701e405b85d3044e0fa4a628682844f089c03c4231a42e01e205bc079016e032406684a8816f008c11880dd00f2174c06c8021016e0c6c2558497105e14e218dc079004208c406e85d3063620bc9ef431b8c86008c03c80d9046208bc198831b016f037c2e985e50a6a17c48ba82350d4202da0c1c18302710c6e26d8324846301e42e980d9004208c4392831b05f6089c3b483ff282d0c6e03c8231004603641cd93850ba60f3c98883d30bd61d9c8ed85d709ee159c18d872f08ad0c6e99384570e0a003c390812506f62aa2118c0790ba60ff4118831b044e0fa49fb431b8046190c19b80c109b63b0440985ab06350ffe427828d10a90c6e09892931c6908c618d8023270a174c1b682310bd6175c1ff431b8e860c6c419857709c50ffe32193270cea12ac5ca83e787ce1f8a118c0230c860cdc06084db04610ff601184eb00f105fe1af8031003621dc433826d02fe03821e7c0790ba61da21d7c4cd12910e6e01087250062006ca4c85d306c60ba48d4905d05464434a7c8591070a05fc2bd4347824613c2191c8c31195096630786e48463008c1b683ce8327074c5678abd14ca4c3c55540c3905615cc05ad54d1b2e064c748407980f202d411885d1064602d411882591542521c31385d129da4e0403c80230186468a12cc231016a174403c8259064717ac3b4847f2511096603c849700f20d1c9c4423180f21e2205ac23107fa174403c80b50b6e17ac3b4847f064614e42558258816b01e411883fd004647742e885eb0ed211fc2eb8643066a52ac29c84ab0a6e19b405a83b086e7140c4e3428b8bb2074a118c23105150b865ac84c316a50a2e03c828b138a0c8c12ccaa1004650248d1854b14ae0962145c02300f250244e294290b0e1694145854b0b9e279a145c5c712e108c603c849681870b84261823080f301e414580c30ba20e6c2f5945f09560dcc27f8af8873701e4199c4fb09fe2bba061c07909ee0ccc255853b01850dce2eb944d26150cce03c833309fe0c6a199c02301b20a2c06182150c860cd419983731f020db21b9c891051505de27d84ff169d030e1458ff900f2008c061839306da008c321821506623bb427d956e81870084011828b1ff20dcc03c817709ee03643218215018617941ff85350be2426c00e887b09b610fa061c3650046190c010883901c20e6c28d85e727c613b430986170186164a1cdc3650046190c010883901c2179c2ca80c3859a0cd41d74079851601e41cd86270ba24c44a7683d328be4e0425580c287370a2c03c88cd0735112601185a2873716742d443338042019419983ff0a6a426c29e801d07350cce0f786c905da0e12061d38908922be203cc07905163fe49c0845d0902008c06180ad107e0b5c19988370f4511761458ff9004617ec98883d3270a19243dc938908ba2be22fdd3810b532a642d440798046036403c85d100420a2c7fc8373082a05dc2c8439b90f611021b9c0cb019203341cd837280f32a641458ff900f116de28184ff13990db601186e70bf616ac37485b706da281a2fdc023140216ac37345b7942a16ac5c0428b87fa4c44a0b83d3040a0a2c2d7c4ff0a062612145c28b14e2298ca7a8a6485171744a08937b0516261c4c994f513090a2e30f85f305a60a2a1fec3fd0b5e16ac9b045af8a06258a1feca9907f916a60119429276a18bc2d143fd87fa16a42d58905097e2bf22d4c8dd097e27ca2d1ca070b562d6a2cec6590cb64f2418045878b9e171c54e40d981b21cea2a5c61f0c9255f43dc44eb8c86524a270c5cf0b8e2a0a14cc2990be1097e12f92f7262a353a239d47d1a7a10847af41eb9092084a0a2c6290ce9036606c89f10b5e2b7206cd2cf03d603640a2931107a652842e8862709c217ac2eb84730b5e4dec3d781d30b8e17ea239c023270a19243db8fa913fe13ac23944e1804613842d78aeb15962a9c4c193d115c1138601189ff12c627b44f493d113e911ce500867488bb1d6c9698b0488932a842fd41eb8b0e051681280d988e6008c9c281eb0ba603640a28bcf168e11745c586490f861cd42a5414581b216bc4fb40d98b5616a451184e10b3a008c2d485ab140a190c06c93850c9211240a28726889316a49bd8adf0f5e11222cec1eb0b0f04f401190b683d707ac2c38ae283d7008c32185a90b56172c06c8f8100464e149bd861f144607ac4b48501235d152e3f385d7238e46fa287c65d0cb629f227ec10f2ab513ce2a292c307824fe220fc4fb0d1e1af21c5c5091fe9096632c865b182506fe3348562828f032c73f40ad908606fa011c0ad0ba2051c3b48023015a17442f5847f27bd051e05685d10046051c2f9825905d608bc01087250bd6175c19d86270c8649fc3209417082a13f425481490672) (ReplayFast.packedGroup 6 0xb941d484c685cb07b42e89417295217ac60a85a90c32184494c855306564ad43e34193915a38da09ad4a1282e064a089c11302690906a088372846f137c7b94193a3ba0ba4a0a8193048201e49c089c5282208720c9c3ad281e47740f682e5046e064c1d4806f29510eb68ee83ad0325131e2e88556848347740f691ef243a503c12043b38c820bcc1c191ef27763fc4439943c86bb17bc28d435b86b61592170c35d07060eca0f6c07d045e01e4a0b81ed00fa0d9426383332822074c32d82e0898f1744313838683db01f40f682b30bb507b60f685af282e2f9c03c8a630b9e1822159c67b1cfe50520f6c64900fa0acc25584c703da2a9a159c6490566074a33ec0791efd192603c807d0b5e192431786450f721d6c3df878f03a6505c2e894150bd60f4c2eb92d315fe1d044f946498956131c2588adf03db505c2e8867b03d913ae27581d2854f03ec1534639a6f61e82304d37b072d09de32e8a14828f051c13b4601a5061edc7d48521018203643c184ec8bf718a432c83970bc7172c2f145e7897240822f1c5cf13c516ae42d8fe52a9d087610e8f7e86ef21fc2b0421d86ee08722d4c6170ac90a1e1439443281516963cb92f48b474d54006442d885a34aa170cf7f05c20e5a2ced0df21ad0d0e0ec83428b0702b45248a41095a28da272c3f109c90b4616885828b231884870407f9bc6384a01ec03d00fd160e9e694d709dd15fe29f857e85c318ac31782e0886b10d42c181dd13a9161e310956a8b0724c421a89b08b0313fc3ef457b8bae4a12112c4b3044914561a9839906a6071c1ac443188622362215c42b0a2a32d22bbd21f0bd50ca627483288adf1d841bf454d81be4f4a152c81d054a0dec5948b64882315349d484111f16105c7c3454d906a1fcc7c484191f09104621184111f2d152eabc829e8a7b208c59a837106ea2c9a29ac4ef09ea19a49d1443583ae07545d0443192aa0764498442f82be24ba1cdce4d073635b205ac0b519a510b679882451dfd10ae37d81611bd110a6215842d086a10a42178d52885710b4218842b084635a2218cd5908623e2a298cecf1ab2056c74244739d12483c666442d88e610b421284271ad910b66b3842d1f39145696b8cd0848317442a48568816b19f412080b4899b140c94644b5896a343a265c4cb0ae215cc7b244cb9e1215bc78a44bf9e3e3c6c2078f24896b3c2420d8f0c894f3b446b6815b1d1511ce7c78f8908663552139c2e5075609cc3fc40c788e6091406344739c4e055c73741e581d6079212fc25f0d7510fe239843e864f14c41938dad1a7910fe6a18f6f08363d8a1fec2090d710c9e96e840f1a710c967b28f150ae63de2182d48b064d0bbe8fe888d11010b1e32387b90f761e0416342c98a86176431c42a18e4a528203ec56700f905de2e3852080fb074c03e88f700f20a8403e817705920bbc32587c30e6a296c16b880912f90bbe03c864b0f72187cabe8964859305dc03e80790592189c2e894ed154a192c3e1873513d2296c55182d721522ad2164c64b0f721e044f4954725ea2aba0bbc07d02ee0ace03c864b0f72187cabe897c82ef171c03e82b300f2129c0bb84ea856701f403c8aaf0c961ee42c18aa8854301f45524129a53a4a3c0d6407d80fa01e4094862f0c8a1ee432183370c3e0a84abe88ce854318bc32287b90c3e55f432184dd07fa261a094c2a10ba2190c19b8079025217cc7b790bd0566529c17794b101f23dac2278dcc856717442f982b30591064e28291da825301f403c8643066e3b1418b807d00f2196c2e384ca80fb0a842e886270c5e190c19b80790c8a1ee438c8325298a129c03e9195241a04a421f85d10be6442c0a792cc825301e431786450f721c6455b8a5f01de2b6a03ec643054201e419b83250c4e1744a6284a700fa505c31786450f6e1c3c3df878f0dea1ee438c8193060a12d416b930f087e2ae45618073025112d625a88f314f6178c54844b58a86088c7d1858114ee0fc453c4305864a0a8431385d1298a01e42539417032618bc32287b90e32278498789ea832701e431786450f6e1c3c3dc871913da23ec55b819315aa0bc4182407da82e17442f585f32aca456c7db807d01f23cd2253c62707d90c9603c8643066e0c92164d41704f201f4a4c823880fb153c2068f73282a3bc4789903d1a8601f47b742a18c5e01e430f86450f720a8425f82a1099a2bc403c862f0c8a1edc3b2870f15fa24141648487027e129c2858123269d0a8615080790b8a196c2d78f7e8953237410488ee8543133403c862f0c8a1edc38787b90e3212a415084b51f02145225ac6450f7e0d9c2e983ed07d20d2e806882c854318bc03c86450f7212a42e2865b0c86136c1a58903054223fa254c4a915d90d2e3218337096a0d2c8fa909322e5145621f85e314ba36944f544eb8cb63dfa271c9ed0412297a266c62f15a601e432287b90eb62b3c05f8acc80cf049428080671e45132e31786f1235512feabe898a895301e42c143fd86962e8c25a40b382a247d484980c901650d2e25a90930a290c5e83283fc859324142f18ac082ff00a40bf40f581ea20f20f1c0f303c501ae2a6806a83770d2c164414b862e052a0b7c1bb02dd125e32d91ac858f188416342a189f20a8216cc44705b106f60de876a85830b0434042db88360b6a133c65b04cd)) (q (ReplayFast.packedGroup 6 0x1be678680cd0df23c4c2128ea71e0d1be67868f0908323c4a378c18d09d23a7a377c8071e291ba66878eb101921b8a373c3cb02c2432471146e58d4e1b8e1e5816120fa388a364ce9f256a39aa35dceb11a1e0f2c0b0904d1c451ae6424941a8d6f1d3c9a04377989e19ba107c20f04220dda358c16122d91a8631e84dc885f057c217468f84da0a8a139c2ab04e51a3617880ef06f61c6c3898ffa850f0dc414344e189c2425a345c98310322b72344c03b113d1a0628691e10d79047e30b8619023d11ce20684c12052101c018814f08e519f625984ad12050ebe31083ae8ce700748b44671811a4562324c9fd2a9229ba323d027059f151431e93f926b2037c167840327790df6964837c8c3b081402242bf86f60afa0c9c5d106be526431f85530325182617981fe8c0b190431382f322dd180e03c85208c0301e49cf45fb842211722fcc211041e00d22fbc32f0c7e0ce221fc43f15d1049e3088619024e536a2f7cd371e0a09247a942ff9b260bfc6dc45e39336027c53a45df8ba217ac94c847927fe4b7a0fcc61d03f2046c44445b781d601ea1adc35b0e122b6a0d4c1ad0352043ca9345a989c62b4a0afc8d702be075c5cf455b80b60154a6644f983da01f2156c2ad088113c60be8ed70c1e3f6a26fc4ad0a1a13e424386bd211a1f6c3f0875b0ef650ac92e4015802a1b1c65144cd807e01dcab480eb1d65131e0a78151003603247e244c3a93a22c4261867102c632da261c8b10e6e3272153c4b3097228c2143c2d7050d05962e982a6818f086c1cd80c702b2059465f82471975031e0638d19048e34ca1cdc39b02b2059466842a7a09e0a9c04141579c1e33bc0ab8e5c8983102420380cd1c2112de31f865288df3c242378f10892b008c1ca447585ae0e42235d23f29160d4a233c5d9161d0f3e3209311282e13cc02d951e856f0adc814856287672b4c0ee8904875f188c57843ad91d625cc5208225146d0ea61f18ef284d31884134436986d2074a1cbd1e72012179a1c4c6bf0c06243a13bc65904ed0e0e32c93ea86434db49b483210ab60b443b742e7a8820b9a1b9c4870b010da624384af24c90d6e23386bc86ab130431883f10a1a3ff2137c26f2ab10d2e06d80dd0bd10ca60878b62861700cc9db41ed8c860c0c17481ed04810c0e2a782f7842a011217ac97f0a022aea170d1e90dfa1dfa120c07904810b1e163806726c2019c16382e100460c542908b1685cf0f7424a42e5813e49e2163c2e10046090211bc521046d09062e585af0a42090416342e1808a01f2163c61f058e17e42fb8df08567027c6da426389ce0ca2122c24504c509ce07987288307033c0c1415f873a057a131c4630e4504f617a82f6824f0b2c1954045808a27fc0938643027909061ee8af8827b0ba42ed813d21ae413c19a830b08d508de9d78396843b3c0c28d404580f201120f6c33500c90116093804521221efc1b185d305d20d2c0e9404580f2049c033839d15e208740c481ed160e011457e41ed83da08760338af109fe42443dc875b2526098c57e41ed8a1221442e990d70a6e0b9c42291a8824f087409381ed004627fc57c8a7107ba15743c38761017e2c1210ec12703da019c10e8023056642443dc87812ac2074a10ec023046d07b60338b17024e019c534802300ce09ca093c079024e019c30f821d0bc607b2093c21d00ce27fc32183350482049a159d0910f721e0415989f1287e074a159ca3309fe17ea10ec21d0c860acc3e283351de10ace10e8067162d0906a2f81ef09560dac448421d80ce42443dc87810c52087412082730b9608242ae8fb50c0a0f741b290910f6e1c3c3218aa9066a23fc1d8836b1ff62bb2139c5cf0a4213fc578424194d208de2e58f8d0a41087610e8a690b9616bc290421da1221ee432c821d0b5e4a3210ed3610b9e14820f6c9ff0cb242443dc950513e9049e2f190910f72196409389e1099a258a093d3610a41026ea248fde80df0d9476b4067a82e5054093806f07c2019ca548c150c32184431385b90a0e026c1bb406f824e252c321806f0672049c03c823683270bcc1818354824f019c28480d98ba217ac26987688183196432d8c0280cf177c03c861f00ce271432387b901820ebc290812701b212dc5f14127898612c42e38bf681b3270cabe8bda8183177c03c8067138a0302033c5df00ce175403780790c4e036432387b71f524fdc25585050f4624ac1e7930925d903662ef80790b5e030618a819280cf01e43218067138a136c0fd9411043a04c432d909f1899019e03384ab112d019e2e8806f03da01e4313941100ce13dc06080d90c96155c3dc87bf0f6e0da42db87990f1e3ea417985d908ea049c33987b1043e111c285836b0c0213c4309830280cf01e4a0885211efe192c32d87b913be2fbc033895e83274dec8d5418f89c20e5a09ac0df0e2901bea0b822f00de04d40f6818f23ba0eac92b83650ba219eca0a8c1506b645e442e810d2565063e03781ed06ca1744a54867b282a30542a986190c2245e41958493256501be03791dd075607b41c1838900f2174415982e9299e064a037c06f05ca5002037c2e5138a07b4037854524b252fc2e183b3031e19f2037c2e5138a07b403c94a90566305403786190bb6090413982e080df1744a548c150aa601ba0c9c1311e6a064a172d1dd0c4e) (q (ReplayFast.packedGroup 6 0x3c342748070817b010c7838eb11e1a1bc403840a18096035202fc0431e0e3c3402f80a11d3e06240218f0700023ac407e86f91e1a343c37484cd007e115434894ff1b721b04052c0f91e020e7c782814b02e2042473540a180863c1c0008eb101fa186430a861b0df23c3407180cb18d201a468786e900ba133422a86951b7203e40528f010f2a13a477e8f0b08c21cf2034c04303be3c1a02fc0f708aa36e2021c0011d6203f437c8f0d01c603b468780fb01ee013c7808db90112010c787935b087a3c24031846300d202f40dd8e230346010402f80a10d3a09cc3be8f0505620cf478a41bb887a4a3a05eceb101da343c02780f71b72010c7878069087a4d6c00086190c2a1be47898597137a4aac2654069831206340ca8e9f271a388a021c0ed1a1e03dc6dc8eb11e1a010c3788654808703b468780f71b723c3403481bb008501a678680691d62000407e852b01da343c07b8db901f63c0434f80bd0377113c1e18f0a81fb06d40d98f05029639aa021c0f71b72000430a861b018a31a402180411daa388c08886a280d33ac400086190c2a0324634815d00d239aa076ceb100021854786806d0dd203b473581b301fa3c3c295865300661a5c34d86dd0eae448c0c482011e161bc46dc80f90376212c0fb82c711d50806786846107ed06ee00086f9000e044408d8e2302cf1a4c74f40fd9d6203b473581b300da1ba402e80011e1a038c9ad8f0908c603f407c8f0104e21a5439e8efd0402059c047808b1e163a7c08d800682cf00040368eb126b63c2407e80f91e0201740768e6b03663c3423180e30dd209c434a873d1dfa059c0dd8f0484e301b4019416780da3ac49ad8f0901fa03e47808f0d08c61ba402e80f10d2200ca076c001022e431205ec0010196031413c828304fa3b5477e81f700b60be4138405f8002186430a861b019631a413c827d00bd01c62268f0a80bf1e5477e40339a1e1be435385b71b7203e442540019e1a02f47848463052a36e402f8f0f0526343c75880f91e0200cc37c80cd01da107400081671e0a225c038416780ba03c435b40ed9e1a02f4784846300be3c3c1498d0f1d621a6c3ab9340817b02f4783805f1e1e0a4c68782951b723ac40b380f91e0200cc37c83c1229615b4789884b01da1a6438587931fae16c42d98f05004607b4a3040bd80be0a4c14a8db91e1a0f4c05e844d1e1611147e642959d620a4c687803900be3c3c01986f91e1a14ac20e816702771a5c36e813a85273c3407b8db902e60a4c24f8f08852703dc6dc8eb100be3c3c0198f0d089e3c2c2748e9f031a06c4149817101fe04248628e6a85271b2c3ab86c283bf03dc01e8db880bf3c341498db900be05ce22a8f0680bf017c1498db91e1a013c21e844f23ae3c2a02fc29300be3c240198eb101fb36e46878f0d0df201d407e81c10d8a1b6c16986a70d2205cc09dc13b089e3a7c2748f0a82e70224786846300c6038c6338529089e116478584e91d3e06340d881df02e61df41b79562852700cc37c80f701f2343c78081c1052603b478942939e1a00cc02f8f0901ee3ac407c8f0108c61be407180cd0d321a6c3858757090614744258fd700e23c12139c36b073e03c41da88a083833ac43738d0e817b03dc687803f1e120eec1e980f91e023c3423186f918ce31ac78984411096462416d869b0be21d5c2eb8b6908a6107c516405f80661be4786935b1e0e3c4c02f8db901ee03e4687884b1e02462434c844d0f263c2c4eb856d00f216ca02fc03326b63c1c01ec4551e1900ce7868f110066149c75840339e22017c78480331b7200f4786844f08aa3c2c78383c3100d01d603686f9019201d201ecf15007a3c0407d8d0f1d621be478680c91fbe1d4403ac6950dc900f604480631e1a119437c80e3056203d43a7877d0dee0704364403380be3c2478880331e223c2c0478eb101f23c040318f0d0df200f41398efc807b03e407b8f0d019601d401e8293234d00f66878d2d007a3b5203ac69b0eae01d2019cf0d08ca1be40718033090501d637c8f0d08ca038c24140339d6203dc68780631e1a119437c80e30ea21d3c83c843b01f23c0407b8d0f1e1a033415882ab1e2a3bf4225935f00660ee414a94f90f7a15b415d405f9e22017c03a8f0b079202f46dc80f90c1502f6788805f00ea3c2c1e480bd1a1e03ec305c6a51e0102f605e86f901c63ac43058e2302c206548a186a68d4b0ac4377460b9e1a119437c80e322c601b437c80c90c161a9a03acf0d08ca0fdc3a8869500ea3c0407c844f1b71182e83e83ca80eb1be478682af1e0a01d46dc844d1e0e182c24f8d0e8c17182c352407585a61be407b8d0f1d623c4c42580ed00ea0f2c8a28e2287ef1be4786844f1b7203e45b48f0080bf3c34788846500be36e407b80f91e020fdc687805d1d623c3423286f901c61d3c21dc00b0dee10ec1e5400b80ba1d443a786950016000403b43f78df22da4786405f9e1a3c4423280e3019a02241fb8e6b00be0704357877308aa3c1c289849b0dfb3a9c78743f787ee3ac237dc6f708774ad474f43f781123c3478883f7001610ec32ac44f1e1510ee02e8d0f1f9a275c21d8539098e3c4c32a8023116d0fde37c8f0d01c603343488455089e3c1c7858ea71f9a3c3c21c8d0f00720fda37ccf0d019a103437c8f0f0846105c783913b1e11) (ReplayFast.packedGroup 6 0x3c2c1df8f1323f241e43a886c2807f000404888451e2a073c0038f0b08f600fc07082a905863c0407a8755089a1dc478385dd078210e48a840139e1e103421184171e0e4504784400b9e22002c020801300f6010c25a403f800e00047e381cf10ae49ca009c033007a388c788805f1a1e00ec07580770d221b0435a8695007e001c785800b1e1211a4031808f00f636e402a80851cd604040d981410efa004c0e481cf1d3e3c141bc911e810b3c4401f807b1b720154048804115be002c78480071e1611a41df8033007a388c02f8d0f007603ac03b86910e720fd431b869500c612ac047800118d2319c63581cd002606c407e81b51d3e3c1408a91f5108a0c7478a83c70aea00d40f38679020a041c3038488802702440038f0b08d2018c04780010efa0aa400980e11e0211fc78a8671244e3bf202fc03f008200040424043a53a36e2020c03f081a001c785800b1e120efc2348063011e00f47118033000210f47868d0f1e2603cc01d80770042026c34886c50e721ad41fa84cb108a3c140da80f1185a3bf400b81c9039a3a7c73581030316447ca9c872b028100fe7838039800e00fa005c0071e164d6c01c8f06800f00f47118eb1000e01046dc40078016343ca6f90f5000e00f427485070455002e78680a5000e3ac401e8e2309d2059a003ceb11e1a03cc0038f0700663c440db8527008607840c490f51a1e109c00540438066001c78386db0d2a55a4687805f008502960038f07081a103c7e68f0880eb43d41f694de800f00f47118007014a36e2003c3c300aa0fac00091792932001c9ff80550002417423b93aa808702f46dc80750092010c06a8f070872475a06ac0d5017a36e403a804900024172021c0bd1b7201d4024800120ba035c7888f0f1e121264237803d1c46010c74f810303123c3429181bc80eb035c03a8f1081af035c00f941e81af548c78380bd1b72000482e80d583123ac401e8e231e1e010c74f8103036204ac7864043808613a478840439e1a3c3c019852301aa3ac40db80f303c21b7c3ab80431fbd035605e8db900ea062487a40bd807a388c052c0411d6101ee01e8e230083065402040759e1e00f47118d0f007600cc03a8f0c8087105c0e88f0880833c340b98f0d0caa01040e880431e1e3c34758852b00f6343c21c8fcc8083010c786803d1c4601042278f0b0786507c7868f0908c63c3c01980011e22148c44f81af1a1d010e78681730086000421e808480873c3401e8e230066343c02186a70d221a6c22786c10eae3c2c0528f1109d23a7c2ff8eb0814b3f7c75840439e1a010c6874071889e0f9402a8db880b300f47118033039a07247358eb11d3e062c1a0403d826231a402c803d1b72000402880d6807b01640c4851d007a3c1c0388d0f1d623c34052807b81ca00cc353807b0d2e3c4436e887c814b142429d928926b612d2038ceb11e1a016401e8f0700e200040dd8f0f03121474019853901423c2420b846300221e9c735401183660d0424e80110dad028621c914080e3039c75840599e1a028402c80711e1d004639c86b507e600440a140a18066240a03dc03302761a9a005cfdf036e03cc01987510ea6002c34a86dd0d4e01ecaa181e51b720b5476a90771e01004e0008013055e3c544228f048137343c019869501490166786813100b23c1c00084551b72067c0ce81a10142136a02cceb100b2026c2498e6a8137026c21e8d0f01e6103401980bd03660624363953f06523a7a02cc09b087a016475880f3081a0004097938d01fe043474f81b901aa1b1c0b8818d1cfe36e206acd0f006602f634b80a58d4e01ec6dc884b22aa216a050c275226d026e26c84011e1d01d62328523113d01c62958eb0806700cc758404388663c4a019c0010066343c0218e6b02aa42cc71140438066343c0218e2302c601a6787805fa07a3c1c7868455209e36e2021c0331a1e00043d3403f9e1600e62268f0c806701b40e081611c460f2c0198131039604340a78b6b114500ce03686e2800300cc01c8e9f000236e40c68eb08003000401c8e9f00660624758818b1c46044488c403980660624786803f1e22119400080c902360d340c38f0506a20bcc0e18efd007236e407b80f91a1e3c0475886b30a4e0e7c36e86bb03c900e6000803303120d34782811b0192061c1a88efd007e3c440e18f0d08ca038c01c8f0101f63ac4687805d00ea30b201cc0010066062408d80c9030e0d4477e808d069a3c14375803f1e22070c16980391a1e3ac40ca80a11c4500e6786803f1e22119400086190c2a186c37c8c6900da00e4656844f1a5a3c2c22a81f91e0d00ce75880331b723c3401f8f1108ca00040718527036e010c782814b1cd61154783805f0a261db43b9906f0dbe4afc0f08e23079605740dd8f0e80bf00fc78880cd0942126c37e8f08808700fc78881b71e1a149c00080e30192010c0f081e3073e3c0407d83cb022e0532021c03f1e223c3437c809a80673c3401f8f1108ca000407180f701f2343c7808eb100ba00cc0a58f05073e0abc0f186fb0dad00ce786803f1e223ac429380f701c639ac1e583410db61a54019403f80021be47868eb101fa010c78380691a1e1ba4266803f0d221b040388e9f00be1154a7f80a51b71017e05e8db91d6201c474f818b1c460144000811100be04b2038c0431e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x15042e2890b09f2016c47d83a50f721edc3cc8fa9121a00542ec806880b7243448583a50f721e640e985410b8a01e43158fb5040a00542ec867f0b7900564858629002a23ba004c6270ba2155c28280e523ba14ec06c94170a8a4c443b3843700b6184c004859680b703c428280e528b2189c2e8855701b21d9c54f931107be03dca0b813123ba442c02d92630a8a14dc28b8c17045203d4a7287c7110220e48fa8349205e0eb419b92cd0bde245c05e82fe81cb17448e180f50a0a03dc31380e50062007c370948f2366409a072c5050ba2470c07a84ed0a2e100c07d851929ca03c485e85f30ed230c4a0b931100b6039419a843e81eb17449e080f481f703ec06c86270ba21d9c2ab40fb8ba2470c06c9417106247ea06cc50501b103de31385d10aae2eac1b280f701f60f3ca6340fb81f6495c07b86270ba2155c1b28bab0bd6477409e91fb295503ee92b80f70ba216e4313855706ca2eaca6286130c2e186c8e1845b29524b7c8ee81752412414493040f78a0a174429b853b0a2e17cc3b480f7282e4c44a72902f26b6184c96140f78ba2141429b8517045214ec31394c50aae0d941c980f10bd642f42f9876918624c4435c935b258618f419888bb0bde27f2078c6270ba2155c078836500fa16e403385052942477490691550a6e01dc0d187690126139c09e91fa81eb1414a0f853681e3141431385d10aae019c07885632a3603d407b9291232a098c29b40f780ce141431385d10aae03c42b1951b01ea151c30b9311041613b428b876881eb17442b185490c22186430b93110c4e0d8c8d982970aa601f48bf85ed05a20caa078c0670c4e17442ab80f101e70a5c8ee40f180ce016c32185050ba2084c8ca802b03e617ac8ee8537045220bc862851710724aac03e8339064103b61c2838f00f9039e34582df07e22402072c5d10c4e49b431e84f322de0c2402040e3a94a1592070c5c90c05035e28185cf0f5903566e98f990b6902f647a88d880230cc400840bb89961ea2053c1f527210296aa389e881431924630409b89522412008c00100222c6a042c623155101ee0928aa880ef037406680d3105d01c606e80cd01be034c236406b83a601e490c40638446000200ac1d30e962372003c07d00f2074c32188fb0672018ca0b8ef1120a12a42e285410ba6243484887b90f6e1f0c3cc8fa90e6a01a42eb800711f2471c854400780fa23ec0e98063282e241403c864306723bc425485c50a82243484887b90f321edc7d480690bae01ac314921911ba081c32d861f0fde01c41b5838d25fe142c0918f6b1d36001c75282d9002a1214085868480e3190405d4069828a00f42de836b11f2096c304406383a6081403189050b8a1504300890c80c7190c03c833911ba01f432088fb121a42443df87b70dea3ea403185d7028a00f41b580bb11f1018e2a282050c82164c10f8f4304a5017e8ee910b0ba24b7ca1d83cd0559017648084871206243432c841f0b02175c02cd3231209012618a863f0cba0ebca2b86510c9e0cb4255804900b22bbc1b98afa80b30ccc32e805900ba2b3456791d306fd017632e81dd0f9e23fc2b7890080b30ccc02c8acd159e2b6c1bf850d202d016632e90cb0f9e0dc43b08b0506fe2be2024cafd160e2b4c1d9837d162d010e0b5825d049e1a1a020d27f24b2095c02d9138807f18f4a13403d86e2125201dc5d7092d004e2a185d9002500ce31e94170066191a01cc079111d00ce32785d1282e4c442a283e1086e07ac2cb401793e6082453240138b92098417882be8023545c192400b819e072408f8034800f0d3ca4640019d6200cc000800b036e3c3403d80f30a4e36e401c8f071cfe06240f086db00263c3401c8f070022001c78583c100e1004e008807b1b723c24009929d0969004e0038f0b077e1a5483c8f0d01e600f4711803303e2004c5018d0e80233c340038f0b00ee005c784840d00f636e40058f0d0a4e06dc01e8e23000210dc21c8f0f1a1e010c0084017881a01ec6dc800b1e1a06dc0038f0b006600041df80391e0e005c787849903e21cfc36e80431d91005e206807b1b72002c786852701e606dc0198001087a026c36d804303c1004e005849900d1004601d841d210a448a005c0071e16002c2308f0c8017002c788801300be3c5401f8f05036a002c7878f11000e3c2c047803d1c4600040088d0f007603ac20e805d0d2e1bac36e801700b214ac7864011807a388c788805f1e2a000401f8f050082018c02486eb002e072474f818b0206073473581b500163c3c0198f0d0a5604ac0088f0701423c22031cf11000e3c2c0318f091e1a028403bc44d1e0d0126788805f1e2a11fc01f8f05036a002c78780071e16023c01e8e230002423c385807b1b72024402480770312062c0538e9f04f2072407082c522363c0203bc1b5000e3c2c047877d0dae00cc7648f0c80bf017c03d8db880bb017403b405f80163c4402f801380263c3202fc03f1e0a0af40da800b1e1e001c785808f007a388c02f8d0f00ba00ec0758077a06a107202fc0391e0e00fc78282bd00163c3c78880a11e12018c78681b5000e3c2c0478033000203cc295848f0087062473f404181e63c3201fc00b1e1e00f471180331e1a14ac01f86891a1d00fe0058f0f1e1a0004788807b1b7202444228f15002614ac01f8f09000e) (ReplayFast.packedGroup 6 0x184c5718aa715ca085405285a1044601a2063c14f018d032e096803c815304c416f800715ca01cc25e8cb0814b551c80188c114c1015e09f858f15810146098904f035100de0038051021604c400b901900ae27a44b1813f1bca053c0a88037003602a202bc007002e12cc4f84051800e005c028945f054d0146028912706ca001c00b901913d227e44f8813f0282015c3278611014a3a2c0658e6f1bca15cc2b893cb1d0e3a3423e87d281973a2c72f8121292a05848278117037e06b2052d0190165015e4f783d708e60fc47c28e871fd6053a028c0cb01ea406405980a5000e014418683e31d05014680c80b30c9e18440a580572a4e014409e414b8986413c1f740cb81ea40640599127000e04cc06584c281eb40640599127014a006c8898e83061a1114065c0fb1f8902ce0a7859d003602ca052d019002e001c09f89e8813f08546f28e1d027e029200bc9f3224e03d480c809f002e1f449a8814f016a031e2618006816b047c10a401795fe406407a80c70ce608e4065809f000e02d455582230bb62bf400b814b1cca3b62063d01901ea032c04f8007016a130c03685db029503062d08254816b47d4849814f098e00bc11c80b5130d027e3278611295240640a99195029e464410280f50262032c2e88097013e0b4c26188d52aaa23c40608390813f04c410d884d018e22b404f88d482a70ba48ee414b95562bfc532935315f9032e07a80cb00aa39fcabb94c08197413c22280ca828b000c10a81451c36115470b4145a66e551c111954a80f723dc03d897c8197001c56f8aff0b4e406403981451556088c0a594af0106130426380cb047612fc0b181591cad052e0909019029608e4017814f0735052e68c816319c9051656f814515fe3f0c80c8aab04462b7c03980f70296327c6538fa103fa2c143fc831a829703d40984145a95e130420840f581ea449c57f4143802e2bf20a0c5110b4504f69e5844525422d8c27e85648277465490640fb81960334176947a81eb15b480c8aab160a04ecab280fb0ba2299457e80f503a504ee7e190191556088c00383650276422409e8f2b1ce2057475a413d8b422bf428393fa82772c1480c8aab0446001c09d8abd06f63c6478b85a115fa002401e84c515d904ee32786110c2a4064555822310d6001c3fc950123ea05e409d85a70b422b7c57e92df0406217209dcf2b1ce20574420412fa6a24832096c4b9000d04ae0928006823f413c026852c82371964134872d1e860e9a08bcccd1cde10e42b98e86822304fc662410d83a601e497a410b93e204944b1410982a6001a083c00913ed01764ff85d100ba27c4a0284de820b07741be410380464242080c1ff01ff0a342f940fda976059207dd1911f42069207bc51119ca34640b1815d193e430465d40f18a22000201ec033045e00f2072c5d303b500f60e9865b0066174c01e8b070b8a2bec0788aef000e076c07240f1961e074c01e8b070a822c3403c90910f721e041168aee807b196c2e38afb007a2c24577931106660f4c58794f5090e1fc4586403d806621bc01e89f50b4e16845708b070e4a2bec5778007161e074c32c85c70b7203961128988807b0394586807d062a00cc2b680e5161a2f043dc8799161e2b440e985430bb216f401e839504b62afc1b5860881cb2b440728abf0066174c587863103a61764a2981db062d0396312868315a2001c18b8aef0262088470a40498b8e1e82019c1d301ca2c340788b0901ee2afc02480fb0c4200cc583404993ea299c13080e5161a18f432885c9065a2b440248b07282e08141438b0e8093299c4fa80e5161a18f4328832d15a20b5c2a783fd0b5a012457040fb95de03dc55f8865155a074c0788b0914ce09840728b0d0cb62bec243863b00662c1c2a087a50e36555c58740f781e22c2407b8b0726220f4c0728b0d0ba21514071886f282e449c255863d14ce074c2e4865b0c4a46548138861090a0ccc35f8aee81ef3fe40788b0903a6299c0728b0d224e12ac9b98aef000e088434340f193ea074c07d8b072ade03dc2d093db01e22afa07dc1d30a86299c2e4833315de188c58785d9092e098455f8ff914ce262404f800715de04c411080030ff6477207bca6704c2153c4fa956f0b42119c2d240f58b424d5c8f282c881e33fe44e240e594ce0ccc0e985c90c062c3a06cc35f05c61a3a05ed1270ba24c4412b843707820b3c92c40699dba3bc4a9082cb0be1017e19c830480b71c34120929280b315042c8401584d21ee2003c8ff121a001c02e890500b6241c4808059002a017c47e84d5045e517c46e809b042a23bc15a88cf0b420aca02fc4ff275a4f0c3a34007921a242c003890500bb002402cc33311fe55544818659120219f4243805900ba24141ee84910ec21d6c8e8887080bb24042e888710eb64b4c1e9927f00be505202cc8ff120219f4199890311fa136425287c100b246e44854059894a1f8435e85d7224e241c1aa83db00b1016e47f8905000e242c31e84ff00b6116c48088fd11ba16b41b4405b920a001c48591270956172c310805c802b005422d85f70cad005600a8907120a2434480863311fa1d1c2cf877f0f16431c0e9401592022414a2888fd11fe0f6448686590b96121c25784ff0d7d001e321800703a615042e2890d0c3a1802003c90b002a001c483401583a6)) (q (ReplayFast.packedGroup 6 0x1754004862705e6015402f83c5078e4ba48a6830f09ae044c084405f85e6209c2ea80e30aca0d7c31385f900be3f6c08e8115021e1e440a982eb25560a64151405f8baa03fc2b2405585e6175400881010ac9013e1af9499009e08e4179846a809f175407193e506be526402792032a5a0d4c22b83c104b1013e2ea80e30c0a4f92016c4150c7a449c7538596804f00449f283df0baa038c2b2835f045e009c016872505f205e407f8358804f00449f285d501c6048ca4c822f004e013ca308e7f01b2060c1cc404f8022175407181232932209c39281850271009e9f283df0baa038c2b2835f08ae0a348ee40118022186401392b706be3dec0c28724804f18642a28011028208bc30885470c4e185c0ff826d0172013c0138193284d013e2fd8066804f101c00485d50a9e1174108856b009e015426b8be5004e166456f850d17a5009e7cf8d6b004e0352008c123045e00442a6835f0c323dec2a286110c2e5264117800909ea061495a872524ee017a008c6190a8a184431394370a8a0d7c30c82bb1ef6184411785d50bda0bac160838f01da509c008405d8012017401e40498092074a0a9c6ab0169052e03c8236828f01c426841459b9e36ec1248c8e827b002426c40fd86ce03f202ec05d13e503e68aa80f922f215aa09dcfc1100215aa08fc3ab0169044ea5d94af0ad10436004833301121eec30f810d0b864dec3d6410d8112002419987b90eb604340e9802302ed043658287a315f24b4c1e9927e8207189c0894037806e1aba07dcaeb0c52035c03540e5840a03ec3dc808881af0f6418940cb971e2ea42728b9c815f51041bf40999b7e026413f8ee2815350d4098408f9ede4a746e694af1189023631a90a6811704c405480ae810f196423a403783a600dc065807901ae473a01bc0cb006e0e7403e808f0116023446481030f721c648e4889d05e61b3445c862700f2021c03385d1001222d48d0881502fa20942dc94ed1d4a0c3c107408f819601e404780d78f361eec072408f819600dc1ce807d01ae21e432d861f011e22f408185c70f721f5c457408f819600dc1ce807d0a8a505c119810d019601e4047808d20ae177c79d410d8ba215140719311282e189c0658037073a01f43208079010e023c04682f3078e158424681f51e75035e047808d0a86171c2e040898046039201bc81b10b2032c06b803705fa07b402288bd00f2043201bc0d710b2032c02288950046043410a82e90616032c011808d2352047c04480370d5210b2044c08f0112201c6e8410d811e0224313867b0ba201bc88b85df1ba1035e06580d700f2424206bc8590f72035c43a88630e92023c04485cb239503ee3c0810c81af035c11780cb0ba203ec09d80a700cd04ee0658079011e023479d40fb87aa123206bc8530c4e032c3dc87190f3e19743dd861f011602340378803068a0dac86b80d7107503962b3864a819703ec42c80cb1076206c09e808b0112023416b80e502760a2432f81990da61ccc85540e5827a076401e80e50412002443a40e585ae04f4044808d050a039409dc7010e6242aa072c1d5000d032e44581d3027603ec065808b011a214c8e4885881971c7438f879d0da6473c07280fb10b2032c43a8141801200f209ec0e5100504ee0a0835f110a039409d88152afe174c28288b523421b3443888b282770d7c09d88852afe141401e413b81ca13ec1af8659110a023c04685c7027a203c286957f0ba6410409d8879095a21c43ad939d06fe0f4c9888810827b023c04691a10da21b543ce813c828303ec42c40e581ca2212096c5b90541039607d812d01ca3fe442c80e501160234429888b23920dc438c872d07420e8c0a082d7108e07743f541419052403c3f4413d8b8217d4330412d8a12476407d812d0a125162096c12d10b2217c41d8089001221d489388790a7e167c135881a825b12ac096836110c621a442984870cba00242c08874825b1e7ca3640fb825a2214431862501f61e7c1c5880281f703ec367875d000e49c443440fb8a02022c04480fa825b221409680068277141c405412d8c4a218c199879f00de00f4401808b0112075c09281970d9e1d748f38868822f088c085c10b000d03ee095819a817f18b405f84b1237903de1c0851f25d903d603c803d09f650042e684ea81974684401407f80fe055a063c6690a9619a40a394cc816b4b3400340b3943e25cc0ec8a48815f1c3470340a9886a10c204fc26f1ff1026e04d9293115a08240854069a1720eda029cc450cdd00de0f98052802f449c034801701061fb4a604017816602bc034904f016a176c00b8897000e02a480c84c7006e03ec859809f018e19a433580cb0b4206b416f40cb818e19ac3348069016603ec80c8017112e001c054904f016a176c26390b3013e06b494940c780d203ec7e2801f0b0902ce03485d1016502be00b8897000e02a480c8069098e02bc09f8e8a8167475407d9114815f01a405a8017112e001c0548069209e00dc80c85db2a8e3be2034c00720323f0c00b8037112e01a42e891d501960294261813b05d2435c25388bf048e094407b40a9897200f2052c14f0b3a4652034c06922262d8c80c80c680d300dc00b9019088a01a48fa9093029e02cc2ce8429005e006c05480af0d1608e40a24069888a001c01b8017203218943278429045e) (ReplayFast.packedGroup 6 0x9a455f403381ea187c53885cb006603dc3d0406b8f72022427c4015812e13e407a8a7f0112143c00a40238b9602543148023159a0f74035409595f202fc582402389f2025c011852109fe2aec1b88094812f3e0412040958a424bfc27b902c81270f5c01f409189aa005a047c4af007d02360929271096605a2045c65927e101c62e98070810f342467f8579018101d600283e28017002c03a407f8016128a03bc00b0aad01c60058ed680df002c177406780160fb202fc00b070d016e005943680a718844844051864e00fa022d44706fd00ae00591b280530824a3f4019933e4cc2005c5510016199c3078f7b01a2033c06280910052006404a802b0126462c7c887fd05fa01141d581ab1fca05340998c47187e306461c800302de30ea022c019012a00ac048918b1f22189c926804500b5002e028800b00f231e2005c00b00a2189419a802318be014c3128339075631ec19a82fd0cca189c33386630622053483e8c6d00364d441bb82b91fca319461180eb0d61002e02886250cca18343fa800b066a008c62f8053038a0734277405398aa017c003400b8cca189c33383b1038e014c005943480a301bc31280070cca189c33383e9042a016c32480671836439402881a90e1a310a033cc590c4a0cd4332866702c2019c62181c5029202a2037c6250c4e01bc1f4864880df0fa431286650c4e0854452883906da1c0c26984db18c5019e313816102b630e40978c5080bf1994333866302b605546118fe306ed016e3138625042a0282029c6650c4e199c31286630262016c029405d86e2432a02ac125072d013e1048086807f2b7401f800726f62b7c24384b3000a160457140498b8a133a020c65f24460b8496587dd047e1e342bf403f95d200fc07d8ae2807f0024a068ae9007e187c9bd804109c20222020cae900f24dec553862f031d00fe574803f15c6187c9bd805f011201243dc403f95d213e404487b90a9e187c9bd88df281a1e8201bceeb0fda341a01ac61f0c7100b628780f505b9009e29f85a1016100966df809904f63702005d3510089001600292d90049001600285d1017a12ea002c02525b2002c0528004802719649b1400b8016009496c80bd09a1002e0098005800a17440128027002e15ac21e92d9017a5594004800b0065004e8ee8025000a442c8ca920d023e00942e8862700de174401391dd004a037400280a706321fe496c80bd232a4834885932308f211f422f956501f20024206818700ba001c03f801300f6000c22785e31c92149c7064013885620346638013005a000ca9b80e9006e113c3ab8e491fbe3832016c72f05be0dec061897e802705146cd802d0e5e427c45682df002625fa016c44f1c71009e012813d002d009601391dd000a174401282c110920f3c93f941707c2084a012c027000a174401283cf24fe15140164027807e00968ee80052959008600b94748017099402e4005800a52642ea85450aa6185c0a0822f0c4e2eac01091db002217cc17580250422157c00580672646009c2eb809302da45fc01a8181109e04d423e81272772017409d825f154e260c1a1808d01950096a4c85d50ad6156c0634021800a185c336804f09da00142a285d5264642f423c85e8800b17542b287590baa15940719499001209e403880050c7e193c081809709b210348ee9577004a024c01480cf004240140a6842b00a90096313833b0ac10016004833300e2004411785d527ca0f4c0a094990082509c1ef83930c2618f42a993230bae226c005853522fe001421e8525054a14f4256835a800b509c221864d00ba00040128249000901068e1927d1fd6010499191dd028e13d41a5818680e31754a8640358a8e52642ea85f9006a156c2b54067802200244d1822f0baa074c9c0897f156e171c03386231575019e0048abf03b22f7c330405f845e0044198807d00120e4c45d8f53004204b404540278a6a4f0427a400b8022526402f80dd019e013c01385d500ce4fec00582110ed2189c2a2863d0ac1019e02f80dd045e1754033807d021a1da2033c00900be033c096822f0022526406d81cf0192009c2ea862700ce1514988941701c6158432088bb066208d475d80b30bde1aac21e83fb0079019e02f85d50419017e00485d500ee146a02ac003196a37f405b8e148017073406494990baa52fc2b594cd0a8e156c73f81a10015013e2ea80f3001208bca0b876901ba01c41ae40278012027430c93e5045e0024313848b035e009c027832f06720cec93b404f8c2a194400484db0211009e30c861503d100460048011013a009c02a861905f61c94027405586be5264004821d08f611fc2df846a804f00241af8011004e017c2ea876901a6015202fc8210b2a11fc10e40558022002424585d50ed20374417402786be00242ea847b0a36087406786150c320bec39293e509e60ada008c35f045e00242ea80110aca4f94013804f00aa13cc30a863d0c82528402f83c108064fd406f85f1051a145202fc331000201f41af8f7b0ada16542eb85e507fe017c4fe82471e823cfc75b84191791017e000808f1e8a3d8c4258d43048a207c2c18a4914b21a0452040558022009c02785d50aca0d7c1178009056e015403e805f00ce03fc1a98615284d019e19884d717ca541c58d405f845e01542a6948926450156013801127ca))) (q (q (ReplayFast.packedGroup 6 0x23623d913f0db24f2c96640898012005c26c850906ca04a4003832d08920224046853101ae001418f408d8012005c26c8509065a0d940448449025208bc003800503a602344f989e113d227fc7c0868d13d50236056807315fa2bc455780930221022603a8008810f00240038091007a2bf4578898b03ae023496c8aae80fb02b42ae404fa052013a03cc0cb0011013e05f8d3b017e013c7b14071a4da002202dd02900b63d22035c95312ba143457f405b81aa3d3202ccd371dda092c79e404f81a63d7a010c0210011011e8938008806b001400440158b96035c2c3401181b6406a004c00906660054008822f00b1005600485d1007a025419993a7062a004c054400983a6027400480e90022002c0548487008e0052016d43f049a1202008c0a7005a00d402d8011011202549d38315066619643d0872d00d6029201ac03d06664e9c18a807d03b2021a016c09d014e00b49d38315012a00d40528371009d01ae7978078809f02cc0088095001213fc9ef850b013500d600880890166002400a805b01a201f43d9870101c100b6053809d006a016c05e93a7062a029404a802d06e2022427f933300f100d69d383150022013c01e809500fa022432c957503b200d2027c04f00120f7400a404f802203449d3809900d603045778071012e002400a93a7009d030618a80970cb21e8439681d9215601c2027c099159a013c03540bf817e031c06f8d3c817f03946a140b9817234e406c8f54817300fc06a8d3a8157141428c84ee808715041ee804280b30c5400a80c1017e074c05980588147372475081911c65026e18a808920c617f406281d2810f025401e80a903f60e0a02dc0111f01003671b800d1c5e40a471880df1c6500360508e328017002c006805a80df22a4077406981261afa02dc22f0016042c0049293015a026c10a929307c6035c779400d812202e2005c3650242461494480ed076e0034428800b01462114800400b81e60d940908509034e05f41178009042a0d940909185045e14240d3928901da0edc00680ab019a002454c800b10a2139c819832d00d20c3c1838015018201e4003806f0522030c02d92ab02c2021a079c1210a120d940bd81a681db14241b281a70392214414040eb9cee055475f40c5802a15042e288830b221c1c06240e980220302065c0e9019600e44fc40e9816e02b40028b1081cb03647b740e389ba1a8432840e185ca01e201ac72d006900fe207803e81bf106401f40d9883600fa06ac427007d034e219803e818f108401f407380e600fa05bc5a7007d02b62d6803e8143109401f409f882600fa03bc4c9007d017e1f8803e808f13fc1734011802200b611780a7012a02942e980471106196418a805f0f421cb404f8077005a02da04fc0471106025432c822f062a1e843ed80a706e200f433b80a880bf03440338332808f004400493a7062a08bc0634035a15601e2008c22f008e0344008801503a600d412d82670bae01f405380950ba60d7c03b803d03b2046a01ac22f1106196c00a85c501a21f3c369807d014e02542e9803506be0d5c1a9816d05e602841ba8077015a00f410293fd0d59011e01a8217006a0d7c2e9805f013e074c00880150a82171404a8447091a048c1e883c90a1613a482092b706ae4ae40618615008e02842cd86350af50346281807c819f001456940cb800a27da01dcacd14c6014c4f8403583a6004432d8035045e0d7c2e9803b019e0a7c16985590195033e117836b0ab208140e98011016600d4056803b06be174c27840ad802a4e9c24080ac81974e9c19980ce815b032c577403b80760a3c1a7835f24de004401a8559015a08bc008888300760b4c0e9865b019f0dac7dd80a681972b343ff806a8077074c00880150a821714441825b0ab20ccc01d85f0818f02a40538095007a029431984fb0a1a537200ac0151629031600a87c88187005458d40c1802a192205fc0152ae102f600a88168173005438640b7802a1d32059c015182d02b600a936e8153005458140a7802a2b62052c015158d028600a8ab2813b005457b4099802a2a3204bc01517e1025600a8b2281130054537407d802a264203cc01513f901c600a8a3680d700544e540398b3e00fa01ac015270500cea9682390a22556200ac033045e074c32d8015066601e40bb801515420ccc0a54033862a01f400a8333011200d43dc4015801200cc00a8b168067074c0198015060201e484887b9002a01ac9b08315007101ae00a89cf0c3e55f2019c06b00ce025404487c30e6a01c4019801505ee026404b8b16813300545604097802a025c7978a68812f0054569409580e201ac321811900f901c603c807121221edc7d4806b0a1200ac0be82f700fa0254412407180d6142401580790066005454d856717fa18b432287c30e6a01c400a88252ada0daca058ba6812b0dac8e0834680d7008c035807185ee01f2035c0890f7200f400a83010c3e2a64a82403393fe01ac019801100e100ce03880330a3a3fe404b80330a3a207c04a8960812f01e484887b90066196430f847113c1025607081d280e327fc019851d015a46e43dd82770666187c18a87ac80d700544fb4033807a0054083402d8b12001a00ac4f901ca0054163802386ce01c200ac303012e4e0427c80890f6e3ea40358023002a00cc04b854f005a) (ReplayFast.packedGroup 6 0x1cc00e8a630162299200ec00703a6150402384ab0012174c4028cf500ce075400f80b1130d006e19980ad03a6035c38b400d8a9e002413c82d70412085400680ad00ae00da006d37b0012027c199803d00a6001a004c093001a006c01a80890152002404f803d00ea02bc0e9400981160024046401b803600d4044401b811601fc00680930a9e03041ee82150751003601a808903a6022c00d80ad01260f7494587870ec2014400e8047011a0284006401d812612ac01180910a024b4c03a400d8112022c056809307ba4a2c3bf878b0a8218c4006857c8037022402880210126027401e80750ba6011200cc4ff090e023c0344017802e1fb46b040179a6a4cac7a340119ac24a3c722400f881215dc2f885d3014900260048099006a026c04980750956009c04440098012021a006c05f00e9002617e8000800b0264000c0430001000e004800180de01740018001029e424ca98809d00e20014006806b27560b7c0628e06801b001402e80030002053c0a880dd0192437ca98809d00e23d4476180b3019605fc7c040058002053c017807102a2036c11e80dd0062102c2f480ba800700d4000814f26a2006c038952921be16ac4ff806d00e201e47a9400180e20044006803d000201d404380070116023402880630bc200cc0414001801a005c01e8333000227a402e84ab000e077429787751f524dc44ff4001801a005c01e8333000600140008af2800b0174255808516aa245432c8005099d000e00c8aff155600060068003007a00040074019801a000c00b803d0666001c2c687770eb6497409092cc802f003401e8003002e27fc007c0510006004455a800f163a2c14031858b00662b22007c95d00c614449aa91910066003c02c40178a1a01d457f89f3155600061118375002e0002001c00300963f9402640038022009402e8065209e40f4001801d0032000446387d9048611546d9401d80220094026801d0472553a026d4c11f89000e0088025001a000a012c035209e013410a910b06ce0cfa001c007006a0174032904f207a000c0128ebd08aa36a2001c00308aa38ba012c03d02aa07742aa8094802300d400840178a224d548c88058802301c40068131002e004470380cb017a168471b4011802e0b7c03d803d04460004288823b0e5e02e475d80a70021005e098810b0156381a006c071001a017404e80170982102405f805b1a6d005e02e804f002e01ec16f800d013a009403080e71e96045c0784061809e0182012c05d009e005c03d82df013a009408b8000804b4a747d082190b76009414e88ac802f01740278131013a005c02781310169003602e804f0262027400680b98e5e01ec1ba80910256024a027c05d013a013c94e903d251e4a240d184e908a1013e05c805d013a038c02740b980ca017404e80b901c6451c944403b8a1614ca008c011059a3d42004c0c70011002e005803a8197002c21740c7801617da062c00b02bd030e00583b28183002c27140bf8016153205ec00b0dd902ce0058322801f002c00740ab8016204a054c00b0b51029e005892c8013116c00440a58016529a051c0090016509a050c00b24bd027ea288008813b1354004409b8c9e002204cc63f0011025e31e8008812b002c50d409380162b32048c00b130102360058ad48117002c4f6408980162b4a043c00b1549020e0058ab68103515c0044005801200142e58b5080ff002c00480ad019d01d60058ace80db002c11389ec803f007c4c24065800e00240328d3d026e01b2032c06500ea03ac719804b2a4e04c47e2848b275501d60058065209e3afc83f92b50346028c01e81dd13010196004806509aa4a3c04080831c66006c064814d01d501be09b800880db3afc03681610f6a424c719406580123db425b80651c66424c73b815d1d7d01960b18ebe80bb3f0c004405780e6001a028c00b15b5010e005832e807f0dd41f39370803f27c4004804315de00145788af900162b342d7800703aa196401f8a630ab2007c55d404380a2002c5668aed05ae0764021800914c600142e98af915e209a4438405180162b340ec8aed074e1ccc3bd80070bce2be2021c1310cb21cbc620403fa51a50b200fc00b0cb2188456685cb00b9005ea578083010238bc71980cd003e00fc2028e3080170024021800b000e024401e8017000a4b6458b8087155e08bc7fc8056802f00240e985c70086002c0038091007a0ccc00b84ab0c42014457c850d045e022c96c898515523fe42f08aba80a3074c0048043002e12ac005809107ba121c2e3865b06661afa021c0090016001c048803d0666005c2558aed000a4b645828afd155627cc1ee81d30086261c283807f14ca3e040a1806f1579010e09281d7008500e601c83bc8017002403a800900ca0cb40288131002e13640058007011227cca6189e9027e378495a8151285e02aa044c009002e014409884d90016001c03980891c8232a49958e3b01be38fa044c009000e01cc00b8051026213640058089196a02846574089a656022472280a11c85022604f803f1c95019600480510262005c26c800b000e019471794c300e632949958e31007e38ca032c00900a204c400b84d90016001ca578ca524da01cc4fc902913e6017c71840518012001c00b84d906ca1424094808900ca07bc89b9289039e023402883f90535)) (q (ReplayFast.packedGroup 4 0x242b6800b007a008404e80b7000e00d40398afd00be003453482d7002e487c007400d806a174c2bb8d61002203f4949400b800200d45788b1715fa0a2c002c4df000d000e000803515e2001c2598afc80030034001800115f22c741ee8005000e01dc005875f0f0a00e2005caf92a3a0092002c00300022be41ee800914e2015c0094001800602b40068009000e01cc002800114c62bcc0059356800300140018001000e01cc056800d00120f7403b801314d614fc318828b25ca001c004877f0f0e3ea43b086752a3a0dac1b88977104a2972009c0ad00fa002e3798028800b000c056800d000a08c40038af307ba01dc32c85cb071100160018659015a005414586310012000c056800506e20102002c4f70056008c17a40038002004c32c8003001a00240408007066600f4005805314d6299414584de8007000c0038005013612ac004803d03ba174c3b18023003e0f741bf951d130d004e002809b0956003457c8b05004e2c72006c6210012011c9bd81d309561714006801b013e00f400381dd003a004c5828af9044a009601189928027006c31080470956074c2e2800d013e002401e800703ba00742e9833326f6004c57687b327e61e1401640138c42004a00ec03d066629c41c18a64803700340e98541008e12ac056801b000e) (q (ReplayFast.packedGroup 2 0x1404e808113d200ec01f4005800227fc4f989f1000a00f2001c009000227fc32c89f3013e011c199803d03a612ac003850d0091000600480010006002c006803515e22c4404b809f066600f40518b1715fa001c061805523c604144c5836b104a2b02006c001006a2bc458b865915fa0c5400c400b8002) (ReplayFast.packedGroup 1 0xd4001800113e227dc4ff865913e6023c1b94003806a0ebc000800913ee27fc00189f90516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31048 : (runProg 6 (evenMask 217) (s31048,get4 s31048 0) p31048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h102 h104 h106 h107 h109 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4058 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5088 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R Z5810 u107 107) u127 127),Z1803,Z1803⟩,⟨(R u57 Z2943 57),(R Z7069 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1086,(R Z5249 u107 107),Z1086,Z1086⟩,⟨(R u38 Z2041 38),Z6713,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3321,(R Z7263 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),Z6800,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4939 u26 26) u90 90),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1579,(R Z5576 u127 127),Z1579,Z1579⟩,⟨Z2637,Z6892,Z2637,Z2637⟩,⟨Z3776,Z7791,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4136 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R Z5126 u84 84) u127 127),Z924,Z924⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7096,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z268,Z4423,Z268,Z268⟩,⟨Z1125,(R (R Z5309 u117 117) u127 127),Z1125,Z1125⟩,⟨Z2207,Z6736,Z2207,Z2207⟩,⟨Z3375,(R (R Z7357 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z440,(R (R Z4817 u76 76) u107 107),Z440,Z440⟩,⟨Z1388,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1388,Z1388⟩,⟨Z2458,Z6820,Z2458,Z2458⟩,⟨Z3606,(R Z7616 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z696,Z4967,Z696,Z696⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2670,(R Z6932 u80 80),Z2670,Z2670⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5163 u84 84) u107 107),Z973,Z973⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6111 u80 80),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z3059 121),(R Z7150 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4696 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5334 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,(R Z6754 u28 28),Z2253,Z2253⟩,⟨Z3441,(R (R Z7449 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z514,(R (R (R Z4859 u76 76) u106 106) u107 107),Z514,Z514⟩,⟨(R Z1469 u30 30),(R Z5444 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),(R Z6845 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R (R Z7692 u28 28) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z5001 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5678 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2744,(R Z6982 u28 28),Z2744,Z2744⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5196 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z6362 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7199 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4756 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5356 u26 26) u90 90),Z1210,Z1210⟩,⟨(R u109 Z2325 109),Z6776,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R Z7502 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z557,(R Z4904 u84 84),Z557,Z557⟩,⟨(R u126 Z1536 126),Z5509,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2605,(R Z6867 u116 116),Z2605,Z2605⟩,⟨Z3713,(R Z7750 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z780,(R (R (R Z5057 u26 26) u84 84) u90 90),Z780,Z780⟩,⟨Z1754,(R Z5769 u106 106),Z1754,Z1754⟩,⟨(R Z2850 u56 56),Z7045,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z5102 u84 84),Z877,Z877⟩,⟨(R Z1816 u107 107),(R Z5843 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2949 121),(R Z7073 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4310 u26 26) u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5271 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2099 57),Z6718,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3333,(R Z7283 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R (R Z5398 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u126 Z2390 126),Z6805,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z7590 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z652,(R (R Z4945 u26 26) u90 90),Z652,Z652⟩,⟨Z1584,(R Z5589 u107 107),Z1584,Z1584⟩,⟨Z2656,(R Z6896 u104 104),Z2656,Z2656⟩,⟨Z3783,(R Z7808 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4163 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5132 u84 84),Z940,Z940⟩,⟨Z1832,Z6031,Z1832,Z1832⟩,⟨(R u57 Z3019 57),(R Z7105 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4494,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R (R (R Z5317 u26 26) u90 90) u106 106),Z1129,Z1129⟩,⟨Z2213,Z6740,Z2213,Z2213⟩,⟨Z3385,(R Z7398 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z461 u26 26),(R Z4826 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1392,(R Z5422 u107 107),Z1392,Z1392⟩,⟨Z2469,Z6826,Z2469,Z2469⟩,⟨Z3613,Z7627,Z3613,Z3613⟩⟩,⟨⟨(R Z702 u80 80),(R Z4981 u106 106),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1634,(R Z5646 u127 127),Z1634,Z1634⟩,⟨Z2680,(R (R Z6936 u28 28) u80 80),Z2680,Z2680⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z5176 u84 84),Z980,Z980⟩,⟨(R Z1897 u45 45),Z6138,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7160,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4719 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,Z6758,Z2257,Z2257⟩,⟨Z3447,(R Z7457 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z531,(R (R (R Z4867 u76 76) u106 106) u127 127),Z531,Z531⟩,⟨Z1476,(R Z5450 u117 117),Z1476,Z1476⟩,⟨(R u121 Z2542 121),Z6850,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z7733 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5017 u106 106) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2781 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5202 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3207 126),(R Z7205 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4763 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1223 120),(R (R Z5361 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u109 Z2336 109),(R (R Z6783 u28 28) u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3501,Z7516,Z3501,Z3501⟩⟩,⟨⟨(R Z569 u28 28),(R Z4909 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1547 u90 90),Z5515,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,(R (R Z6876 u104 104) u116 116),Z2611,Z2611⟩,⟨Z3722,(R Z7755 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5774 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7051 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5110 u84 84),Z909,Z909⟩,⟨Z1820,(R (R Z5859 u117 117) u127 127),Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R Z7078 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4352,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z5280 u107 107),Z1107,Z1107⟩,⟨Z2157,Z6724,Z2157,Z2157⟩,⟨Z3351,(R Z7294 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z4800 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R (R Z5403 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2411,Z6809,Z2411,Z2411⟩,⟨Z3574,(R Z7594 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z657,(R (R Z4950 u26 26) u90 90),Z657,Z657⟩,⟨Z1600,(R (R Z5608 u106 106) u107 107),Z1600,Z1600⟩,⟨(R Z2660 u116 116),Z6900,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3795,Z7814,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R Z5150 u84 84) u106 106),Z958,Z958⟩,⟨Z1836,Z6070,Z1836,Z1836⟩,⟨(R u57 Z3029 57),(R Z7130 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4604 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6744,Z2245,Z2245⟩,⟨Z3413,(R (R Z7413 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4836 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5429,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2480 u64 64),Z6832,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3617,(R Z7641 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),Z4989,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5666 u106 106),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2689 u56 56),Z6948,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4256 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R Z5182 u84 84) u127 127),Z989,Z989⟩,⟨(R u38 Z1931 38),Z6178,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7175,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4739 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,(R Z6762 u116 116),Z2261,Z2261⟩,⟨Z3455,(R (R Z7484 u80 80) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4883 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1490,(R Z5467 u106 106),Z1490,Z1490⟩,⟨Z2572,Z6857,Z2572,Z2572⟩,⟨Z3691,(R Z7738 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z754 u80 80),Z5036,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5698 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7025 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3877⟩⟩,⟨⟨⟨Z158,(R (R Z4289 u26 26) u90 90),Z158,Z158⟩,⟨Z1070,(R (R (R Z5207 u26 26) u90 90) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R Z6538 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7225 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4775 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5376 u26 26) u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6789 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3508,(R (R Z7529 u28 28) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4917 u84 84) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1557,Z5526,Z1557,Z1557⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,⟨Z3756,(R Z7763 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5078 u26 26) u84 84) u90 90) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R (R Z5788 u106 106) u127 127),Z1773,Z1773⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7056,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5120 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨(R u121 Z2962 121),Z7089,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4400,Z247,Z247⟩,⟨Z1114,(R Z5299 u117 117),Z1114,Z1114⟩,⟨Z2194,Z6731,Z2194,Z2194⟩,⟨Z3357,(R Z7300 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4812 u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1381,Z1381⟩,⟨(R u109 Z2431 109),Z6814,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3591,(R Z7603 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z676 u30 30),Z4954,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1604 u127 127),(R Z5618 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2664 u116 116),Z6920,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3803,Z7827,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4190 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5156 u84 84) u106 106) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,Z6102,Z1848,Z1848⟩,⟨(R u57 Z3033 57),Z7139,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4679 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R (R Z5328 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z6750,Z2249,Z2249⟩,⟨Z3427,(R Z7440 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z493,(R Z4842 u76 76),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5436,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6840 u28 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3642,Z7659,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),Z4995,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5673 u107 107),Z1659,Z1659⟩,⟨Z2735,(R Z6961 u28 28),Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4263 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z996 u28 28),(R (R Z5192 u84 84) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u38 Z1940 38),(R Z6294 u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7192 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4749 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z5350 u26 26) u90 90),Z1203,Z1203⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6771,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3470,Z7497,Z3470,Z3470⟩⟩,⟨⟨Z550,(R Z4889 u76 76),Z550,Z550⟩,⟨(R Z1498 u125 125),Z5489,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2582,(R Z6861 u116 116),Z2582,Z2582⟩,⟨Z3707,(R (R Z7743 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z774,Z5042,Z774,Z774⟩,⟨(R u38 Z1724 38),(R (R Z5756 u106 106) u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2836,Z7040,Z2836,Z2836⟩,Z3881⟩⟩,⟨⟨⟨Z164,(R (R Z4295 u26 26) u90 90),Z164,Z164⟩,⟨Z1076,(R Z5226 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z7253 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5381 u26 26) u90 90) u106 106) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2360 62),Z6795,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3521,(R Z7562 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z631,Z4925,Z631,Z631⟩,⟨Z1564,(R (R Z5550 u106 106) u127 127),Z1564,Z1564⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,⟨Z3760,(R (R Z7768 u28 28) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5800 u107 107),Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R Z7063 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4059 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5089 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2945 57),(R Z7070 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4306 u26 26) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,(R Z5254 u117 117),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z6714,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,Z7268,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6801 u104 104),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3534,(R Z7586 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4940 u26 26) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1580,(R Z5580 u127 127),Z1580,Z1580⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,⟨Z3778,(R Z7798 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4140 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5128 u84 84) u106 106),Z926,Z926⟩,⟨Z1829,(R Z6022 u116 116),Z1829,Z1829⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z284,Z4448,Z284,Z284⟩,⟨Z1126,(R (R Z5313 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2209,Z6737,Z2209,Z2209⟩,⟨Z3376,(R Z7358 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z447,(R Z4821 u76 76),Z447,Z447⟩,⟨Z1389,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1389,Z1389⟩,⟨Z2459,Z6821,Z2459,Z2459⟩,⟨Z3609,Z7622,Z3609,Z3609⟩⟩,⟨⟨(R Z699 u80 80),Z4972,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5637 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R Z6933 u80 80),Z2674,Z2674⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4216 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R (R Z5164 u84 84) u107 107) u127 127),Z974,Z974⟩,⟨(R (R Z1869 u104 104) u116 116),Z6114,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3071,(R Z7153 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4704,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5335 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z6755,Z2254,Z2254⟩,⟨Z3443,(R (R Z7450 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z515,(R (R Z4861 u76 76) u106 106),Z515,Z515⟩,⟨(R Z1470 u30 30),(R Z5445 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7694 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5012 u106 106) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5679 u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2772,(R Z6990 u116 116),Z2772,Z2772⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6386,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),(R (R Z7200 u80 80) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,(R (R (R Z4759 u76 76) u84 84) u107 107),Z334,Z334⟩,⟨(R u120 Z1212 120),(R (R Z5357 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u109 Z2330 109),(R Z6779 u80 80),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3495,(R Z7512 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z559,(R (R (R Z4905 u26 26) u84 84) u90 90),Z559,Z559⟩,⟨(R u126 Z1541 126),(R Z5511 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u116 116),Z6868,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3715,(R (R Z7752 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z782,(R Z5067 u84 84),Z782,Z782⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5770 u106 106) u117 117),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2851,(R Z7048 u104 104),Z2851,Z2851⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4083 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u26 26),(R Z5103 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1817 u107 107),(R Z5846 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2951 121),(R Z7075 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5273 u106 106) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6719,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3337,(R Z7288 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1372,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1372,Z1372⟩,⟨Z2401,Z6806,Z2401,Z2401⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z653,(R (R Z4946 u26 26) u90 90),Z653,Z653⟩,⟨Z1585,Z5592,Z1585,Z1585⟩,⟨Z2657,Z6897,Z2657,Z2657⟩,⟨Z3784,(R (R Z7810 u104 104) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4168 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z5133 u84 84),Z941,Z941⟩,⟨Z1833,(R Z6042 u80 80),Z1833,Z1833⟩,⟨(R u57 Z3020 57),Z7124,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4506,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6741,Z2242,Z2242⟩,⟨Z3386,(R Z7400 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z462,(R (R Z4828 u76 76) u106 106),Z462,Z462⟩,⟨Z1393,Z5424,Z1393,Z1393⟩,⟨Z2472,(R Z6827 u116 116),Z2472,Z2472⟩,⟨Z3614,(R Z7628 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z703,(R Z4982 u107 107),Z703,Z703⟩,⟨Z1637,(R Z5652 u127 127),Z1637,Z1637⟩,⟨Z2681,(R Z6937 u80 80),Z2681,Z2681⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5177 u84 84) u127 127),Z982,Z982⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6150 u104 104),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7165 u104 104) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4720 u117 117) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5340 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,(R Z6759 u104 104),Z2258,Z2258⟩,⟨Z3449,(R Z7458 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4869 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1484,Z5452,Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6853,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7734 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z748 71),(R Z5019 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6997 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5203 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z6411 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),(R Z7217 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4766 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1224 120),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u109 Z2339 109),(R Z6784 u80 80),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3503,(R Z7520 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z572 u28 28),(R Z4914 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R Z2612 u116 116),Z6878,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3752,(R (R Z7757 u28 28) u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5778 u106 106) u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7053 u80 80),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5113 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1821,(R (R Z5865 u117 117) u127 127),Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z7079 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5293,Z1108,Z1108⟩,⟨Z2159,Z6725,Z2159,Z2159⟩,⟨Z3352,(R Z7295 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4801 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨(R Z2423 u45 45),Z6811,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3575,(R (R Z7595 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z661,(R (R (R Z4951 u26 26) u90 90) u127 127),Z661,Z661⟩,⟨(R Z1601 u127 127),(R Z5610 u106 106),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2661 u116 116),(R Z6907 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3799,Z7822,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4186 u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R (R Z5151 u84 84) u106 106),Z961,Z961⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨(R u57 Z3030 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4607 u107 107) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,Z6745,Z2246,Z2246⟩,⟨Z3415,(R (R Z7418 u80 80) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4837 u76 76) u127 127),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5431,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6835,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3618,(R Z7648 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),(R Z4990 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5667 u106 106),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2691 u56 56),(R Z6949 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4259 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R (R Z5183 u84 84) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u38 Z1936 38),(R Z6194 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3120 u128 128),Z7179,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4741 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5346 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2262,(R Z6764 u80 80),Z2262,Z2262⟩,⟨Z3456,Z7490,Z3456,Z3456⟩⟩,⟨⟨(R Z545 u107 107),(R Z4884 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1495 u125 125),(R Z5468 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2573,(R Z6858 u104 104),Z2573,Z2573⟩,⟨Z3692,(R (R Z7739 u28 28) u116 116),Z3692,Z3692⟩⟩,⟨⟨Z764,Z5037,Z764,Z764⟩,⟨Z1712,(R Z5707 u127 127),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7031,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3878⟩⟩,⟨⟨⟨Z161,(R (R Z4290 u26 26) u90 90),Z161,Z161⟩,⟨(R Z1072 u117 117),Z5210,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3232 u64 64),Z7244,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4779 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5377 u26 26) u90 90) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6790 u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3509,(R Z7544 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z623 u45 45),(R Z4919 u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1558,(R Z5531 u127 127),Z1558,Z1558⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3757,(R (R Z7764 u28 28) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5796 u107 107),Z1787,Z1787⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7059,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z5121 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,Z5974,Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R Z7090 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u38 Z262 38),Z4404,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1118,(R Z5302 u127 127),Z1118,Z1118⟩,⟨Z2196,Z6732,Z2196,Z2196⟩,⟨Z3359,(R Z7303 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R Z4813 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5410 u26 26) u90 90),Z1384,Z1384⟩,⟨(R (R Z2452 u107 107) u127 127),Z6815,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3593,Z7608,Z3593,Z3593⟩⟩,⟨⟨(R Z677 u30 30),Z4959,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1605 u127 127),(R Z5623 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,⟨Z3805,(R Z7828 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4191 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R (R Z5158 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,Z6106,Z1853,Z1853⟩,⟨(R u57 Z3034 57),Z7145,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4688,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z6751,Z2250,Z2250⟩,⟨Z3428,(R (R Z7444 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z496,(R Z4844 u76 76),Z496,Z496⟩,⟨Z1447,Z5437,Z1447,Z1447⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6841 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3644,(R Z7676 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),Z4996,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5674 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2740,Z6962,Z2740,Z2740⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4264 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5193 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1948 38),(R (R Z6310 u28 28) u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7193 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4750 u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5351 u26 26) u90 90) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6772,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3471,Z7498,Z3471,Z3471⟩⟩,⟨⟨Z551,(R (R Z4893 u76 76) u127 127),Z551,Z551⟩,⟨(R Z1499 u125 125),(R Z5498 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2585,Z6863,Z2585,Z2585⟩,⟨Z3708,(R Z7744 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z775,(R Z5046 u127 127),Z775,Z775⟩,⟨Z1726,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1726,Z1726⟩,⟨Z2839,Z7041,Z2839,Z2839⟩,Z3882⟩⟩,⟨⟨⟨Z166,(R (R Z4296 u26 26) u90 90),Z166,Z166⟩,⟨Z1077,Z5230,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z6594 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R (R Z7255 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6796 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3522,(R Z7564 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u109 Z632 109),Z4932,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1566,(R (R Z5558 u107 107) u127 127),Z1566,Z1566⟩,⟨Z2633,Z6889,Z2633,Z2633⟩,⟨Z3762,Z7772,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5802 u107 107),Z1791,Z1791⟩,⟨(R u57 Z2940 57),Z7064,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4060 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5090 u84 84),Z864,Z864⟩,⟨Z1814,Z5838,Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R Z7071 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4307 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,⟨Z3323,(R Z7270 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5389 u26 26) u90 90) u107 107) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6803,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3545,(R Z7588 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1581,(R Z5586 u127 127),Z1581,Z1581⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4142 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z5129 u84 84) u107 107),Z935,Z935⟩,⟨Z1830,Z6029,Z1830,Z1830⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7098,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,Z4452,Z287,Z287⟩,⟨Z1127,(R (R Z5314 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2210,(R Z6738 u28 28),Z2210,Z2210⟩,⟨Z3382,(R (R Z7360 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z453,(R (R Z4822 u76 76) u117 117),Z453,Z453⟩,⟨Z1390,Z5419,Z1390,Z1390⟩,⟨Z2461,Z6822,Z2461,Z2461⟩,⟨Z3610,(R Z7623 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z700 u80 80),(R Z4975 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5638,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2675,(R Z6934 u80 80),Z2675,Z2675⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4220 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5172 u84 84),Z976,Z976⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6130 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3092 u64 64),(R Z7156 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4708 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z6756,Z2255,Z2255⟩,⟨Z3445,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z518,(R (R Z4863 u76 76) u106 106),Z518,Z518⟩,⟨(R Z1471 u30 30),Z5447,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2535 121),Z6848,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z7695 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R Z5014 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5687,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2777 62),(R Z6993 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4276 u26 26) u90 90) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z6394 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),Z7202,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4761 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R (R Z5358 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u109 Z2332 109),(R Z6780 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨Z561,(R Z4906 u84 84),Z561,Z561⟩,⟨(R u126 Z1542 126),(R Z5512 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2608 u116 116),Z6871,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3716,(R Z7753 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z783,(R Z5068 u84 84),Z783,Z783⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5772 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u120 Z2857 120),Z7049,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4084 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R Z5105 u84 84) u106 106),Z887,Z887⟩,⟨Z1818,(R Z5853 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2952 121),(R Z7076 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4312 u26 26) u90 90) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5275 u106 106),Z1103,Z1103⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6720,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3339,Z7289,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5401 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2407,Z6807,Z2407,Z2407⟩,⟨Z3551,(R (R Z7592 u28 28) u104 104),Z3551,Z3551⟩⟩,⟨⟨Z654,(R (R Z4947 u26 26) u90 90),Z654,Z654⟩,⟨Z1590,Z5593,Z1590,Z1590⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,⟨Z3787,Z7812,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,(R (R Z5137 u84 84) u127 127),Z942,Z942⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R u57 Z3021 57),(R Z7126 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4508,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z6742,Z2243,Z2243⟩,⟨Z3388,(R (R Z7409 u80 80) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4829 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨(R Z2475 u64 64),(R Z6829 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3615,(R Z7630 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z704 u80 80),Z4984,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1643,(R (R Z5663 u106 106) u107 107),Z1643,Z1643⟩,⟨Z2682,(R Z6939 u80 80),Z2682,Z2682⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z5178 u84 84),Z983,Z983⟩,⟨(R u38 Z1925 38),Z6155,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3107,(R Z7168 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4733 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6760,Z2259,Z2259⟩,⟨Z3452,(R (R Z7459 u80 80) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4870 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1485,(R Z5453 u127 127),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6855,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R Z7736 u28 28) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5020 u106 106) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2790 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4286 u26 26) u90 90),Z141,Z141⟩,⟨Z1051,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z6442 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),Z7218,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1228 120),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6786 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3505,(R Z7522 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z599,(R Z4915 u84 84),Z599,Z599⟩,⟨Z1554,Z5519,Z1554,Z1554⟩,⟨Z2613,(R Z6879 u116 116),Z2613,Z2613⟩,⟨Z3753,(R (R Z7759 u28 28) u104 104),Z3753,Z3753⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5782 u106 106) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7054,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4107 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5114 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,(R Z5868 u127 127),Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R (R Z7080 u80 80) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4367 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5294 u117 117),Z1110,Z1110⟩,⟨Z2161,Z6728,Z2161,Z2161⟩,⟨Z3353,(R Z7296 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4803 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z5406 u26 26) u90 90),Z1378,Z1378⟩,⟨(R Z2427 u45 45),Z6812,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨(R Z1602 u127 127),(R Z5615 u106 106),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2662 u116 116),Z6918,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3800,(R Z7823 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4187 u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5152 u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,(R Z6082 u104 104),Z1838,Z1838⟩,⟨(R u57 Z3031 57),(R Z7133 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4659 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,(R Z6746 u116 116),Z2247,Z2247⟩,⟨Z3422,(R (R Z7421 u80 80) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4839 u76 76) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5433 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6837 u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3619,(R (R Z7650 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R Z4992 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5670 u106 106),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2692 u56 56),(R Z6957 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4260 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z994 u28 28),(R (R Z5186 u84 84) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u38 Z1937 38),(R Z6226 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z3121 u116 116),Z7185,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4742 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,(R (R Z5347 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2285,Z6767,Z2285,Z2285⟩,⟨Z3458,(R Z7491 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z547,(R Z4887 u76 76),Z547,Z547⟩,⟨(R Z1496 u125 125),(R (R Z5472 u106 106) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2576,Z6859,Z2576,Z2576⟩,⟨Z3694,(R Z7741 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z770,Z5040,Z770,Z770⟩,⟨(R u38 Z1717 38),(R (R Z5754 u106 106) u107 107),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u126 Z2816 126),Z7037,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3879⟩⟩,⟨⟨⟨Z162,(R (R Z4291 u26 26) u90 90),Z162,Z162⟩,⟨(R Z1073 u117 117),Z5215,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2016 71),(R Z6554 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),(R Z7249 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4782 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5378 u26 26) u90 90) u106 106) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z6791 u80 80) u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3512,(R (R Z7559 u104 104) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4920 u84 84) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1560,(R (R Z5542 u106 106) u107 107),Z1560,Z1560⟩,⟨Z2625,(R Z6886 u80 80),Z2625,Z2625⟩,⟨Z3758,(R Z7765 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5797 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2935 57),Z7061,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5122 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1826,(R Z5990 u28 28),Z1826,Z1826⟩,⟨(R (R u121 Z2964 121) u125 125),Z7091,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4407 u117 117),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1123,(R Z5303 u117 117),Z1123,Z1123⟩,⟨Z2198,(R Z6733 u80 80),Z2198,Z2198⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4814 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1386,Z1386⟩,⟨Z2454,(R Z6816 u116 116),Z2454,Z2454⟩,⟨Z3594,Z7612,Z3594,Z3594⟩⟩,⟨⟨Z683,(R Z4965 u127 127),Z683,Z683⟩,⟨Z1606,(R (R Z5624 u107 107) u127 127),Z1606,Z1606⟩,⟨Z2668,Z6925,Z2668,Z2668⟩,⟨Z3806,(R (R Z7844 u104 104) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4192 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R (R Z5159 u84 84) u107 107),Z969,Z969⟩,⟨Z1859,Z6107,Z1859,Z1859⟩,⟨(R u121 Z3046 121),Z7146,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4691 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2251,Z6752,Z2251,Z2251⟩,⟨Z3430,(R (R Z7445 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z499,(R Z4847 u76 76),Z499,Z499⟩,⟨Z1461,Z5438,Z1461,Z1461⟩,⟨Z2507,(R (R Z6843 u28 28) u104 104),Z2507,Z2507⟩,⟨Z3645,(R Z7688 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),Z4997,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5675 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2741,(R Z6969 u116 116),Z2741,Z2741⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4266 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,(R (R Z5194 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u38 Z1949 38),(R Z6318 u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7197 u80 80) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5353 u26 26) u90 90) u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6773,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3472,(R Z7499 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z553,(R (R Z4897 u76 76) u127 127),Z553,Z553⟩,⟨(R u126 Z1530 126),(R Z5502 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2586,(R Z6864 u104 104),Z2586,Z2586⟩,⟨Z3710,(R (R Z7746 u28 28) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z777,(R Z5050 u127 127),Z777,Z777⟩,⟨(R u38 Z1729 38),(R (R Z5759 u106 106) u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2848 u56 56),(R Z7043 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5231 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z6610 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z7258,Z3319,Z3319⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4787 u26 26) u76 76) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1341,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1341,Z1341⟩,⟨(R u62 Z2364 62),Z6797,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,(R Z7568 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4937 u26 26) u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1574,Z5572,Z1574,Z1574⟩,⟨Z2634,Z6890,Z2634,Z2634⟩,⟨Z3763,(R Z7787 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5806 u107 107) u127 127),Z1794,Z1794⟩,⟨(R u57 Z2941 57),(R Z7066 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4048 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,(R (R Z5101 u84 84) u127 127),Z868,Z868⟩,⟨(R Z1815 u107 107),(R Z5842 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2948 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z194,(R (R Z4308 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1098 u30 30),(R Z5270 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R Z6716 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7274,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1368,(R (R Z5397 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6804 u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3546,(R Z7589 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z646,(R (R (R Z4943 u26 26) u90 90) u107 107),Z646,Z646⟩,⟨Z1582,(R Z5588 u106 106),Z1582,Z1582⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,⟨Z3782,(R Z7801 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4144 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z5131 u84 84),Z938,Z938⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7103,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R Z4478 u107 107),Z294,Z294⟩,⟨Z1128,(R (R Z5315 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2212,Z6739,Z2212,Z2212⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩,⟨⟨Z458,(R (R Z4825 u76 76) u127 127),Z458,Z458⟩,⟨Z1391,(R Z5421 u106 106),Z1391,Z1391⟩,⟨Z2463,Z6823,Z2463,Z2463⟩,⟨Z3611,(R (R Z7625 u104 104) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z701 u80 80),(R Z4978 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5642 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2676,(R Z6935 u80 80),Z2676,Z2676⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R Z5173 u84 84),Z977,Z977⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7158 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4716 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5338 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6757,Z2256,Z2256⟩,⟨Z3446,(R (R Z7456 u80 80) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z519,(R (R Z4866 u76 76) u106 106),Z519,Z519⟩,⟨Z1475,Z5448,Z1475,Z1475⟩,⟨(R u121 Z2541 121),Z6849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7716 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z745 71),(R Z5016 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5688,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6995 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R Z5201 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z6409 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),Z7204,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4762 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1222,Z1222⟩,⟨(R u109 Z2334 109),(R Z6782 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3500,Z7515,Z3500,Z3500⟩⟩,⟨⟨Z564,(R Z4908 u84 84),Z564,Z564⟩,⟨(R u126 Z1546 126),Z5514,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u116 116),(R Z6874 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3718,(R (R Z7754 u28 28) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z811,(R (R Z5069 u84 84) u117 117),Z811,Z811⟩,⟨(R Z1761 u102 102),(R (R Z5773 u106 106) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2858 120),Z7050,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5109 u84 84),Z897,Z897⟩,⟨Z1819,(R Z5856 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2953 121),(R (R Z7077 u80 80) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5278 u107 107),Z1105,Z1105⟩,⟨Z2151,Z6722,Z2151,Z2151⟩,⟨Z3341,(R Z7293 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R Z4799 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1374,Z1374⟩,⟨Z2408,(R Z6808 u28 28),Z2408,Z2408⟩,⟨Z3572,(R Z7593 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z656,(R (R (R Z4948 u26 26) u90 90) u117 117),Z656,Z656⟩,⟨Z1591,(R Z5597 u127 127),Z1591,Z1591⟩,⟨Z2659,(R Z6899 u116 116),Z2659,Z2659⟩,⟨Z3789,(R Z7813 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4182 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R (R Z5148 u84 84) u106 106) u107 107),Z943,Z943⟩,⟨Z1835,(R Z6062 u28 28),Z1835,Z1835⟩,⟨(R u57 Z3022 57),(R Z7129 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4567 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,(R Z6743 u104 104),Z2244,Z2244⟩,⟨Z3390,(R Z7412 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4833 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5426,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u64 64),Z6830,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3616,(R Z7633 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z705,Z4986,Z705,Z705⟩,⟨(R Z1654 u128 128),(R Z5665 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2686,(R Z6942 u80 80),Z2686,Z2686⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4254 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5179 u84 84) u117 117),Z986,Z986⟩,⟨(R u38 Z1928 38),(R Z6162 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7173 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,Z6761,Z2260,Z2260⟩,⟨Z3454,(R (R Z7466 u80 80) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4874 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1487,(R Z5466 u106 106),Z1487,Z1487⟩,⟨Z2560,Z6856,Z2560,Z2560⟩,⟨Z3689,(R Z7737 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),(R Z5023 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5697 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7007 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3876⟩⟩,⟨⟨⟨Z156,(R (R Z4288 u26 26) u90 90),Z156,Z156⟩,⟨Z1054,(R (R Z5206 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z6534 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7223,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5375 u26 26) u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6788 u80 80) u104 104),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3506,(R Z7523 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z4916 u84 84),Z620,Z620⟩,⟨Z1555,(R Z5522 u106 106),Z1555,Z1555⟩,⟨Z2619,(R Z6881 u116 116),Z2619,Z2619⟩,⟨Z3754,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1765,Z1765⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7055,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5115 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,(R (R Z5871 u117 117) u127 127),Z1823,Z1823⟩,⟨(R u121 Z2961 121),Z7087,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4376,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5298,Z1113,Z1113⟩,⟨Z2162,(R Z6729 u116 116),Z2162,Z2162⟩,⟨Z3355,(R Z7298 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R Z4811 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1379,Z1379⟩,⟨(R u109 Z2429 109),(R Z6813 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3589,Z7601,Z3589,Z3589⟩⟩,⟨⟨Z674,Z4953,Z674,Z674⟩,⟨(R Z1603 u127 127),(R (R Z5616 u106 106) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2663 u116 116),Z6919,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3801,(R (R Z7825 u104 104) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4188 u84 84) u127 127),Z35,Z35⟩,⟨(R Z966 u84 84),(R (R Z5155 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,Z6090,Z1846,Z1846⟩,⟨(R u57 Z3032 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4665,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5327 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,(R Z6749 u80 80),Z2248,Z2248⟩,⟨Z3425,(R (R Z7434 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4840 u76 76) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5434 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6839 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3620,(R Z7655 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z4993 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5671 u106 106) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2729,Z6960,Z2729,Z2729⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4262 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z995 u28 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u38 Z1939 38),(R Z6254 u28 28),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7189 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4746 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1193,Z1193⟩,⟨(R (R Z2289 u106 106) u107 107),Z6770,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3469,(R Z7496 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z548,(R (R Z4888 u76 76) u127 127),Z548,Z548⟩,⟨(R Z1497 u125 125),(R (R Z5480 u107 107) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2581,Z6860,Z2581,Z2581⟩,⟨Z3696,(R Z7742 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z771,(R Z5041 u127 127),Z771,Z771⟩,⟨(R u38 Z1723 38),(R (R Z5755 u106 106) u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2825,(R Z7038 u80 80),Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨Z163,(R (R Z4292 u26 26) u90 90),Z163,Z163⟩,⟨(R Z1075 u117 117),Z5223,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6555 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3234 u64 64),(R (R Z7252 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5380 u26 26) u90 90) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z6793,Z2348,Z2348⟩,⟨Z3519,Z7561,Z3519,Z3519⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4921 u26 26) u90 90),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1563,(R (R Z5547 u106 106) u117 117),Z1563,Z1563⟩,⟨Z2629,Z6887,Z2629,Z2629⟩,⟨Z3759,(R (R Z7766 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R Z5798 u107 107) u117 117),Z1789,Z1789⟩,⟨(R u57 Z2938 57),Z7062,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4131 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨Z1827,Z5993,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7095,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4408 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨Z2200,Z6735,Z2200,Z2200⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R Z4816 u76 76) u106 106),Z436,Z436⟩,⟨Z1387,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1387,Z1387⟩,⟨Z2455,Z6817,Z2455,Z2455⟩,⟨Z3595,Z7614,Z3595,Z3595⟩⟩,⟨⟨Z695,Z4966,Z695,Z695⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2669,Z6928,Z2669,Z2669⟩,⟨Z3808,(R Z7849 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4200,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R (R Z5160 u84 84) u107 107),Z971,Z971⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6110 u80 80),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z3048 121),(R Z7147 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4692 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z5333 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,Z6753,Z2252,Z2252⟩,⟨Z3439,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z503,(R (R Z4848 u76 76) u127 127),Z503,Z503⟩,⟨Z1464,Z5441,Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R Z6844 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R Z7690 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),Z5000,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R (R Z5676 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2743,(R Z6972 u28 28),Z2743,Z2743⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4267 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1030,(R (R Z5195 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1977,(R (R Z6342 u80 80) u116 116),Z1977,Z1977⟩,⟨(R u62 Z3191 62),(R Z7198 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4755 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6774 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3475,Z7501,Z3475,Z3475⟩⟩,⟨⟨Z555,(R (R (R Z4900 u76 76) u117 117) u127 127),Z555,Z555⟩,⟨(R u126 Z1535 126),(R Z5508 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2596,Z6865,Z2596,Z2596⟩,⟨Z3712,(R (R Z7749 u28 28) u104 104),Z3712,Z3712⟩⟩,⟨⟨Z779,(R (R Z5053 u117 117) u127 127),Z779,Z779⟩,⟨Z1741,(R Z5768 u106 106),Z1741,Z1741⟩,⟨(R Z2849 u56 56),Z7044,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z6622 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,Z7262,Z3320,Z3320⟩⟩,⟨⟨Z387,(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),Z387,Z387⟩,⟨Z1358,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1358,Z1358⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6799,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3528,(R Z7576 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z637,(R (R Z4938 u26 26) u90 90),Z637,Z637⟩,⟨Z1578,(R Z5573 u117 117),Z1578,Z1578⟩,⟨Z2635,(R Z6891 u28 28),Z2635,Z2635⟩,⟨Z3775,(R Z7788 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z5809 u107 107),Z1797,Z1797⟩,⟨(R u57 Z2942 57),(R Z7068 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4052 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31048 ok31048)
