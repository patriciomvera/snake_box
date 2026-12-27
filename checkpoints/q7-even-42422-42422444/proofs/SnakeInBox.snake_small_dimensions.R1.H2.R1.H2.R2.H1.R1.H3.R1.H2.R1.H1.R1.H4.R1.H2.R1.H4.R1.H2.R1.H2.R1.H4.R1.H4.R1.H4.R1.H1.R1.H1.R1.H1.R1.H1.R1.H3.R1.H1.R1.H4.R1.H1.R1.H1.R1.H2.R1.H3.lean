import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30059 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9060401163) (lf 828753601236353050) (lf 286725)) (node (lf 88858040197222780681601030) (lf 9150539909450900865052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 8412616123096857378880) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 909808493555515400) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 900814492534374444) (lf 828755801064947750) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1008916274136809512) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 136353669906516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 104465953177608) (lf 1810621) (lf 1810621))) (node (node (lf 116558232961156) (lf 1008911876090232843) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 81372115009544) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 891789696731185164) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 134702523793446) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539285) (lf 7674728321559367811092) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 864776899422322716) (lf 972868784883023904) (lf 1597587)) (node (lf 1333091880732491784) (lf 819749693805658152) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 1008911876090413120) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 999881586956746760) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 1144008871808172043) (lf 7674737338654227218470) (lf 1695883)) (node (lf 11215841098488869093392) (lf 116555346772008) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 139653278580836) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 909835981346619400) (lf 3187075) (lf 3187075))) (node (node (lf 2214780949) (lf 1117002668079775816) (lf 2214780949) (lf 2214780949)) (node (lf 12684992669) (lf 954857684774584364) (lf 12684992669) (lf 12684992669)) (node (lf 53332690051153) (lf 134704670638088) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391797) (lf 6493929535256949604372) (lf 3391797) (lf 3391797))) (node (node (lf 6509830173) (lf 85769020833820) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 9371981917422762115126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711999717) (lf 1103500667773452336) (lf 16711999717) (lf 16711999717)) (node (lf 3506533) (lf 936831191234117654) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 85771235967004) (lf 936857579513495584) (lf 11074183301)) (node (lf 59926672416805) (lf 12214255656) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 125357748158536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 122052099178504) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1026920779659116598) (lf 7969930285327948841008) (lf 3288604689)) (node (lf 12282388643) (lf 1117018059967332392) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 9150611997831264501844) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 10404224882845128286218) (lf 16643981323) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 140200686117023) (lf 9150620983040286703660) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958095056) (lf 1103478675661520916) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 738671705165398036) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 1026906483658801180) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1117002666804314170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1103503967784779846) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 828759098526138390) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605864921497911300) (lf 116557292929064) (lf 855785095276511268) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 7114014760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132995510293) (lf 1117002666804428872) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 882796790993436680) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 5771837451) (lf 999917876880851032) (lf 14161191059)) (node (lf 101717107957911) (lf 900814488306401324) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966939803) (lf 8486529217773582450784) (lf 14966939803) (lf 14966939803)) (node (lf 3293467) (lf 7231799293808627335180) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186389) (lf 126452897726550) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 9371810780636921724982) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603340847750594596) (lf 16443179040) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342663) (lf 7674584206371291693076) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 8412616103305648078876) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039095304) (lf 123151745466426) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114718415) (lf 101164465094664) (lf 17114718415) (lf 17114718415)) (node (lf 3441021) (lf 8781532967083465801750) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 85770966990876) (lf 7453250302382673575962) (lf 1106053)) (node (lf 819750800901554310) (lf 1116978477548617756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 116561118134336) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 1071938082556772360) (lf 1007699) (lf 1007699))) (node (node (lf 774704907278172292) (lf 954857688062918700) (lf 7969786164642314584102) (lf 774704907278172292)) (node (lf 11745452199) (lf 1117002666804314152) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 15435874390) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529118) (lf 118759604551688) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691175955) (lf 1116998269764829248) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261814) (lf 8486403088396713525292) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 16441933832) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375405) (lf 828753600296828940) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 1144050653854679160) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1026920777310191670) (lf 15235342531) (lf 15235342531)) (node (lf 15504007367) (lf 1103492970520854566) (lf 15504007367) (lf 15504007367)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 972874282441244704) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 11543085096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1008911876761583680) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 882790193923571720) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 100064886734902) (lf 8191327237512327004198) (lf 1433759)) (node (lf 11879702701) (lf 125351037157416) (lf 11879702701) (lf 11879702701)) (node (lf 6510288983) (lf 17046683754) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 936859778536783880) (lf 3318163) (lf 3318163))) (node (node (lf 5972959255) (lf 704523) (lf 5972959255) (lf 5972959255)) (node (lf 69823350956091) (lf 1026915279752052780) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 1103463281961631756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 7305586274501646270484) (lf 3522869) (lf 3522869))) (node (node (lf 6510092321) (lf 94568469331996) (lf 6510092321) (lf 6510092321)) (node (lf 47833655337027) (lf 12885426234) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711999689) (lf 134704134553680) (lf 16711999689) (lf 16711999689)) (node (lf 3424615) (lf 6272631657866327261206) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 94567060045864) (lf 999917870841004064) (lf 1105927)) (node (lf 11068532859376786292772) (lf 1026920777309929512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 139651399532616) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 792723697592205320) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940557) (lf 1144014369970962486) (lf 972881985465417790) (lf 14026940557)) (node (lf 20669939732) (lf 136347495776296) (lf 20669939732) (lf 20669939732)) (node (lf 136903762026697) (lf 9372062998708729348180) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 10537361555) (lf 116557292945492) (lf 10537361555) (lf 10537361555)) (node (lf 1144019871287656622) (lf 864791188308705334) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6913040483) (lf 972858891627593748) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 101165002129428) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 1144000075715264540) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 15033172026) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 1103503968455868496) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 855785094336987158) (lf 3375481) (lf 3375481)))) (node (node (node (lf 614411) (lf 123154362794024) (lf 936849888569327652) (lf 614411)) (node (lf 8707709974640019669132) (lf 12885426216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200348022960848916) (lf 1008916274808094792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040507) (lf 999890383049900040) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 126452897726522) (lf 7969930293024530235454) (lf 12013756563)) (node (lf 101717107859607) (lf 1035922479140782124) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960373571738) (lf 9150621011627589025888) (lf 120960373571738) (lf 120960373571738)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 139647305891926) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304824) (lf 8412616117599299239990) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789637) (lf 1103475378200330276) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 7674593213570546450452) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 139646433148986) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712428351662) (lf 972854491231649800) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3359103) (lf 7969930271034297679894) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 774704900767711243) (lf 747687700647411744) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1008892085552283676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 126456722931776) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 747680004065902600) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 94567328825388) (lf 909828290939273254) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 15301640232) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 125359358771296) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 936853181466918920) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5838921751) (lf 13422911560) (lf 5838921751) (lf 5838921751)) (node (lf 16644571321) (lf 116559775957036) (lf 16644571321) (lf 16644571321)) (node (lf 15101321375) (lf 134701985955848) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 828759097855049740) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 864776894657396764) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1144014369366655030) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 1103478677137915946) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 6125012669280108625942) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 114361557975072) (lf 2483134469)) (node (lf 95669055742090) (lf 1026915279751708712) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502259728) (lf 9371972915721065496640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 90162369658888) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 12214951990) (lf 972878685991010346) (lf 1187857)) (node (lf 11879686289) (lf 139646433148968) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 1117009263874195540) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 999917870841004040) (lf 3514795) (lf 3514795))) (node (node (lf 5972860937) (lf 15033524320) (lf 5972860937) (lf 5972860937)) (node (lf 96111964126363120197550110) (lf 8412724198492798189612) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738332016672) (lf 134702523580428) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 6051225691885624573972) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 105560230330426) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 1103490773510832196) (lf 2040009) (lf 2040009)) (node (lf 3391851) (lf 6494001593950499291158) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 9060171816) (lf 7969741127546529169444) (lf 581639)) (node (lf 95119232770189) (lf 1144014369366392872) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 8486457146985404858440) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 891802890870751240) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 109955995090955) (lf 972885284000301124) (lf 1812111379)) (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 1144037459110920278) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019320927797406) (lf 1026920777309962294) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789635) (lf 747680009770287126) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 936830091722489876) (lf 3547567) (lf 3547567))) (node (node (lf 2751766563) (lf 864776896133988380) (lf 2751766563) (lf 2751766563)) (node (lf 48933703852103) (lf 16643981370) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 666609712007053320) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 972878684648833046) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1663115) (lf 126452897726504) (lf 7969849213937586257956) (lf 1663115)) (node (lf 3288719399) (lf 1026926274868150312) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1035937872572366920) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007709) (lf 891806189405683720) (lf 1007709) (lf 1007709))) (node (node (lf 5704491029) (lf 136347495383051) (lf 7969930296323065118788) (lf 5704491029)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 9371981942711529554020) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873420) (lf 123154362876000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4765294659) (lf 116560447045686) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 1103486373316771876) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 828759098391920660) (lf 3244369) (lf 3244369))) (node (node (lf 125355399856260) (lf 126454307012636) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270277) (lf 1144039658134208570) (lf 14564270277) (lf 14564270277)) (node (lf 1958065) (lf 81366008102920) (lf 1958065) (lf 1958065)) (node (lf 3473791) (lf 747682203089240090) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204363) (lf 819740903416971292) (lf 972867685371379744) (lf 1204363)) (node (lf 26940786647049) (lf 9371972895929856196636) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 8265096213702441074752) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 882787994900283400) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 1035922481355735084) (lf 1071957877524906022) (lf 1433745)) (node (lf 35737416605737) (lf 17046683688) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215052822) (lf 139653010145376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204243271870) (lf 936856480001851400) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86871553228934) (lf 1008916276754251848) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957843482) (lf 126455380754476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587295) (lf 134703462531080) (lf 17114587295) (lf 17114587295)) (node (lf 3260721) (lf 675621310113693716) (lf 3260721) (lf 3260721))) (node (node (lf 2214846493) (lf 85767678656540) (lf 2214846493) (lf 2214846493)) (node (lf 125908377215173) (lf 9150593966940080570422) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 1103489672657010736) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 792716001010778134) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 1008892084880637963) (lf 891820483057057824) (lf 4630814725)) (node (lf 26941055131685) (lf 1144008871808172072) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 9372062987713613070400) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 107756703186952) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 100064618528822) (lf 1071957878195994672) (lf 5435957261)) (node (lf 450611) (lf 1117015860944044072) (lf 450611) (lf 450611)) (node (lf 5973385289) (lf 1008922871877861460) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323008520) (lf 1106026) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691372719) (lf 8486529189186280128556) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 134700106776596) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 7010456383720266088468) (lf 3473723) (lf 3473723))) (node (node (lf 6644097059) (lf 9150404801462079504412) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 109956934729786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 1103512763743715396) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3285391) (lf 7969741119849947774998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751537157) (lf 105562176487464) (lf 828759099465662500) (lf 2751537157)) (node (lf 103915728511117) (lf 116553870164008) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995625029) (lf 1008916274136924232) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924214) (lf 1071946878649925640) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570224147) (lf 116557292929082) (lf 972886383511928902) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 8412535047308448284716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967087315) (lf 1144039658134208598) (lf 14967087315) (lf 14967087315)) (node (lf 3424537) (lf 675616912067182604) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875817996) (lf 123154362794070) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 7379562420672666271798) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 1103489670912180246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 6493992585651732906004) (lf 3211591) (lf 3211591))) (node (node (lf 55528357437477) (lf 9150449837458353291292) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 1035944469373550650) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 738667307118723080) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3219847) (lf 7305793441184017317910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887652990688889487364) (lf 139646432772107) (lf 8191246171619522560036) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 1144019866924613672) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 123159530176596) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 891809487940616200) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 12886007872) (lf 8191291226307494019142) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 8486367059599694495788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 1144050653250650218) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 765688905285763084) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 1035953267681312868) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 12214681654) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365607) (lf 1103500666968145956) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 891813891221798932) (lf 3391829) (lf 3391829))) (node (node (lf 56627600613411) (lf 954848888681562140) (lf 56627600613411) (lf 56627600613411)) (node (lf 1486230763019452426) (lf 1144050653250650170) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 15906513073) (lf 101165002031112) (lf 15906513073) (lf 15906513073)) (node (lf 9060024331) (lf 882790193923620890) (lf 9060024331) (lf 9060024331)))))) (node (node (node (node (node (lf 286739) (lf 126452897726475) (lf 6494019610548032061466) (lf 286739)) (node (lf 88859811084653856798556166) (lf 9371900838335818137628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 900825485704495168) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 936830091722391560) (lf 974931) (lf 974931))) (node (node (lf 702640716170477700) (lf 11543830572) (lf 7969759143044550311974) (lf 702640716170477700)) (node (lf 11879702695) (lf 1026930672914726952) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 139652204838996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134156258083004) (lf 107764488110088) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 954848892909928580) (lf 1026926277217255488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 900814489246040108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 134700240912392) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 972854491231813644) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 1144040758250029158) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9150539923744552026166) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 1103486373450989606) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 7969876226739257507860) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 864776894657298443) (lf 999890383049900064) (lf 1597603)) (node (lf 1400875) (lf 94561892663336) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1026926274868330560) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1071939182068416520) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 1144008872681259052) (lf 7969885243834116915238) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1117009263874179112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401685) (lf 136354877866086) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 936857579513495560) (lf 3195139) (lf 3195139))) (node (node (lf 1543675913) (lf 1144024265575612488) (lf 1543675913) (lf 1543675913)) (node (lf 105565801250972) (lf 8265096202707324796972) (lf 105565801250972) (lf 105565801250972)) (node (lf 53332690051105) (lf 118755510910984) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424565) (lf 828744804740546580) (lf 3424565) (lf 3424565))) (node (node (lf 53328528777233) (lf 1116978477548240924) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 1116992771199942710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 1103503966308384816) (lf 15504023753) (lf 15504023753)) (node (lf 3539301) (lf 972859988789952534) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 1116978478555529244) (lf 972886377069330464) (lf 13221666949)) (node (lf 59926672416781) (lf 954863182198259752) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 126457259802696) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 130849265942536) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 882809992917844030) (lf 5436088337)) (node (lf 12282388627) (lf 1144039658134208552) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 9150621005030519259220) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 10404224882845061103626) (lf 16644137080) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551833775) (lf 9371981911925203976236) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958062288) (lf 134702523645972) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309887) (lf 747678904554356756) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 1035913683047759900) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1144024264971190330) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742821) (lf 1103500669518282826) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 7305703369191469744150) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 116553870016523) (lf 882806693040783396) (lf 106507)) (node (lf 8707709976289488486564) (lf 136347495383080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200349672429731908) (lf 1144024264971305032) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775325369) (lf 891803990382395400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 9328836666) (lf 1071975470918910040) (lf 10403111059)) (node (lf 105015777091751) (lf 11543199788) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060556353738) (lf 1026943867457142880) (lf 122060556353738) (lf 122060556353738)) (node (lf 3375389) (lf 7969669056758351577100) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 9329000534) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 109963377180726) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603336999258325028) (lf 134703462531104) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 7969732111551181389844) (lf 3457353) (lf 3457353))) (node (node (lf 6778298373) (lf 900805694495195164) (lf 6778298373) (lf 6778298373)) (node (lf 119310502125765) (lf 125351037157434) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 882782497342062600) (lf 17114718383) (lf 17114718383)) (node (lf 3473789) (lf 7674737329858134196246) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 85764591550475) (lf 7674611231267590848538) (lf 1138821)) (node (lf 1035923583015338118) (lf 1144000075715493916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 12885606464) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 693636807732150280) (lf 1007667) (lf 1007667))) (node (node (lf 253969) (lf 954857684640038923) (lf 855785095410728998) (lf 253969)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 868438) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529086) (lf 122058139484168) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5838659603) (lf 1144019867529101376) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 900814490588217388) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932668928030) (lf 134701180551176) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391789) (lf 828755799320117260) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 774704900767809564) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1035927976699150390) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 1103496269055787046) (lf 15504007335) (lf 15504007335)) (node (lf 3342687) (lf 7969930269934786052116) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 104465953177632) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 954857684640038952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 891797393312530440) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 864791193073483830) (lf 828759099868315690) (lf 1695903)) (node (lf 12953460911) (lf 126450683002920) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 139654620758136) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 972888576092618760) (lf 3326211) (lf 3326211))) (node (node (lf 5972877321) (lf 1138774) (lf 5972877321) (lf 5972877321)) (node (lf 69823350956087) (lf 1035922479141011500) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 1103472078054785036) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 7674521155976508391444) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293649) (lf 7822194192156302082076) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 105558888153146) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040037) (lf 134704671424600) (lf 2040037) (lf 2040037)) (node (lf 3457383) (lf 6493992586751244533782) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 94560953106443) (lf 1071975465952673824) (lf 73735)) (node (lf 11068532857727317475340) (lf 1035927976698888232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12470386349580669698066) (lf 954873077937373256) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 16712130743) (lf 101166075904008) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 105562176487482) (lf 1071961177267748926) (lf 14027202705)) (node (lf 169328146415636) (lf 1144050653250650152) (lf 169328146415636) (lf 169328146415636)) (node (lf 136904298930377) (lf 1026943867054456918) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 7305577262904345001996) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 116557561380948) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019871287656606) (lf 900819985864540214) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7181475939) (lf 134700240994326) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 855765297221861396) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 7379562406379015110684) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 15301640250) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941677) (lf 1103512764549021776) (lf 1941677) (lf 1941677)) (node (lf 3408249) (lf 882806692101259286) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155211) (lf 123151745089547) (lf 972878685588357156) (lf 1155211)) (node (lf 8707709976289488437388) (lf 954868679756480552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200349672429617172) (lf 9150593976835685220424) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007723) (lf 792726996127137800) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 9060565050) (lf 7674737355146901635140) (lf 14161240211)) (node (lf 135802102669479) (lf 94565114003500) (lf 135802102669479) (lf 135802102669479)) (node (lf 122059885199514) (lf 9371981940512506298464) (lf 122059885199514) (lf 122059885199514)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 1026943869403299936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304816) (lf 8486403093894271664182) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789605) (lf 1103478676735262756) (lf 15369789605) (lf 15369789605)) (node (lf 3260747) (lf 7969741118750436147220) (lf 3260747) (lf 3260747))) (node (node (lf 94569074278532) (lf 10469687324) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 1144037459110920250) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 1071933684510195720) (lf 1958125) (lf 1958125)) (node (lf 3383707) (lf 8191327228716233981974) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 774704907143184412) (lf 792723697592205344) (lf 1204359)) (node (lf 26940786663461) (lf 9150593952646429409308) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 12885770304) (lf 7449731143) (lf 7449731143)) (node (lf 13651140118577370775602) (lf 792716001010696200) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187979) (lf 1008900883591462956) (lf 936849888703545382) (lf 1187979)) (node (lf 16040583343) (lf 15435874344) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 126458870415456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310257855) (lf 972881979022753800) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517546408279781031942) (lf 954873081225707592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 11543429164) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 16443179016) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 7969786150348663422988) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 900805692213231644) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 8412724203990356328502) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781927) (lf 1103489672254357546) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 6272586621870053474326) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 85770967367708) (lf 118759604551712) (lf 4630618117)) (node (lf 94569476931722) (lf 1035922479140667432) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513254010252492816) (lf 1035933474525855808) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523817079) (lf 91262015504392) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 855785096081817648) (lf 1140957193)) (node (lf 12953460881) (lf 1026943867054456872) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 1144030862041071700) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 1071975465952673800) (lf 3547567) (lf 3547567))) (node (node (lf 5972959241) (lf 15301640203) (lf 5972959241) (lf 5972959241)) (node (lf 96114251527134608856891422) (lf 8486511174787770613804) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 12986944727638820388896) (lf 1103489670241091596) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 6125012668180596998164) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 819740899860201500) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 1116998268757737530) (lf 56630687883331) (lf 56630687883331)) (node (lf 136354878750920) (lf 1103492972534120516) (lf 136354878750920) (lf 136354878750920)) (node (lf 3441003) (lf 828753600967917590) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 3892641803) (lf 8191102056431446442020) (lf 1237127)) (node (lf 130303739125901) (lf 105557411708968) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 954873079279550536) (lf 1728707) (lf 1728707)) (node (lf 1144050661371723958) (lf 936838887815544840) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5570207763) (lf 1105978) (lf 999906881764573252) (lf 5570207763)) (node (lf 34638307581975) (lf 100067101294636) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 1035953265466703958) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 116557561544788) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1035927976698921014) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1103478675795738646) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 972858889278324756) (lf 3195205) (lf 3195205))) (node (node (lf 3020202019) (lf 8412580074508629049372) (lf 3020202019) (lf 3020202019)) (node (lf 44535120453641) (lf 17046683706) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 675616911396012040) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 999900282413105174) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155085) (lf 9329000488) (lf 7969876235535350530084) (lf 1155085)) (node (lf 4228259887) (lf 1035933474257109032) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1117002666804592712) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 972870983906312200) (lf 893021) (lf 893021))) (node (node (lf 696341) (lf 139647037456442) (lf 8191327254005001420868) (lf 696341)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 1117018059967381604) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 7969687071156861091852) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 123152416636939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 12214517814) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1103489671851704356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 7969786154746709934100) (lf 3342673) (lf 3342673))) (node (node (lf 1026915284114751620) (lf 10469851164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335817) (lf 1144040757645852730) (lf 14564335817) (lf 14564335817)) (node (lf 16040730801) (lf 738671705165299720) (lf 16040730801) (lf 16040730801)) (node (lf 3506559) (lf 765696601867157530) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335435) (lf 85770967138332) (lf 792724797103849504) (lf 1335435)) (node (lf 1333091880732508196) (lf 1035913683316555804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966989007) (lf 8412670166292385923136) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 891795194289242120) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 7305793449980110340134) (lf 1695889)) (node (lf 26941055115281) (lf 116554004594728) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777753) (lf 126459138850916) (lf 1777753) (lf 1777753)) (node (lf 140204243140798) (lf 972885277557686280) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100065692762246) (lf 1026930675263766600) (lf 100065692762246) (lf 100065692762246)) (node (lf 11585104749883086422042) (lf 11543593004) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621381278) (lf 108859906113544) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309873) (lf 6051207677487115059220) (lf 3309873) (lf 3309873))) (node (node (lf 4362346527) (lf 1008892084880736284) (lf 4362346527) (lf 4362346527)) (node (lf 125908377182341) (lf 8486529194683838267446) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 1103490772168654896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 101165136347158) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 936856480001851424) (lf 10000375941)) (node (lf 26941055131661) (lf 100059450884136) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 116561655005256) (lf 15101206729) (lf 15101206729)) (node (lf 8523800679) (lf 108856349032456) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 100064886964278) (lf 7969876242132420296752) (lf 2214731785)) (node (lf 483379) (lf 1144037459110920232) (lf 483379) (lf 483379)) (node (lf 8120901717) (lf 9150593983432754987092) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 666609712812425228) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 868363) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1026915280154820652) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890961617) (lf 1103472078591655956) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 7231817312605183361044) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 900805692213379100) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1008916274136809530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609002) (lf 1103496271203270726) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309935) (lf 8191102048734865047574) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2751602697) (lf 105557411561483) (lf 7305703376888051138596) (lf 2751602697)) (node (lf 130304007577741) (lf 5771837480) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995624981) (lf 1026930672914841672) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307161176) (lf 792724797103849480) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 116553870163979) (lf 999907981276201030) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 8486322023603420708908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967087259) (lf 126450951569494) (lf 14967087259) (lf 14967087259)) (node (lf 3490073) (lf 6051207673089068548108) (lf 3490073) (lf 3490073))) (node (node (lf 10478164980977407000588) (lf 123154631229526) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028256) (lf 8412580088802280210486) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 1103500666028621846) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 828752501322055700) (lf 3227975) (lf 3227975))) (node (node (lf 2751766533) (lf 109961632350236) (lf 2751766533) (lf 2751766533)) (node (lf 48933166948361) (lf 116555346772026) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718439) (lf 747674506507681800) (lf 17114718439) (lf 17114718439)) (node (lf 3375485) (lf 7674728322658879438870) (lf 3375485) (lf 3375485)))) (node (node (node (lf 86321394720901) (lf 819749699509993516) (lf 7969903257133114802212) (lf 86321394720901)) (node (lf 4228243495) (lf 13422362664) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 125358553464916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 936845484885409800) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 12885426187) (lf 8191327255104513048646) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 864785693569187884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 134704670924888) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 101164465258508) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 1117018060974129252) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 136351656640566) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 1103503965503078436) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 936849887495585812) (lf 3424597) (lf 3424597))) (node (node (lf 56628003282983) (lf 8412670146501176623132) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328513094792527882) (lf 109964048269376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1712305) (lf 855765297221763080) (lf 1712305) (lf 1712305)) (node (lf 100064618266635) (lf 891797393312579610) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 548883) (lf 136348502523915) (lf 828755800259641370) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1026906483659030556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 9150485886046581620800) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 972858889278226440) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 11543085067) (lf 828759099599880230) (lf 774698310208405636)) (node (lf 12819243183) (lf 1035937872303685672) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 15033172054) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 108863999754248) (lf 2089087) (lf 2089087))) (node (node (lf 116558702747780) (lf 1035933476472012864) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184567) (lf 8265042159511796252716) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 82471626653704) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 828752500785184780) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 136348502524010) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 9371900852629469298742) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 1103489671985922086) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 7674737328758622568468) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 900805696441352220) (lf 891806189405683744) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 864785690750451752) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 1116998268757917760) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 84664543035400) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 100064618299446) (lf 8191246172719034187814) (lf 1433735)) (node (lf 11215908654132681310224) (lf 1144030862041055272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348809) (lf 139653412798566) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 972886377069330440) (lf 3260675) (lf 3260675))) (node (node (lf 5972877333) (lf 14228217940) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 134705073340424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 7010438369321756573716) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 1144000075715117084) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 9372062982216054931510) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040039) (lf 134702926594110) (lf 2040039) (lf 2040039)) (node (lf 3359079) (lf 999881586956828694) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221798021) (lf 1144000076319801372) (lf 999907975236206624) (lf 13221798021)) (node (lf 59926403915789) (lf 100061329932328) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 13422641224) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 747687700647411720) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 100064887128118) (lf 891817192172601406) (lf 5436219409)) (node (lf 100067571941522) (lf 126450951569448) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622493385) (lf 9371981933915436531796) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 828743704692031500) (lf 3293453) (lf 3293453))) (node (node (lf 87421711769747) (lf 17046757502) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551833759) (lf 1116987273641803820) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709823844560) (lf 1103489670777962516) (lf 123709823844560) (lf 123709823844560)) (node (lf 3350935) (lf 765693303332274196) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 85769020981276) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 14227767354) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742765) (lf 1103500669920936016) (lf 7315742765) (lf 7315742765)) (node (lf 3539315) (lf 7969786155846221561878) (lf 3539315) (lf 3539315)))) (node (node (node (lf 221195) (lf 9060401192) (lf 891813892295540772) (lf 221195)) (node (lf 8707655931444491223180) (lf 139646432919592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200349672429731860) (lf 8412724213885960978504) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16711884985) (lf 936839987327189000) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013723795) (lf 125353386082362) (lf 7674737351848366751806) (lf 12013723795)) (node (lf 105015777091735) (lf 94563771826220) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060556353690) (lf 9150612004428334268512) (lf 122060556353690) (lf 122060556353690)) (node (lf 3391773) (lf 6051225687487578062860) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 136348502523990) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 900819986804178998) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 134704670638112) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490121) (lf 8781388850795878055956) (lf 3490121) (lf 3490121))) (node (node (lf 88255274378863047984037892) (lf 9150485866255372320796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 7114244154) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452495) (lf 891789696731021320) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506557) (lf 7969885235038023893014) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 85771235426332) (lf 8781415875692177211418) (lf 1204357)) (node (lf 1035927981061849222) (lf 8412724189696705167388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 123158187999296) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 82465519747080) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 954857688331354156) (lf 882806693175001126) (lf 647185)) (node (lf 16040452267) (lf 704552) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 16643981398) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902398014) (lf 130854232637448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691241495) (lf 1144019866924613643) (lf 3691241495) (lf 3691241495)) (node (lf 16644513974) (lf 9150485875051465343020) (lf 16644513974) (lf 16644513974)) (node (lf 15101321423) (lf 134701314785288) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 7453250294686092181516) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 819740897712603164) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 100062672371766) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 1103500667102363686) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 8191327227616722354196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 107764488110112) (lf 4630585349)) (node (lf 96218878664867) (lf 94563771711528) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750412361) (lf 8486529200181396406336) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 936833390257324040) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 900819990092513334) (lf 7969786166841337839658) (lf 1695919)) (node (lf 106114751766673) (lf 7114244136) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 1008922871206690900) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 972891874627551240) (lf 3350935) (lf 3350935))) (node (node (lf 2214764553) (lf 15033491552) (lf 2214764553) (lf 2214764553)) (node (lf 69823216705591) (lf 1116987273641639980) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 1103475376589717516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919820304) (lf 8412490002516081475612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 1026926274868150330) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876169) (lf 134706147819630) (lf 1876169) (lf 1876169)) (node (lf 3539303) (lf 828752501456273430) (lf 3539303) (lf 3539303)))) (node (node (node (lf 188423) (lf 94567328481320) (lf 828753601907441700) (lf 188423)) (node (lf 97318390292645) (lf 100062672109608) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 8265096218100487585864) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 855774093314916360) (lf 17114783975) (lf 17114783975))) (node (node (lf 114361021636748) (lf 105557411708939) (lf 891820490707484740) (lf 114361021636748)) (node (lf 20669825044) (lf 819749694074175532) (lf 20669825044) (lf 20669825044)) (node (lf 1117015867454554312) (lf 123152416637014) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 7453151215494289850380) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 1144019871287591070) (lf 12214288438) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181492323) (lf 1103472078725873686) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 882786895388737556) (lf 3506497) (lf 3506497))) (node (node (lf 8338730055520019054755) (lf 105563585773596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 15435874362) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 1103503968992739416) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 891813891356016662) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1269899) (lf 125353386082344) (lf 999900283352629284) (lf 1269899)) (node (lf 1433647) (lf 105558888153128) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 1026930673317609544) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 101166478606344) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 7114014731) (lf 7969885260326791331908) (lf 1220629)) (node (lf 105015642841255) (lf 1116987273641410604) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 1117015860944126048) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 7010456379322219577356) (lf 3211553) (lf 3211553))) (node (node (lf 990878240020267148) (lf 1026943867054456843) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272048) (lf 9150485880549023481910) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 134702523777060) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 828755799856988180) (lf 3178833) (lf 3178833))) (node (node (lf 125355869642914) (lf 123155772080156) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013061) (lf 1035953265466703930) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960177) (lf 675621309442588680) (lf 16040960177) (lf 16040960177)) (node (lf 3408255) (lf 8781650060673777647638) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 819740903148535836) (lf 101166075904032) (lf 1335431)) (node (lf 22542605918217) (lf 8486529180390187106332) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 136352327729216) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 101165136265224) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 972878685722574886) (lf 1187975)) (node (lf 8781505959783715651750) (lf 868392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 15033253984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773386943) (lf 891820483057057800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100615985488019) (lf 109960223178824) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957909034) (lf 123156845821996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 134702925594632) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 7969885229540465754124) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 10469310492) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 8486511180285328752694) (lf 117111478853827) (lf 117111478853827)) (node (lf 15503777959) (lf 134702523875376) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 738672804677025814) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 85771235803164) (lf 122058139484192) (lf 2483200005)) (node (lf 95668988559498) (lf 94565113888808) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502259728) (lf 9371981922920320254016) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 96760244731912) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 954863182198259723) (lf 891813893100847152) (lf 2214731789)) (node (lf 864788446912544912) (lf 1035951066443415592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 8412724220483030745172) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 1071978764487606280) (lf 3178761) (lf 3178761))) (node (node (lf 1261056276323024916) (lf 15436144742) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 96114251527134608856825886) (lf 9150593961442522431532) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025212121) (lf 1103496267310956556) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391803) (lf 6272586620770541846548) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 13422362682) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030211084387) (lf 1103496271069052996) (lf 61030211084387) (lf 61030211084387)) (node (lf 3457387) (lf 7231871356900223533078) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 9328607272) (lf 828755800930730020) (lf 1368199)) (node (lf 103915728511141) (lf 109955995090984) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 9150539933640156676168) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 972867685371379720) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 475147) (lf 1071964475802632260) (lf 1812127763)) (node (lf 65424633159703) (lf 7822239236948668891180) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007624) (lf 125351439925334) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1116992771199549494) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 999880487445200916) (lf 3227973) (lf 3227973))) (node (node (lf 6778298403) (lf 8486367050803601473564) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964745) (lf 116554004594746) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 693631310173929480) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539321) (lf 1071957876451164182) (lf 3539321) (lf 3539321)))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 7674737337554715590692) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 105560230330408) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 9372062992111659581512) (lf 121510599237781) (lf 121510599237781)) (node (lf 208915397443676) (lf 101166881308680) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704491029) (lf 139646432919563) (lf 8781623064364780814404) (lf 5704491029)) (node (lf 135802505322663) (lf 864785692227010604) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843421) (lf 1144039658134257764) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 738667307118886924) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651824268) (lf 1117015861950873696) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5570601027) (lf 123157516910646) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455)) (node (lf 3277139) (lf 855785094202769428) (lf 3277139) (lf 3277139))) (node (node (lf 125355869642884) (lf 136349911810076) (lf 125355869642884) (lf 125355869642884)) (node (lf 972891882211819716) (lf 136347495776314) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941713) (lf 747678904554258440) (lf 1941713) (lf 1941713)) (node (lf 3539327) (lf 101165404782618) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597579) (lf 85765799510027) (lf 101166210138144) (lf 1597579)) (node (lf 1333088032240467976) (lf 1116978477548781596) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040730831) (lf 954868681233039424) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 936831191234035720) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 94567328989228) (lf 7674728331454972461094) (lf 1302667)) (node (lf 35737416572945) (lf 1008922871206674472) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287348821) (lf 15301689444) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203706269886) (lf 999906875724562440) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100066162565254) (lf 1035937874518523976) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 134703730999304) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 6124994653782087483412) (lf 3326257) (lf 3326257))) (node (node (lf 6509830175) (lf 1026906483658653724) (lf 6509830175) (lf 6509830175)) (node (lf 1026937276696404162) (lf 1026920777712959542) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 1103492971191943216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 882787994900365334) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 1026906486007955484) (lf 972885277557686304) (lf 11074117765)) (node (lf 24741897609229) (lf 864791188308672552) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 13422477384) (lf 14027399313) (lf 14027399313)) (node (lf 8523800663) (lf 114354578259976) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 7674737344151785357360) (lf 3288473609)) (node (lf 417811) (lf 1035953265466703912) (lf 417811) (lf 417811)) (node (lf 66526963769417) (lf 8486529211176512684116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 1138794) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117047) (lf 9150611975841031946284) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 1103473178103300116) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211583) (lf 7305604288900155785236) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 10469457948) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1026930672914726970) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288167125515646877738) (lf 1103500669249847366) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342703) (lf 6494019608349008805910) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4899086345) (lf 109960223064104) (lf 7674638258362913259556) (lf 4899086345)) (node (lf 103915460010125) (lf 125351036928040) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 1035937872303800392) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924184) (lf 101166210138120) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403094675) (lf 116557561364538) (lf 1071965575314260038) (lf 10403094675)) (node (lf 105015777091763) (lf 9150404810258172526636) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005387) (lf 136347495776342) (lf 14967005387) (lf 14967005387)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875768844) (lf 125353386082390) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926222913568) (lf 8486367065097252634678) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162274341) (lf 1071939182941552662) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 7231862348601457147924) (lf 3260743) (lf 3260743))) (node (node (lf 6778331173) (lf 900805693153017884) (lf 6778331173) (lf 6778331173)) (node (lf 48933703852041) (lf 1117009263874179130) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 765688905285599240) (lf 16040911055) (lf 16040911055)) (node (lf 3391869) (lf 7969876227838769135638) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293082253) (lf 94561892663307) (lf 7969930278730879074340) (lf 95118293082253)) (node (lf 7449468967) (lf 954873077803057192) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 126458065109076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 972874282441244680) (lf 1941725) (lf 1941725))) (node (node (lf 954848892909928580) (lf 954868683179196480) (lf 8191327260602071187536) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 134699569741832) (lf 15101304989) (lf 15101304989)) (node (lf 3424553) (lf 855760899175350284) (lf 3424553) (lf 3424553))) (node (node (lf 4228128799) (lf 1117018059967332363) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 954863182332723254) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1103475378334548006) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 972878684514615316) (lf 3473749) (lf 3473749))) (node (node (lf 56628540153895) (lf 8486457122796149047324) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 7822320312737077985344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130857723101360) (lf 882786895388639240) (lf 130857723101360) (lf 130857723101360)) (node (lf 9060171787) (lf 972862187813208090) (lf 9060171787) (lf 9060171787)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456395) (lf 7305676349792728727578) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 85769021210652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 9371846814931498893376) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 999880487445102600) (lf 1007715) (lf 1007715))) (node (node (lf 774704907479523466) (lf 11543863340) (lf 7305703377987562766374) (lf 774704907479523466)) (node (lf 16040468655) (lf 109958276907048) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 15301640278) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 114361557975048) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 105562176831552) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 8412616112101741101100) (lf 12886417590) (lf 12886417590)) (node (lf 53332690001951) (lf 134700509380616) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326251) (lf 7969732107153134878732) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 136347495776267) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1008906378532274230) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 1103490771497566246) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3277151) (lf 7969885233938512265236) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 10470088732) (lf 891809487940616224) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 900814488306286632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 8412724209487914467392) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 765696601867108360) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 100059450884107) (lf 7969930279830390702118) (lf 1695879)) (node (lf 106114751783085) (lf 123151745466408) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 16643981418) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 999907975236206600) (lf 3293443) (lf 3293443))) (node (node (lf 2214780937) (lf 1106006) (lf 2214780937) (lf 2214780937)) (node (lf 35738356244535) (lf 1008900880974135340) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 134706147213320) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506485) (lf 7231799298206673846292) (lf 3506485) (lf 3506485))) (node (node (lf 6509830161) (lf 7379472334386467536924) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276696404100) (lf 900825483422728250) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892553) (lf 134703463465030) (lf 1892553) (lf 1892553)) (node (lf 3408231) (lf 6125057705276382412822) (lf 3408231) (lf 3408231)))) (node (node (node (lf 882795696851353733) (lf 1144000075715018763) (lf 972891874627551264) (lf 882795696851353733)) (node (lf 11068262641749675245580) (lf 1008906378532012072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151171) (lf 136352864600136) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 765702099425329160) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 936853188446388286) (lf 11879456909)) (node (lf 20669939748) (lf 1144040757645852712) (lf 20669939748) (lf 20669939748)) (node (lf 136904298930389) (lf 1117009263874359380) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 7010429357724455305228) (lf 3326221) (lf 3326221))) (node (node (lf 10671595675) (lf 17046790270) (lf 10671595675) (lf 10671595675)) (node (lf 864796144030826654) (lf 9372062976718496792620) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1103500665894404116) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 792714901499150356) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 1116978477548388380) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 704570) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 972891876976427088) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 8191147084731138834454) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 5771689995) (lf 909828290805055524) (lf 352267)) (node (lf 8707709976289488486540) (lf 900825483422728232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544182333624451366932) (lf 8486511190180933402696) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 972868784883023880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 125351036928011) (lf 7969885257028256448574) (lf 14161207443)) (node (lf 135802505339063) (lf 1026915279751823404) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060556288154) (lf 1035951066711900256) (lf 122060556288154) (lf 122060556288154)) (node (lf 3440925) (lf 6125012663782550487052) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 139647037456470) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 8265042165009354391606) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603340847750348836) (lf 1103473179177041956) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3162443) (lf 828753600833699860) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 9371846795140289593372) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013063) (lf 136347495612474) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773452463) (lf 936825693675814920) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539325) (lf 8191246163922941165590) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 774704906874748956) (lf 7969885237237047148570) (lf 1335429)) (node (lf 1035927981531652230) (lf 8486511165991677591580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 125357211287616) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 738672804676943880) (lf 811059) (lf 811059))) (node (node (lf 647179) (lf 94567060389932) (lf 891813892429758502) (lf 647179)) (node (lf 12819226791) (lf 15033172008) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 17046683734) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388959) (lf 891817184522125320) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5838725143) (lf 13422878792) (lf 5838725143) (lf 5838725143)) (node (lf 136352328261814) (lf 9371846803936382615596) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114603743) (lf 134701583253512) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 7969759128750899150860) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 85765799608348) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1116992771199778870) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1103503965637296166) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 693636808134836246) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 108863999754272) (lf 1409392645)) (node (lf 783720904639398026) (lf 1008900880973791272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 1026926275271098432) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007253) (lf 972862187813158920) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 12214919222) (lf 855785095679164458) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 136347495612456) (lf 12953460909) (lf 12953460909)) (node (lf 8120901719) (lf 116555346788436) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 999913472794427400) (lf 3449251) (lf 3449251))) (node (node (lf 5972959253) (lf 15033171979) (lf 5972959253) (lf 5972959253)) (node (lf 69823216705583) (lf 1144008871808516140) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517664) (lf 1103478675124649996) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 8191029990041315360788) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1035933474257109050) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711983305) (lf 1103500668712976446) (lf 16711983305) (lf 16711983305)) (node (lf 3359083) (lf 7969732112650693017622) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 100064618266664) (lf 7305658340891777351716) (lf 319495)) (node (lf 130304007577771) (lf 1116992771199516712) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 8412670170690432434248) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 882795691481792520) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 109960223064122) (lf 936856486981271620) (lf 1204243)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 1117015860944044118) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260687) (lf 7674512144379207122956) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1008922874092453972) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588483047582) (lf 100061329965110) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504023779) (lf 1103473178237517846) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 891794094777696276) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 868410) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1103512765085892696) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1400971) (lf 125351036780555) (lf 1071957877390688292) (lf 1400971)) (node (lf 3288719403) (lf 1008911876090232872) (lf 3288719403) (lf 3288719403)) (node (lf 121510330785989) (lf 9150611991234194735176) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007725) (lf 882798990016725000) (lf 1007725) (lf 1007725))) (node (node (lf 237589) (lf 136348502523962) (lf 8191246189211708604484) (lf 237589)) (node (lf 105015642841239) (lf 7379562415175108132908) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 9372063005305799114848) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 7231817308207136849932) (lf 3195173) (lf 3195173))) (node (node (lf 990895282651873428) (lf 1035951068658057312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115490054320) (lf 9371846809433940754486) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676901) (lf 101166076616740) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 7969759133148945661972) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 125351439925306) (lf 14027399365) (lf 14027399365)) (node (lf 1958097) (lf 693635708220506120) (lf 1958097) (lf 1958097)) (node (lf 3441023) (lf 738675003700281370) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 819740897712504843) (lf 891802890870751264) (lf 1597575)) (node (lf 26940786663433) (lf 1026906484061798428) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 954868679890862144) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 855766396733407240) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 1026915282100977708) (lf 999900283486847014) (lf 1302673)) (node (lf 1450033) (lf 16643981352) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 136354475212896) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243271902) (lf 909834881834975240) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 819742003734659206) (lf 109960491614280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 125355869110316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587343) (lf 134703328296968) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 5682272796012252938260) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 954848888546983964) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1008906379203444790) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 1103486374122078256) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539297) (lf 747680004065984534) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 130854232637472) (lf 4630683653)) (node (lf 1417261) (lf 1116987273641295912) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1116998268758081600) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 12348293128) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 954863185889493046) (lf 972878686393663536) (lf 3288473613)) (node (lf 1466419) (lf 123152416636968) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 8486511196778003169364) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323024904) (lf 15435874315) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 96114251522628260181950494) (lf 9371954890327439704108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212113) (lf 1103464382010146836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440955) (lf 828747003763834900) (lf 3440955) (lf 3440955))) (node (node (lf 3422871587) (lf 8412535038512355262492) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 954873077803057210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 1103500669115629636) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 7305658333195195957270) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 105557411561479) (lf 7969759141945038684196) (lf 1630343)) (node (lf 97318390243469) (lf 475176) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 999889283538255880) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3422740499) (lf 1138746) (lf 936857586492899398) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 819749695953223724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554312) (lf 1117018059967332438) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3408153) (lf 5682272791614206427148) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875818004) (lf 1144030862645379156) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441187619047604256) (lf 1144014369366425654) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 855766400827375638) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 6125057704176870785044) (lf 3342661) (lf 3342661))) (node (node (lf 3020234789) (lf 864776897476165660) (lf 3020234789) (lf 3020234789)) (node (lf 48933703852101) (lf 1026937269984591930) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 76967961526280) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3187075) (lf 7969849206241004863510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887580933094851559428) (lf 139647037456424) (lf 7969885242734605287460) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 14227783764) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 882802288551657480) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670547) (lf 900825487650652224) (lf 7969930297422576746566) (lf 117108525670547)) (node (lf 135801968320663) (lf 8412580083304722071596) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 1117019159479009382) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 747674506507845644) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1144037459110920203) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 125356540198966) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 1103496268921569316) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 882806691967041556) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 139646433312826) (lf 1663051) (lf 1663051)) (node (lf 1941681) (lf 792714901499052040) (lf 1941681) (lf 1941681)) (node (lf 85770966892555) (lf 855768595756744730) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 1335443) (lf 85771235573788) (lf 891803990382395424) (lf 1335443)) (node (lf 1333091880732508168) (lf 9372062967922403770396) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 972859988789870600) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 1144008872412823596) (lf 7969876236634862157862) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 1026937269984591912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 136354743648356) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 1071964470836232200) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 139649520484396) (lf 12953559197) (lf 12953559197)) (node (lf 53332690051161) (lf 134704133701640) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375413) (lf 6272568606372032331796) (lf 3375413) (lf 3375413))) (node (node (lf 4362346525) (lf 1035913683047612444) (lf 4362346525) (lf 4362346525)) (node (lf 954873085387358340) (lf 9371972910223507357750) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892581) (lf 1103496269726875696) (lf 1892581) (lf 1892581)) (node (lf 3457381) (lf 891795194289324054) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 1035913685262712860) (lf 999906875724562464) (lf 13221601413)) (node (lf 26941055082509) (lf 900819985864507432) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 123158724870216) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 118753161641992) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957257) (lf 1008906381418037302) (lf 7969885249331675054128) (lf 5435957257)) (node (lf 3959873587) (lf 125351439925288) (lf 3959873587) (lf 3959873587)) (node (lf 6510288969) (lf 1026937270387376212) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 10404098780955983101962) (lf 16644104312) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 9371972904725949218860) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709958095064) (lf 1103475377126588436) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244351) (lf 7969687075554907602964) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 85767678803996) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 1035937872303685690) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176132714901618730) (lf 972886379418288198) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3482023) (lf 828755799991205910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282953) (lf 1105960) (lf 7969786163542802956324) (lf 4899282953)) (node (lf 130303739076749) (lf 126450682773544) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 109958277021768) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 855775192826560520) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 9060401210) (lf 972891881070067792) (lf 12013707411)) (node (lf 101717107957927) (lf 864785690750566444) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005339) (lf 1144050653250650198) (lf 14967005339) (lf 14967005339)) (node (lf 3277083) (lf 6493929530858903093260) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 125351037157387) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 9150449851752004452406) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603340847750594628) (lf 134701180551200) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3293511) (lf 7305649324896429572116) (lf 3293511) (lf 3293511))) (node (node (lf 3020201989) (lf 8265042150715703230492) (lf 3020201989) (lf 3020201989)) (node (lf 12101460469257547055112) (lf 1144030862041055290) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911023) (lf 792710503452475400) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 8191237156723686408214) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95118293049477) (lf 864785690750451723) (lf 8781623046772594769956) (lf 95118293049477)) (node (lf 7449600047) (lf 109956934729768) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 14227947604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941693) (lf 1071953475719790600) (lf 1941693) (lf 1941693))) (node (node (lf 116558702747794) (lf 105562176667712) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 134700106678280) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 882782497342226444) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 1144039658738401380) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 1103478676869480486) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 7305793440084505690132) (lf 3490133) (lf 3490133))) (node (node (lf 56628540203047) (lf 954848890023739420) (lf 56628540203047) (lf 56628540203047)) (node (lf 113263322349706) (lf 900825484362317888) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007735) (lf 891794094777597960) (lf 1007735) (lf 1007735)) (node (lf 109960223064075) (lf 6272640667264605274138) (lf 109960223064075) (lf 109960223064075)))))))
set_option maxRecDepth 524288 in
private def p30059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82602a820887ff01c41ff421180aa0842106c0550419082e02a820a841f0154107423580de08d2117c06f045d08c60378230846701bc119447d8c5e11f21e0c0570781047e029811e810301ac040408780d6021a08cc053023115ce3168572890718bc241447f8c5e11fa23dc62f08f5120631784808ccf18ac333414b80da052a1e1c05707850f1602b83c4a2470e1489150ff80aa43fa8d4c2932389045e0298116a32b1c94387c7bf0e1d1f1e10b91a882db0c74131416b82da1a040b54701a3561c021e3c057078d1bde33284d48deb1bd43e3873e8d8b09c405b919504761b12353c0070d4e1bda917c021074948b60dd922b8522483602a920ca453008c1d2511580de4452913c28d0bd11b3e20d85fc81231b3c04852258196106c0575223815e006408c5221944a288c1948a38a41b163c1055129809644a23b4c05507d24832365c09106ee1b2c3ec876907f10ff61bb83fc840b0814048521f84ee4652364c7d90ed1000602580910d921f5c35a80610002465a90ec2b1015d486e02283a0a4330bcc1a85217979e2f4c90ac5d11799484e1ec8430a423060c03280d505a6044a368c02700f1176604886d10f121eec2ec5129842e44a2907c04b07a60ee2894d12923291a8604886a10d911b363668090a337466c04846cd8d9a1ae4030520d8b2a0f12369c6d30121482e23b84d687fb16dc1fe4083812e027404144358a5210d2904c6c90121465e8cb8202a25344a415247c38fbe1f0c30946c580ea1b1437b5207865228ea5f4c11117d1481602080faa4070abc1b547178d721c5a8d4c355054908168d482048e831ee43a0519f800e02448cf86a2a34301bc8d0520181b61d8208dc05302351d860298195023104f60c1806502791d563e387548e8706f413346e18e8a1d82198c3f109a504f6198813d0e861e2437051ffa3aa47f68bb91c8a36746cc0484251807a09440de81eaa23b1b2c0484435812210d488e86c8a3f747941ae51f9818e0ad28fbc363060547d6171836aa34f06ec8d351f38caa0c328f8c6550621089e1898226a3df019c113516385320d7237ed1630df947b619483588e6b1f7c39a51eb857645e28f4c2bb05921ca43a887d523a9479e33283108e0b1c14362c7890d8947963e6874aa3c71f2c8ea51e181de03cc4ff46a78f121a9a8efc2830411477632c91db8cea1f2c3ef87dca3b31c9437fc7bf0dfd475e02980db023544de89b852ea3ab18cc32c51d38c7219623e6c7cf0f9947463688090a39f10ec2a247858f0a1e543f947798fbe1de28e6c1210591472e15d82c88d1b18f4282868ca3930aec16351c7831e0d423f4c7eb0fd245ea8e2c41d015d46fe15d91bea38708a4048919f0e0147063e386f48dab064c172811c8d731f1c35c411d80a60472089c04d01221b5408951bf858e457c18b47338fd61cca8dec2c7237345dc32c408580d60212360d1b90d8146ee38091b9a3560a828dbc7d90d81464e8c982a0a36b1f6438051a9a3521bd28d9c6c90fae1afa356c76101221ab436951b18d9a02423adc7c70eb546be37b87890ebd46b603a829f0d8246ae3ec87148dab1b548d4c7c70d991c6e04886d105461aa6354871aa34f0a3c02a82e304111b7e3dc86dea34b01ac04146f18fae1bc236ec7d90db9468e133826b00de0a2c8d0c1bd0469467e3ec86caa337466c368519d812e0ad208bc0db022d07d603781f4a33708048ccc6a90ded1ec63ef87b0a32f1bdc04886a90da107d6145823083db07b400781f4a32b06d4100519381221c4c3eb86c8a323025c04c8350a31f11dc080518d8a0215028c5c6330d1644368868656a313015c1be83c2a30f004401181ea8fb71f6c33a510f8c66443a1a5c4250a790d261a580a906914616055834c8e63176c34c46b38d661cc28afd15f0e65460e0e281c70c5146060fe8fb88d6311943bf865b0d621f4a8bfc4f1034214ba8bec6350cad45ee3199164a29f453c3995179859245de3e587218fbe1c82357c6af0f9a195a3b6c7cd0d5e1d2c1ac46a18d421db42195175832e0d348b9c0ad0a3545c6325862b060a199a8b7c1bf004945b631f868ca2d706a41ad51698e8e1cae3f5872aa2cf06941ad51658cd21a32391c72306b6458e357874aa2c31fa48afc7eb0e3d0706164867503821c8a8aec11105b1456e15c915983fa0b5a8abc6e70ef71f3c3bd51558c8e1a628a9c72702721b6e35886daa2a30d8c2fe867d0cca15128a7c7eb0f911cbe357872f05b14536249914b8eee1e0e3f58782a293156431451478dce45163e78722a2870acc15580aea28317ac3414559803e00842ac513f8c8a12a40888494a27b0c7c341513b851208ba89cc52d226f1f343e78790a26b127c899c44508c544c60068021073d44be02183a6a25b0c74571512b81f6007c0f851298de21f5c3894591863a1a0a1dfc057077d16262c485910c51449e05080a70049449633a879d03831f3c3f041bf837e0704314512380ae107c1df5121885202ba7c4cf8d1e5e12247c4511f8c56191c333511d8fae1db288dc67506b21f743ef8748a23318e4260865aa22f0c843415115851a08c2889c6590ac244463e5879b8fbe1e6a887c6590d1644363e4910b8fd61fa2884c637095e196a883c6390cb5441622784510049440e30282c6a20319b415f8327062943fe0e182890421) (ReplayFast.packedGroup 6 0x48d6005801b03d53b5e91a82d31e2e3e3c0aa8ed6a643027400c811ea46b01ac0368ff11e660554773431b8cda48d418d531f8b96099a98ec5c5044a0c6c2dd87b50e713cd6035806f00da3ba47f981551e694c6e005801b03e11ace35986589dfb19b43ca4eed80d601b477e8eeca62b18e498d4efda62a3d2c0a98efc9fef1cd4396472f8e5e1fba776ceed1fed4c6e16c865b0d671acc3ea48c58b8a231298cc2bb03814c5e89582d8a54f4a9c3ba4f39a57e118a776cf3902aa3bb298ac14f02a23b1a989c1531e050a2614481c304154c46141930aa61f18043068492a61b1c843ca82450599072e0e481cb0c514c2e0dd820aa613465c19091a48d3f013c0d8869ea60f15f41dd476780d210343b35305816e03046eb53038a4e14ac757505d817a02fc82e53018c761a2a97fd0d107b2437a97ecf7b07b23dda97dc42707894be606a8181009a44748d881130d4647041d982068fd31fa43e452f7a222196297ac54b0ac94bce8ed9106a5e33b440958eb6a5df0c1c33352ed87ba0f647ee52eb8082040203cc03100f14ba61428346a5cf1e4c3ee52e580de0a2c05752e3851e0822380c5cb01091ade35186b68d8315543288628853f09bc14f870123dd01e611f86c100f14b860c680e3023d4b2620f92c8a5bf063c1458346a5bb45143a5524986de49242a252db83fa422a96cc5490ac14b5e222849d08c94b563d28798a5a71e4c3f952d189f61a0a967c4fb08f5041606e814a81ff041400680fea59b113423d52cb898e4af2964c38507814b1e2e48682a58b18ac1d3c3210b961a0a1cec39d00220e9a961c045074d4b0615c8729058d4afe3bf87dca57b13dc226847ca577170c94452b9889a120218cc32906314ade0e782c6a56b0e6424145bd8f821ed42de47098f5e1c22959d2ab25631cdc8a291caa55f184416452ad89421ac2955c06500ce4a2a954c38f08f54a9e3bd8464a54b18cc32d52a38ea61dba950c7cd08ca180c32d529f8aa61544012415989e2056294ec44d09c54a6e30f84e2a43b0aa490e52998bc617840579297887e150294ac5e3015d47968f2835aa52703d40ad46e38e661b8a948c6750bfe196a947c66d00ca019c3ed82bb0e660c6a946c2af0bf94a2e15d831aa51301a40339282a50f476c32d415980ca018c0d28158a50b106c21f80aea507152c2de52818516471a93fc00d03d50f8e1be83e3077d49f601f91a4866f0c4c19b527b808207c293cc62d03e149ce05b9272a4ef13f40ba50bb879e0f5485d5275831a038c0a55273806601e2075c14b01d6138a938c6b500c149be01f80848bdb17b4341526d832604622ccc41b0a35165e2cb85990c51096612c8682a4d713fc34152698c9e1a5a1c4c389070e18a2933c4190781499608084ff02e1498e2f08696a4c34654124525f803e03ea92ec3650d05496e167811ca4b317dc34152578076021292ac193050a0d8c1728346a4a717e43415251815a1102927c197068d493601d91a4a4970c842e58268a4930a140cb9224a243065c890524786e20eda8d4c19300a646a2922c425078d44861499120a48710941e2524186fa48fe21283bea47b0aec18a523ba392457c18a523988320efa91bc58d078d097e2fa868284bb097c12e8682a46b1ccc3ed523380460e82918c62b0d0509961328346a43f0df41e35213802a07aa908c03d234907ce0df81f2a41f1ae403052098d561c7a132c2930d2d0986132867f04c1477e34a8293069d46fe1e48440a377064c08e51af807a46b606491a4a32f0324042518b86fa0e8a894c26f22510e0e33a874f06b50e061c183810c5145b616b912b8e561c7a894c1b3237608a23f2c0b7006208fc3f2510f81b604623f5c775228a472237bc3eb07890c061e486f685f30be431083008fcf46bc1dc47e580c646b2362c0630d891f8e0279196840b013c10247e184e244a2113c067044d1f7e05f921287fb01a41fe47d984f648423ebc669221d1f3e020912a8f8b101490746d180c61b423dfc66d237d1ef602081ea8f7719a48c547b98cd245b2030c04b00c116fe33585be8b7b19ac2de45bb8cd616ea2dcc66b0b710806027820080f3018c03c422980ce08a209fc065027d050e0328142877301441dc407580c601d21fdc06907f50ede02883b6877b01441de43bb80a20eea0a0c0650281081e02782068407013c10143f980d20fe203bc06300ed08ae033822a8d1319a434443158cda0c5218dc66d06350c663368318862f19b418b468b8cd21a2a3d4c7cf0f511b663e786d88f3b1f3c3ce47958fbe1f12385c7df0e151b963ef86e48ecf1f5c904469f8fae1a7a3a8c7d70ecd1d3e3a8874e8e771d4439d47298ea21ca2388c7510e211bae3a886ea8f271e543c9477f8f2a1dfa3b2c7950ec91ba63ca86e88f6b1efc3da47ab8f7e1eaa3b1c7bf0ec51e7e3df879e8d571fac35547af8fd61eba3d2c7eb0f491d163a287bc8f171d143c547738e8a1dca3abc7450ead1e263c487ba88971ee422547878f721e1a351c7d90d451d4e3ec87528ddf1f6437746758fce19d23eec7e50ce91f163ee86748f831f8c33a47758fc219d2309c7c50c251aae3e0861288971dd422540078d56001a352c6a5000d1a8e35180068d3f1a7c00351c5809e487a3b4c4190ed146ae02a91de8d1b19a4346513b80de44ea044c06b0111)) (q (ReplayFast.packedGroup 6 0x42a4734812b1f754e0e9a2937d1d164d149be805300ae438486d8fd307aa12249c0c5b112294dfe4b088b903fa21929bec0a70146199c9bdc6470a354de674481291c294dd69b993751bf2014c9bbc1211c294dd60298e3726e74dcc093812d1e454dce7a481231f354dc670e81211c054dbe009800902014db60939034a6d7048c0938f54a6d3014c7108e410242381a9b3c869035221628a5c4ef22954d9602b90daa6c71d3c3fa53618e420b229afc919035223da9aec127025a3caa9adc959035223fa9a2c6652689225e0eb81dd112d4d6607988d8a6af13e43415355a64a472a9a2c5b1014e02542209344a6a7217448e934d0afa4d2c746535180ae014c7e68e85024e40ba9a7c8650222213a9a6c0551cba421410c904ca697085c10a9058a69321749a3c8ad03fa24729a2c0531f9e3a1c0939030a687085c85a5341801200540f8532b8b5607c2994c05500a60cf417c5321814e0254220514b888a4b9c8a5913ea5cf03cc96b52578956129c42e843b10d148be13887e2839b188c31381cca447063408c43b786e20f341db52198362446613e8202a197040407d90af89fe11ea7dfd20f0ee13cd60088017003a008c882847e9e2f109c1e04789851e48623a2c64f0d311c1e1c686288baf039c08f429b82be0412114c0510afa01a42db81b50452080c2eb86f884530a6c11487070baf1d142eb429b85361e242eb4ef9a3ca197276bc1610209258e314895b88460e341ff49538f5e1c7a4a7c0ef01e627ea4a5c0170012473c1d0482d81de03cc416486d83c2075c436493180a6488a458c0550416006c05748a98f961e6c2af48a38bd6455244ec5db0c9a1a5a44dc3911123152c2af488d8c061814994484189fa150241ac64f067a1a6a418c67f06d51176306845d0ac9204e92b816e901b003491747dd807e022218dce5d211a0f3c84740f1a63e028646b880d264222c43ee88dd063620c444880f10cce028444e40f1902601ac00c800b00da131c07e888d01e222a2050c0a1013e02743248647113617a41a888a30ba20cb48654831901a23749908831106a2104112806f02223efa418c80d11ba4c844188931044a01c40368963117613d427384e912a61404221932a92630064005894b09f603f477c4831864a20c446e89309297027c04e806f215e3cd41a8494389e603c4997431b8636250a49ec3250e631934398492b847e3c2a3eec7dd1255238e038806d09f2139a3eec8e30fb924c600c800b01f63b5a41dc1111fa520c604f801b04111f76458807100da22ec3ee84e709d214042218887124a25a4336883b09de20c241dc95b10751f7649887dd110d20c695f88308fbb25a427688bb0cda24943ee877f25ae03d4415483190624b5a43dd2e70a5d207e2d884ce863722c445d831a903303bc8e5431b903e2064406887b105624f449282250b8a0afc0358019001601bc279831b1e16054c07e8f6c917f19d439488b682e701ac00c800b00da04040b9487b91ba24c240cc81f10f622ec40c48b783c2472240cc81900e201b445b84ed09de446427384e90f92252c28084430f0644fa45bc51d0cda22fc25988b6917f253c2e28952916f19b488387cb12d21e5240cc51d10320c7c45f487b90f622dc40f84f10cda25a478b487b903e203427884b310f61dfc22b814d0cda01ac00c800b01ea040c23286030cb63b1498687ca918b173c192869890f719b43e987dd220e231240fd32110f622ec40f4f379e923cdc0a88ec4a67f13d479a533d8e42472a40fc2bf0032002c037806d111a040407982c90e3e1cac40f8890a67703d499cc2c9266f1ca43ea865aa66b173c34c4eed80d6002c037801b03e209a276bcef91dda0c4c76b5333898a11ea998c561265b1e7c392531f863a01ac03782af263d3d2e15c80ef05913c7e15c82c891bb0c7c035806d1e9522fe33688c5117e237478f88b7917622da3c4c78923a13af67a081511d793b5e035806d1dae3bb2991c72123914a862a58560901b20341864f3580e201b428784e69df301bc79a8ef902a2054c7a24ef99e6a01ac0378ec1029e3be27a5c4fd02e13c7e27784b30fba1dd43bf92a0929f22dc4a78f17a3b644624b4c5c51279203640688e3863e499246ec06b00da03b4079817309fe22da406c8bb1019207e15f881e917701c403684f7264522a60888f16901b20c440688a9103222dc15d82c90e4e1dfc279932f117520c607780f31061203646e880d09e620aa46ec019001603ec990806f00da237415f82c90e3e1cac4a5881f8c8a044478f82d8901b006400580fb013e006c104932100de01b4471881f101a0afc164871f0e4e1cac3bf89691e9637b408888349e970afc09381331e3e0b64301846492d33d0c6f88f1905a6085c7a583631e8d238e00c800b01f64c844b4806b00da3c5c08888e29e2f3c5c75b81511e313c7e78f83131e2d4576322915c92d3006400580fb013e4c8404e807100da4cb427384e90a02110c998850f06a20afc995896905920cb43938f251bf61dfc0958464a6630afc4ad82c90e4e1dfc25a846492b74cac4ad532d857e006400580fb09ea4cb416487270efe256c997c44509461192996c4b5034219947a9532b89e6191408884a301e212548a58464a6531194993c2c9264b1ca43c0526580d60064005806d24ca05aa991c44d09d1) (ReplayFast.packedGroup 6 0xf24053809500ae3cac2208f849e5710b41e483cf07aa4c847c0934f1e564d047b04f2b80aa3da40298f2b021a085443a93b38cba1f4c3c981270a614ec69ae8f50a69f01547b48571269e3d829d4c17b1fe1433e7e5812720593fee86b8167879e433a040c16701013bc62b89340909f213c7fd81531e01213e0aa814f1de110b642783d907ba10b41e4810d00ae1354876805700aa428c00b8009074215c483b934f842a217a249c6110c0a124a81cc12720714b1e31692c6a337015c0298f9f02463d3a8bdc6330d11213e086884f12bb12f42528964909f015c2168e451d49200e194917a8fb3015c02a80530c3e188c313859d0606230a216c3cb07a60f441e4842d109e3a6a217c0a7002e0ffa216c3c9021a1f64266801700120f243ec83a30ae2167c1e983d1085a10bc08693a91caa257402a8e6700a6387c342869323361a547348951100626049a7865d02f61f4c3c993a2a337015473381b100a6387c0248e930d32061c169827b0be239f410987f923351f661e4930707a60f44216842f014a028c02a8053002a18bc72293a91c3e399c4ae8685257a13dc3418ed71c5e01940c0934f0bb61a5411a8e931ce61f6418983b111d14d3e02a8e6700923acc734827d0bb11a4e02a8e6700a6387c327868f0c9a1a4c734934f1d254ebe18f830aa75b1f2c9d5c721058d24d649383b112694e4e0ee91c8a3d747ac32e4dd79bae37c46e881511bdd375e9c98dd702a638929c9c155029e37529c3c1e10b8e159a983c0170012477e2b683a09c8b0f24427c10d09a91ffe13e82711d1a17c473a410d909e3914332810d0ffe477c1e983cb1d0611dc48c51df8cca4d423ffc3c900ae005c00487ff27263a123ffc3c9002e00241e983cb270d1fce9ad8e84821b391433287f300aa014c0098009123203b408682f902020c9426488cf11ee4d7c356c723239504362d880a30fe63914332884f00ae015402980490ffe4d7c456902f203a38dc7cd9035080a0b4c05f810d022240ac8ef903704fa1ab498353a78ef21e3c9d1c4ef0a5d4e7e18e82af06dd4e4e1e983d90b560e8c8665387a73e3a0a9b2c05726ca4dd61e983d91efd4d9602b93539bfe0f2c6fe491980a64dd23f9d39300a63914332865f00aa4d4c17f82b70c4e0be419293290936213c05380a30992146c9b28919122a233c491868d0fda1fcc39a8793062e45fc09d882509fe13929b2d36507a63a2a9a9ce450cca213c9c9938726a60f4c1ec805700a63f34866812308ee3de29a9ce4527261324332862b00ae014c0048015115a245408885ab1f9a13dc9d1831f0d0616942f585f703e24d4a9d1c91900a620940d08f9aa70f391433280551cba39149c984c9270e22b49d18914a70f39143328057270e4e8c2d288c307623a129d1c1111c8a19940298e14a727207c722537da7262182084c10d0212467a9adc3d307b243329a7c2d31185016602c919ea68f07c4995c5cd0d054086079846a9c8b4d1c9ad8e452746002400a88bd042a4cac8105347a6b63914758937d268e38fc2d8935ea68f014c70f9171269e45c402a8e6700a6387c0048015268e07c472a82131cfa0d8c74982d303ba23029adce45109e01540298009002a4ea49be895d26b645c49d38e1f1cce4d3c2d581f11caa084c73e83630be245529add3a71c7e015c752935b07624eac2d2896ea75706a42d28904a753015c75883d321f54e9e02b805307a64e967f2812720854e8e2d8885ca7430154029812b02663e5a9cfc5ab07453e9e2448fa6a73b0774481539b80ae01547319087a09e0864843539980ae01541e883dd1cc54e5e9cb8919093e25629cbc49d096224529c5d209058d4d1e2d085af268d4e0e10982151cf94d9e99682c6a68b20240d290429cd3015c759857d1d491c5e38b82a092bb029c051851a909f16ac4279383060e39a49bd9345001200540f8895d1c8a40849c58ead1c7e4d9c10985fb1cf94e2e02a8053042a21a442c93670a623e8c3c7879702461c843a782c906b60adc1928302a043014c7d78e55024e4062722c5b127292576004801503e222f4722895d095221a40ee896a917b01540299020909f4e0c9a2805500a60c1442788bd2043399c7dc812720413c7602a8053271638440988f1ca717015409581251be9391602a80531c8922f69ca85af12ba002400a81f100aa014c25488bd10d225ac08881dd1f4d2576004801503e20154029886512ba0774722ce4502563e9a427d383060a213c9ca85a927164dfa9cad39512b212fc48a5395895212b448c539392a207f4459537b814e028c9bd4e2380ae014c70d8e0f1c46384c9c8c57d271f084c438484fa7060c149a28053001200544278e1f1d5a4d3c2fd8e7d04264cac72a484fa68a213c9c4c0531fd2049c823484fa7060c149a28053271217ec7e2821710ca21a4427914b10c2113427b847b07de4c829c4d321001200542d781f1060a4d3c2fd8217042a417a734d3452712014c7f58e69270a41260939048a71b0ec44385389a68a39a49c4938500a604cc7d2538b895222f44b781fd10d14e26734934502564e1602b80531d6238842448ea69cd34d147348eb100a638840948e409cd34d149c18e69270a0c149c3c865117207f42d28960a70b256447f938500a606a47d25385a68a23fc4ac81a902564122734c05300aa))) (q (q (ReplayFast.packedGroup 6 0x8fc13881e505421bbc38a43af8792002400b83a1002a4efc2fd85ef0b3e388c244896100c601241d7857d1c8639fc72c817b016a09c4109823f23253a5e0298e971c3204a471c4e9780ae014c1e68e1b025238ea734c0a70a6e015c02a80530092005c7528d211c3e399c71f817b05aa37a403180b51cd23a6c1b885fb0bde39f475982710826447436483ff07f23aaa734c3c900aa399c00b8009002a0e849df85fb0bde167c72a8e7d1cd24e3a16ac09500120b52040c0950012020273bd1c1040539be02b8d211a320f3468b4e2b842648ba703c0a5002a08dc1178e071bb208e46ee4e29a3723c7a703c23b047e391a68dc23d1cd525ae00b80090c5e18b41d147918792015c7588ea7079a3a7429ac53f0453005c0048479073d000e34980050f22000c29c853b1d1634948f381138bea379a001c791000a000c0898eaf079625bc74e4113800a1a4c3c88003079214d408983cb12d608a44b78e8292d701544b78e60845308a4376c1ad002600243418665276508a620280530dda386471c817b12d639bc13b85eb085e17dc74f8e97045239da4b5c0a5002a172c11746ed88ee25aa0d6c013001206b22bcc0a50026002400a936f01f611dc190822f1cdd124e0da827700ce014c0098009020203ec31784770d0638640b093af1c520b3c97c4207814a02540098009056a379c0d6c62f0201044e3c88e870cca126c49f892701b318dc32b87cb267a234a001c79100ae000c75140d7a61e1602047c6570f961c848e588de80071e4402b8e850cca1a4c7538e3b0186014c70d817b00aa398c68d80490a1e381c047896512ce18cc8ea87cb0f92442c8b2868904f60b4c20481132362000c06b80d923821f0c2bc8206811f1e4402b80531c36001474286931d4e38ec06186650a6a023c08584930622015c0298e1b02f601547318d19002600241a9887501f6053418f81ad0d061bb42fb86dd1cf220c409f8213064a1efc47744938f22015c24d8e3b0c6e195c3e587c90e421e0c249805700a6473470d4e0780ae01a40328ea109c238aa3c8c69300ae014c3c883d9079e381c722cfe3024e4102703c05700a614e47f3812720891e4600287910d25380699b91ca92df11dc9b7496b802e00241cf4791802600248c7805700a61e441e98801a0723f623c8c7911fb6049c81d47918a723f7c093903e8d273914700808f000a1a4c1e983d51e5e2002349ce01011e04344ba80a70146014c7038eb11c3e1e447b4896f12b2146c24886930cae015c02a87cb0f3625ac2ed859c9ed30ec44ac47918792029c04a8e9b07961e42400c3cf07a60154878909f0bf6200485d48938642224a700ce4500ae38047038ea49c0338041e480a7012a015c70390ed07b24ed2700c08f021a25d470080049e5f015400a93bf277221a2795c6050591381e047810d1c0e25d2754c7211e3d38067008e0789562562700c3c9014e0254220801700120e7c23b8d0100ae00547528379a77e0de44b84d0180ae01548519399214125c683b83dd20e90016002857f80ae37fc0298f29024e3d3a16ad30904bd0016002808f07920b54990857e9003085c434457f879e0f4c7c0857f1de23d822bfc0551ed20de610a886885ab00141ea83d300a60b549d880530a723cb40938f5285ab014c0dcd36b1e5d001670383c9000a04349ca84d51c09001602a8df500a637b46fc80491be205ec0948e050a72380c9b284050796030c33280050762123424881b906f20b5403480651c0213846f7437980aa37d413e82711c1217c46fb42d582f647448cc82d4837338146fc86651a0201546fa81b103720b446f987990f9215c42b1865712f50b56088820685a306e40db86aa800b340402a8df500a637b4024880112ca0b4416a827b05a646c4089875b000a035c06c83bd0afe15ec73d42d592e23822168c57d04fa46c43ad83bd000a0dec1bc811305aa0b4473dc6570d561f22716ce0507a2380a4b8cdfb0fae1a544b3496b871e151c2b4896b12e2170c2af408f8792029c04a851d085a3cac04784411c05023e28e8f2b085a0f2402b808f26423a8a6f3c01300121a0c18f80fa92bb07f443a408f821a257404747f78e4a1bfc10e408f885a3cac04783c90026002400a93211a3e394c75692eb08ea03ec0f887bd0ade445a3c8c4411d591b662a585c30ac1023e795842d021a023c4ae85310f221b6409c408f8792029c04a8f2b0882023a3b2c7650fa5023e216810d011e2574756408f885a3abc7438d1f079204349058e9909ae0dc401c84750fee023c73d80d58bee1a0c1b28310811f014c70e817b00aa39940d882130182023c06a47f780c601946f38e2d0342057c3fb40d584e201248e8919902120802047c0551cca09c40298e1d0092023c1d7840b04063aa437986a301aa138471653b381f643d618f83109e57391421683c927660f54795865d0fa61e4c29880a7012a110487a53b78a92157a87ac053024e3fa2795d3b307aa0f3c795842d021a015400a93bd13024edc87a93bb277f15c493d50f5a1e217bc87a53bd80aa00542cf927b277721d49dcd3b9042a086485385fb21114ee6828907d042e17ec82f53b787aa0f24053809500aa15f422090a6a76704344ae842d021a015c02a90f7214617ec85f821710ea015c02993b31fc94ed622090f6a69f1c841664f2b885a) (ReplayFast.packedGroup 6 0x123c20886e1077a15f42f78e8c840f15fc0898379000a000c052805700920054400888f09263a546ff866512e237940198d010cfe39fc23a8e09040e39440a693af1cf208bc16782130d8a39c2680c50104be15024b8c50105aa1502040ce7f0101124e00280030a020de4089888f0dda124a447c013001214ec27d84fd01fa223a4b0c0531c320f2c70e449386f2044c0028801000615fc2498682911f4d94701480180260024317810119fd1bb633e85f50a8115e60298d031c320f2c70e853b04bd124e02984931bda382433290f48927124c340867b0cfe002400a866503d616441884493891e140434085410822025400493090d02150433284930bf6029400a8df71c92377c73f888f045e346a249c6810cfe03041388e07021237f46f18e4f0af200c42494109814601240098371111e0c84704814b1be637446f781b10072018c08492f88aff044c1bc80050006015c02a80531a1a398c72e8e111bea398424783cb1cca14ec2bf867f1cfe11d40408207111e381c72d457f80aa343412f411380ae015402981130afe3edc093901e8aff15fc0168113000a20044b089710a7634043768d629c13004c00480fa9ac7014c02b81271f991bb629d805700a61bb40938f289a03029402b80490026002400a8f4f205e358c33284750d06405c73f821501f60204103814d275e3c04813822f059e1b148124971814e258404a91be92c315fc1ec811300a6015c72244758cca004c004801502020c443de84750b212006400857f07b20de402b85f51ff520060028003079219942fa867d0a02150426a457f86f2044c40045358fa21972089c3c9000600141bc83cf07a614d42bf866509a611d40d6841100aa014c02f805d12c23f6c7da85ef02260b547f08f9d1dc209f42be817f0616018c167820492c3017c4b080028aff0f3c1bc8053219d14d60298f27024e3d321bcc3c9002e00241d0857f06f2167c02f938d10c90de600283790cca0f2426a8009002e0e7c23b84730afe000c28080531bda123c29a854092df014c0bf81891c190966052809524ba096415a4693844a44022bfc00512de15fa1bcc3c9002e00241bc839e8a4b1ca41664379800a11dc7a480531e46049c6fc4255802e0024239839e845308a474283db219908a61ea83cd1d05001612a83c9002e004c004800509fa13ec1cf8379020608a21d7c6370cb50de600980090206015c1bc8dff07b63dfa1bcc3d5079a37f2002c94b000908a602b8e051f0e0f3c7c1400584aa000c02b8015075e149411480051a021a4c87b904307b214a41bc90ec8d270f2402b8053272e0f6c1ee90eb1fc611e42438948845314941e48229272e0f541e88485079a252423c8e9884530154029801504520f3c1e990f1214e3fa49df848f20fa085443245258026002427e84fb01f90956001850104aa1a4c4b885251c1214f41144e098a020f2429e93948a4b015c28080531d463a9470d8525090e14f44ac497180ae014c7048d011c5a0f747f190bd090e25c2716c05700a64e92704c3d507a64e226edd1790cb125c610b88648d271a4c4a5c3c926411a4e00185378a0214fa29ac0551bea015c6ff8017001217bc1d08e090b3e14da12ac2550bf60ebe02b83af0a6a3e1c1ee8f848a6b0f541e98f8a875f015c7168dfe84ab000c2808015075e1a4c29a853d04aa252c0028229090a0f444ac85271c79252e02a805312960f541e98fe927722586247886492970d94052809500ae34044b88215056a219442c8869064212949a246938a020f2405380950a7e110229bc57d12c114d602b8ddb0a6a0f541e990de8a6b43641ee90d6875f0f2402b925912d639bc2fd83af07a60f3c1ea90f0875f36ec1ec8db08453014c71f8ead1c3e14a42478958800b140402b80531c763a949818e1b090e2562001c3c9000a1a4c00183af0a6a0f4c1e783d50452252c2fd8544845308a4879853721e1252e34980030a8a000c1d7853507aa0f3c029894b207a049c7ee4deb836a1f8a4a5c00500060ebc29a83d51296015402980151bd63f147dc93bf042e3ebc73f80811dc608fc4244e7f8026002419080fa9bd7000c1d7853507aa37ac09390289bd7000c1d7853507aa22f400183af0a6a085c6f54e698b8e07841668e43a65a159a6f5c3d50792005c00483a10bde167c438857d024e412a4a5c3c9079e0f546f5825f129537ae4b58db692970f541e783d30792005c0048dc521e2477c3414535800a1a4c00183af00ae014c29a894b07ba04ac7f1494b80ae0f2487b83d91bd643b212ac2550f7914d61d7800300a6015c9d283af07b61a4c00280030a6a14dc00a8e6910024efc4a58e430b5621d492b88649003015c02988009cd317ec02b805302563f0a721c297042e4e6a29ac3c900ae43ec1ed853521dd0ebe0018693000a0f2402b83af1c863a9475183d71bd63a52721c3c91c863ab41e58deb1d35390e1e483d1079a37ac74c4e238fd247526f5c2290a89376e02b8e851d120f447434791825238da1d7c693000a000c3c88e69079214dc02b83af1bb639bc16a8de5079a378a6edc05700aa005c004801512d60e8416a8de51bb617ec2f793bf0b3e377c6f593911bb10ebe734805500a60ebc70881291c650ebe73483c900ae005c00480151d2e0e842ad83af1c7602d49df85fb1ca239e40d880310426)) (q (ReplayFast.packedGroup 6 0x3fee8af923c9fc719b498c4fe1865247548a7923c9c0f381c3f74fdf894212dc62f4fdb894233327ecd1610d153f0e25992869f6b196c3e5896f8e421de44b74f9d8c2211927c7d32508c93dfe9d6865c9bff19a46ff4f2b8f2a1dd43e591451e5619627b4c1a502b93cbe95f84689e53199471b4f27a5fa37e2791d14505993c0638f82c69de707f416d4ef1a69e1f2a771c64724c53b860ee8ac89db34b741ae4e45888a3912755d2ff1d113a8600881f09d3f18543414e9d884617f2716c4451c593a5e156826a9ce34a2c8af91c88fd31fa432d4e6f876216022dfc54d0ba216fa72dc59d0b520efa722c0f51c5938e61d88f869c5b18dc9564e2b8e520b2270cc7810e523c7a704d1e5220d381e3e691d49bff1e548f14dfd896212cc6394de58c66444a6f0c0f51bc1209600188249bc311ac6e9d3250599356600189129833191c34d4971896212cc24e8c608b7b19ac2e185bc92df4abc23245bd8a9616f24b5c6690c664a1a4b0d1db0cb9256631b9286929b129c943433784f20cda3f0c0bd0fc1252e27792e69137170c44d470181921c02113c279044d0ff620583fc8f2313ec99941c5838a1e421dbc403076d24ee2e192f48f13064c3c4493581c6488a499c32b0f711b4627792d6816702cc36842558b160952454c3ff089a0dfc240489380460ffa447c429051a02ba442c4c50a791c262e489330b9617040318067110a078449d824b0e124a22434c0f3265d21962638666906f0cf43a2480183b2171c96c47ff8506083a3fcc21d25b21e6c37d47e5803e00340f8479185be08323b8c1bb04191d9606480868eb30104081475390024c4c7fe46ef89f611f2376d3731c2a4dcc3c846c5989e03d44f046a3872229ea2bfc1b104f608022bcc4f508eb1134272443183220412216c55700490ef63198de4876f0dcc1fc43a78b1a3c5a0e1c1c322750de6843821707790cce1a69269068d0c0618081d703ba26b2180c98b03c2267216ac4fd074d096612c8c19094230aa12cc49d094e307a12ac61d0c2e188c8c182830415081e334866d066504de37786f282270f5c01980b9080a0dc408983b70eb21d6c3a98771072612d4218411387ae00cc05c84a309520e4c95184308213128c25484af1975035631a854911521962045c08b129a129c4a4408b896612844ac402f8afa4462001c053005e0c04084800301160f5405ac12d1f45022e0298e1f006b04bc706402f80a60c04084802f006a022c70683c9014e025400b8009079e02d42208de10ffd022e001812d0602014c6818035005e04241e4894b0ffe387412a820724b2384c02980551c220f2400b8009074215c4707821310d100d6017830102120f240538095006a0e3c1e7844112c100d601780530602042400183c9014e025401a8e0d1c32022c2208e1c81170c0402987e50006081c7788e0f0116384c06a8dd3085a15fc7058321029e20da06ac2070006055411f889308e9022e340867b0cfe014c12c82d51ba60c840aa8836806b014c07683d3129624d2017c3010fca04240018035011600ba05ac05312d63562045c3cf005214e41e480b5025a022c02980a300aa004c7ce8f971f4a1d9433285fb1de2061476c8f991f2a3e3c10b814b029a1bb205ac3cf005214e402983c900aa01240968f9d1f2e3e943b285fb08223b647cc8063016609c488e91b71de23e5407786c4805f00d402983010212340c06a8d63111e25c46e98053060200d408485391c4225bc2088e0d000600bc05a815500a6015470880490bf6384c138911d236e1b1403a8e0f046e0de206ac3c90cfe4c1c2bc4035860237f402981090ffe00d47788e0e806b014c1808dfd1c3a0f243f281090ffe25ac08986650006035470980c5080a0154708849b009200d40d8821310ea1fe4432827107620ea431b922f0406195c37987c90fa61a8c3c186db01a604dc0bf84949bfb04241808053000603b41e98935a6ba3e823ffc05312c20f3c1e98fda860324d43ff80030fca03b418086650792134c6f7c4fb2571379688686889bc706c47154de1873e0e84239856d0d0524d608483c9002e00241d0859f126937563b6865c9ac714ec3414d1b83d615ca680c62f0c5613324b8c06500c6019c05280a3002600544478dd51bba08bc190814a911f025400493088ecb25ac3b2486190c203d4404480182aa053c77947ff8006048c00181250006048471f47e5800603b448c4765a60e029c04a800908824c2408986828ddb06c413887e50d8a0d4c36191c104020b3c18546c5847e01d22bfc09500120212084c003021215fc076919a8aff000c0968108840f147410344938652388a23ac207106d10b6051801302c6052a1dec21520b50de6004921285ab029404a925d0569081e294842c8227005c00484fb073d042602b800300a6386c0908e3a8103188c24040058cae1d941ef40038792029c04a80030882044c1bc8057000a3a1474183cb1d0d001600283010007044c1bc80050006015c2bf820705aa38ec71c83bd010217ec71a408180a638342478df10822223c400827109261a0c23a80811c0e4c1408444938a021bb21dec3cb1c790b5610381131c6d081e2bf811306f20014001805702fe081c6898e851d0610441e583711d0e14ec1de849305aa3782249c04900c602d43ff86d2877b015c74280531c2a) (q (ReplayFast.packedGroup 6 0x51ee19487d6a8f33a24819812d1ef951de27e86829c0f381c8bd4c2580fa099a60bcc17097251da60bccb3095a315a5fecbfd097251e25fecc17095a2ff260fcc25183d51c625d9470a8f3128c5ff54778946318aa3ac009002e015c1d283f4a8e7114c1ff53bd83c24ef2a38c4af182d51b6a3690a18972128c6304c25894630927efc6392141314e7ef8c53095632baa37c391224951b665884ad18a9390e72182c6a7bb07849ee507f8006220283dd05720f616dc83f546b9c963eb40939014a8d310e42a254678d921dbaa32c391188d518e289869ca8c313f494c8696a8bf13fc23e545d895e332aa2dc4ef18f54f2615c93c925e55166076847ca3a71ca43ea91d2827b12cc63f40d181a204f2a2bd14306dd4f2624d93c908f951560f0930f8b864c3a9edd3db0ac110b62aa842c8f0b1e1424a538b8b8e51523f4c6330fd114d629a8560a14307842e3938b0886078431c82b9058e1c94394879f0faa1594850865a92774d9c49d545583c21dd4a22c79d228a0b3416380ed0c1e51142405453835204447cd545180be392a888c5c322211c2e3858748a72f171c2e18b448ea3078494846bf8ea21afa29ac79f0a6942ee85d9440a54318e49cb51118cae4444950544f835238fc0918fa2a89b450c1b5544b872230fa9c5c2b92715409615c9024a89304ec0b75447896a03cc7cec77503821dec7ce5445871e1592a21c5d115f151062a585baa87f0ae4a1d470d83c21c34125531383ba4c4a892c66b224950f69f887c2a87745aca1cd2dd059150de16694358e421b5a3c5d331058d001e3c58006a5fb191c9774c9da5fa3272a19c389078d4c9e0799326a86305bc0b8942f80760402a16c4bf0952312aa15c4b909463162a14c0ab0881509e073811aa84b06a443d5423801e007c08054218a020c9460c532181e64c82a0fc6690cd633e2a0ec42107fd506e3e887ab0b05506625d9394a82f140434d541583520d72a09c63923b950462e28ad2a7ff31fc2e28b10873f003c011839ea5234a4439493ff058d503e64a85c51629503630582c6921f000c4874b818c7218d45c0540b857218e416b533385320d624b8d33312e213040848cb0a6675034999940aa81b32b465d84ab1899502e635849f199d502631986390c6a2e82a03c11905f1501621084232631500e26a847aa80312bc2618c58a5231f5494853ff8c16181494353fd8c6e18e45c353fb86fe0ffa8b0d16105914fe63199338a7ef32a42e28b1ea7eb129c25e8c62a7e7329c2e28b1ca7e3110c3089038a7df0adc16353ed8b9248c29f5c1d7058d4fa60769338a7cf141425383bca07340e42404f23837e07aa386cf230e194f960eb8706a7c71d241ae53d7834a4f5c0ae51cd893a47329f0c23f05994f7e27889f2a7bb47549d5d1130f96183c9d553db8c0a4d9a9ecc0ed09363bc6778865c82af06840ab53d78dce1bac8a286750c160b229ead32d25b14b062e392c0a7a7078458f53d183c2077451752c183c24b022abc6510aae18a29e7c0c70bf94f360f081dd146d4f2e02f8138a79303b40e053c7a222195a9e2c04307414bd60768f1e966f172497a4abb966e075c55d53c38c66329631a8ca4a6d715349b553c1960a12ac59353bf83ae2aca9c7c5c3271d4ef699882cca77727d42788c969bc703046f153b5992213c44f753b381da4af29d8c4f7089a4ebe02280410901346e2e48d1aa51b172c946476d8eda19629d6c5cf052e17f297bc5c325ee22429d3c79f10014e960f081dd144944968928890a7371ca488144b189620e44231474b8f3a1d2a9ccc5d10c761a229cbc2b91cf54e56079888c9ecb3d5c7b2857d1ebd4e462598b92a71f171457b538da64e11aa9c4c5050d114dae1d884ab0cb61f443d58580a6cb0ae432186aa9cdf15342e88e6ea68b077402f8df2a67b194417f53379c321b427c7c4451f1e3c7a999c4a1096e3162997c1e1227744ec8835321a64e21a298cc6470d2d4c4e15c930fa61e1c94163530f8a961e7c2b053098c86477297acd1b25e937962a58de4a60f00f4044530583c21c1e15c82c687170e2c383530383c219a4292c5250ce94bd697a83fea5ff078416652fd8b864bf268dc0230022346a97ac0ad01364bd22dcc54d0ba216e2960d2c10ce9327664e85c716354bf62e28b16a5f3187c27252f5856a3a7268dc38d06fe346a973c5730b5a0e7a96bc4b3257f03d444652b7800622b2957d2ad13d213c463c52ad89de13cc4f652a985724ada951c1a507054a2699682ca9f6b12cc4464ef3882e14f212cc259184122364468fb493ab3bcc4ea528384260d62934c5c3193d49662e189eea4af18d432c522fa66e3c7a911c0f5111a443274ec4171d39484e0ee92d8a417105c1ff51fb8e4e1ca43bf86750c1211a28f1c64f0d35477e9578468a39b14149d386d0a3834afc23551bf870a107c1ff519b8b861e528c7c66b0a96170c8bcd1250ac144ee15c93aca2330a4c2fe46e38dc64aaa886cef10cb543d6038910508f611f41bf80f7004943ce8bb865ca1df06844e946af8e6e18cc35750bd863a48c285dc7b30f3a2242850c49b2551421e06e80fa9c130c9c704504b8006248a81ec003123d23de00188f6929b18dc4a6503b80420044080503981da0b22813c2b90595409607982c8a03f47ec32d50178b864a0a7fec3111ad9) (ReplayFast.packedGroup 6 0x2594402892d014e028c02b8049001200547e385a70b5a26044bd81f103ba413c0fe81f903f6231c327851b2a6a042c087907900b2395a827c0a70146015c02a904f091e414c28d864f06193fb627f913c80b30ecc1da805b00b13f1e1868e21925a029c051805700aa014c328864f1302146ca9a8fbb1c423f9c2be82171fda17c47e34843925a014c0098009108603ec0d080ef1e3154d64c4850512c954ce45c8505119154c61868918aa5f13cc235552d80ae0154847848f212d54ae312861d05fd510633682bb0d554f8e390866d05761aac3ca84ed27e149c672e857d1d091a7e015869f24e11ade35b806092eb0afc19382d6810302042b9408b8116255424e8974a7c3166ca5746a783621a9c2bf433783060cda986c5c3288122462e1889097d719a45f552cd89ee4b323f3c57d0fce00ba969c24325a53b6676c91ca848719bc121930d27c54b4e3ca87750e9245149f0835c855b14b49699164854f0ab415380aea99713d4a65532790d20aec99340fd808644c407e55298c8e1a5c1498c18aa4f134c6d55525898a14fa2f3c64d0bce1a62a91c22304c1548607a91caaa3f450ca2b867f0bf9547628a8540a3cb479432c551b857654660779338a52b178494a5119850a4462a8bc51324c553e61a0833f015d532e2878540a87350e4a66549b834a13c429753f59efa3a240918fd0a6ef09ac13482a704693a5e03e8e96a6e701b403884e898eb438424790d8893f337c63a849f199149de09681211c25245e25784c3122d485618f92769fb330ec2778c3e99f30c9c3914ceb89fe4b1a249d117092530e60ba817101ba4baa5d2cba518712d062a99056957709a413582a90469124e2cf84928f530ca47ec91c88927539424993f30f522d02249d4e51576124c24d84f90b9218b46759477166e113495e816109d133ae6758c17092533aea7284f90926126c55d8ceb19f10926112824899f32bc453481d7299533ae29b8e23242a381a55dc49319f232ac9fa8ceb1576498631a91b899f353943d494010927167c2494bf9a6e638dc9bb8df88927124ca4d4b4198722d1c5658bf919f20a640eb92612981254e11294c112a616ea249d4e509261ea6a7c87a8892713e4a728b370c66196c3ea874f0fa21bfc3e58721168218cc32d87cb0e6a124c578850109ce04ec57194db857654425a0cb4129b6295c14c81d722c60884096910caa2b0ec402f83deaa270a648b194fb825a0882a7ccc1517a20ca454b933383ae4ccaa6dc32929b647225fbc23906b12fae336866b17ed1fae33687ea95772aec5f5549ba9362c7aa5cc5c5179d4a0e0e791c8a47b17146094b41a54a1f2c5d48721297247223fac22324791fbe19493328f532bb457e8a3716822d14194863b0a9a174434587ed0fde1fd439087a90e9e47249418582a15b32042778c96a0af1724a7c4f13aa0217f2495d0ab12564152787c07129f53c1e78390ad1e2608f482f4f079e0e08e411f8f0e9e0f3c1c11d9056aa230ca418b550f8b923a74a834abb95764722a81c1472a0554362778c08aa17024c04f82b4aa130a0411855079a360ffaa80c0ad2a0154161128314a853025ca145503819a02ba8cec0a92339540604d82b4a9ff026405694a0a9fb0894738527f803e49faa7dc37f004953e6007802325cd53de05a8f531c0a049c79654f5855e09aa05ad4f3016a387aa79c121024638faa78c30d273d53be2f78544a9db0abca75c26306d653a61458234a2b30aec8ac54e7863e4b1aa72c31f0b9218b49ab526d85fe49b417d540389fe500a391c723058d538e74490b7042e4252a70c4fd0a7d537e269853ea9bb47245e840d184f20342a6dc35904723f82a6cc28f0415034618980d0a9af0a4c2f454d5884a0f020a2c14502dd33e667c8b46974b2fe41938ba4a9a7031ca5d54cd86520d6a999d4cd2665449e27c84550292449ca68d41d09d1449e27c948709ca0ffc0a49126a22f18b42e484f9222d533e0a384e4a90b0ca4a4254cda6461d22a65d1d50f961c848e48ba8a993000c73a885ca98f08947fd54918ca252dc3144bb3a9222ecaa62c3291695514619487ba94f3075ca284a5194a229941938a78a967075c7385207a966481c51e4e759cea392c9a5904ca8031304a00549b9532075ca4d54c383ae086aa60c1d7239152fe17f94bd81ce18a2a5dd49f0bf952e60eb8a6899f333e41128bf88927124c1de54b7858252daa40c055014a5202a21c03f232d124ea21849315d217445755443a8862beaa4fc099013617a273ad49f1ce952de1618024a96b106c22054b386560cb452954b180062172a57c291041552b627f94ab86424b1aa54c4ff089a13a40af92bca6db3a2c9b68fd297672ecc1968b5ea94f425483594a5842a3a22a51c193069948561949214a94311042fe5215a42a2f3aa4fc219042639724abc957093a259a60fd471183d527627f9105004a03dc23e549b97a632ac15d8f7ea93347245ef54978c4e0beaa16c4b71771421625a942c9ceb42149a58e74a92b0b141c0549380860402a48c32b06522d52a47c64b2911523627e923081bf037c0708628a91703cc8e6548985860beaa43c4f909c53fee8e483291ff5521639191c8a907194c3144ce9957207f4674548180a6028c1a682f8a8ff01f40b8547d8c6e323aa03c311280d329632c91d51949))))) (q (q (q (ReplayFast.packedGroup 6 0x24b429384a90a61149e0ff81f9014e028c28d85270a63259400193808a4f24b402b8053090f14149c28feb02463e220ffc1f912ce24b402984a929ed07e607681f912ce000c49181ff090e16c44c4448792ce18dc70088f2890b121c24285271f3d07ee2778fb48117022c84b41f9814e028c28d81f903f64e1402981ff076741247f541fb821a03b44b288df04060aec9fc41f9925a14144934059925a01640fc849b0a62195408686470c960ecca9981fb257a03b425489670e8250fa0fdc1fb0a6307e410181f903fe2592290d363299907fe254892c83f301640ff83b303f2043429085330c9e231c49680530a6114ce02c81ff03f2029c051851b021a0ecc49681a9062240d2290c1ff03f204344b241f980b207fc1d9892d014a028c29089650c8e192c1a7953312ce0cac00181f90a661984864453380260024264897a8a630c2ca2945218a4207fc49695350c9e016432689810612231c05280a300ae015402985311f9a423c16983470ebd14c602a8053091e25747d9452180b207fc1d9864b125a141432388c900a606a40888f9b0cc63e8a1d9c92d12120434323890b0a0a23fa0ffc059076623fc02c83b303fe24b432a86310a0a242c32788ab06160ae49f4891887671954029801300120ecc27b84f902061344a7b43b3925a06a41d94507864e0dea1d9c1ff125a18c432d87d50e9e0d6c28384f10a4214c445c83b30652237a298c92d03fe1414318865b0f961c84457864f108a14c443b452183fe24b4283852109de18c432d87d50e9e0d6c001861f059e0ae4193933901da1d7495e8481119e195402c830b07da40c2283c631125a196c3ea874f06ba1f4c3c98533018a01241ad82730316101c3e587350a0e000c350475f80ae014c7e4848f218914c630a84f911e64724a6081dd113e25fc190932a83571f543a787d30f2606ac29880c506b91d7619388d88e8323fc19588b883ff01640ff86850146195405380530a361d04185936c8e8307fc05180590caa015400987e90deb0c94a0341ff8caa01640ff83b3061624640ff83b30c6203b491788b88767193c4b341ff80b2028c4968631014e015c02a805303fe194432789831216146c40381a900063e9481190451c82407c08583b30246085c05e869f1de107fe02c80a30caa24b4053830b03fe242c28d81a9206907fe49680590c62195432d87c90f061cac3e5872100060c2c0299351123203b40ff91cb0d1e229415c8111227e0b2c7ea82db1c2a111c10a842f882606c43f341ff80a64db202cc92d00b213040ff80a7014610bc28d891e8d67225c42446718e6a0dea0ffc0a7014610bc28d81ff00b219540298013001204042688feb1d62048c7c6457b8a5a10ac946448b907a0774404442f83fe0164496820309161a3c21786310c9e15ea2bfc66d0cd623aa2bdc65b0fa61e4c2bd852d085622bc89d928d000615fc44088490b5a225a2bfc1d710da16b4a58457b89e2209a217c615063e13e434186310cb61f2c30f842f09d204ec46987352516172c49c82251105122e02c82030c3e122c30f80a3012a004c004814b09ca19f434084f7234a18c4327857b12aa205499d88b28af70ae489d9339039e21840eb94f5111203d4407450380ae3a9c2be8eb48407130449641ff925a01640ff85030405141e95587fc8a07193c31885030a0e044440a8955040d141e45c88330572081a281c5010c3e122e217948686f70aec18b42038406249a103c4c12a31080e101892c83ff24b40ff8927040714144a241ff80b218c4326864f03fe22e415c937f0d660b6a0ffc64f0c9a1a14280892d00b218c425385070a0607fc46182b9075e4c543e587c90e421cac16d8203088a247c4a8420386a6081c13d87830006014c24b82d10d560dec1dc875d0ebe1d048cc833504064724a608215042622641578e12840f09ec029866d1a0a0b1c19a8215036239dc39f41ff925a141c02c84a70d0a0d4c31880530916196c3e487d30e561e0c3c984970762081c15c82db262a15ec0fe81ff254219b43388d0526720cd4014873f0d72018409680bf0a65081e31884a70c9e196c3e48783092e0ec43e5872106a622b44aa857f0c62014c2be857b040e1aac3488d5c8aff01540298d510d5615242d688c0840f014c2bd86ab1aae34141638207042a1bd42bf49558c9e0aec452448b8c9e1934280805700aa014c222848b1f6e247c9be47ed8afa0ef2045c05305a63f4a02cc05903f61fb432788c712ca022c4aa80530026002408084d1022238860798f2c8fdb24b402c81fb131254d405380a30a36255427789650116015c02a80531c4242a47f590fb1cae1fb43bc88689caf18c48b2868905a615f446386511301388602c84d103f724b40098009021a07ec4bdc663020224624abc00303f107ee323864b2a66192402a8013001207ec4a4937f020212d40798f6a83f70154029850503f6255c4c1918110ed016602c937b123f187c27b842f09c507ee02b80550a0a123c243898310ee07f485141f9922a14144914059814e028c02a805312ca25ec02c8fb32a5a146c3278111118d01664bd88750006247c0298009002a016470a8e21042a231c7d681fd03e2168c4c0405992ca201449680a70146015c02481110216043c46386512652260428d953503f207ec745805921b525ee43a8003123e) (ReplayFast.packedGroup 6 0x1cfe006873e862f0afc18b475f8b824a1a3aec19102951d5e0ca811c837306e493b8df68e83019c0328ee8853f06cc11c829e8e7f00841d0472f80460084a4a471da5124e1a38bc7570d8d1bd64da899b03fa283a366c2d3041e039c054811e8d6f083c054811c8d67107c1c283c684ab095498885728d3f0dfca0e4689809a013c16d416d8b9605b2331c4f50a1e139232dc291041d18fe07993608c03143477984e28b47168c30093da8b474eac32c458781ea13cc4464577817a1c5c0304567880610ca299c4fb2a49142631a85d10d110e3631184e509d20e34a0e4503a20a11ea248c5090121123619d836c89171ca48e441df83be4722242c31d240511d631f872f0f710ece02586cc866b0a34211889304690b4e8c1820c85a301bc035826110990a8606282a108661dcc38e41f986e20f3422f8392837304b40938f20821b13dc23a408f83fa161a00bc017124d016619e830c8093049c7d7401781160164496805700a6012400b808f021a140434b8485021a24b41d985290222014c2f78fe8811f24b402484a90222023a053d09505a64322047c01700920b3c029830d1fa1005e024808b011e044402c810d0a021a6c192892d0c8a000c15c82d90e5a1c8439a87791296005c48984f7089a139409d837b119d005e2648f1f00b20434280869b105a4d6427c8325014e005c1bd813b07fe139a0d5d1cb034f4c94368419d8b96164206cc325282d02d605e8060811f022c342804909a2023c08882cf016a036402a8053061a21d470a82151f650366088884309fe18bc18f8683059e014c0048015061a3eb42b781f0816b012415c808b09a2044424d82cf00b224b488493150f961f2419287210f061a6c280913f09ee4fc423b9530811f044424d82cf000624b402a8053061624647cd8e151f6603b423b82b9035206740d38fcb121200b48849315090e1f2c13d8721066a0b2c39f8215241d0126001892d00aa014c0248501021a06e405a849b09a203643fd830b1156231c48c93510352442431b80ed08ee3e6c71b901d0356407c886902d0216023a06cc0490a02043449681b911f2028c02a8013127e44243ea874f0dea45aa05ac053095202d449f84a901b106e60248501011606e4457810d125a016402a8053067a0c0c15b862700060b4446788ef221218dc10387cb10361de427c894b03f22362168c93f125a12a402982d083730124280810d09a2113427b84d50116016449681b9114a07e6317805500a60cf4477830310a2442431b82b70f96081c3cd872110360c7c34185c120720e3c1cc88e503ba159a0dcc0490a02043426884d5127e0aec27b862f125a442431b820703721f2c1cc8721239221b4245831f0d06172c35940498006022c02c892d0026005402481f9091a1a5c41a88ad058a229428184c9092222ca281c4d10c5e13dc226896309c51236045804903f224b4254800300a612342948523034206a49af882109f2232c99388fd0992242431b8487037204b409083ed1c3912462779326891b012404581f9091a123c8f39350891b012404581f900a6479c7cd41f983f2123441a88a4891b24b425483b30352232a1d9c05700a612320fcc92d0952015c02981f9076602d42438909035212367d1848f2085121e31b8e008767014c41a88c705a318dc05a8e0083f3000c60c832503f2080c8b885b11159080e2d888f683f30aec4968053289e50ea0dcc49b0caa380426880ed257101264968053095201241d9938480930434001808b125a015c02a8053009213440dc88c7100a20d4484848711de06a407684770cda3b647d28e412046411481f91cb042e02f4246810b092200b41b8871f05a21ada0dcc92d09520ebc31b88af0f961c84496800300ae015441a81b901da11dc70088cb0ffa06a40d582c9059a407c7209023208a40fc15e808f84320dc434f408b8a06080c02c808f03f2249c045849b125a0ebc3e987930f92442c3e587210c6e195402b805500a6134426a830d0a66141434683bd064a173c18187d90c4a1674474887122fe38048e4883f01da077427f897907321202299c87711e6260c8e481dd0b4625fa281c059011e07e4493808b125a195405380a30a360c344a2849b075e1f2488587cb0e4218dc02b805500a619a4282868d077a0c942e78303056e14cc2be85031fce048c1644203811e07e44938203011514ce02b805500a642947dd8577091a1aaa101c1f9059e47ca045c49b125a0ebc3e4910b014e028c28d820301162512101c49b125a029c051851b128a0ebc3e4910b0006015c02a80530a0a1a3486d9097064a1fb417c88c30b4e22b2045c0550a0a022c34641f9811e24b40fc8965021a080c4ab85318026002426481008a4f16a49bf41f983f2080e04780a70146146c49682032a6a06e602993690372048c0968fa4890f24b4029890926d206a47aa81231f49080e332891883f3023c4968013001204040fc95350992255a0fcc0ed014e028c28d8059125a015c02a8053021a262431e81f90406231c47791cb0e3e442c3468689064a173c18186250b3a26049cc898484070b3c18641ff8c7a1cbc34641f980a607e441d88c683f3262402a805305f20bfc19282b722c21a32047c1f9014e028c28d892d00ae014c0ff8203090e149c0ff82030c6607e495e894901e6023a101c2030a4f)) (q (ReplayFast.packedGroup 6 0xee42f78ed48def02f437b4ec983263ed21f1c3e31d913f360e582349f970f9c43b4fc7817a37427d2cfbb01523e947624eef9dde3b1a7ddcebb1ba23cc60938eb68def17ec76143b9877215e676881331d750ee675d80a9024e3adc76283b91f4a3afa1dcc0ab1f76049c75b8ec50cca3f1c76580bb02ee012c0c98ec704fe063475c806523621d6c0ca86f70af20f241f88f31077115e626a857909a53f1e1f583e3077e135426983871f7f13ec24046f78aea15f437b8eca9f7710547dd8ed3032a4bc27d2c2e91f493eee2098409081e3b2c7678ecd07ce448a7dbc5fb1d9d3ed675b81271d753e96104801f02353e7e1388f9b8be23b0a7c6c31302853e2607294bc9eab3aec0938dd09e873b343598eca886b101c21a4f4187d23b3a79ec06704f246c279bc40308123b2c7668ed50b1a1aca798c3711d913c661748ec49ddf0b8c7624deb80ce37aa76fc2171ba13b6e958837a9b970f941d34dad864201f40ba46cf815e4a543679262996b32d474d83d321e132d61e583cf1d592c7e2e38b1e97e712ec2608cb4907b20f479b489391262fcc1938ba09b532e7c618832717e1369e6d38b5b065a2eb26d3c32b06522d42698c89306560ca45a94bb3a06638dc0958f9a974b2ecc5d24baf825604c40998f18935726ac11e82391dbd26ae76d823b1f550d5668883551a291dbe07780f313551ae627c94ce8b37433c7414433817e3efc2b341c78046071c82b83a481670abc0598982877710142194269884e4f842cd8023078d02ce31582af062202cc5d7862f055e50bc6b0812d19c902ce69880bf0166172c33d8f3d005618ac31782af046e0c443b78da900ea1b0c3ad86b900c208546c085f104d216546d685750b4e369c2048f31077612bca934da98c5605347774d318c560abc1888da881673cf4316862b0c5e08dc1e485fb0be216cc2ba8d311a6a372c0598d8b0b2a3bee6dd83cf1df502ce10a92190de646dc0594d318c560f2431782af07ba0c44a93476f8c560c4469846c9807e18b43178f4087f7159c2db876f0d920fea081c04302053d061bf83a49e7f18ac7fe4f3d855e3cf45d782af0c563ff4317812d25d6339279ec62b06223582775c62d0c5e003c9144baf8c560abc1888baf1dd6036c6aa8f33824e35826d4c5fb1b513bae5d782af0c563baa798c62d0c5631bc0ee8a8899cb18ac1888d42975f0abc4c149b58c5a18ac5d789b5094233940ee8ab8975f18b4315862f093a129c5d74f21884e0f1a77fc62b0612344a134c289262209a277dc39d1b693bde4b284d31b6d3bd61ce8d3292cb00fc4b24ef38c5a18bc1ce4eef8c5e03fc775c3111ac204b46a149fd81e627f2774cee9035206844c84ee994de067c4cd40e981d2052a773c32b29893b669d28a709d7b106ca14851a9d6b003c01183a2927313cc63e492581ea24e2426d107229e44023a9c753109920ae41584f3124939de26291ce9cd713ec26292b49caf01ac037924a9c9313143774e47847a08ec7ac4e4189e24a8a715d02b024e3f2270ec64502224c5a70dc2bb2871377e75e8f3082a73bd47f781531e8137660a98ef6909f47648e44845909e21126dccdb91c36376411c8dde9c3708ec11e8e489bef027c04e80a1068d37b627a84e89bbb0774726487390e60b4411288549b733774723823f1cd51fde3fb82ca858b008c01082c49b67172c9184d938b864c4a6aec89125ee1e8c3028e2a9aaf4f1c4484d518ce623ba682c26919ef031c8d242578c5a095a65dc62b0c5e134a65bc0bf017a367a0dbc1b1036e0b1a5d7ccc103ba2a8a5aec63923721c1a507d3d1277e2cc212bc25703d9183e30782c6936b18b43178cb503ba2a724c4c045130b48a40f849838c560c446894981a3b6495a2d1c5c70b4525fe1ed83dd1b6925ee2e1912492f318ac6c98d851b6636c46dc85b70afa33da4bac63923c9259e50980f519752596316862f2315258e2608cb692bb03cc5004475865611d20fcc0f5132500de01b81f892af19e430c937292ab07748ff4951a3b2530a4a2c07d04d524e627981c0924f18bc190926a92470d1408c491f85f60bfc0c994bf0231168e0f085a285db18a42ce918305d923e672983d520e923ce007923285db0a3c176820891df07742d148eb874a13141d048e9809601340288e1a91cb06040bc8e0c91bf19f433f817091b306ec93d48d38c66171c9ee48c98c5e13dc34147858c7a1e148b248c78cfa1a04133450389fe140a461c63325ed226e44d84b7278d2306021847a915f44cc222914c907f0cb415f8314907b22bc41e883e915f055441f489f82aa053c77348998c3e525a449cc35175e0cb45ae4889851a08d2441c64303fa25d243bc419078921c6308849690db13cc3ca486190c2054c0a78efe90c33bbc0aa8ff8908b2114765485190863afa426ced11e7e05447a948499e7605447a648459e9e054479e48439e6605447a1483f9df6053c775483d82a63fd241dc1dd03ae2b62419c2171f7120864109378904f209c09981271f89209e4198e128093209c0998048906704a473e48279caa04a470748218266049c7e842eb841e082c17591829037037c07d4815837e49ea407c31f02e120260948dec900f13ec29c819508fa114408c48058742008407d47fda50e1fee31c863716c91fb620b93fa8fcf0fdc27147d98296) (ReplayFast.packedGroup 6 0x38ae7158e809d7f40dc7ea81271d193aee2e185c715f5248e07584e685f7193c17d892305fd3ae6268843b09a532b625d8cb29897130c25784bb18953136842942b189a12b46564eb788ee44ba4d5c06723851c0e38189ab1db93ace16283889c8707f408882da826b044409a4deb808611dc89881009bc30aec1654dd1859a4cb436c4dcb85fa0bfc147805a9aaf40747d981271cb91f06147821085af45a416b471783ba183a1c9c66d057e1f0a019c03307261c5c03b460f8f8219d43cf87290c1d34a62e381e10f361c84307c60f0ac1148e194896b254a1fa43ea85230e9e5332603d1fd25492ece2778fc293fb13bca2349cf894e0eba4b1c3290d1920fe8a180be8f8f07b40f885cb0e851f1607780f3139d184e2a486410c251e1e15d8e428ed7170ca3747678b1e196a2f2c64d0a26179434b47198c6a46f206bc6410f061e9406b47138296064427146a38d462a42381c07313563ea411f8fbc8df301cc11d892a8def0e241df46f3851e493a351c6a315151bb607789fc8d9713cc6f0426584ca1a6a301c327065a301a1fcc40d07f116de0b8803b02dd050e18e81428b2f00ec8d6413581de04d4a1a8f1e8af30e241e1446b8a221ae2207c1dd081e0b32219c43308d638d410a901a88d708641098e328867404c71882172021107e30391128827180c2ff84f3254d103e996856287c7008400880fa821304241f184bb098232b2204c4bb12c50ff633f836687c704246678109096a32c21e3c6ed27e90ee630f862705f90df618f836886ef0abc1b342879d623acc3438e92850332d41ec8ea4845720845d94209889a18cc95e848109360e3c6ab4205857254620d1c4f301ea4d542354185844a20fa0b5c08502d505de15c863f0f9644220a1c5cb119104fe0cb851a81c7189430e82fa819f03fc5fc40bf863e0daa058d1970022482a000c0011f7502462c692fa811b00b41ec843280b7460c105402f86fa372a000c3b91f7602340008ed505223afc017828d1d820a1c7618edf238a0b3c764402f811a000476a80e31d720a4c763828d1d820c4c04880cf01621bca000c091011a038c75c806501ce039475b8d2900023b0c141813f005e016c2c48eca80b73afc0278413223a02fc7db402f827e1bcc04680011d860a0c75f804f01c63ae41408ec1036a02440328eb7081e44740a18ecb005e016c6e84143811a02b401083c6827f038c75c808d00023b0c1428ec705023b041898091019e02c636e81428003000475f8ec505d23b22000cedf0042000420484131d9e0f8c76540019f8e374404880e31d72019475b808d015a00840bb80011d9615f492d820480030f1c1df857507920002048c0e304563ae2046c0e701ca00846948091011a3b2c2c483c6811b061476a813f0032004c0bb8091015e02c40468ec704123afc0718eb91d6e15f420981a2830b0614048808d1d8e039c07280211a52535c2ba85971d960ddc1ff8ecc86ef04fc00c801302ee024405780b1011a3b1c1048ebf01c63ae475b840b0347068c115c1791d75068e0328205059e46ea0c2c13f0032004c0bb8091015e02c40468ec704123afc02780e31d72019475b8021003e1a54769818507fe3b34206876723a21c4c8cc82351d824714167834706a6450c1528ec28123024409fc2091d7e02347638dd1042e3b1492a8ec28123038c07380911d96109420f84ea8123068c76782091d7e04fc2bc8ec10802013c0718eb900ca3adc0488ed50852108c7698ecd030a1b2a048c1b50802038c75c8eb7005e15f437c8deb0dc206140488ed306ee108476641a3827e15e476084010136023476382091d7e038c75c8eb7003210648d4841b1d963b54769857d030a37aa09fc0bf1d9e1bdc6e840918f8a3742046c0e31d72060c04686df019e007c11a8f8d1d810236046813f01c63ae40c182091d7e013c03280e701ca3adc6948091034610142018ecb1d9a165c35941a380420394073808d01c63ae40c180651d6e082475f804f027e024400c801302ee068c76987191d9e489475d8ec30f8e37420d1cd29080e104476585971e823c5a09fc013003205dc05880bf015e1074767408d81c63ae40c180cf0026006400f81771daa08ac05880bf015e3b3c20c841b082e3b2c7698ecd0d0e02343b583fd046a3b02046c0bf1d9e106c769808d0dbe1e1c09f850b03463aea207c413081e3d0a115ced501c63ae40c182091d7e013c0328eb7019e007c11a8ec1036a0c4c381822b0b6e3b347778ed101213bbe010840107fd1c0e06787031da31b7c0a142099e320822764c1770239082600f82089d6f3adc136801f04123adc7648ed504fe3bba764ceb704da007c9064eb79d7e09dc760826d0af3007c11a443582fe10d21f1c3e924710ee60bb8118816b085c05a41779ba205dc7da8ecf1d6e3b2c05583dd07b20f8c76841779f6a3b3c0bb8eb71e6d05de6e88ebb02ee019475c818d1e6105de7d28ebf07723b547cf83b91daa3ed476780bf0af23e9475f81770002085c7cd40bf817e37422bccdd10aea3adc7658fb51d9e3e9475f804f02ee3b242bc92c91d9a01a43504ec99f4a3afc13d8ec88af315e475b83eb1d953ade7da8ecf1f4a3afc02781771eaa3adc0c9818d032a3b1c75c8ed31d7609ec03280c31ba20f4c21a4fd38796491a7dacfb51ba13b267648ec69f6b))) (q (q (ReplayFast.packedGroup 6 0x5c04585fb0b5a39dca3a408b802e022c2fd84f50a89022e0458983014a0b54410408b814a209402b8013002a080c15a8123106622947b9920524f6022c1884833814a209402a80130fae085c8288d8d1ed6172c73f947724090ad602a805310663f12101c8250406085c9d04203825604cc0298f98814b209410180a5012a014c15a907f0532209c71a8f99025640a2452c82500aa2294095905f042a4222452c05500a63eac43ac2151f6121762d4885c904b209445288749157014c5d78e0d024a37c2452c5b129612086101805300260024410488585724c8242cc32717ee4402412d1f100ad208641280fb01de2f7ca7b47d780aa08641098e668aff129c76e408b86421734a46405780a6004c004885900ae022c3eb820300a615fc1e380ed104218e4714482180a60f1c076882100aa004c44291cb0592229415b82fa910b015402987290e421f543a4910906b622e419282f88aff131400b405780ae24fa045c7d700a615fc11584c50115029e0538fd090b304045fc47d780ae40f448c80ed0006014c115849b122a121c46740a388ee524a02bc0550006028c42e8057001200542d285ab123a07c448d88ab03ba17c4442453190b24192051c0a32902447c29889188147080c05280a30b621f5c1a788f70b4a23f4195904a91fb000c02a891d25b6217247bc5b1256d232e324866691570154a6447d7802e447c39ec4c70aff4dbc48c420391ee080c2d389048407080c02b80550afe1cf43eb8885a0ca413442cc57d20dd1f5e47b85ad273a216239ec009002a1cf447b457f9212014c10180550afe0c9417c88ab0b9e18d447b85ad10b2240c0fe92570a92506a2bfc5cf121218d4101805500a6462c45582f90fae1a5446589070afe0aec2a688ff002e242c47b89090876221447e84451cf5221627d8884921723dc484849b094e128449688fd087613ec29e47d792121f5c485518b91ee080c42c81fd0b5a17c49a0934c921323dc2d88908a3030864733420384060c4273bc4fb1ced45fe31a863914953f361458fcc9e5f4164332905e9dcb47ec164860b0c223cba6efc4ff0905055689582da82a7377c0a98155029e3b928b7c67b06dd45a638882489e0708e4782473d8b5a07c236ec0b901863c0a19bc4fb0905060e0c1833706261cf436e81409f2f18a47c8c45508a60092712c4a109662a9a705c0e10eb1040e3ac81030ae500f601e81f091cb12bc8f54181887e17f20bcc8e502f206047cb48e5a7523e420bdc8e51c4a05ec705516589e603d4292488f80de223a8b0c18f01d145666218c7d0722326a8a7d1fd0cad45363b08302a27f320427989f4a26f10a42fe512789f205d2892c06704de46c288ed401095231aa88cc1e10e31444e8ec822089b7500463084bf199d10c626f843109b611f287bd397167a171467950f583ba4f549c950f187c622a2876c32113e943ae287889ca1b7193c287869aa1af1bdc2ce42d785ae0d6a7fbc7212151141e2838ff71105433e0d080ef239650d4864c4bf279501e6139807897873b9c5e150bb8d361e4c280949aa1531e3c3a481a922d6036429750a581de26ea792c2170d4537ee6fd812b1e4942165d7812f10110d3688c834c86971a0420c834aa107082c144828304c141e607980ef14052f7e0cf8baf1be127264e480f517bd06c60d981b121052576077895ca0eb2f2427889bca0af0694a665053a2164c02827c6251b95412607491490295411615d903f83ba4c3a81cc2bb261d40de0cf8e1a9fe72f142598bc89f273fcc7c981271c4d408e2e18ca8a03f161c4de501b8d0219fc1c68572a02730242c389cc8d5f1abca6d5011938a03d45ed4fc99eea40ac0908fc89e6f08d4130427984f609e48404c299e6e30a40cf8a109ffb272c0d489de9ff3256c2714ff5829e53326d4d32505951fa619487e89b4f369c6d44fcd8c42186c3138fcc9fdf1c4c27444b189de12c27f5c63d271109262e282488c0313d43004fa5803e3e9274bc31f1d2d3f9e27992929e87185c7a14fd3880a3f4a0b6c2af02d93e6e2e58f9a9fab13dc94e474180c61d027e3c0c924f93f0e03695029f7b172ca764fbb89fa4a627dbc31d26ed3ed62e58aba9f6717249734fa989e6488a72dc6491cb501e605b80789f4b0034893470d8b8e1c326f3c4ff21e906b60d68de69f3f0494a794f9b863a53d27c6cc4b28d93a8e2e190ba8aaf0b042ab47df89e64b5a0dec1ed03e206f4463440d808245ba1dbc40d0a520edca3387de85ef008408d82f105ee0e2274cc03f06fe0e8274ac18f25c932d61b086828bb3062c34385d885030a0465a83d507a20f3474c428185023a541ed83d71d453a5687583dd1d290a0614090ec8fe71fcc86b4f5589f6131c29e4f438c3a18942bc40f781f203dc2164f41851e083a79bc1a10352275a798c7c704d50ab628282ac924f172c4934f19864e3b32777c64322b13b7e2ed88369dbb44dc1d74ed58a2e498a769c5cb055e1f1ca7a4ed18762035a3a5c8010e96458a767c1a9096a4e8a047c6450762023a766c2bf22b9175e263811901b6039c37741178bae045c23e437d89fa0c7c924837c9d9713f42a2410f81da5122085c10f0216467a764c62d26553b1e332939e9c8b13cc7224ec58c5e4b42761c3430e890a0614090f683e74ec40f94377863a0dda760c0f52a5d) (ReplayFast.packedGroup 6 0x2784278805718c93c065b6910916c93b763a8847c9da7279426089de9d9331bc2608c649d2b13ec00b49bb937613c45dd4e7f844a405a73ec9db09e230fa718cbc1180a0c9c5b6412b809238c480c812b1f2938c60248e309cf72a0c52a8a8705765152716cc4116c64c4c6224e0d9f823eb410c8e149bcf145434d417589fe11f4241844f074200fc0ba4dd3817e01641b74d59871e4fc49504d03895e30f2627c01518771e548544bf788fa11ec0768aff071e39a25efc1e1144d2c0626392fc92932d2c9978ae0927f4f042538b02925b188c31390d6924b1454447836a923b145c34e488f8566223a48dc5f30d39246639885b2911f1e744819462818f031c04340038006223a48ac0031f2d244e0018f90881b000c20640f7800603da487c0031d290df6001837c885b000c216483f800620fa367c0030d9d242e00194909213000c94f45038006140a153c003054d241e00194f8920b000ca8f490380064a5247fc0031f8523f60018f0e91ef000ca4e48b980065182459c003296d22b600194569157000c6f348a580064b9244bc003243921760018fba9063000c94247cd800644823cec003228502be00180ae804b000c01247518006441239ec1dd14f50ad62e382b48c27374c434448b833e0d7215ac1e122c907e624587a282e730ec61e8c4102e613b427a88ab119e184c5da8015056a005424e844503f24a9a0b9cbb502e6184c620873d116622ac61e88cf093a111400a87751e7245149c986a28e7b191c76a862b0a1e1a6c44e86c5031e052c22a90488d8b143c331947309cd184e0b98bb50c26313c27c92c51602169442e8c508c272ed430985f91fb222b2309cbb502e61b1427c873d0c2613bc96280150b4a149c57f87750f3a310c40086a3276d184e2d28c59088a184a39ed2c5002a30046328b0709de31b42e286750e222a0c14c81d704911b1600184f90c8e143c99f869b28c2063c235884109ce114c905445d8ea22c0a1d7c3af18b105ce61d883102e611744b8873d1882311c46780150eea225c3e6833d0e621b12418c00308ba143c99f84f5114a10fc21c94f90bde1a723edc765279e021a0b9c00308ba17e47ec831f09f225c462087db0c9e0cf441a8ed50a3205cca2647db988e233c44b45f980060c7c27c850f267e210445c86830bf210fc21c94f910611b168be8c4288bb117439e86c50fb6233e2e18c448fb711745da82bb002a24944ed46c598de316c3628e2c8e7b13cc4ed4461a536015222ecbb508c231043ed8fd912e21cf422e47db976a118462084f90b960c84341839d12e2133439e8db688c32ed4287933f113a310445c82d5117a32743ed8c47187a311431b8460917b000c327869b068a518245cc003267e143c30c861508d651823edc8b9002a1f6c3998bfb188a08948808b62917300545868b0926122b4222ecaff0b8e00543ba8f3923821e740f0845c8e7b25c47ec80150116512c61e82bb0e7a2532356c19f01de1ab2459c4f309de277a456d327187922aea25897b18d1229628784d30a79225e00a87fc9103073c7cd485f83ba152415c93651e010d5e192835690bb217453e4613857600546338a8118b24e4c394861290bb4e4c99688009067176c2d9473d8aba3dfa382c23511120a2c34c45278b8e170c58544a389461b62230c2bb25ee11846ed44db9002076414c84a3a2d21e8a15ac775228a4e4a113c31d06dd080e2508c6281173154a328c6e80af13dc263801680ab143c34b4053a23a136a018cc3b01ea276a00bc50f0a7d00563368bb4802700c411e81b300ea1c1411340099f120462001c01700ae00240098055000603ec18f948d011613ec39e85f50a89000e15a800300ae015418280150a4e3c7441940159066015415a8f1d002a16c4001805700aa0c149a440159e3a000c02b8055060a005402985a10b522174456891b040604440ee8e0e81171cf415a800300ae015418280130012040442f8f1d0a4e128c04585a91225149e02a85271229217e0048013020220ce39e805329ed1cf615a866500a90ad615a80170e7a015200ac055002a00240f885af121d10be1b8842e8d6317fc30486b0905b436484a857d21c5015602a885e83d70c7c1b7405580aa40f4001805500ae07ac48a91090f961c8400b88cf09f64724a6081dd1102246c413c31d1d911f5e0798e0083d7356425d84d300a6004c004810129ed06b61098d0c812b38dc74585291d0d015600b805700aa07ac15785cb012a209c0d68591106610ca04ac0570b5a0c7404a800909fa469476941eb89ea22943eb8009002603ec00a81eb00ae16b42fb88971cee20b469d925d1eb51f5e0048013114a03ec00a81eb0b5a225c3eb8e771059229602b80950026002473b8101010a4852419c05500a606e44198d4f042e340a419c127024233fa413c057063a002400a9279268d209625d92be904303bc6ed47d780aa3d5c6f982171eb10ad6029822a81174df44a488b300aa014c0888fb900aa014c08893a11c21015e02b91e70115029627b92b88117022c15a8825104239543eb80a51cf920864108825042e02944524821856a22f2101c1310256085478d408b802a022c00481f10406015a15ac08b00ae014c00a8821056a42144554821814a209402a80530866209c09981290092084c70842b5a4f6080e2d78310814b)) (q (ReplayFast.packedGroup 6 0x153e1cb854e953b13f489e47e7953a324a2dcc5b90a021f9a070c0e129252d6630e86250c4618b46e580db023202a40c98b5896d3026493e4b6784160a0c13149a783ae301a3a8ce25134d153e2a7839b0ea12d8e27a85110a811e2e49a878a96b3154c10580e284cf48441334b0b8a0a526a583c28305d52c1632783451bcd2c062578be295df110ca2c4a9d89de31f206cd49b01b2459a543c39511ed2a1627a868283df008c00881ee95070a24985826294ab334c67086d119791ece33687b287730ee402d4a3f821a10845134813863e13e40a3880e8fb302943ec810c901f204c4074a27889a13dc4f1cfef01ba13a24f0c4ef151d277e32a84d493b70d141a189ba939718bc22686288ea318bc3a8890a937710dc21e80ae934f2a6c2538a9c92b300047238f44929312bc2618bb8927b146c0c884e881ef13fc31180f708f924967e781271d0d248605784f5252d00f6131803d04cd01fe03f9126919f233c62048c1918211f248ccc9d0f2923962618c62917f12bc65648a389e650620f9c44d03e5106620c86f68ffb20d42148836802f13d400b47fba3924b748f641f38c5e07ca3ebc4ef28311ee6334866b19e91ece3358bee8f17036c3a9473d867602ba387c44501ea36a4232457f8a0a15fa301c8b30c51175e26d8c468a4f1d5c7e842038406315a26dc3f7176a31044aa8a7a87ef015c62443af89761f5a18bc32d22161ccc18b87b883ff04440ff43178a020c5c09d810c86fb23741be94e082e705cc5ac81730c062e9a0b9cbc3064e3b9c5b74057875e015c0b9835f860a0cf441b85f106d90d5e878941c82e70fdc2eb8173075e015c1af83570a4e136a1afc62f09f6131c88f870f06be53bc8aa470fa23e48c412f85eb22a2228a2ebc17300ae0c741fb85cb1d8a0d5c46784db987e276c7168a3f026a29fa251c1cb04650fde0b98c41124e2bfc53d8b6327ca0ae4392871f0f3e1cac4008d9312410d5e5b489e118ca04d462d405782e60ebc226805709ee0d5c38785a50946136c1fb85271502289c54382bb03c206a41128723288a0c943d991550b9e4c3226dcbbb14aa2b845df81a90e95128e5d393a52072300a1fbc3f70ffa06a40ec82990e96128c63843f7960a319c26d8c6886af1c3c02b8173075e191c27d84c707ee14542eb878b03da0d5c5fd83af0b4a1fec3fe81d90532128c63882bb0e791ff68228b0a8ff739ec5134357974e295457081e11a522fdc14c86fb0e92189ca6181f7060601241ab478b875e2c040b9470f9802015c5838a8305322ef40eb94c10e4a1c3c1248c6c80af0ebc3c580568f7f146460c818f02191e2e2d28bb505761cf4542903f18e11cf646785490e7a1e2a1fbd3190bde3d5202bc173124e0ebc3238c011e1e2ef44f0805718ca316c07784a90ff9015e0b98057075f311c62088cf117e1fec62083af02e624640a68925127a0fdc27887bf09ee23923dfc01515a2113427b938a87ef2c145b387bf03c2113427b813b288a13a43d983f71cfe31a249ec015169626ec22684f7279124960a1817292330ebc3fd8c4102e600540a18b631232269c73e92c09233005427f8aff12223112472c015089a4f2245fc8e5075d1efe15f8b0503c222fc49e87be917f2c1488c8c668ff731041d788bf123223940b989250ff6078474a849b229d24963fd862f09f606744d38e950936546a48cc1730c5e0ebc27d819d18822b840f0850f113a20d45df8b4b05721c62472c33d123122fe0b9862f075e13ec0ce8c41117e2392490cc5f18e224f48ae48e595fe30f45b184af265d22fe18f88dd067a249441a48b78c5e3fb23fecff723950ebe62383af176a30f422ec0ef11c90ebe22e87fd1cfa1ff40b98c41075e311a243c22526190ebe493805309aa121c45f88b70e921f2c884917d075e3174398832522d62ffa45bc721116d22fe5dc81e10c6e4ecc886448796062b849d984868ffb11743fe89e51e3627823fec7fd059e31040b9862f05aa22fc5868e3118c24c1415c8e1c917f1ff462081730c5e0b542768015117e12bc5818c5f1223152c7ef48bf8ffa0b3c62081730c5e0b5488389490f961f2439a872b117e4cbc57748bf9e324404581822518bd1ff662081730c5e0b5448887fd0a1e22f23fecad116963c040f091fc88bb1ff422e89e113963b4c7fe89df117e193c18584d5206522fe00a8c3b0b86278a22ec173124e117445f89211d92171c49f8b0c924325642e38aef161a2c144908ae092b330046378c65177a24860d48e08917f11740298173124e005445f86750f2a1ca43e59107260a2c3245fc01525e631ba22ec173124e11742938b070b8a31b222ec05302e622fc49380150f2a1f2c7ab864f08ba30146278c6a88bb442422e48bf802a30045b48c650c9e30ea3fec92113b605cc31782d5188222fc29387fc917f18bc16a88bf095e301458693050e3e1cac78c8bc0917f00549608b028ffb0b541678f1d117e00543fe8c609243276c0b9862f05aa3104293892116da2d942578f56924331040b9862f05aa193c4ac869b0d3214542f1892092b30d0c1a2892192b2126c7ac891712413d6645e88311d95256678e88bf08ba318245fc015117e00544ac8b0c9eaf00543fe8b6c9e3b00545e08959177104d60d084a902693b368958ecc9e3735444c947af8f321ebc9864f0f82e6) (q (ReplayFast.packedGroup 6 0x152c97b87c3071e034a002c00516f20c3c0028e7a861f142c24b86390cae1f543a787c90e561f2c39a8721000a1c1c29a830f27ca2baa29aca3510b22982285c6390cae1f2c3908005204a142ca568c7e8a1718e432b87cb0e4240940028927197e112c55044978c72195c3e58721000a29d424b93e515f5125e00286390cae1f2c3908497185e52b48128c1c892f001453a86390cae1f2c245c721089707743834007833e122c077850b0599001624b8007282200121dac65d0faa1d3c3e886ff0d11001629a8005076a19743ea874f0fa21bfc22586898532458c0eb8221025a3bc2225cad508962b321daca3b0896290a002c3b50a6a290432e87d50e9e1f4437f87cb0e42001477891c92a262b32002c65d0f921f2c0eb85ad0b3e2b6c5668ad10c6a153402f93e315ae0e3c1d880048a6b28f4567865d0f961c84a608b48876b0ed432e87cb0fa21f543cd87210dfe1d3c29a883b0db22b6414c916329f60b3229aca490b4628821daca3d076a2d6a24bc007092e26c407791eb1699142e10c8138892f125c003850b295a31bca0c8b70892f001c5208b77076b152c2e181dd0a690c3e31c87070eda084ca054121a7ca29aa069c4430f21001e00380d3061e18e432b87c90e561f2c2cf83b50e423c7c15c86391e96125c08881211c1226fa24bc2d905b60c9c0fe89c2876b1c847a5898f1e322662187c6390cae1f243e58721061e167c39589d105723d2c08889d4861f3d2c4c840078c72195c3e587212552034c24b8655061e142c31c86570f921cac3e887ab0f961cd4390859f0b5a0ed4003869309a61a2483594a5053242543ff90b68d274094515869314b1001e32a80d3092e142c2d684930d0a167c28e8006876b195406984970a1616b424986850b3e147431c86570f921cac3e887ab0f961c8400383b527ca1a263448ae91e322caa344c54d03fa220c2c28ae107622b921dac49701a61954187850b0b3e21342a684fd0c72195c3e5866b0d120e6c0b583b4888f1ffc32d85fc876b18e432b87cb0e423c7c0efc0ed17f1001e31c86570f921cac3e58721000e0ae49f28af51c862be2003c6390cae1f243c1872b0fa21eac3e587210cd6215c42d8a53144a29cc5338a6d0e0e074c0ef854d26ca0ec41da8447000d142e31682d4892f142c35280d30d5616b432a830f09ae41ac069859f0cd62d041069095294a1bbc979849727fd1aae06985ad0caa13fc2cf85c90d4a0c3c355906b0f8a529484a87d78ffe083c32d94fe8f8b18e432b87cb0e421f24335884d0a9a4d945778f1e8d57034c2d689de8d4b034c32a830f295a142c19085ad258e135c5a08fb502d251e2285c1cf16b9125e3eb8a8e86eb085c6c94177842e42ca069c17701a618e432b82b90f921cac71882d9064e2f2a069c1770c72195c3e5879b0db222443d887c90e561c840ee837501a63c6452b41778c72195c3e5872102ee125c31c86570f961c840bb850b0f8a3c7a344c721057250f2285c50b09da3562285c5c30cd625820bbc6390cae1f2c3cd872102ee142c6388a708a174e9436c41778c72142c49381768a17195c3e5879b0db212660ee8a6882ef05dc611444b81e647aa1bac5c3220e1f24335863905721aac94340d380724aec2a5866b0c720ae478f81d525421a241ba80d308961a9224bcf4b13a51126590869317a905ae08e92e123ae025c0b5417782ee306a003c11110e2125c24c84490316001c28549d19e9627422e9cf4b14090ed62a685d3076a16020a2c11b028a047273dce7b13e5391e723819f21de309a75dc38708f53a5618e947e883f17fc20f41c78376071a600c6211801038623880e0880700847d2410b809a042a1fdc40307f51a9e02786a691ff058c47f4e7f863a3ef220fc66f083d39ee31c82048df30a5c37c41c7801e071a575c32715d5391e4e981a91419356632e87cb0e421e6c335854b1ab2224270ec5c3112238741c784ed090528fe25d84af17a9289e51383ff0156041451f4c018c4e300433147d981561f62718cb770222321a659c38f11211aae2a592f708b21aaa101c203095612dc6594e2d97d62582712c49b0a8a0422438c11110e2457270ec96123ba13049fe4de7a7be32524f0c4c128b9204e04b88128ddf27845454601895e31da262c11b23ae11443774395898a4b342268601180a0e541ff4939927227c26ecc9f309e631fa6e5c6370c722e226d4c0ed093644326c9c2710aed34c631c86351735099e18e85cb04ce05b2449cd311125227e2a6931c90a3214444f8dd91fe132f6336866b14c131866308c7a94bf18d452f4cada8b63242638d3e515ed31be5ba84ef16e131b6186836698d7026404b809b06a220fa634c9b109e22dd2633c9f709e6320a632cc0909e62732631ca8f09e22652630c4f313dd176620a85d898bf3aec9c78c2e830b06144c74be1895e2f8262ecb7109e626c262bca8b09e62652627c5c51529297e31b8639171521365628a4b1466297c4268a72977713d45dd4c4984ce098a61fc90729ad2eee30e8bba980b289c95e4c0395fe17146224c018a1e458434d4265828e143c13246098c12118a5fbc4f51fdd2f0e0eb913a909b08944264bbf8b8a27ca5dec66d0cd62baa5ddc6230a1e3fe402a4bb99e42491434b4b6785122d9a5b7c64f229a20d25b6c0a900110d0e1a185e30e89) (ReplayFast.packedGroup 6 0xb4e447951d0a2a246a0c2c59f030a13ec32a830d258e21440408a3d041a297c07686231cea11ec24d86571c021f2c7548a3a830b195418680050b9218b405087dd073615a40c282d30989194e8358e89043242da262c4c50ca6206c1e342d389f6395c21c843f120e0db20c2c5690fba13ec0028655061a172431680a109360cc452f86570f961c8439a82d31cea39846c982b7059203bc4c589a5131a06144d04e619cae14e421c85ef087e241c34e4e578bfa547438542d385a6194c107865b067e17f429c869c9c870f8c5134e359bfe25846e3c66d14c936fea098b95097a2daa691c0151a4636fc1e98dc682e729ac0b983b1112538c6340826a9c5f2f148998bc69c53005473e89609c3b06440574e098b5a50026f4c673151644cc76089988c1318243ca4dd7a2662c4a6c9c46d290508d6536924d013208d26accfb716d32da411a4d058b5a124a043c087293e1f6a661cc11181654545fd4cc18b8e2b4a65cc5c7145132c6a5c8ae2995f17dc783440988122582638c5ef05010b4603589491e0e0b42204c98108111c2e2f8870a98df193c8a691e298b746bc4634c598cfe17f421d85b294ff29f44c98a7f1c8a2a225dfc9491e0e28a248ecbbf13510cc6311857308da0cc22f6c79d0bda247262ac3791cc6084c73c470b8bde033448142478e16091a3d7c7af0db1308e2778b1098431ffc05f44498b96112260fc5db0b4e528260ec1cb0e09179e19f85e697c3172c04c82a905163122260c4c117c1306e4c584f1145d30068dd848493770cfc1a089bb25192ffe7ed8cb896f33374676849d198d2dde26084af154d2d962578b288ea31d4455c8aaf093a2a8a065c0cb0881250e8ab89428b7316e49cc4b5b93c60ffca0e80ab020a1392567c3b1159d2c866588cc3076231523ecc7d90e7e2fda430c4fb0a89022e4b4808a909319fc80d857300da242217ec64f05fa1d8434d47c190c221240004291a6ba4dc2108c2110f820a4258fc66d0cd62fd2581d11503ea1a6257cc0a5257a0fc426a41b983723d1c71a81231f312bd6582890295e718d464449d9963e3282358c6b113b206a45094aefa93e0602575d269194d276635889d895cb28141d88a1486970d2c1e24ad9895a436256ac11b078d1f6634f87d91151244e471891309c92b3e2a4858125aa1582566d4130bad29b6682826292d329b45668cc0910f25a44434acd8722327a536c39119011ac60d0819f1855104e358841294d7323c5b9832b1815180625d860094cf12bc2608c84947b17242b94a25872231e24c8c5710b65242e4c8890a93f3494c2a249df88ee03f20a9c1531bad1b767178e931d5a37a47398e551c7e1b740a8801293a721146eb83cf10c200044e981511e7527769ba8f81079e3e124ead3531c05274e7a683cf1e9d2566091812712b10e8e01083a293a33fa49768e1e912313fc1ce48518b92154c2b9415382a60854428405380a6500444842298452215a4e1ce63079a39824c8c9911cca0f6c84e499187ba0f5c7304975a3564b8c1b5494992924e0c72a821720bd2526844918120a1251672a907d07a641da491d3b9042a0f64839490b9216399a488d06507a641a2485d09f07b2429a42cc33f0d9d1fce733909f079e428a0b3c7f310b2059c7434891897e12b46674883a4864bec98c485790ae4342438ca4302222a6a362c4f50d8921669ad83cb1d05215e74483cf21b11bee37d8220909b3ca471f47c5873603e405247c398162fec7378c108f2312bc66c476d895e321a383cb050c9e13d428780551246108c1ff86c50d8300840a546ab8c9e0152352c44d01a60dfc274442d8d8210b448546938c6e4daa209c413250d1a26a6d8ff523950996a8386c5290e187c132429185221a622ebd39116fd174e2e18b768a6b31fc2778c948a1719b4a0944698c1a11a2255c5c512c1125e2e58eec8907437c2fd90b68893395c44b8945015d0c3e31088891f9a1a62040c6810cfe0202185cbb709562f5216ccc010c510afe3d58584825319ac8cd40d3889a53440864005800a034c09484af171904a600284c1097612bc0698639093619546668caf098a19643e5872109360c2c78f80ed078d04862d68b6481a7001406984af16e5034e15f80d3000a048425d84af0c7219643e587350891048600284bb01a60afc31c8af30cb21f2c390812081a7001416c8129129216b406942d981a6001426084c3095e308431c8bff1cd603b471440d385b213ec00284c3095e0afc33580d31606244462d40d3800a0b642578c870c720ae406942d9892e001215fc2bf000a0c3c25784bb0c720b644fc430f861e001426184af057e18e424d86590f961c8424185ad1e962772241c4fb0c7219643e587210ba64bdc1c792f509050c3e00284c1057e18e432c87cb0e423d2c4f642d98572208215fc005061e142c29a41298c7219643e4872b057e0c9c16c812912e914d625d84af0c7219643ea874f0f921cac3e5872105721c1c78f8125025e0b6c1ae82131535142e00286390cb21f2c39083210c5e13fc28585cd28ee130426184af18b2126c97a92b48a1700142858497898212bc31c86590f961c843cd866b0936332c78f80ed1c390c3e0028655183e52b415c8005098612bc31c86550bae0c3c24b450b8c5e0b5224bc005098212bc610430f9846034e32c87cb0cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c8098c77190631e458589e8873f4f0c15886590f921f2c3bc92af081217341cf844522660e3c2b985472882407a1cfcc850fbe27aa158d3c3008e0ac432c87c92216126c27a88bf28e228fc29b88028563102415893c30b9a011c1cf85732036151c09d848320262f143578c828907195c3e49013203e1abc2498463888a51021cfc2b10d024f0c32b87d50e9e011c1cf848318ca319c2318bc489070e3c15886812786195c3ea874f0f961de402390131c5e320c231c4090fd247b428082970a823f1ca918fe0873f4f0c1cf8c651bb224e463384f30ba251444de439f871e195c3e587790e6a118c8999013088618442418493073e04eca8842b188122d042e68b67056216b42b98f430caa011c2d6831109a6529c42b8a7e8927161c50542b1881217345a08493056249f47da449384d62bbc93e43df97aa2edc5ec8a5907620de41ef4483a57e26fa204c65509264abc268810909061024262c0ff0cd647846a444938b92011c31683231509120e339939527fd0da6056918486c30de462a8e508663188c82742ab8caa0422023c5ad008d0a8e418854481c7301495e92cd06fe289a023c88d011e038c381804681c7038c102c655092503f627e831f101d038e2cf8047055e011c0478703008e172431680fd09da32d407140fd854638b2071c047011e038c10282ab052e19541b484d501f90a8e9fb8633054503f68c480fc855717241b288c8840b038c27d80470b9218b465a808f008e038c1028369040a13ec15586a524ea0be410585fb003e2d8c0a542a3a1e60a8a102c365040903f686c8e8906620f4c24140e3808e0abc02380c7011e03f426287030caa038c26b80ff0b9215cc12a952b24ea1d4c9e1861c81c7023c02380fd098a1c0c07f80c70c5a19542e48b41055615cc10585fb01c654ac65a927509da0d8230ec6570f961c845f592af13520e9c943436986d219fc2b9825501c5131632a80fd011e28f430e804706c618b43118b070c4a0c0c93a80c701fe131426b87532a1217ec36e83311216248c4ca44c58caa03f40478a3d0c3a011c1b1862d0c462c1c312830324ea03fc1b280c7258e17c42fd84ed0e8a0d8626985430ea62474921896b0502279a07ec36101fa0e3c023865509ae023c0638703098a1d4c93a94f685470e9c15144c597d64abc20484c5135232c44d393f6873f37b434f84e486c31c54898839f008e023c155820b0e161a041b082f90bf61d842a04715808e0d94385c62d0b922a12381c5f1106d128e1cf8850808f167c023429f9c860292119c651038608c488a84a3015a24b2023c047096e023c119831d053e173418e826b1cfe003c42891a51f8e52ea040ca3d16b2020228dc51b0b3244da14fc33d06d508ce119950f008e195414f4331980638a214fc4d5180908ce0478707008e172427d8655053e0cc41198a3d0902154451342338caa1724023829f066208cc4ef93c30cae1f2488585c9010e13eca8786a51faa49d428085390bfa173c8bd870b0e0625646dc470b965e2d0c7688b0e846708cc118801f015202b40a595071bd90e9e65885c529822a52151c9a92a3632c214fc04709f6151421c9507180908162e48ec4808f011c047865509260cf405f4047840a011a0d9d4890ec20be2023c5c90caa011c04784d706a62d04119829f03660d0c41b87dd0eca0224105801112920e9c140899314fa1f7c540429f86a6021c0d9c0ff1e0e1dbc0008f631ede3dcc0d9826f016e0a8c38a91b523d647ba023c88f0b921c2c2b98553008e0c74a7540478e16195404785730aa608cc07f8047001a0224269829f0686082c5df40478e16023c2b986250aa6011c1a1833d041631ba023c0ff0ae615442a98087008e0094415888712d6251a385c70b111f0c7c090470b8b920e7c385831d1ab2098a385c39f011e19543ee888f068620dc582822f0416134c168870a911f1f7407e839f04660a7e1a9865509a63c1c3b78f731c0a3d8c7b780bd04320a7c8f48a38911b130c68145b5867a0da2262cc570cba38d43e587791bd112de18f8cea811f023ca728004840b2d0473f41858caa3412090c5c90c5a51da047c08f02422dc42d68185011e312a0c2c08f02422d0425b82050b3e00140c28996840b167c0478121170208120c2c2af041a19540c244b7811e04845458bc3162104862da84a1096e131409045b5811e131462e888d01ea26c2262c639057219643e587211bb603d42cf808f168208340028655132a4f944d482af030912f62d68970811f16b40474185861a39d2047c08f02860012047c185098a167c04784bd123616d42ff86350c7231a46df45b58cb21f2c39093e527d631a430591dc897b00142e4808f097a19743e585b5135213c477e912d119116d60c28b14897b023c26281850cba45dc447408f8b3e13140c2808f097a130c49f44bd8b6a12f460145b596ea324c93093e4811f300c262865d0f961c844c687d10f56167c58c8ad30c6a07f4589808f076216142da8b1a931b4f94a608b4c92372c5425e80151cfa504c568488f83ae4f946349290898b06142cf917f18c6131465e91dc898b313c51441858b5a0612169c54d2411061627d8005104e167c0c280050caa172431684fb01420c3465a85fb0a82151416987572486126ca0486570f961c845fc80ed1bd63c7c70081671695) (ReplayFast.packedGroup 6 0x2dba03fc32100fd0ab6279870e854718f4156428b8d82482a078c3cf1b6d02e614580b901e209f641b833d0be202fa078c007051602e432a80f10b960abc98f8e9706160d0419f89030d9e26ec32685b281e30a2c15180b901e2178418f8655102609f218acacd12c10a8e14580b905460d04050831f0caa0c543268ed504f90c560038c9d062a0f7e47785a314510c561458a5f000e02e427c82a306820c94050831f062a04ec1d7851723e622b21d7d2f90d2d0c5632c82b18f9619c45e542a38142195418586990c2a0c7c40984f90bd909f618688ac818f152c1d792f6817302e414580c7040b0cf424240c78caa53c405cc28b000e0f7c05c80c71dbe32741028c63197a168c4c08a32840b327447740c7851602e419e90da817302e41ef8007040a06c463180c6840b0a8c47740c78b46288c2858a20817302841458655097602e410283df018e0c9413e81e128aa1c64562427d944628845168ecd0629081615c82bb1475031e050848281730284145865509760f7c0ee80a109060a2c32a8007068202842d980b90bc21e741868204817310ec1e48f410682028415880c706c61e7482690151e0a41bc8348513009e09f403180b9086a41b2158cc59061a0ac2241c6550516001c24185f1061a0db2241c69d0a2614543ce8c5918d90a8e15191d319810f7e145800709060f7c76f8a91276a32743d991dd0cea181431a872927d62ce21efc00709064ed41ef81b114ba142c52443df800e372c00383de89070a2c38386550516028424184bb8bce1794398889d0bb60d04418830d1209120e0038a911a620f7e1ef848303ae1db48a74483935a2d94a8d43df95ce2d445808bc285170a2c54c80071942408c47743af871e4f8a145c48307be249c25d83df0906249c1ef84830b960a2c15780070caa2fcc1d7808109a2124e6908da1043235e21d7c63314ba0ebc54f448389260f7c0038483028614da241c143090514de8ea87cb0e4214dc2a38a572a4226522a3c95503ba3fcc7d489bc872b13ec22683951c861f6414f449387be0c742e584931d8a12ee3198537097603cc1d7910d03ba295a29bcbc512aa2a2a250c8ef18ae37fa249c3df0b960c740038ec5090731844a791e9138220945eb4403a502237a19dc30d03d50a2e0b682af063a100c05f832505160cec71184490a0210e442044038caa53c21efc00707be100c4ec85a311de28e2201c3df11a628a44aa8ae287bf001c6508007162e47543e58721000e2a44a608bca874f17dc45b439f801e25d2198ce4b079e419218ac98b1e962882185c31f18d90bee6a88cac85630d9c7a08e748547112c6604231944a3242102ce75041e1d9c1478c5906cd07964a781e10edd06c665c8a90826f0b141c5412183ba023e0f08a3281030c7c9ab404786161284a1640078b3e16b404781210102001c0238655040a249c4b8892716820c8411b85c90c9e0b3c2ad8b6709ae0c4474494a720d642540158705036242c40f281372389081604781210c9e001c1028ceb080622ec3e289091092272c1cb88b2840b195409085c9011e193c00380470c5a4d5c10285730926406a102c081008e001c32a8121011e193c76a950712e219741c787c9099a18b42e49357068608c4151834505621a5410285350fce1bbc83d86350a9a075c5718c2323d6510422d8b22840b011c090808f068602045a0864f1daa0e3c1518325041619544b8865d0faa1d3c1e284cd040a0a5c2fd83591a46120c4b042b189f20ccc27385ef0be223fa151cb410242023c1a1820b0c9e3b541e287450b9e17c4040865512e219743e587b1040a19cc29a87e71fb2153434985bb178e08946118b26840b020432a89710cba1f443b187cb0ef21c84102866d12c24ffc1d38dd6840b32c41cf83de8243081400340818b5a0ac40478b050c9e001c1a180810936245c1514081800e0ac40478655008e0cc432e87cb0e6a0484040834309fa52ac58283110a6e006c00c950b04160beca038e75056e0c9442a8873062914de1cb839b0c9e0d0c582862d054622cc23685368663023c1588b050c9e001c023862d0caa0d0ca8b84d30546002c00e80931f6624c419842a389fa0a8c45c42b1830a001e15886550b5a001c26a80e2800f001c383808e8a6f15a43144235807608d206cc7d50e9e1f4c3c98c95182603644f94007800e16b44464007800e4f0c32b87cb0e422f4c40c89f6800f4f0c32b87d50e9e1f2488587d10f561f2c39a87210b5a011c29b82b10b92011c0478655000e3b14040c311010114de2a387c30a6e161c4b1868913d9161e5e492171fd5151e60989f3192a415c5e74007a7860ac41cb838f0b5a011c0034537978e1a244f5400789f6195c3e887ab0ec6034c09d80070a6e1abc5e38bcd1cde2ed229bccc314d1001e32b87d50e9e1f4c36d87cb0e4214dc3578a61000e271229bcbb12a36275a249c9350661120e91e8af086630c441984409895e23921cfc7790c110ac61cf808f0562102463b84a70e0e31e2204c2b1073e023c3278047202619743e987d50f261d3c38389e901b231e21cfc2b1011e0e7c38392ac873f0e7c2508bc708121ca43ea8af30cb11026a9089ea873f10242e6901f0cba1f2c3e48779073e18dc2229133071e15cc2a39440873f4afc4f542b18caa0ac425e93c3008e0ac432c87d30f26)) (q (ReplayFast.packedGroup 6 0x4254377812d1ece355c06d80bb211e01d480085d900ee03fc22b8477211a0c6c1b880fb00763c240a8803280ef064c06d811b11321ae203ac9351aad004e09990950dde425c0968f671aae036c05d8d810c4e188431281831e12009c18982cf05de0b0484580a3211a0cd4009908f036a2db43f7909702fe02ec0a8908b004e425c025830f00ea420413c814080eb018c1178889046e426403a827f2365004e06d8d81023224d404e900102a201dc84883850d66448c20684a1209a22240099080866b036c051908d004e0f2418d83d92246424c91c909107c6053403b4313825a3d9c8eb8d56861f21d4845802700c6425c0258077248e42443ad8f3d2362420413f83352131060e377812d1ece355c44791d7031a00ec06d82c1061e03ea0a0c31300ca05040c186df0921223e6ab80e502311bbe80e86ef1cb922361f8921a90eb028c84647ef926a4002377cd57025a48047b345d99aae04b48878f668a6b191c98c924f0d3113be0eb87ee83f307840fc92d885f70bec2ec88750dde14d412484ee8bb313b495794e70bb232b2443c2252475176617d81e10a6a40e427742fb89de176444382fb0f95221e85682ab0cb90bee39090ad2392073c00382fa90eb543460644ef979213bc5e24873832a16622ecc5d9255e21b627692c48d7f03bc4cb415d89e203bc7a581a102b911a63bf846887f3429c86082171d59084e109894886e72a5c0eb8b1c80ef0dcc1fc86bf00ed21961e49189078621dc010811b13a1215e3328fe490ab003c92f48499092215471e83d11c7d21561e983d5208d21268208e3b07ba410a418d3cd1582075c59e482b8cea4e6c8ee482585720caca1d48218352522a40cd3e50532254225ac4ef01e612d44b790a88a4314844b148138ef21c84436855d89e61572407c5c512a5092614c824890131f2c0e793228493075c124919529811b1e4a288f907ba0f4472846898e9e1ca439d8688804b07a40f3802486f31b1c3b98378900b283c0d487e9a74a3b640eb8af68fcf011401f8aba87bf156c64e83de8fbf249c0f6476785b20012381c1dd17bd127e37b8e2a8913078415d893a849b09340f643bb8132025c1a342038406127a1bcc3cb0775084e38183790ece084c62a84891c211d9e72884891c1d0de61bc8219042e3e9a01ad4f7175e1d9c7cf80348ecf2ebc4048df087130e245dc47038ece12247d588751c251bde9038a5088331bdc20c87028fb30e2c90541259bf604c40928e16874700341d147c5813249423e1c2810cc215e23e0cf1520ee08fc85f476798aa416a3b2cf410cb64552398cf511c7a048c7d04719a4864bec34b471580a61354358903286630cc4831470f85864522385c64f067a06cc41a45e78c3e179a0dad08f0822425a027c04f03691c0e212854086ef0c941bb46dd90ee0f1497d8f12836b06d413b89aa8d835364a5791548d5f1f043a983cd10891a964ae87bb20f1154e2e6855303ce15ca301c3e31e690956327862d0ad2180a0e3c5c904aa071c1054387a4861acc1e1838709c51a7e32588648d27075c1564671889a18bc9d88f228c070e6c23683970c0515fe328857e82bb451c0ae463d943a03d46634635964a03d44d746338b8e4c0a2dac31d0b69184e0ee8612894f189c16082c3118211f425380fa8c3b19a46e3461383c228d21dcc64b0c560ee417c42fd803e0b0417e460993ba27522acc0090ab20462302c67f06dd17b60f08ace8bcf188c313891e8bcb171c0f091788bb3308c58a45bb991a0ec465145878582007c3279183068115fe99e80db24d90bee17d86ee8a97350467f8d3d0fc234fa2a3c3911811129e5438502827b04f45ff44a187d6167222fc3bf24721094420445d818a02f474340f181e236f219dc0231d41043e8e5810f06f50b6632a82d9055e0cec06c42d98ab608d60f680b8841303d44d0420783ba268206cc55b000a030432a94f103d9030600380c113de321c22e8bca818f08d455d40c1818e117c06088ef01b219b410385471bcd081e8ee86371519036683a8bcf179219ac4a68bc68183031c2a580b90b860304654864f191632544e784a701b103062e385c3018e02e406091d50f961c843ea874f0e6a18cc10486890576081c60642098ce62ea45e481a50afe2f1a063c0c708be152c10489f717a60aeca3e88208413193c16c40c788be02e48ea87cb0faa1c8439a874f0b0e47543ea874f0f961cd439087c90c66031c250868904122f3a063c9f3018e26f22c3c5c3182627cc3448bce89432ea407791e888bf128495785870cd6170c4bd896111de14dc22f8a8a8b0f27cc63f87df192912862a584a10b0e1c1c63345878942152c2c3870713ed161e2c388ef0a6e03d454545878b8631fc7228c8a8943161c33984a08b0f47543e587790e4237fc2e18c7f13e6157607a82cd0aba477a060d1d50faa1d3c3e58721139a26f48f694cd1fc225548e480c12251151e071849b0cba47ac3e580ed0f36151a104ce4304110b66317844d17760b622a5c0b90009151e65980a4882703d420945379e5617fc3058dda8a2b0aec156451388fa2304402847a8a1703cc309430f89f2244a0e4c1c9061d034e27b80d2897701b4490435788420d5a0bac32102e9120e13f85d8841313dc10443fb86e60fea121c673048510d62f0883e84cf0abc1334341867a) (ReplayFast.packedGroup 6 0x126c95e92cd01da035407b8025095e47a45f140f78f220e6420440d589364b341c792bd01da19cc3b380d5095e35742dd8a67089a22ec24d84c319b630f407b81ee8b77126c0718a670b76009463045bb94ce005c33980c11bb2319c0e78de48b73240c0578699050a17f22cdc39d0d46166a2dac0f31dc915fe2e581ec8aa347245e445338532017c0d482210dfa458a298c2b922da3c7a287c5490bc914262e385ec89eb50141ff41ef89f618bc32881ee897703b429b444b8a92112c0ee9330894f1994832448781ea11a60ee82cd081e11a4393446ba2361fac33a8297039e1cec3fa826288c312fc25c8c7888ab03cc35f444981de27a21b2c36513f1107602183e301f64f142b480de883316c453d4417a64e2f221f3c5af14f50ede0d4852080f3069407a86d10f021d3c375872906ba0d6c7b4807905990b4631b889a81cb03942bf406f80de0b421d7c3210891024e0498c6a848313c411f824127ad055e07784f102ad0e5643290d8870f16ac54f43858ba21ea2199cce917310a7e8a78bc885171dc487f816c84ff11cc1ce4265860a16d212ec9111c9507be2538628838f121c4629504830b4b349ec80a48307444c8e4415383ae444c9f5414b839e030209ccf7b0cca3e2a02ac1dd053234a437d404798f20bec2854017a1d6005c2f794ca802f13d428780550c3e138c98c94cb0272011c00b83f31152134a09cc50f09ea105c20e8460808f011ca6581392996143c27a861f09c60f8c9054047a996143c27a814b0c3e191c32784e30cc611ac359841702c23a7c3f683ff02a6060c01280468307143c30f846b267e2172023c0470a1e1a741998285051e172c0f7827e82a714cc81d414ba99604e602a841d0272143c34d814b031e12ea0a5d4cb00aa107436240d992ba03644a74047804a17e41ca84f50bf2011ca65410389ce0ebc229842307fd03ae39793c4813f46ec1b54047887210ec28786c5008e063c60c84d3002d011e14580ea804b06142d585ad004a005c14f84d2804b00942d5859f008e328c1f3809f030a27d40818ca7195630546468bd11cde1a243d641038b56011c31681850b5a27d427a819d190242841b98c8d0a2a2f4204fc5ab008e16b46234025808e16ac2d68c47008e16ac2cf85bb0049021e3448674804b011c2d58cab008e16ac65385ab0b3e16b427a8387030a18b42e48a85004a0c747218311205e0edc7bc40258b3e011c2d58ca307ce15342e885810f561fc43d387b109ea00949f985b8804b011c2d5818513ea167c02385ab0b5a189c27a862d0c3e1064012862308a611340438fb30b9215cc01f809f008606140a984df0a7e126c9f9838f227e110ca0f8550813f188c229844d1f6617242b9803f00862d0431384f50b5a18b430f841908aa167c2d58185008e2a14876815309be052c2a080a90bf63cda043c44d030a18b427a8e0b010e097498340878b5616b422684d30ae2189c27a85ad0c5a187c20c80470b56061429f84df188e274c4fa40258c4e13d42d6862d0c3e1064226845308aa188c2cf80470b5606142e481c70b6e2bbc2fe843904ca14fc28884df1162027c0128087030615c40818531188d060e2e481850b3e188c22a8453089a071c2db85fd08722bbc27a82650a7e1444458809f004a021c26f85010b56011c65183e70b5a3ecc2b980431f1a1d4c0c140258b9200945a090831f8e15ca132c59f089a071c2e485b70bfa16ac75c4185830a080e2d58d04830b17243168a85063e445c27a94cb0a1e4cfc21c88bd04c9011e31685c9150a011c18f8005030a532c99f86ab087e2bd20c2c185008f001c0e7862d0b922a1436b859f0b5a080c18e80050e0e4f0c32c87cb0e4247245e28047203d080e2d6859f0dae1ae400381cf0caa49fc8c386df17ee110c2e285010a1e4f0c1c2804723fe080a1c2c657070a1f246338939221614222e2c4f50dae16b432a94de870b1bbc4b583bd0b8a0e12377c6570f961de4390949908ca453c4e446df89ea507490585408daf113436b8e431f7d1b5e2b880068d731ae436b829fa996143c7ea87ed053d1b5e35c844d000e073c2cf857127864b3c6d48fbe8d73195427a86d70876389435c46d798a61ae600381cf0cba1f2c3908ef123924042357d1c91789188607a8ee48bb347dc18645b78b3e48b45a094ae8aff0b8408d45519e723202298c6af13e9071e14181c689432f046398b0d151212462a6880e881b39b4855821920a90f9e31d864119bd0c6e2a8857282a7054c18d8844876f04b47424183800e15cc651913f141228041c78183115d05de0bb8e80870b2c6c2e88b18866b4a0c003431b99462abc1d88a8886270854298430f907628840f08a4885eb4f4c56181d7167d0bbe4188d6c84ff001418488311cea0cc4544427985ea016a0a2d1d7028905c60b885b70e0108be0d28ef90cba0c9485d87d282bf00ec06e815f01f506d60fe8012830728241d889e4827b04f45bc417f9d1a085c85c4151a4e23a32073d10f0232039c23f414187ca462209cc50f00aa0a4c34d40bb946e2b24531883129f9028e7ad8f71043237e204ec4290d2a535a03bc44109f60e72009c013203901d606d80a280671b5c09c40139cba04b40998d571ece425406d86ef212e004c019811b023215fc055921f0d660f14846909107ce0edc84940338266))) (q (q (ReplayFast.packedGroup 6 0x21541f187bd0362130432281111f5e16c453d808f1c3e15d402e8155109628c415c81351e3e283c0ea871f09f61cac0cc82da82ab45c4097808308fa475c1f3885507c61ef40d884c102223ebc07685b114f6023c70f805d0aea19147d181a103c2283c43784fb05723c7c0e981550333028c53d847d025e3e8ca348199077e215c1d687e31bc609ec7e283631fad06c607685a10b5e29ec52081b1152512de1f383e3144e020a23ec3e71329106617d8135110a31e2041c12f22e20f9c20c808318ae21a43c0872908aa3c7c520409fa2e2046c04f878a8107115407f899710e23cb408d811d0f1600340414419883204ba1f3c12f07ce1066256841887cf11f425b847d0b4204bc8b88a4115262a2c07981b107cd11f618f812f22e211f4a1391d7028a517c2768a57264e2a2a23ec47d0abe130c29389270a61157e54881ed145207847d745318202388454545278b4a2a4c260812f22e2149c54580f303621062293c0f92579023e0d8808f1579130e8b8816b08fa0c7c932801f001a008447b880d1fba16c4351416b823630040b544c1a2e229020b5c00d02d511f609791710222290220ec1f52a1202fa187c1ed1e5a3d8c088830e825f04bc5464399a65a4eda097c5a50b6204ba04fc11b013e003467b41bd83ba075c58b4113837a09aa000c00103da0e647b18f611eba044c7af4399860220ec0fe884286ef15bc2bf432d8786462479a412f987a32241bb917100be0cb41cc81fd01da45c4097820d003e046c01a412f9cce04bc719439981de26ca196cc3d00be32241bb80a322e20cb423e83e307862154106839903fa26cc5c384bf034238fa1cccc3d0c560e64330841c88fb017c3158e05097e19845c381fd1bea1b3401a432d987a017c644837722e211f407f8e0509722df432181fd0a6237d43b28c17065a2f5223ecc8922e211f42608ad703ae0b340128725274e2e22260c4fb22e22e3426182cd0e4a1e7c36c84c0898713ec8b881dd0983209c5c4447d89f6322420482b9187a017c0fe87f7004a03da201c1a121910dde1bb85a5191103de0ee80f686fb3d04610426184d6100c13043778b6215d41be837706fa45c42ba8023041a30f48c48877121607f45b94377814645c461e831f0c5611f4a738377073a4af433080ea88fb45c4011820d09fe13f4626847d097716ac1ce447d850216ac2fd833b12910df62ba8c3d078613e418f862b29ce0ddc1ce93c525790dde12f828085170c7c8b884fd02de4b8401a41b182220ec425688651fca475c7c340a3836216c414580a3259a3132145c37706fa16ac0d8828b03ba3df483592cd072b1f94975437d8b6206c4333861f119629ec1be84b9095a12fc54d92cf154d0df611488771d550dde2d585b106ee232c8b88c4106fa292455483b1095a04441ca437d8b5616c462081b106ee0a2c333861f119612ec1be92cf273e03fc23e88771e4d12ee2d585b118820ddc465911f22e212ec5c48b9f17260ec428284ad21b2490c87044bb8b6206c41bb86670c3e232c8b881fd0982004c62683670d0211ea0d8c5ab036216c462088cb23120ddc9cf847d83da11f45548a79165111f61d88ad883634e7c46585b1231245c40d883770a92156c1c7828b0cce18c40f6830f0ac61e643d187a50e52378423e44af8c662b4223ecb4b14762d3c36383b10bf616149a58e5088130c746d941b185720ddc2a4838f05160b2420787250f3e157c2ad939f03610e663f989c307b60f5484d43778b56199c30f80a30732102414588cb223e45c41bb823703da11f45d08cf105ea0ae42e38d6f038111f63198c9a881313b423d82fa86ef232c1bb939f14650dde051828b1196447c8b8840917162e845cd8b9515b607745a98de10e3e442c1bb868c8813028c14588cb0812077481387250f3e1b64673840903ba11f425488cb191111f683587e505163df402083990cce187c86544098732028c14588cb259a386452a439981460a2c4659171071e4e7c2d885ab081207b41cc8b3916562c2451981dd094a41aa1ccc5ab071e0a2c465917107324e7c2d581ed22e2232c14580a3071e10242d881d71cd2310483584a519a50e665258399157910265ca8ce116660e6615c81e10e390cde2d8839c8147199c30f80a309f60df42d885ab0a25028e9cf837d01fe16ac0f685b1051645c405185fb0a861d5c1e340a386da028c8dd859a85170e6414588cb01e631f2145c28b119645c40798337073212ec54d43998b5616c433380ed0c3e45c41cc43378cce03b430f9171081211fc2d885ab066d1026204814d01e60a2c4659171095e004c0fe86be8813232c8b884af08fa1024145801303fa2652204c0f30516199c076861f119645c418f837d28be31e42828367002607f443884a9081111f6079828b0cce03b430f911f08fa0df4a2f8c79154a12a4260447d81e60a2c33380ed0c3e232c88f91711406269423e81fd0d02004c1b3cf410ffe0d9a260c8cb22e207f400987710ffe194a25dc1fd002612be7a087ff06d9102629390e0851716ac2d880ed0cce187c8b8828b073311fc19bc73f15a90a2e8b880f316e107be8b885a5055e0a2c4a440f783ae2ca206ac0d501ee38244f040f781aa00943b640d5895e322c06a84c105764c3c0ee8b7681ab170c30080d5093625ec1c784bb066d03563008a67002e) (ReplayFast.packedGroup 6 0x2c741128bd0861f00942d9415d8aea3d040ae42fd83ae53f2148c5c70c1d0a2e14c83b120b509ee320850884d719940b34261888252d4771425380024bba127c6651d49091e2638000847f0b3433987250f3e484a11ec33d060a16a4323869b05fa1b040d9423b81e625ba0ffc1ff047a08fc6c841ff9ad208ec6b541f192561be411e905883df50c407f41d594962b1c5558ab5022207fc28286110f09074e0ee8cf28387145c28c879c834f069c16641b18c9e2dea0aecb8f036a2aba0adc41b1c39039618880ff0d620392033ce4301fd01962478c3c80c7056c031815d0f96196431b806500ce238443381b112bd063e2b8818482b7056c0c7806283630774738418f8b3e495c49b415d8e6a074a0adc8d503aa1f2a0acc0ff0c5e206a0abc0d50cb9018e0ae806302ae23d2031c157002e2f244a0864700c6055c0ad84f111c223340ac86e5095242a2031c15700c620720abc063031e4acc0ab80f3105d055e031815d02ae063c42392b301da4aac39a80171072250432392bd0936070c854418f81de4aca0abc06302b601940d88157104505760ad88fb11aa0ca403186ad1051018e4a0815b02ba018a058c0f3104901a60798c7880c7063c03481c100ca019c03180b106320ca439a874906b253340f78299035222520f7d16b10d502c6032806701622282031c1c1179221f4031806710a606a414c81d7048e458a0c7c1c110fe23340328067031d075639a92aa831f39c40eb885a816352cc43c4069838218ac3238069280a063c0588c191606075409b83fe83ab0194033900505ca3e4a058c18f00d20704032806703aa1d040f784dd0162401471391550e82178c8fc806700ca400c805862b0b4a0bac3598fff200e085c2d883d314f507be0c781c100d2075434a94050c8e13e41c684dd0c560194033862903de0b7480241ef80ce019480682c50de63ffc72d89370d6615f480341d58c8e2c0a0c7c64703822c0c03481ef09c25014323862b00c6019c60c9529031e0d1c78582dd07160ffa034c1c10c8e0194034806703aa2c0c80441d5838207540f7c62b02c60594384868283ab191c034806300ce2c0c78641d3a55623520aec4fd258a16c40f781d302ba075412981f1049e238425688d084a721f495980ed2595093e0f885a511a223840328063126e0d2c1d88f1502c6403a0f8c06500ce39c40f081d7004a21ba0f7c4c703aa057607992b310fa00940ae41d580ca019c44588db1ce2075c431415d80c6019c079870d2566239a0adc15b02ba075418f81d283ab07540328063105224a44a18fe683ab056c0ae8001098e20bc07792b311b5074e384948c82bb056c0e98987257605743db41d3804a25f20aec73b255623c20adc15b02ba25020e6cec7000105760e6806900ce05744bb8bc912e64aac39c87b50b7e4aec49b85a112d90576034806702ba207447684f10b7a16ac473415d82ba4a3c0e1c4f1105105762d580011d8e32720adc92f1282056c11b81cd03a605740ea81ef01fe019c45380ef060a1c2c0e18f6c83df18ac22688a7106e0c143858587245507560ad81cd03a601940ab415d83a6018c0ae41d3903a4aac15d8737228a4fac40541cd8c560c7c384935682b71c24315808102b6204418e82651192205c417881d204a457c955415b80ca056c27b90bd10fa055e371815682b713c4032806301de056c373877b228a000424d8f1f0592184423288b504ca222a0e0c4f9258906c6486801712010686291851f1005066619c873c82e30a44398416b8e8609aa0aac309028b328c54b81b516f504be33e8a6d0cfa2da455d411da75e07c207cca771346069455c40e592ba3d22071c4bf10f5028e1898150813f082c98588508113128465140838cea070439482bb059a298c0eb8aec80bb47d41b740319a861a0a000c5a50b56020c19b8083013e45c4000803101f245c4097809f000200c42d888770f8a083c02e85fb042500c608e85b12851000604f808305f6017409780a322e218ac2d880e325c2475c072811b02d630043e1801f001a00840aa8089006208341e1800081c716c404180e301f31f94975803481c7028c330812f013e020c626805d22e218ac0f780e305023acc1e140e3989a0bec62081dd1f5e395408883f7024612ba041c5a502e2038c04190af1bbe03e418f92650a0645c41be81cd116e113c30f812f09fe051402e841d049e094c109836b17720982041c0e3010615b445b4083a2e2066407180830b520df2041d171033223cc04141998b4a05c40719171025e0c7c27f814500ba05041d3821282e305c4071856f116d05c63ef80e28203283c0d08300813f040404f84fb0b62009409ac44d0a25040618f862b013e13ec12f8eca813f04d427e9171014604bc04f831f0b623b2c02e862b051640ec54e836508be05c406e92eb02020e7c1094135814645c409a86d50eae027c2a186810bf60daa0aac0ff0dda0554628888516d5055602f84ad1c0904d607f8034813f1d5c29f408f8c56191c1c440838b4a083202ec083025e01742568a7b095239dc547405d896e017418e847d07ce027c01a405d88fa020c1f3812f22e20174047813501de0c3c2d085af149629ec1968e38826b45c409783e7010611f402e808f022203bc796408fa84e046c3c587dd08fd017623e808307ce04bc8b880ed23ae)) (q (ReplayFast.packedGroup 6 0x39631380e9058a534206bc92b03e23c0c78840c7a2721972050c69b08521a62040ca0f0aa101f6040807d018e02840a180d70d1e07cc06040d781aa0284040883705b2372c0a1801701ae283c14f40d7810220dc16c80c7002e4ed403e8081106e0b646e586570fa61e4c05088bb03861404296842b0bfa1ecc3af40a1818e01f42808081002e0bec06081cf0142081416c8dcb17e60a7c32b87d3090a1e4c34a857a818f0c7c32a8dd3063e49940e1807c8143020411a407d906a0b64040801700fa04ec08680f905f603040e78b5d173a26dc2eb8b7f0ba6104a03ec0a1010220d416c87b3002e01f430a863101aa031c06093b5039e035c94340c789f2067203ec0a1106a0b6404080170d361a5c19280c70bc2238c27c832505b20204483807d1b5a03b476d8b510c720ae432c87cb0e42220416540c781824ed406381cf01af2d742e98b9c818f1ecc33a873b28260dec5a840a181ca005c040883505b21ecc64e80c7290e028407c81470276227469881030b9e256c211843501ae0ffc3488bb3058a272c5bf82fb2825040e040883501ca03e409d82d90d3a035419282b10cad03e627c810309c90396040838a81af33845988ce317920aec44f40c7889a0bec18a40818c5a001c063856f0101031e06380170caa134406380f901ae039400340d7818e03e400b801d01ad03e600b82aa81af131406b40e5839e3bc206bc2fb0ede12ac8f040c789ee209c1d9409f8c82118a035c01d013e00140ab87cb0e4201ac0e791c901ae193c2b581e703d218b446b93ef1229027e88b806b004a00742cf85ab013e2f4401285ab003a305464b80250b56007435885ab00d6073c8e487270f260aec06b8025277616b4391832523c63234280852f094a311a04fcca3039e1dc41848013013e031c5bd40d7804a00742d5820300d615c40e7859f01ca328ca6e87210e922f446558c9701f2035c60a40f9943a415c61b40e5839e32943e587212392061406a839e812302442fe40d78c760e12063c1fd057229dc67c8a62813f051407c406ba22e16ac0038025192e16ac00385ad188e16ac003809f00d6031c64691e30a021d142e780252776167c651801d0762129406b878d0d6214ba063c5ab000e32ac01285ab000e325c2d58007003a00943588c15191a14845e8406b804a00742d58007182a1ac401285ab000e0c94035835b192e32343a3910b0d1a32aa035c5ab000e16b462380c7013e193c2e680e5050a04bc513859f0b56001c65190ed191a0ec434080c70b5a173407282850786027c0ae816b00da01aa0b5c39b04aa3b72035c06b108905760638569013e193c07282c1139504be1cd85cd0c5a4b1c0978a6d08de072a063c5ad0b9a039401285ab0aa628f431184d508f611fc34080c681cb00942d58007003a039204fc5ab003a0c2404f414599460ccc0fe8b5f034a26e204fc5cd004a167c2d687d7000e16ac2cf814481333124444800f234a05aa04bc28d1d3a17a200ec5ad222e1734316831d0d0600741578097118e099c04c859f29a5025e18e8143222e12145f0809681330abc62d816c803b00742d594f0812f53a48d084a28113249c0aa406f909e087200ec2050015006e0f0829080331914088872b0f064574a108494801716ac0ae8343004a193c0aa85c90b5a25c42cf81930016006418d801b261649fc1a0809b012d006e012834302aa16b44b8859f001600640c9864f0e3218b400d806f067a20dc2f7801d0ad200242db830280df064c0058025068605542d689710b3e00642e480990635007604f8281129229ea00dc5c90636026c3ce80988033006c00c923504160d04a85806e8017193c31281930b92002c18d809b003a1e7404b401d8b5a193c012859f0e3200742b8822914f618b431381cf02aa25c41a1805b29c60b743a2828b011108a63278c7104520b7434c401d8b92064c01281550b5a25c431386250c5a167c327834300b6002c18d800701322a5c159894880170554005801d246a3eca18dc3430c9e02bc36787fd2a01064e1a2851923c50576012815509a1025e2cf81550b9200942d685ab0e3213344b88097088216e428c869b068a064c00283091fa2328c63a815c812f05542d680250b56133404b809924fe0c6a044c5cf18e2022218dd2eb02320c441e3428b82aa16b401285ab12e20bec0ab87cb0e42440c1d3866f2521026604c81550b5a00942d5859f1682001c1058a9712e2133418894a6850b0e5c18d41558b5a055433885c907660a142d58025000e15cc311940306221c52142c3b3166e16ac1428347051652a43ee428b8b3e172436e8991000e00946238ca3163a2a5c20e8c2b199e075c145441d991a0ec425287c0868f16ac01284d4850b16ac0aa83b30b9200942d685f1166e542c8ce8699050a13dc22688c909d20c8c76b834728060954a2f41558766193432786470b9216b436e8309000a10743b88154883b328c6468c47152e0ec48328e85042a086400987ff21690ece1d985ab07cf009457c43b38766172445b839708f211c45ad43b38b9222dc27b844d014a278c68d8a26874f453c6588960873f407c5e2438b83da03021c4c82b0bfe182c8de406380c6120a085c06302150df603186a686cb018c1d9434b80c61a8219bc0630da50cb603191928633018c38d431388521a5409f4225994e) (q (ReplayFast.packedGroup 6 0x4a610c81ac824f00c46888d6b042a35fa059c0310c5a19ec33b81bb0165048e01881ff1a5e34ac11c8d2c81b300c468883db1b31034668b8d191a1610bc686403981b2345c01c8d0a816700f40f64045808a18b43178984806302cc0688031002a18b4315862f16222c7458b8b1b05a22c4a068c62d046e07b406840d9805a00ac6b940d1846e03442fd80d9006218b431585f10b66185c30a8cfd1a1620c4091859d050608d48fc41238c5a08dc317803112ca345c0de86a281b300c400a862d0c5e036469a83d91de90366018862d0c5616cc31780d91aee048c2ca89651b1636d410a86a2824700c400a862d0c5e3bea06cc031002a18ac31783d307b20f7406c84d31b790366018862b0c5e3bda068c5fb01a208dc01886790c5a18ac317854505f625c467d8d79048a258441840d1997600c64ab803080cb18b4315862f0ea226d40ee8bf319ad00c601880d100ca036468581159abe04540e540d9806218ac31681d301a218ac03280b90621034633c867b0c5e095c61c406582fa068a018c03101b218bc07f862d0c2a186c31580651a260b3c188835306c60c0c49a8cff1a123454683814f01a2343c0b58d0b01660c0206cc62f01fe18ac06c895d19fd03660fb862f01fe0a5c0ab87d10dfe087c22a8cfe80cb18ac1868128806304f431780ff0cf219ec315867700ca34e40188127061a0ba469b40658c5a18ac31780d9024604b40328d60827b18bc07f862b028a04f426881091aca04b46a341458c2a186c3158bf90bb20c4209ec6790c5e03fc2fd854507d61504316862b032a1d840d1801f001a49e4188814508520a9c05c895d0279051631780ff0c5a185c30a862b0b3a02cc05c814482fb344c6b086790cf618bc33b817d025a063401880db03dd068e6b086790cf619dc689817d025a443c01841159abe18ac18686790cf618bc09681a31a76063408a81ee83a702cc41841cb834604b48878d3a838718ac1888d61130604b40be910f19c906c6316862b030a36920d3c6e1066d068e316862f025a049c69b83951a9905f60be8d54832718b431581ed05dd04a633c862d0cf618ac317867701fe04a20c2cba50ece369a0becf331a2505ae316824c828b328c418895d1ec904f64188d3a82530364018406585d2352a00ac1290b4a310c09485ab188229ec0328015119e1c5a032c0650ce604a42d58c41027a051453d921303ba1e8c39482cd214a21b40944145825216ac62082bb14f619cc90981dd26cd04f609485ab188219cc57082bb14f61c0c9b3921280cb04a42d58c4114f620043d1872903b213b403294c1059a04f45d39231063e429209ec055025a1d2a032c67f0cfa04a409e855b07ee01945fd8c45028a2bfc0f094c71769051e332906280cb04a42d281290002019453d867d081216ac0f686650cfe0d9c2fb8e7480cb01940a2c67f025219f46d9406582520c143258001093618ac2d285ab0bd617dc2fa8a7b03da31041fe81dd067207d48378f2f20d239d4206845d00b6536417988f31f5a418c1fd9067237e1374832806520d904f69f68c408253311c26d8c4702ae1f2c390800725062ed2087c17d069503e6194810e80f313cc310405780f203e42ad812900ae04f417d800109360e440a289a123c211a20a2c1a3090e298209ec55b00ae0e440508ced143a37f456481d30d9504a6050812919da03e4050863d19ba3b840d3412981f201e48f0823d025204f45089337140d04f620c8c8a82532e5c5268b8d03ba069a03cc07901f3028466389ff18f2156c8f08aa103ba0b3439386db080616c402b407981f219bc05080e900f233b461b8a1d034a204c3a4878f06b60c9434d8501027a526a03cd1e10ab60bec2d88057072211a44d08ab714ea01e455640f985f604a407c81dd281a1c5a07cc0f905762982094c7250e521e7c33a86070ac2077454a40f984120b22050c01705f6055c3e587210ef2051409480a101ea157429b40a1802e02840a282fb028e19ac10380f8828f005c050814502ae1f2c17d87950b8627ca094c14502ae1f2c050801705f6051c09489fe828b05140aec00500d6002a0a2c1570f96028400b82fb028a228c0a3c07d002e03a463c8c0901aa08ba0a2ca170cd649643ca412f9382052c8e4410382ae1f2c17d879501f319bc1c440a1800a028403580f88143064c07c8321092e01f42e5834301d2040c1d7809b01421b3c192829702ae1f543a7814501aa04bc6ea8498828b0d64607412f82ae1f2c39091c902ae1f543a783591751040e07c8321092e172c1a180e92342040c05993568207172c1908c250d9d03e600b82fb02ae1f2c0058919177a168c3d940e9802e027e04f864f000b01f4002409f81f2027c323864d1946193c5c18aa303fa18c40358cc7164a15349f285ad0e4a2c8415f409f81f2191c3268ca301d2193c318806b0b5a027c54b81fd02062f9c61e8b2d03ae017c037410385722c7c222810315da2fd416993e4820711140fe8103161a2d141d8854d07261e9c2c24103888a07f415c81d72982206415687250e3e1bfc39594410436456c2a68297064a28741858c36813f293c5c78b55174601ac2a68add013e1c7ca6040f981f2191c64f40f981f2040c3238a968207191c3268ca3020604bc2228c80825f191c646410390be19bc22540f98c8e06c2074c6470211) (ReplayFast.packedGroup 6 0x169c1e4804d0c5e345c015812701a2349c214922701422a5a015c02f00c634640188d110c5a19ec12881ed19fa1f1c11b80b724e60104361837919fe1d5468f803707e63482013c04d005e018c04885a7079200c4059809d004e344468c8d0d1a3a34540288271081617bc68f814f021e3422014c04d0a0200c433d86771a16098c0464027805a00a4036804d005e10f40ad826d1dd60fb421d819101220f24018862d0cf618ac3178677008a00f409380272886048c2bb8a2f145628dc2598da0805300b433d802f0b4e013433b80b3013a173c2808031008a098c014808d1ad500a60268191004e02d402540278052009c0158d2b053634ea05ac271006219ec33b82630122049c0178cb70276169c1e4804d0a0218b4315862f00c21ad4378808d025202ea025c091024e00bc1e48d831afa09cc6b3802b047215da016c04b005e018c04885a7009a02cc04e85cf03220f24018802d018e32dc06c80b51b0e362c6c1840504e60d2c0c389351a9d02d601783c9009a1404316821704e20dd405a82370d7607b435482a506a6023479f40d9805e018c04885a7009a02cc04e83c90062367c6cd8d971b2235fc20282770696061c49a8d52818f01340c8802f016601b421e843b12061662016c029005a009c6a2829b1a6502ce026819100da00bc03180910b4e0f24018862b0c5e19dc2fe83ef087a056c14a80b301423b0c19f89791dfe0c2401681931b2a004c11b8374816700bc01886770bfa10ec2cc804c812318bc0178091087610f4026841b0062185433d862b0cee02cc06380a1183e084487f800f0376098c8cb81231639031e0598091017b00bc21d804d083600c433d862b0c5e04fc1b580bd027a3ae46d740bd8c5a18ac0c240b3805e024421d843d009a00c430a867b0cee02f42d382890166098c4ab80d90152065c34c80c681b30c6c2cc40c7805e024421d804d083619e430c820b0046482c49e40bd8bde0246031802f009a1404018862d0cf618bc33b85fd0b4e48b42e794af088e0a24131800f004606bc0468d0b1aee35ac6ba905d1ad235b4025840504de0ba41718d4d1ae2061c892875b074a00e46b98fd306e2042a046c62d0c5618bc41880a10119018e031802f07d634841f48d1f006219e433d862b0c5e34242a2852b01220dac1aa8258812300bc1f583e90cf2151401886770bfa0c4c0264063805e0fa4031408d9c0e0bd2032c02f079200c40328d9906ea3612032c031196e00bc1e4808d06ea36242b38d8a80c700bc01883e507d6169c65b86770bfa0f24316862b0c5e068c13486b3067600e409380610d7a1dcc0318751005e19e48e74063805e0f246e285671b8500be0178063002a01941ed80d8805f018c00a8065028a00c433b85fd005e25fa032c063002a18b4315862f1de6345c06a896880c70194690804d0c5e18ac0488d19002a3bcc68b83cb00c6347a032c04d00ca02f404892411b6d024602680310cee340429c8090817b019402680310c5618bc06380bd00c6368205ec065017a031e0188677012102f6317862d0c5600544b480a1009a019405e84250cf2186489185391279019600a804d0a0218b4315862f073a019406c83d9079e25a46dd853905f6031c11840d9802a18b4317839d00ca0134315810700c714e4266404d8c5a18bc0be8063002a0634026839d00cb03c41ed83d51b610136032818d00c605f40268145017b18b4317839d1b6e1da47928d8c80cb06340318015006218b43178da1073a0362031c04d0c5618bc75c804d087618ac3178109009a17bc6e681b71b7a10440328daf031600c46d0827302fa02f41e4804b009a373c2d38063037a15f40168d8d06ca0a24059816a80cb06dc026843b079206b40be804b006201942f7813d1b9a36846de8dcf082a02f413a81cb1ab6123c0c481a7248d072e33c861905ca4b842724065809a06b40be81bd087600c4315862f07de1d440328d99042e35cc8d38d84837b0fbc6db41b787d201320d6c04d028a0134315862f1d7236aa0c6c04d0c5618bc75c417d809a18ac31781451d7234820a2c62b0c5e042421d8f8c809b01340a286790c3205f46ad893509c905f633c862b0c5e150426841079b6236d41e98d16811b00c46cf8d11011a3672026c145006219dc2fe817d039e48b402681070c563232083c62d0c5e02840838cd9180e2f8a083c1070b9e18bc050818d0f76323a0c6c62f0142185430d832506060b64535404d806219dc2fe862d02fa0cec0d181ed046e48b40268dc91a4a368c6e08d8f04e20f4c2028217054101360268189091e06320d1c427246d06360188dbb1b3634646c3814f080e09c410b832c82fb051401886770bfa173c316867b0c5618bc0be818d024e163c144826904c6068c41880a105ea0ef42478d9b043234620d1cd7b091e35d20c6c62b152e18bc05080310cee17f42e7818d151e4f9c54c418d8cf215020bec0310cee17f4316862b0c5e05f42ed85a70b1e00540938aa9155e2a6c5568ab10722230a0beca8d006218ac31685b3009a051433b85fd0cf6049c144826904c605ac1f8817d1a1635dc6bd8d6b1ad235d46b98cb70312101c892875b1fa505f631680f682d700c4249414f806232dc0628d10828b19e424d853d027b18ac3178108825302845ae8201194a45dc0db4127824e04a468582171acd))))) (q (q (q (ReplayFast.packedGroup 6 0x17a42008427061a0b3c17291a311d20264028816902ca05c40dc80c5032e09bc18c817b0fc205e20cbc229032e1eba117d31f086e10f461f8484832b06940ca4005800a259a114c005193d064e0028192844b00141124083800a020a10fc0050d61087600286348177001405d421b800a328a10bc005106108560028372811700140454211800a507a104c005227d081e00290f6840300144ae41ff800a43b20fdc005277507ce0028be683e3001464041ef800a2dea0f4c0051639079e0028c8c83b3001460a41d3800a325a0e7c0051345072e00289f48387001450941bf800a26ba0dec005159506ee0028b24836f001459a41b1800a2bf20d7c005168d06b60028caa834f001466f41a1800a33ba0c7c005199106060028bd082bb00145764157800a2f720a5c005138d04be0028a628207001450f40f9800a2a5a06ac005165903060028aa28173001450040a1800a2baa03ec005194d00a6002800b21ed001e6508bcb162e13bc6074005800a001c050802900d601f4a0781fb01ea247203ec02900d6001c03e93fe800b00141018028800f02840148007039e063c08140a1804a00a203ec029000e073c0c74029800a02e403e80c1039e00148ea80290f9501f60d881af000a01f406880a1063e035427e8bcb02ae1f2488587cb0e6a1c8432a812f1006069c280843b0a7e06b426940d599ea2cfc5f882491861028603e80d102ae1f2c39a872109fa00140d781b101aa08d40a5812f01f202820a5c1b115ce0ed45d640f981f204be0d894c115ed02e60d88ca080fb055c3e5800500fa073c014c79b005101f603e8005036202e45e581b1181e06c465081570f961cd4390832109f203e2014c1b1005247fc5e5407d846a055c3e5872101021f24885800500f9028667a8249167d01f60d887b9193a1e546508bcb0342303a002c07d02ba02840028927035e03540d88c0f076a2c5a002c15d000a193c0508655068604bc5829517018207b498d85cb015e225c0c08e77106504be09781570f961c840a58550825f057405081b701aa001403e81b1124e303c0d881570f961c84327822f025d06de0db81af02ae1f2c39081b11796530458b41b782aa02820d7c1b11522055c3e58721066a295a0d3c1af0b82069a0d8c1b703620f7c5e389270c6e030406a81cf22222f3a0dbc1b7018220240ab41b787be249c0d8c1bd037e055c3e5879b0376073c36c81b101420f7c0e1832109fa06da0e1c1570f96073c20f8721102647244de41bf837a0beca0c41bd8376073c0ab87cb0e421aba0ddc3df01820636190818c836f055c3e587350e422f3c60980f9195106c605c81570f961c840e786af039e055c3e580f3269d06be0ab87d50e9e47b49d6947a835b536c401813b0a0204320d3c3291bfe388c276918c834716ac670419d8996000208ac4fd0229065e0e780b9193e077454b4195832a4b4c9eb41958ce6090c7b486e70dd245143a682cd04820d720c9d0ed031b172c06f418b8cbe199405485fb0b4a016c73a41898b16164c02641879cb239442be87f8830b15a4026417d85020fd400a416b873a09aa0afc67d1c6104de03293c4816f113c2aa80b6811302246824003800604da0adc0031d6503ae00180ea829f000c13c41458006450209ec0030bcd04a600187d8824f000c38741238006156202dc00300b50456001819c821f000c119410980063072083c0030af103c6001858881bf000c9ab40d9800610b2004c0030011034600182d4818f000c82440bd80060bda05bc00305d902d600188148167000c175409d80061b3204bc00301bd02460019432811b000c2ab40718006358a036c00304bd0196001838080c7000c2c84061800606fa028c0030d05013600186288097059c00a40459d4a00f61e181411d7500e625f8014806f0e4400a403180be0152017c391073a3e0a016c0ef03ba50dc201402b84761e3a014cca10db232a2013c3d70029000e30a8027000600a42f786988053186c001802f004e10ec02680910c2a16640ca83030179000e026802f004e10ec4ab843d0836000c01886790c5a185433d862b0c5e19dc30c8197027e276c42c88a5014213a49058023061200f40c94027800619e430c84e9006200bc01386770bfa013403884290a32178c057801700c618ac31780cd0d9213441fa402780e200c433b85fd0b9e00bc00180910b4e013433c862d0cf618ac3178097004e0c9414981970f9a0d441a682cf06a6389401482631d2a1f3c2a5862b0c5e1a92014c03122de19dc2fe85cf009a140431681ed011a04540144027804e013401886770122185430d867b0c56146c1b5819506060c240d84027809a1444018867b06d6070a001c04d09c201340c880310cee009c02285fd000603340158037005e00b401c80450cee00c42fe85cf0122049c1e48cb700c21af43b98065009a08dc280893502be023408a8bf8808b00bc013804d032218540224037805e009c02681910c2a00dc022c41b087a10ec2f7890f0d32166201bc251009a00c433b85fd019a000a016c62d0c5e26240488127071e009c111802f0b4e0134018862f0cee0fbc2fe85cf085200b405092268057009c0488223005e169c02680310c5a18bc33b802b071e0fbc2fe85cf0852489c050802d1312049a016c62d0c562b247518ac0805700bc31580630122) (ReplayFast.packedGroup 6 0x15c0148017018e19b404c92c5124e13b400a864708c230ea04cc00b0b56034c548800b0b56034c2d8801502ca02648c480e9001616ac06985b1013205948c481ed018e015c00a80e3019503a60eb80f7097e017c59c83b1049e3a1204cc00b0b6200540b288830132002c2d580d300ae031c071c5ef0e8a0c949998b1681a7002c2d581ed018e19b42d8801502ca005c06981dd0e2e1e1c17d838f259a220c332833081a728a4063800b0c8e034c54a40c7818e295a065c6c70cca0972063c00b0b62005402c8057018e16ac02f80cb00aa2b8a065cae714ba075c29940c78052249c5e24059801600a40e0800b002e015c2d5845705f6031c32384b48017000c02c800b0452059410d8207013f06040fc81e880b300a40a6819280af015c0ec802904fa000a02bc05700b2099400140598052015c49385b1002a00b42a38c09258a13b402c9135181501663c08729175212648e440578b6216ac0148165002e000c1af805700b20c943f48c5f013e4b643d1872901021fa462f92d90f461ca43d0877f03da00548e482c714a618442588883181213fc5d584bf00be0ec42538044813f2eb457b8c2f0576221a02cc00306be015c2d587450b9e01645d68af714e212446174059800616ac1af87e900ae317c96c87a30e521d142e785b1002a472456f827b1755015e0b28c10805b07642d58c0e8053000c0168165001600a402b835f0b65015e04f8057028a00b4191405780520054016800b0c9e059400b8697019603ac02c80568197005c0b2864f005a002c01486970e8a20dc0658c9d0a020c94074866b002a391c1c18c270cd6391c07140e98cd6005c0b2864f005a002c34b8745106e032c64e832501d2463a065c2fb00b3016406540e9941e1fa47208300805316c4016800b0452085c0b2821b00524b643d1872902a9027e016800b09da03a42d8807d013e08a20aad1c9059a03bc0a540e98cfa00b400583430c9e059400a871902aa07b42d986651606059c34b84f709b21f6c1ce805b04d617ec0744167805a193c0aa8165001616cc38c8015002e17bc267847304d5055632781650e3200b4005801702ce17bc00a81ed02aa21220b3c4ed005a002c3278017106e1a5c28084f7002a31340b5816700ad05ae07f8e47129e3d4a0b3c66b0b861dac604942518f1055608086c6805b00b4045c64f000500b6001802d02aa01ac045822882c7086c066c18121ea03e2016c1550b62005400b816500d6081438c8167097e05ac0b6802d1c8e058c5f6402d8b62005425f866b040a005c2e1802d019a13c44c7402d8b62005401689bc82db26fc52d802d17c505ae25f866b057605b4084816b0762302c0b885c3207e30ec278899882e32b948678aa882d70aec25f816b15ca433c55e416b8cd6170c81f899f14e613c461d416797920aec0b5816d02ce332c81f8aa682db391c81f8ee882d72ad482281a282ab08140358165002e01f42d8801501d61c64614815519ce33340b3c4ad02c70ec4084415580fa12fc0aa810907622f9455690cf140d0556562802d143504268178665208503ae5f78abf19c6433c50b40e598be29d457d8c331762484c99694c0819b2f2461d8a52819713dc22683571fdd031e5e48a0f0fd5027e10b918e811f3adc5fc406381fe11547bb4003813e16c404f864704a6027c32380631daa032c06691551bee000c3ce92e88007023c0b2809f0cca018c06691551bee032c32380031106005476a85ab002e113427b84e9018e07ac1dd82610b72059c33f80eb24de449a066c0cb013e000c3238ed50b5605942f1808f089a13dc45d84e9015e031c2f785f1028a058c06640cb82ca027c44180150b56005c3df942902d5000e323800309e9023e00b84ce80c3018408e4063813e191c0b28109011e018c0ad9266811f16c404f40638212005c07285cb011e027c3238ed50b560054130839d01961f1406488c700c614d42678c708213039404f864702ca05542d8816d0211039604f86470b560594493844d09ee1efc063838d09ca03944e5416d82b63c5a0aac5cb013e4a342fe82a90a69042604f85ab073a005404cc26b02f9023e04f86470b56059408481c90e0a114c226808f001e02648aa83a50bde16c400a826b18e1026604f86470212005c5818705045a073429a831325be0eec2e5845309ea139c34084f90be20262074ce7501ae28a2069c1e123921c9438f87b50e660aec0e3409f82ca086c07c818103de027c0da8309003a07a49f287250e3e1e7c39588011dde08a4192815500fa03a499a8490813f07bc0c080f902ca086c00b87ff0cb608347a0801f00461a6434e807d013e034c09d875d05fa141c493830b15e105a618684d500a641aa0b2c59f0b4a049e114807d011703e4822818080b31144093402f8b963cc200ec485003a01640a1839d011600bc08a85cb002a0abc0b285fd02d205b42d987e50b1a1d64100860882d30abc2e585fd0b9e007411482231d4601f20b2c02f263e10e421f8164805f050c02c8015003a08a426b897102d2080407f8e0500be00bc0604169863a172c0a1805912e2135c0288015003a22440458e9b00be03e20b2c0c5273d016602c807c818b06641864059a73e01649468437087a0c3498f8199090901662d3831d055e00741a985cb046e173c11784850526089c5418059293e)) (q (ReplayFast.packedGroup 6 0x91c2fa85fb091a01fc082810c80fb001427f831f2462001400086650bee181203dc3c3009500ce079823b006501e604b949280e7322455a84a903a901ae8c48877218603ac86340659d6a012a02ec05f1d09014e7409061043242ca020ca2d14720a8c517403b89760012006c47b08fe42bc006803b004a165c340867d0bf6044a01dc005002211fc857803b0c9205f41f183c2807700440be803b01e2041a01dc47f001a42bc3128158802316c4002400d800a16c400288c10022003423f803b0b4a0f0a006c0050b4a00344604035a1f243f407e8eae801b462427f800d08f200d201dc043008200ec0be85fb02bd0036226801b004a014c00688c1023219f43409429001e05f2029c05302fa50a40734053800a0e8439f811b0c9601941708666804b16ac002401b800a13ec26385ab02690016002806b024d001600d81d9024e009400181ad03d20014029801b03ce074c10f81cb018e1e5c3a7916301f1014e2d68126800b00140448126803b448c7ea401b8006006c01f801d004a085c1148dd100f900c674490d1028a436200dc05d0b4e020400281430036020c0f6821700fa08a403d807900ba1b643d18711044a092c039810f000a13540298caf116d006e01880050286020400d8228810702040028143042e07b40b440818b3e017203dc005028601742cf820680f300140a181e880bb007402e800500f201ec93f8041011203ea03dc05d000a16b42e482850786009410d81e70192014c10a84d520ed01e600283e700bb00140a18207045200140a1809f0435015e0549172800b0014050801d00ae0bec02e807b02ad0176079800300ae084417d8005003a02840414057804a08a4002807d003a085c01f8dd080530af41be40058142001401482fb0b6a07c2014c1f1000a0284014872903020094114866d0cea00c406881e9091201f2014c02901e6472a014c02901a20574012822901e64bfa014c005014201e40a5400583b207c400280a1010208a401b85a702c5001600180a10062021c0f88057000a00a402e80910a4a06540eb81ce812319a43058091037a040c24e869280bb000c050805d0cd227f2014c003035e087401491cd01a9015e0438025042e00c410080a100ae1492048c669034d001600181a10cd2070c0db80310142001415a8f9d097a08a2043c031000602841088091031e055c04380b88123000c1088031014202443ba877b025e024c36881f2825f02840188fe3000608442e58031014204ea048c0030422172c01880a1025e024409dc05d01ea0ca40ff846a825f000c10880310142024c5e48775004a451411482cd03ba04ba050c0a1040e02040508207004a074c0f8820102760602050c06b014101ee03d87ea81bf0c7c06f413b8356079a08ac1ed011e24d441e830102e103664268e3d029a38ea062c0c51d06047486640c5829e03ac74240c1810a3dda02ec05d031d02fe8618145218902ee9e2847a816f033474240af8e9e5052032c0650c05026e829871e813333d459d8bef185e13bc55f4093829603d40ab409180623f8a046ce8d21aa051486e40598a92016428740859bf205147bc405d81ea040a01fc05d007e021404c805d007e0094100800103ca07b44a78201073a051c01b8448810b0674100407b8376075c060405d89fa0c7c036831f01da4854046809306de02fc46e805d00f61f348a8850d018901760578115004a07b418f80ed242a045427e816f011a024c1b780bf010a026c0128c9d000604ec46e84df23220c1402e82e705ba08a410b80bb01b210cc10d8091293e04b40c340af81da13f418f814902dd024e27e831f02de064446e850d0f39023627e8541063e01b201fc0ed09f6091c00e816d242a00fc2a094431bdd00fe12380ed02da485473b84fb063e05bc049802509be1204920803f015e0074186830f24de23ac328808d056602dc05f4171a0ca392c08e9068815f13ec18f816f126a2fe2049c4fb0a8a14fc4038034811b17742ef80ed09f605b490a831f11ba05bc049854109be064424080af107e00fc046814905ba0362049c8dd000617cc21f80bf0332024a0b6c0ef048e072a049c093238e02fa0b5c5050572044423a401b83d206b4334801a818f1414063949a802b0f8400a4167875600520aac3a90029054e1d68014829f0f2c00a414d87a200520a2c3cf002904761e9801481fb0f5400a40eb87b20052074c3db0029017e02f801481c712e400a40d3879a0052066c3dd0029032e256801481930ec400a40c7894a005204cc1cd0039003e00787e680cf019c7a04093822a03f2046c003012502262d580888103000c101407f8006146a033c28f029d015e3348003035900c6104844d0062015c04681cb117607ec2768067014a39242a7801501de03e4114811d2689015e0e58057041207bc0c083170e3e3d2a02cc673277900c6018821a80af07ec00b81ac806307ec3398025019a08a2014c1bf034a06c2005cc89145a143c55440038052000c00585ab193900a600585b10052249c2d5839d02ca005c0188883099e05f2018c029124e002c96283210b6216ac00b85fb04c203240af802f0fca4bac03f40038006002c2d880150b56015c0148165002e016404c8c79124e2f24507808105761c943cf803116622acc14c805f02a500c696c8b3300622ad204cc00b0b62) (ReplayFast.packedGroup 6 0x1ddc396801905b607f4063407b802e009c011811305f601ec03ec1a9002e009c011811305f6126c03e808b02f612d4854848b18f501f600b80270046044c17d807d19122214662407d8572190c0fe81b505ae1ffc3b8832700fe383203dc0270226024c03d849b00f9024e0018b8480fb06a44a5850b00661e0410c80ae80f72e445be808b096901ae2828097191201ac5b9805383fa0cac029801280d7025c52280b11535008e011807b0006024c0b6806b006101ee0128003004e0e7423b809302da3f22011c017004a008c013807d03da0cec2e5888d00f60284053c04b1e2e17f2050c003002e1f14a1492670bde03e4050407b804e009444685fb00f501f60128027011e005c01280231cea17ec01381270096056c1e14023841e083405687c5004623cc03e40539e821ffc3b8805280ef2e4c7c78cca80d701ac7404017804e02ec00b80ce806302fc74040178062009c05d8133002e029c29c8077019a057402f8bf926da385481d848f24723a12066c0170126009c0998e81218605148629239024e056a03bc07717f1029e01880a702ca005c0498027026646240668e8502e63a02066c0270266017a053c0270266021c062812702b648fc4204077804e04cc6f540318062005c0c34031802e024a013c011014e009c06687570455009e013816510ee009421c843f006201dc29f402782ca021c00880268143004c0bb80b7029d00c60508030819b045406d40b7802605fc0a8857d2685029e0538147004a059406d80270c3e021c43b80a1007650a4479873f09ee23042cc88fd09c5029e0b28011019a029c2f780b6819b00442fd80b7804e021a053c011004e021c43b80310bea036c08a80b7028e1f5c3e2803b285220b427b811701f2029c52540b7a9c61dc43294027804e034c0a080b721b1009e06c8027019a3a0a06cd0d101d63a22069c14d023a3a22050c0a11d0a03a486640a181a603f47414079814201e4066814d1d1d028674890e501fa43a203cce93023a439a002c0d9019a04740024035806a01360268ea7029a3ac2026c0cd023a43ea021c2df031100b60b280110142063c021802d02f9010e0508087002204bc01280430c4a04da021c011010e04bc084818f014201e401e8025000613dc07080b5007e010c1c7804d02b20adc16081c505c222ac0ab80f7028624f47ea40f78022042407b82c90e4a1c7c3cf910b02964e1c548414b953228b4517814b0d19063e06f80868213021c06f8011014205940438861031d03de1fc821306c203dc084418f825e01e40be80ff207613f4a6a853c80f344bc2b48078816b15c405a410981fa394a016c03d20760f0a000c00100590016084800481b30364002409980020262072c00101c9062e0c58004800f000400341878002127a0c0c001100905ce000817280330064002417b8b5e00120bcc84d000905c6000836882df000436e416d80021bda0b4c69f0009058e3b2800482bf0ee4002415d800229aa0abd2c50009053e000889282970004910414980023ba20a3d11f0009050e0009500827700048ce413980022ff209ac00122e904ce2658004825f198400241278cbe001208ac64b0009044e2648004821f00046174105800229c2081c001181104060008c1081f7000461340f980020d3a078c00114e903be0008c2c81cf000453740df8cca001206dc6670009035e0008b6081ab000461840c7800230d205dc4c7000902e60008b48814300142d88005027202847c280fd1c05028605081652311028600281391f0203a4701409f805e27ea04bc0011815024e0008348812313dc22680bb2579007e00280010586007c325820b05fe528ca47408980062a62043d03100223a1c099812d124a437c7bd807501b6012c3b08935221e02ac086903b077d0216002849b0cca0424426814520590076920801c81070b3439286ff04420206008805e8037249c00d407381c63a4a01ec4f7007900fe0008306805f2a2c00285ab18f6000400285b11812067c63b80ef03ba032c02f91530599002e1c380048003001400086650015003e5238885154d002e002800f0002002c01f881e80170014007807301fe05940008011001637e47bd802f02823f2c7bb80eb1ef5018e831838f1c9602040758fcb20d1010601b8468801700140018073001e16ac9cf81ed0bf60db40058e750f12033a005c0050bf60db41928041273e16942d5842b00e6003c43b800b007e03fc042806280170014001861d00e6000424d800f05f6002c04182a318f22f2450785151335020e0018073134a299415d80050002126c00782f5055a2a92040d06520c60514725407f97d22d5a03ec3c1009501ce18f836f0bee037a033c39d21a63a2c02f86a28083001400784ba805f37e408e8f78801f0014000866500e601f400787dd000a003c000807308e60c74918825b06dd003e020800500e60c742d585cb055e003c017404182ca0014039800100fe10ac236807d048e126c00185ab03da17ec1b6832500ce07d473a80d71836010203fc0050b4a01cc0a08001099211dc03e85ab022901ce0528003000a000426485a500fa0f8c1e188550cca012c03f91d7041a001400086650026169403e8247093616ac2fd85ef273e07b41b68e75064a51ac0398ebf020215f4084407f800a000433284c90b4a01f41f183c30096))) (q (q (ReplayFast.packedGroup 6 0x160c0f18167271a00a43454013806e119c015938c801f041452e903713390026279819f0065001600180110026001427b844d003e005495e800909d210c40b0806c801313dc226801f118211ec9b9811506fe22cc0c28090800b00240078c9900262f2422684f7022a007c95e847b01da02d400e802d000a030c00a8135240201e4194832f012e039c02f80cb0256387c75281d103b605540a9810a802b13dc226801f118211ec95e810d1faa421c0b0837f002e0242004c01f0a3a13dc004844d257a230475e85f5021a01440b090868013004c00480ab09ee045428e844d257a11ec07680b5221e007401680050a5200d421084e9002a10c400b8927030204aa004c4f7022a14742269373257a11ec46080ed003a00b40028529009a04fc02b893d24020dfc45983030012008a00ac0dd02c21c4a007c4fb01761512006c013002200342e8801f0cd2003c00a802503da006455f8a350c260164726813120e100660f6805f1bba006200ac5d1002a03c41948a60802b00942e8800f0aea006400a80e48033017c0f6801f1676075c66a80cb1ca9005602f80551635003e2e88a95004a005400685d1003e175402f800f1d26008409288d91c9a0774087803f17dd00562e88a9500be005400c81f70192009402f85d100360ca403781dd021d006e2e88be4802b007c2e880190afa0324733803900290066006801f0aea173c00c828724863a9200cc5d10072032c00ac0150036333200ac0e30ba2040c1948bda801f017c00f800f00623a4c62680d1005e27fa007c575007a3a3c2be8e5e801b007c2e88575152a0034008801509ee2f9402f80cb001d0056008802517de2f6c2a4803701e6103a006c6850ba2006400f8575004a003404c803b01c9003600880250ba22a5400f85d50c76173c2e58043021e017c2a481dd00de47240c1857d0e4a1c7c14b879f0ec651042fe8563088610ac1c7800d02720052021c325007f08dc01286ad00be00fc0ee8a170086386c07680f302ea32fa021c02503520344671403f8ff63feca42806f053a066c027403b83da184c02494848063017c039402b8ce6116c22c83990591009e16780128013010c004402381660022010c2e90011007e06f800880330b9400440178ada0142009c03f0011003e06480448013000c0078027002e04cc0b4802502ca002400980210182012c07f9423072a14e42fa85ef0a7601c40688063011a058417a80670d0e139401894d9003d004e00b802702660094007816900120e740094009802e009c0998165078a0f0c7a18019017a0022009c027002e003c0098133004a05a404286a3025a3a0a009c00f002e009c0998165022a077c49a802100260bc4083804b0a7214ec09484e68027004c010800f002e009c0998165004a05a473a8377067607b41e180a701a217bc05b86ec8043005c0078027026605a401d401383be005c00780270266059401281690bf617dc009813b02de008408c4013801e005c2fd81df004e04cc0b2802502d2045406882a90dda004c178820b020e0192009c0170bf6021c2f880270266059400980c5078a3d0c0044013801e004c00b802702660594012816902824b0c0514019802e009c099816500320f12004c00f022a02ac0b88008802f059400b400980120be200fc13d001d006600780ad02e2057a00bc011003250a400b801f004e156c75b8bf90e7e046200fc0270032133c00f893510e6043200fc00f003e015c09a815e803f003c08a801f004e00647e584cf002e156c27b80a509ca018403681611dae02140c58148803f009c22684ce8033006400780170ab6045405480ad078a048c013855b011e012a00cc087001e007c0af817100320f14062401f801e009c267801f126a1d840864019804e005c2ad808e802f0094008801701aa32640d48a9900be38da00bc0170032041404b80fb00be03242828e8b24863a1200cc027099e003c08a801900ae113402d81350365006601384cf002e126c00c80231552332c02f81a902f1008e06485051faa2acc964805c803340d40d48ab300be3a2a00bcc8919c203bc67883b717d9003e008800f002e0594012800323ae46ec08d86b70fca17ec73a8018802f003c0b28017001e009c04392e10eae509c0b28025018a01d4093809d0026001401184eb1d3220f413f854102921bd402f80948047021c062889109c900861d1804a803305b47408f75025a40aa00bc3c3078a0084055811e801f059400b80270046044c17d806b001e006404b810322964c9c05c4019802e008c035800f004e044c17d849b003206a4297878f0ef200ac5228869148500ae013849b035214bc3c6910b1266022200cc0170046003c0158047003232240b5807c808f009c0898b708057005c011806b001e009c08982fb093600ac7674019802e008c00780530031003e013811305f6126c63c808b001e01ec034804703ba009403b407b99122e1c029807e80d7005c013802302260bec0358c7900f6022c00780931912014c5c3409385f6105c63c408b882e025a03dc027022631e417d800f00f601fe6688c8900fe2e1a03dc027022601a463c82fb0936011c0ee817b00ed01ae0138023022601ac0448019802e009c011811305f601ec04b81030032000c06b4019804e126c00c407f82c606d200cc2b90c8a111408888690c7e) (ReplayFast.packedGroup 3 0x2e002802500060024003801301a2253c50c800d13820ca404d91ca80130014017800b002e001401780810011002e00380130016022401280f3031a003a00ac01700be0022003c0050026001c0448003004a2cfc63d80d505ea03cc14c8082800f004c00380251521001e01280130d0a001a005c0050016004e002801302060054006863b003207743d48bc4803300140098a8a802b004c00280031905004e0798013002a0044020401583ba08fa009c0f3002e00543398011006e4edc3d0877f0026184423340178022038a00ac0031532009c00880f3001a18ec2a4803701c640843be87770f3e1eac88585630b02)) (q (ReplayFast.packedGroup 2 0x393c0029158801300148974007800a31f2001c00500060e7407f8009005e00dc002802f01ea038c0034009800205944f840038002000c0b28a148007001404f8003000200540b28abc800700040b281008003004c0018000800f007c7c14003800e0634002800b004a000c0048013141a027c50c88211409) (q (ReplayFast.packedGroup 1 0x38c079818d00120aec8e5938d0e4a1c9c339879f0efe119c30681210ac900260008e6915d10016001818d000203cc55e805f03da2ce40eb8df30012) (ReplayFast.packedGroup 0 0x2200940b28001000e001401b80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30059 : (runProg 6 (evenMask 217) (s30059,get4 s30059 0) p30059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30059 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3939 u107 107),(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨Z938,Z5019,Z938,Z938⟩,⟨Z1977,Z5592,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6742 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,Z4206,(R Z7568 u28 28),Z294⟩,⟨(R u71 Z1158 71),(R Z5131 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R (R Z5715 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u126 Z3209 126),(R (R Z6839 u28 28) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4443,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1392,Z5248,Z1392,Z1392⟩,⟨Z2401,(R Z5959 u68 68),Z2401,Z2401⟩,⟨Z3519,(R Z6939 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),(R Z6410 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3715,Z7147,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4070,(R Z7419 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5058 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R Z5618 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6761 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4251,Z7613,(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R Z5153 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2245,(R (R Z5742 u38 38) u102 102),Z2245,Z2245⟩,⟨Z3318,(R Z6863 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z547 12),Z4508,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1546 126),(R Z5268 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2456,(R Z6014 u68 68),Z2456,Z2456⟩,⟨Z3564,Z7042,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4917 u84 84) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1761 u102 102),Z5502,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2694 116),Z6518,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3782,(R Z7197 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4108 u117 117),(R Z7469 u80 80),(R u65 Z69 65)⟩,⟨Z1089,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1089,Z1089⟩,⟨(R Z2078 u102 102),(R (R Z5657 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3032 57),(R (R Z6790 u68 68) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4346,Z7723,(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5181 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2261 12),Z5777,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4547 u38 38) u102 102),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1589,Z5305,Z1589,Z1589⟩,⟨(R (R Z2504 u80 80) u128 128),Z6126,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3610,(R Z7068 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R Z4973 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z5530 u93 93),Z1814,Z1814⟩,⟨Z2772,Z6642,Z2772,Z2772⟩,⟨Z3833,(R Z7238 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z164,(R Z4150 u84 84),(R Z7522 u28 28),Z164⟩,⟨Z1123,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1123,Z1123⟩,⟨Z2154,(R Z5678 u107 107),Z2154,Z2154⟩,⟨(R u116 Z3106 116),(R Z6810 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4387 u93 93) u107 107),(R Z7763 u28 28),(R u65 Z422 65)⟩,⟨Z1370,(R Z5223 u93 93),Z1370,Z1370⟩,⟨(R u109 Z2336 109),Z5838,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3447,Z6909,Z3447,Z3447⟩⟩,⟨⟨Z684,(R Z4602 u107 107),Z684,Z684⟩,⟨Z1634,Z5442,Z1634,Z1634⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6310 u28 28) u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3651,Z7090,Z3651,Z3651⟩⟩,⟨⟨(R u26 Z882 26),Z4996,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1843 u52 52),(R (R Z5552 u93 93) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u120 Z2859 120),(R (R Z6721 u28 28) u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3876,Z7271,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u84 84),Z7337,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5027 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5598 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),(R Z6747 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4214,Z7584,(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5136 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2198,Z2198⟩,⟨(R Z3232 u64 64),(R (R Z6844 u28 28) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4462,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5253,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2418,(R (R Z5970 u68 68) u80 80),Z2418,Z2418⟩,⟨Z3527,(R Z6961 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),Z4730,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5475 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2642 116),Z6426,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3756,Z7155,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4079 u38 38) u102 102),(R Z7440 u80 80),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z5634 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6771 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),Z7627,(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R (R Z5159 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u12 Z2249 12),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3326,(R Z6869 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1557,(R Z5279 u107 107),Z1557,Z1557⟩,⟨Z2463,Z6030,Z2463,Z2463⟩,⟨Z3570,Z7046,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4926 u38 38) u102 102),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1767,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1767,Z1767⟩,⟨(R u116 Z2700 116),(R Z6550 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3787,Z7203,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u84 84),(R Z7483 u80 80),Z88⟩,⟨(R Z1098 u30 30),(R Z5096 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),(R (R Z5662 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z6795 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4366,(R Z7737 u28 28),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5188 u84 84) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,Z5788,Z2282,Z2282⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩,⟨⟨(R u109 Z632 109),(R Z4554 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1601 u93 93),(R Z5418 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2509 57),Z6155,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R (R Z7072 u28 28) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R Z4978 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1818,Z1818⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6678,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3858,(R Z7248 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4162 u84 84),(R Z7526 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1127,Z1127⟩,⟨(R Z2161 u58 58),(R Z5689 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6815 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4402 u93 93),Z7787,(R u65 Z430 65)⟩,⟨Z1375,(R Z5230 u93 93),Z1375,Z1375⟩,⟨(R (R u109 Z2346 109) u125 125),Z5845,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩,⟨⟨Z696,(R Z4620 u107 107),Z696,Z696⟩,⟨(R (R Z1655 u80 80) u128 128),Z5448,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2589 116),Z6354,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,Z7102,Z3663,Z3663⟩⟩,⟨⟨Z909,(R (R Z5002 u38 38) u102 102),Z909,Z909⟩,⟨(R u116 Z1850 116),(R (R Z5558 u93 93) u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2877 u117 117),(R Z6727 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3880,Z7283,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R Z7398 u80 80),(R u65 Z23 65)⟩,⟨Z969,(R Z5038 u117 117),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z5603 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R Z6751 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4220 u107 107),(R Z7591 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,(R (R Z5732 u38 38) u102 102),Z2209,Z2209⟩,⟨Z3255,(R Z6851 u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4472 u38 38) u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5258 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2431 109),(R Z5986 u68 68),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3534,(R Z6982 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R Z4908 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z5480 u107 107),Z1726,Z1726⟩,⟨(R u116 Z2647 116),Z6450,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3760,Z7175,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R (R Z7448 u28 28) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5067 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2052 u38 38),Z5642,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3018,(R (R Z6779 u68 68) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z334,(R (R Z4328 u38 38) u102 102),(R Z7648 u28 28),Z334⟩,⟨(R u120 Z1224 120),(R (R Z5164 u84 84) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,(R Z5759 u107 107),Z2253,Z2253⟩,⟨Z3337,(R Z6878 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4528 u38 38) u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1574,Z5292,Z1574,Z1574⟩,⟨(R Z2479 u64 64),(R Z6062 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,Z7054,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4955 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5517 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6602,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3803,Z7216,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4134 u84 84) u93 93),Z7497,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5101 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z5667,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6799 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4375 u93 93),(R Z7744 u28 28),(R u1 Z392 1)⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5801 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R Z1605 u93 93),(R Z5425 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2541 121),Z6183,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7077 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z866 26),(R Z4982 u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1823,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1823,Z1823⟩,⟨Z2836,(R Z6713 u68 68),Z2836,Z2836⟩,⟨Z3862,(R Z7253 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4170 u84 84),Z7535,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5121 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z5698 u117 117),Z2171,Z2171⟩,⟨(R u62 Z3182 62),(R Z6822 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4415 u93 93),Z7808,(R u12 Z453 12)⟩,⟨Z1381,(R (R Z5236 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u62 Z2364 62),Z5856,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u80 80),(R Z4658 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5454 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6366,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,(R Z7118 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5007 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1858 116),(R Z5576 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6733 u68 68) u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3884,(R Z7294 u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R Z7407 u80 80),(R u65 Z28 65)⟩,⟨Z982,Z5046,Z982,Z982⟩,⟨(R u71 Z2010 71),Z5610,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R Z6756 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4234,(R Z7596 u28 28),(R u71 Z321 71)⟩,⟨Z1193,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1193,Z1193⟩,⟨Z2214,(R (R Z5737 u38 38) u102 102),Z2214,Z2214⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6858 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4486,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5263 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2443 109),(R Z6002 u68 68),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3548,(R Z7038 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4912 u84 84) u107 107),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1752,Z5492,Z1752,Z1752⟩,⟨Z2656,Z6502,Z2656,Z2656⟩,⟨Z3775,(R Z7191 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R Z7461 u80 80),(R u1 Z45 1)⟩,⟨Z1077,(R Z5072 u84 84),Z1077,Z1077⟩,⟨(R u120 Z2064 120),Z5652,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3022 57),(R (R Z6785 u68 68) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),(R Z7696 u28 28),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5176 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u12 Z2257 12),(R Z5770 u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z4538 u38 38) u102 102) u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1584,Z5298,Z1584,Z1584⟩,⟨Z2485,(R Z6110 u80 80),Z2485,Z2485⟩,⟨Z3594,Z7059,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z827 1),Z4964,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R (R Z5523 u93 93) u107 107),Z1788,Z1788⟩,⟨Z2740,Z6626,Z2740,Z2740⟩,⟨Z3823,Z7223,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4138 u84 84),(R Z7512 u28 28),(R u12 Z155 12)⟩,⟨Z1116,(R (R Z5105 u84 84) u93 93),Z1116,Z1116⟩,⟨Z2141,(R Z5673 u107 107),Z2141,Z2141⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6805 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4382 u93 93),(R Z7750 u28 28),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),Z5216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u109 Z2322 109),(R Z5806 u107 107),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z6902 u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z676 u30 30),(R Z4594 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5431,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6202,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,Z7084,Z3644,Z3644⟩⟩,⟨⟨Z877,Z4989,Z877,Z877⟩,⟨Z1831,(R Z5546 u93 93),Z1831,Z1831⟩,⟨(R Z2850 u56 56),(R Z6717 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3868,Z7265,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4187 u84 84),Z7549,(R Z270 u38 38)⟩,⟨(R u7 Z1143 7),(R Z5126 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R (R Z5710 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R Z6832 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,(R (R Z4426 u38 38) u102 102),Z7824,Z484⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5871 u117 117),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3506,(R Z6934 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),Z4674,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2626,Z6386,Z2626,Z2626⟩,⟨Z3708,(R Z7130 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z921,(R Z5012 u107 107),Z921,Z921⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5586 u93 93),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u120 Z2920 120),(R (R Z6738 u28 28) u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z3903 u84 84),(R Z7299 u80 80),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3955,Z7332,(R u1 Z15 1)⟩,⟨Z940,Z5020,Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z5594 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6743 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4210 u38 38) u102 102),Z7574,(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5132 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,(R (R Z5716 u38 38) u102 102),Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z6840 u28 28) u68 68),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4446,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1393,(R Z5249 u107 107),Z1393,Z1393⟩,⟨Z2406,(R Z5962 u68 68),Z2406,Z2406⟩,⟨Z3522,(R Z6942 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),Z4706,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5471,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z6414,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,Z7148,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4071,(R Z7420 u80 80),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5059 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5619 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6763 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4252,Z7614,(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R Z5155 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2246 12),(R (R Z5745 u38 38) u102 102),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3319,(R Z6864 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z548 12),Z4510,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5270,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2458,(R Z6015 u68 68),Z2458,Z2458⟩,⟨Z3566,(R Z7043 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z773,(R Z4919 u84 84),Z773,Z773⟩,⟨Z1762,(R Z5504 u117 117),Z1762,Z1762⟩,⟨(R u116 Z2695 116),Z6522,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3783,(R Z7198 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R Z7470 u80 80),(R u65 Z70 65)⟩,⟨Z1092,(R Z5092 u84 84),Z1092,Z1092⟩,⟨Z2083,(R (R Z5658 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z6792 u68 68) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R Z7733 u28 28),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5182 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2262 12),Z5781,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4548 u38 38) u102 102),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1597,Z5306,Z1597,Z1597⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6130 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3611,(R Z7069 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),(R Z4974 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R Z5531 u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2777 62),Z6658,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,Z7241,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R Z7523 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5113 u84 84) u93 93),Z1124,Z1124⟩,⟨(R Z2157 u58 58),(R Z5679 u107 107),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3107,(R Z6811 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4388 u93 93) u107 107),(R Z7765 u28 28),(R u65 Z424 65)⟩,⟨Z1372,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1372,Z1372⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5839 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3451,Z6913,Z3451,Z3451⟩⟩,⟨⟨Z686,(R (R Z4608 u107 107) u117 117),Z686,Z686⟩,⟨Z1637,(R (R Z5443 u38 38) u102 102),Z1637,Z1637⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6322 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,Z7091,Z3656,Z3656⟩⟩,⟨⟨(R u26 Z884 26),(R Z4998 u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1846,(R (R Z5553 u93 93) u107 107),Z1846,Z1846⟩,⟨(R u120 Z2860 120),(R Z6723 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3877,Z7273,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4051 u84 84),Z7338,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5028 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),(R Z6748 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4215,(R Z7588 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2200,Z2200⟩,⟨(R Z3233 u64 64),(R (R Z6845 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4466,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5254 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2425 u45 45),(R Z5974 u68 68),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3528,(R Z6972 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R Z4904 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5476 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),Z6430,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3757,Z7163,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4080 u38 38) u102 102),(R (R Z7444 u28 28) u80 80),(R u1 Z38 1)⟩,⟨Z1049,(R Z5063 u84 84),Z1049,Z1049⟩,⟨Z2030,Z5636,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6772 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4318,(R Z7633 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),(R (R Z5160 u84 84) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2250,(R (R Z5752 u38 38) u102 102),Z2250,Z2250⟩,⟨Z3327,(R Z6870 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1560,(R Z5280 u107 107),Z1560,Z1560⟩,⟨Z2472,Z6046,Z2472,Z2472⟩,⟨Z3572,Z7048,Z3572,Z3572⟩⟩,⟨⟨Z778,Z4927,Z778,Z778⟩,⟨Z1768,(R (R Z5512 u93 93) u107 107),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6554 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3789,Z7204,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4123 u84 84),(R Z7485 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5097 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2105 u45 45),(R Z5663 u107 107),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z3048 121),(R (R Z6796 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4370 u93 93),(R Z7740 u28 28),(R u71 Z370 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5192 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2285,(R Z5796 u107 107),Z2285,Z2285⟩,⟨Z3384,Z6894,Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),(R Z4556 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1602 u93 93),(R Z5419 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2512 57),(R Z6174 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7073 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),Z4979,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6686,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3859,(R Z7249 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4163 u84 84),(R Z7527 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R Z5117 u84 84),Z1128,Z1128⟩,⟨(R Z2162 u58 58),Z5691,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6818 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4406 u93 93) u117 117),Z7798,(R u65 Z431 65)⟩,⟨Z1376,(R (R Z5231 u93 93) u117 117),Z1376,Z1376⟩,⟨(R (R u109 Z2347 109) u125 125),Z5846,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z699 u80 80),Z4650,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5449,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2590 116),Z6358,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3666,Z7103,Z3666,Z3666⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5003 u38 38) u102 102) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),(R Z5571 u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6730 u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3881,Z7287,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R Z7400 u80 80),(R u65 Z25 65)⟩,⟨Z971,Z5040,Z971,Z971⟩,⟨(R u7 Z1996 7),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6753 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4226,(R Z7592 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R (R Z5733 u38 38) u102 102),Z2210,Z2210⟩,⟨Z3256,(R Z6852 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨Z1461,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1461,Z1461⟩,⟨Z2435,(R (R Z5990 u28 28) u68 68),Z2435,Z2435⟩,⟨Z3545,Z6988,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R Z4909 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u38 38),Z5488,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2648 116),Z6462,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3762,Z7176,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4086 u107 107),(R (R Z7449 u28 28) u80 80),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5068 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5643 u117 117),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3019 57),(R (R Z6780 u68 68) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R Z7688 u28 28),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R Z5172 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2254,(R Z5760 u107 107),Z2254,Z2254⟩,⟨Z3339,(R Z6880 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4531 u38 38) u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1576,Z5293,Z1576,Z1576⟩,⟨(R Z2480 u64 64),Z6070,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R Z4957 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R Z5519 u93 93),Z1779,Z1779⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6606,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3805,(R Z7217 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4135 u84 84) u93 93),Z7498,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R Z5102 u84 84) u93 93),Z1112,Z1112⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5668 u117 117),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3069 u107 107),(R Z6801 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7745 u28 28),(R u1 Z396 1)⟩,⟨Z1358,(R (R Z5211 u38 38) u102 102),Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5802 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z4576 u117 117),Z657,Z657⟩,⟨Z1606,(R Z5426 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6190,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7078 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u26 Z869 26),Z4985,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1825,(R (R (R Z5541 u38 38) u93 93) u102 102),Z1825,Z1825⟩,⟨Z2837,(R Z6714 u68 68),Z2837,Z2837⟩,⟨Z3863,(R Z7254 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4176 u84 84) u117 117),Z7542,Z247⟩,⟨(R u7 Z1137 7),(R Z5122 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,(R Z5703 u117 117),Z2173,Z2173⟩,⟨(R u62 Z3191 62),(R Z6825 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4418 u93 93),Z7812,(R u26 (R u12 Z456 12) 26)⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨(R u62 Z2367 62),(R Z5858 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3500,Z6928,Z3500,Z3500⟩⟩,⟨⟨Z703,(R Z4659 u117 117),Z703,Z703⟩,⟨(R u1 Z1666 1),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3696,Z7124,Z3696,Z3696⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5008 u38 38) u102 102) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1861 116),(R Z5580 u93 93),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2914 120),(R Z6734 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3885,(R Z7295 u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4066 u93 93),(R Z7412 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5047 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z5611,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z6757 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,Z7605,(R u71 Z322 71)⟩,⟨Z1194,(R (R Z5148 u84 84) u107 107),Z1194,Z1194⟩,⟨Z2242,(R (R Z5738 u38 38) u102 102),Z2242,Z2242⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6859 u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4490,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1472 u30 30),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2452 u107 107),(R Z6003 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3550,Z7039,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z764 12),(R Z4914 u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1758,Z5494,Z1758,Z1758⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3776,(R (R Z7192 u28 28) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,(R Z7463 u80 80),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5088 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u120 Z2073 120),(R (R Z5653 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3029 57),(R (R Z6786 u68 68) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4336 u107 107),Z7708,(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5177 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u12 Z2258 12),Z5772,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3357,(R Z6886 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R (R Z4539 u38 38) u102 102) u117 117),Z599,Z599⟩,⟨Z1585,(R Z5299 u117 117),Z1585,Z1585⟩,⟨Z2491,Z6114,Z2491,Z2491⟩,⟨Z3596,Z7060,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4967 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z5525 u93 93),Z1790,Z1790⟩,⟨Z2741,Z6634,Z2741,Z2741⟩,⟨Z3824,Z7224,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4139 u84 84),Z7515,(R u12 Z158 12)⟩,⟨Z1118,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1118,Z1118⟩,⟨Z2143,(R Z5674 u107 107),Z2143,Z2143⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6807 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4383 u93 93),(R Z7751 u28 28),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),Z5217,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2325 109),(R (R Z5807 u107 107) u117 117),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z6903,Z3437,Z3437⟩⟩,⟨⟨(R Z677 u30 30),(R Z4596 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6218,Z2560,Z2560⟩,⟨Z3645,(R Z7085 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4991 u38 38) u102 102),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1833,(R (R Z5547 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u120 Z2856 120),(R Z6718 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3873,Z7267,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z284,Z4196,Z7553,Z284⟩,⟨(R u7 Z1146 7),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,(R (R Z5711 u38 38) u102 102),Z2183,Z2183⟩,⟨(R u126 Z3206 126),(R Z6834 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4427 u38 38) u102 102),Z7827,(R (R Z487 u76 76) u90 90)⟩,⟨Z1389,(R Z5243 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z5939,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,(R (R Z6936 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),Z4686,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R (R Z5462 u38 38) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,Z6390,Z2629,Z2629⟩,⟨Z3710,(R Z7132 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z924,Z5015,Z924,Z924⟩,⟨(R Z1894 u38 38),(R (R Z5587 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6739 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3915,(R Z7300 u80 80),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3967,(R Z7333 u28 28),(R u1 Z16 1)⟩,⟨Z942,(R Z5023 u107 107),Z942,Z942⟩,⟨(R u7 Z1984 7),Z5596,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z6744 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4211 u38 38) u102 102),(R Z7578 u28 28),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5133 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2194,Z2194⟩,⟨Z3211,(R (R Z6841 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4450,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1427,Z5251,Z1427,Z1427⟩,⟨Z2407,(R Z5963 u68 68),Z2407,Z2407⟩,⟨Z3524,(R Z6949 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z4714 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5472,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z6418,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,Z7153,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R Z7427 u80 80),(R u65 Z34 65)⟩,⟨Z1032,(R Z5060 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z5623 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R (R Z6764 u68 68) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4314 u93 93),Z7615,(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R Z5156 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2247,(R (R Z5746 u38 38) u102 102),Z2247,Z2247⟩,⟨Z3323,(R Z6865 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4516 u38 38) u102 102),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨Z2459,(R Z6018 u68 68),Z2459,Z2459⟩,⟨Z3568,Z7044,Z3568,Z3568⟩⟩,⟨⟨Z774,(R Z4920 u84 84),Z774,Z774⟩,⟨(R Z1763 u102 102),Z5508,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3784,(R Z7199 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4118,(R Z7471 u80 80),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5093 u84 84) u107 107),Z1095,Z1095⟩,⟨(R u57 Z2086 57),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z6793 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4356 u117 117),(R Z7734 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5183 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2279,Z5782,Z2279,Z2279⟩,⟨Z3378,(R Z6891 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z626,(R (R Z4550 u38 38) u102 102),Z626,Z626⟩,⟨Z1598,(R Z5308 u117 117),Z1598,Z1598⟩,⟨(R (R Z2506 u80 80) u128 128),Z6138,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3613,(R Z7070 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4975 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2781 62),Z6674,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3841,Z7244,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7524 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5114 u84 84) u93 93),Z1125,Z1125⟩,⟨(R Z2159 u58 58),Z5687,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u116 Z3117 116),(R Z6813 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4398 u93 93),Z7777,(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5226 u93 93) u107 107),Z1373,Z1373⟩,⟨(R (R u109 Z2344 109) u125 125),Z5841,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3452,Z6918,Z3452,Z3452⟩⟩,⟨⟨Z687,(R Z4614 u107 107),Z687,Z687⟩,⟨Z1643,(R Z5445 u107 107),Z1643,Z1643⟩,⟨(R Z2585 u58 58),(R Z6334 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3658,Z7094,Z3658,Z3658⟩⟩,⟨⟨Z887,Z5000,Z887,Z887⟩,⟨(R u116 Z1847 116),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2868,(R Z6724 u68 68),Z2868,Z2868⟩,⟨Z3878,Z7274,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u84 84),Z7342,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5036,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5601 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),(R (R Z6749 u68 68) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4216,(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R (R Z6847 u28 28) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4467,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5256,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2429 109),(R Z5978 u68 68),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R Z4906 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R (R Z5477 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),Z6434,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3758,Z7167,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R (R Z7445 u28 28) u80 80),(R u1 Z39 1)⟩,⟨Z1050,(R (R Z5064 u84 84) u107 107),Z1050,Z1050⟩,⟨Z2035,Z5638,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6774 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,Z7639,(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1222,Z1222⟩,⟨(R u12 Z2251 12),(R Z5754 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3328,(R Z6874 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4526 u38 38) u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1566,(R Z5283 u107 107),Z1566,Z1566⟩,⟨(R Z2475 u64 64),Z6054,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩,⟨⟨Z782,Z4931,Z782,Z782⟩,⟨Z1770,(R Z5515 u93 93),Z1770,Z1770⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6566 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3792,(R Z7205 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u84 84),(R Z7491 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5098 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5665,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3055 121),(R Z6797 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4371 u93 93),(R Z7741 u28 28),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5208 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u107 107),(R (R Z5798 u107 107) u117 117),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨(R Z1603 u93 93),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2518 57),Z6178,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z7074 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z859,(R (R Z4980 u38 38) u102 102),Z859,Z859⟩,⟨Z1820,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6690,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,(R Z7250 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4166 u84 84),(R Z7528 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5118 u84 84) u107 107),Z1129,Z1129⟩,⟨Z2164,(R Z5694 u117 117),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6819 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4407 u93 93) u117 117),Z7799,Z440⟩,⟨Z1378,(R Z5233 u93 93),Z1378,Z1378⟩,⟨Z2348,(R Z5848 u117 117),Z2348,Z2348⟩,⟨Z3470,Z6923,Z3470,Z3470⟩⟩,⟨⟨(R Z700 u80 80),Z4651,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5452,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2598 116),(R Z6362 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,(R Z7108 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5005 u38 38) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1855,(R Z5572 u93 93),Z1855,Z1855⟩,⟨(R u120 Z2908 120),(R Z6731 u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3882,Z7291,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R (R Z7401 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z973,Z5042,Z973,Z973⟩,⟨(R u7 Z1997 7),(R (R Z5606 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R Z7593 u28 28),(R u71 Z319 71)⟩,⟨Z1177,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z1177,Z1177⟩,⟨Z2212,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2212,Z2212⟩,⟨Z3257,(R Z6856 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z531,(R Z4478 u107 107),Z531,Z531⟩,⟨(R Z1469 u30 30),(R (R Z5261 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,(R Z5994 u68 68),Z2437,Z2437⟩,⟨Z3546,Z7018,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5489,Z1740,Z1740⟩,⟨(R u116 Z2649 116),(R Z6494 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3763,(R Z7188 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u107 107),(R (R Z7450 u28 28) u80 80),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5069 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),Z5646,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z6782 u68 68) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4331,(R Z7690 u28 28),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5173 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2255 12),Z5768,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3351,(R Z6882 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4534 u38 38) u102 102),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1577,Z5296,Z1577,Z1577⟩,⟨Z2481,Z6082,Z2481,Z2481⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1782,Z1782⟩,⟨Z2720,Z6610,Z2720,Z2720⟩,⟨Z3806,Z7219,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4136 u84 84) u93 93),(R Z7502 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R Z5103 u84 84) u93 93),Z1113,Z1113⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5670,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3071,(R Z6802 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7747 u28 28),(R u1 Z398 1)⟩,⟨Z1361,Z5212,Z1361,Z1361⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5803 u107 107) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨Z1614,(R Z5429 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7079 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u26 Z873 26),Z4986,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1827,(R (R Z5542 u93 93) u107 107),Z1827,Z1827⟩,⟨Z2842,(R Z6715 u68 68),Z2842,Z2842⟩,⟨Z3864,(R Z7256 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z268,(R Z4182 u84 84),Z7547,Z268⟩,⟨(R u7 Z1139 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,Z5707,Z2175,Z2175⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6829 u28 28) u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4419 u93 93),Z7814,(R u26 Z459 26)⟩,⟨Z1385,(R Z5238 u107 107),Z1385,Z1385⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5859 u117 117),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3501,(R Z6932 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z704 u80 80),Z4666,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1668 1),(R (R Z5457 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3703,(R Z7128 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5010 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),(R (R Z5582 u93 93) u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6735 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3886,(R (R Z7297 u28 28) u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4067 u93 93),(R (R Z7413 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5052 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z5613 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6759 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),Z7607,(R u71 Z324 71)⟩,⟨Z1199,(R Z5150 u84 84),Z1199,Z1199⟩,⟨Z2243,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2243,Z2243⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6860 u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4494,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5266 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z6006 u68 68),Z2454,Z2454⟩,⟨Z3551,Z7040,Z3551,Z3551⟩⟩,⟨⟨(R u12 Z765 12),(R Z4915 u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1759 u102 102),(R Z5495 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2665,Z6510,Z2665,Z2665⟩,⟨Z3778,(R Z7194 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R Z7464 u80 80),(R u65 Z67 65)⟩,⟨Z1082,(R Z5089 u84 84),Z1082,Z1082⟩,⟨(R u120 Z2075 120),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3030 57),(R (R Z6788 u68 68) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,Z7713,(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5178 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2259,Z5774,Z2259,Z2259⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R (R Z4540 u38 38) u102 102) u117 117),Z620,Z620⟩,⟨Z1586,Z5301,Z1586,Z1586⟩,⟨(R Z2501 u128 128),Z6118,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3608,Z7061,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z5526 u93 93),Z1791,Z1791⟩,⟨Z2744,Z6638,Z2744,Z2744⟩,⟨Z3825,Z7227,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4142 u84 84),Z7517,(R u12 Z159 12)⟩,⟨Z1119,(R (R Z5109 u84 84) u93 93),Z1119,Z1119⟩,⟨Z2145,(R Z5675 u107 107),Z2145,Z2145⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6808 u28 28) u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4384 u93 93),(R Z7753 u28 28),(R u65 Z418 65)⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨(R u109 Z2332 109),(R (R Z5812 u107 107) u117 117),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨(R Z678 u30 30),(R Z4598 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6231,Z2579,Z2579⟩,⟨Z3647,Z7087,Z3647,Z3647⟩⟩,⟨⟨(R u26 Z879 26),(R Z4993 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1836,(R Z5549 u93 93),Z1836,Z1836⟩,⟨(R u120 Z2857 120),(R Z6719 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3874,Z7268,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z287,(R Z4199 u93 93),Z7557,Z287⟩,⟨(R u7 Z1148 7),(R Z5128 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,(R (R Z5712 u38 38) u102 102),Z2185,Z2185⟩,⟨(R u126 Z3207 126),(R Z6835 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4430,Z7843,(R Z488 u76 76)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z5954 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3510,(R Z6937 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z713 7),Z4687,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5464 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6402,Z2632,Z2632⟩,⟨Z3712,(R Z7133 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z926,Z5016,Z926,Z926⟩,⟨(R Z1897 u45 45),Z5588,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6740 u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R Z3919 u93 93),(R Z7303 u80 80),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3971,Z7336,(R u1 Z18 1)⟩,⟨Z943,(R (R Z5025 u107 107) u117 117),Z943,Z943⟩,⟨(R u7 Z1986 7),Z5597,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),(R Z6745 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4212 u38 38) u102 102),Z7581,(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2196,Z2196⟩,⟨Z3231,(R (R Z6843 u28 28) u68 68),Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4454 u117 117),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5252,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2408,(R Z5966 u68 68),Z2408,Z2408⟩,⟨Z3525,Z6955,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),(R Z4715 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5474 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),Z6422,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3754,Z7154,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4078 u38 38) u102 102),(R Z7437 u80 80),(R u1 Z36 1)⟩,⟨Z1044,(R Z5061 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6767 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u93 93),Z7623,(R u71 Z329 71)⟩,⟨Z1210,(R (R Z5158 u84 84) u107 107),Z1210,Z1210⟩,⟨Z2248,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2248,Z2248⟩,⟨Z3325,(R Z6866 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1554,(R Z5278 u107 107),Z1554,Z1554⟩,⟨Z2461,(R Z6026 u68 68),Z2461,Z2461⟩,⟨Z3569,Z7045,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z776 12),Z4925,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1764 u102 102),(R Z5509 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6542 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3786,Z7202,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4119,(R Z7479 u80 80),(R Z87 u68 68)⟩,⟨(R Z1097 u30 30),(R Z5095 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2097 57),(R (R Z5661 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),(R Z6794 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R Z7736 u28 28),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5186 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,(R Z5784 u117 117),Z2280,Z2280⟩,⟨Z3380,Z6892,Z3380,Z3380⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4552 u38 38) u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1600 u93 93),Z5312,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2507,Z6154,Z2507,Z2507⟩,⟨Z3614,(R Z7071 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R Z4977 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2790 62),Z6675,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,Z7245,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4155 u84 84) u107 107),(R Z7525 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z5115 u84 84),Z1126,Z1126⟩,⟨(R Z2160 u58 58),Z5688,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3120 u128 128),(R Z6814 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u93 93),Z7778,(R u65 Z428 65)⟩,⟨Z1374,(R Z5229 u93 93),Z1374,Z1374⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5843 u117 117),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3454,Z6919,Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z4618 u107 107),Z695,Z695⟩,⟨(R Z1654 u128 128),Z5447,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6350,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3661,(R Z7097 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z897,Z5001,Z897,Z897⟩,⟨Z1849,(R (R Z5557 u93 93) u107 107),Z1849,Z1849⟩,⟨Z2869,(R Z6726 u68 68),Z2869,Z2869⟩,⟨Z3879,Z7275,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,Z7379,(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z5037,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5602 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z6750 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4218 u107 107),(R Z7590 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2207,Z2207⟩,⟨Z3254,(R Z6849 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4470 u38 38) u102 102),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5257,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u109 Z2430 109),(R Z5982 u68 68),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3531,Z6978,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4907 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5479 u107 107),Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z6438,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3759,(R Z7173 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R (R Z7446 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z5066 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2048,(R Z5639 u117 117),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6775 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4326 u38 38) u102 102),(R Z7643 u28 28),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R (R Z5163 u84 84) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2252 12),(R (R Z5757 u107 107) u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3333,(R Z6875 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4527 u38 38) u102 102),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1568,(R Z5284 u107 107),Z1568,Z1568⟩,⟨(R Z2477 u64 64),Z6058,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z7050,Z3575,Z3575⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨Z1771,(R Z5516 u93 93),Z1771,Z1771⟩,⟨(R u116 Z2706 116),Z6586,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3801,Z7211,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4130 u84 84),Z7494,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5100 u84 84),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z5666,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R Z6798 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,(R Z4374 u93 93),(R Z7743 u28 28),Z387⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5800 u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3386,Z6896,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4564,Z653,Z653⟩,⟨Z1604,(R (R Z5422 u93 93) u107 107),Z1604,Z1604⟩,⟨(R u121 Z2535 121),Z6182,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7075 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z864,Z4981,Z864,Z864⟩,⟨Z1822,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1822,Z1822⟩,⟨Z2825,Z6698,Z2825,Z2825⟩,⟨Z3861,(R Z7252 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4167 u84 84),(R Z7530 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5120 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2167,Z5696,Z2167,Z2167⟩,⟨(R u62 Z3181 62),(R Z6821 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4414 u93 93),Z7800,(R u26 (R u12 Z452 12) 26)⟩,⟨Z1379,Z5235,Z1379,Z1379⟩,⟨(R u62 Z2360 62),Z5852,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3489,Z6924,Z3489,Z3489⟩⟩,⟨⟨(R Z701 u80 80),Z4654,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5453,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2599 116),(R Z6363 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3690,Z7114,Z3690,Z3690⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5006 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1856 116),(R (R Z5573 u93 93) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6732 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3883,(R Z7293 u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R Z7404 u80 80),(R u65 Z27 65)⟩,⟨Z976,(R Z5043 u117 117),Z976,Z976⟩,⟨(R u71 Z2007 71),(R Z5608 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z6755 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4230,(R Z7594 u28 28),(R u71 Z320 71)⟩,⟨Z1182,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1182,Z1182⟩,⟨Z2213,(R (R Z5736 u38 38) u102 102),Z2213,Z2213⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6857 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4480 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),(R (R Z5262 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2441 109),(R Z5998 u68 68),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3547,Z7037,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R Z4911 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5490 u117 117),Z1746,Z1746⟩,⟨Z2651,Z6498,Z2651,Z2651⟩,⟨Z3764,(R Z7189 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R (R Z7452 u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z1076,(R Z5071 u84 84),Z1076,Z1076⟩,⟨(R u120 Z2062 120),(R Z5648 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3021 57),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4332,(R Z7693 u28 28),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5174 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2256,Z5769,Z2256,Z2256⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4535 u38 38) u102 102),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1579,Z5297,Z1579,Z1579⟩,⟨Z2482,Z6102,Z2482,Z2482⟩,⟨Z3593,(R Z7058 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z825 1),Z4960,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R Z5522 u93 93),Z1787,Z1787⟩,⟨Z2735,Z6614,Z2735,Z2735⟩,⟨Z3809,Z7220,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4137 u84 84),Z7508,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1114,Z1114⟩,⟨Z2136,Z5671,Z2136,Z2136⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6803 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7749 u28 28),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),(R Z5213 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u76 76),(R Z5805 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3433,Z6901,Z3433,Z3433⟩⟩,⟨⟨(R Z675 u30 30),Z4586,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5430 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),Z6199,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7082,Z3641,Z3641⟩⟩,⟨⟨(R u26 Z875 26),(R Z4987 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1829,(R Z5545 u93 93),Z1829,Z1829⟩,⟨(R Z2848 u56 56),(R (R Z6716 u68 68) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3866,Z7261,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4186 u84 84),Z7548,(R Z269 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2177,Z2177⟩,⟨(R u126 Z3204 126),(R Z6831 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z473,Z4422,Z7823,Z473⟩,⟨Z1387,Z5241,Z1387,Z1387⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5864 u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3505,(R Z6933 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z705,Z4671,Z705,Z705⟩,⟨(R u1 Z1672 1),(R (R Z5458 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z6382,Z2625,Z2625⟩,⟨Z3707,(R Z7129 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z917,(R (R Z5011 u38 38) u102 102),Z917,Z917⟩,⟨Z1871,(R (R Z5583 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6737 u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3899,(R Z7298 u80 80),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u93 93),(R Z7416 u80 80),(R u65 Z31 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5056,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6760 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4250,Z7608,(R u71 Z325 71)⟩,⟨Z1203,(R Z5151 u84 84),Z1203,Z1203⟩,⟨Z2244,(R (R Z5741 u38 38) u102 102),Z2244,Z2244⟩,⟨Z3317,(R Z6862 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u107 107),Z4506,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R (R Z5267 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2455,(R Z6010 u68 68),Z2455,Z2455⟩,⟨Z3563,Z7041,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z770 12),(R Z4916 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1760 u102 102),Z5498,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6514,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3780,(R Z7195 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R Z7465 u80 80),(R u65 Z68 65)⟩,⟨Z1088,(R Z5090 u84 84),Z1088,Z1088⟩,⟨(R u120 Z2076 120),(R (R Z5656 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3031 57),(R (R Z6789 u68 68) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4344,Z7714,(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R (R Z5179 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2260 12),(R Z5775 u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4546 u38 38) u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1588,Z5302,Z1588,Z1588⟩,⟨(R (R Z2503 u80 80) u128 128),Z6122,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3609,Z7064,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4970 u93 93) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),(R Z5527 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2745,Z6639,Z2745,Z2745⟩,⟨Z3830,(R Z7228 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4146 u38 38) u84 84) u102 102),Z7518,(R u12 Z161 12)⟩,⟨Z1121,(R (R Z5110 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2151,(R (R Z5676 u107 107) u117 117),Z2151,Z2151⟩,⟨(R u116 Z3105 116),(R Z6809 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4386 u93 93) u107 107),(R Z7759 u28 28),(R u65 Z421 65)⟩,⟨Z1369,(R Z5222 u93 93),Z1369,Z1369⟩,⟨(R u109 Z2334 109),(R Z5816 u107 107),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3446,Z6906,Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z4599 u107 107),Z683,Z683⟩,⟨Z1633,Z5441,Z1633,Z1633⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6294 u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3649,Z7088,Z3649,Z3649⟩⟩,⟨⟨(R u26 Z881 26),Z4995,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1842 u52 52),(R Z5550 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 Z2858 120),(R Z6720 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3875,Z7269,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z290,Z4203,Z7563,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2186,Z2186⟩,⟨(R u126 Z3208 126),(R Z6838 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4434 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1391,(R (R Z5247 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u126 Z2393 126),(R Z5958 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R Z6938 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),Z4690,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z6406,Z2633,Z2633⟩,⟨Z3713,Z7145,Z3713,Z3713⟩⟩,⟨⟨Z935,(R Z5017 u117 117),Z935,Z935⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5589 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2938 57),(R Z6741 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3927,Z7320,Z3927,Z3927⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30059 ok30059)
