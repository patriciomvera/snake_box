import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s17758 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138001461313598) (lf 548869) (lf 548869)) (lf 4228259887) (lf 66526426865689) (lf 3391835)) (node (node (lf 3288473613) (lf 1130531063375659082) (lf 3288473613) (lf 3288473613)) (lf 12685107357) (lf 9076870068535266394278) (lf 128653061865496)) (node (node (lf 10268876937) (lf 6493920523659648335884) (lf 10268876937) (lf 10268876937)) (lf 954875284611965060) (lf 1728691) (lf 1835104)) (node (node (lf 3422904355) (lf 855785095410728998) (lf 3422904355) (lf 3422904355)) (lf 5436465227) (lf 3178773) (lf 138001058430984))) (node (node (node (lf 1409392645) (lf 1103509463195516966) (lf 1409392645) (lf 1409392645)) (lf 16040452263) (lf 1558297154291318810) (lf 3359091)) (node (node (lf 1543675923) (lf 8559955857719852957704) (lf 1543675923) (lf 1543675923)) (lf 105565935583390) (lf 13355929156955920744490) (lf 116558702215196)) (node (node (lf 1286173) (lf 792723704303190036) (lf 1286173) (lf 1286173)) (lf 57730333810761) (lf 1153058410315284712) (lf 116560715481146)) (node (node (lf 1324114368627269666) (lf 828759099868315690) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1712209) (lf 3227943) (lf 134702523580428))) (node (node (node (lf 9740205143287027277828) (lf 1130517867491098672) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1466419) (lf 1843297) (lf 3383707)) (node (node (lf 83418980732527781374738436) (lf 828755799051681800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953526449) (lf 15906480301) (lf 8265096202707324796972)) (node (node (lf 6375596055) (lf 747687708432056346) (lf 6375596055) (lf 6375596055)) (lf 5302231115) (lf 1153058959936815292) (lf 9150593976835685220424)) (node (node (lf 102816082665643) (lf 8560226095687728234544) (lf 102816082665643) (lf 102816082665643)) (lf 696403) (lf 3506485) (lf 1130531059751780372))) (node (node (node (lf 112711552835717) (lf 138004280049768) (lf 112711552835717) (lf 112711552835717)) (lf 136352328261784) (lf 15772442819) (lf 102264782405656)) (node (node (lf 152834129723415) (lf 855758701897170952) (lf 152834129723415) (lf 152834129723415)) (lf 5704851525) (lf 811091) (lf 136351925076026)) (node (node (lf 10537345169) (lf 999895885306118192) (lf 10537345169) (lf 10537345169)) (lf 42336231399437) (lf 3383707) (lf 136354475212896)) (node (node (lf 1351139264859291660) (lf 936853182003937342) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 117112149942421) (lf 3244363) (lf 1130496975293464602)))) (node (node (node (node (lf 1161964990027153412) (lf 134705745002600) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 7449468971) (lf 66526426767385) (lf 3408225)) (node (node (lf 5436219409) (lf 1130534362313244752) (lf 5436219409) (lf 5436219409)) (lf 864795044787617948) (lf 8121032807) (lf 102265050841116)) (node (node (lf 828746454143238280) (lf 7453151215494289850380) (lf 828746454143238280) (lf 828746454143238280)) (lf 15503843529) (lf 991351) (lf 1917034)) (node (node (lf 12013838499) (lf 101166210547750) (lf 12013838499) (lf 12013838499)) (lf 7449731147) (lf 3162391) (lf 137997836812296))) (node (node (node (lf 10000343173) (lf 138001058709546) (lf 10000343173) (lf 10000343173)) (lf 3288719405) (lf 761933) (lf 3449251)) (node (node (lf 10403094675) (lf 747687707224096776) (lf 10403094675) (lf 10403094675)) (lf 1581121) (lf 9224444023324234301610) (lf 126454307012636)) (node (node (lf 10537361557) (lf 747678907909849108) (lf 10537361557) (lf 10537361557)) (lf 14027399365) (lf 2056379) (lf 9150639005135377612858)) (node (node (lf 126455515504802) (lf 855785096081817648) (lf 126455515504802) (lf 126455515504802)) (lf 12396576851988690042896) (lf 3162411) (lf 1130534357749841932))) (node (node (node (lf 109960827576452) (lf 1130531061630828592) (lf 109960827576452) (lf 109960827576452)) (lf 12550824099) (lf 1585320401457348688) (lf 7084324427007554584600)) (node (node (lf 117108257235077) (lf 7231916385199915925512) (lf 117108257235077) (lf 117108257235077)) (lf 9445602264933595545776) (lf 7449960527) (lf 8634085127377715462188)) (node (node (lf 1564831) (lf 936849887898239002) (lf 1564831) (lf 1564831)) (lf 7181262915) (lf 210014640521278) (lf 8486457149184428113996)) (node (node (lf 129205167038635) (lf 104465953390654) (lf 129205167038635) (lf 129205167038635)) (lf 1728707) (lf 3211583) (lf 1130496975025029142))) (node (node (node (lf 918828891648401540) (lf 1130517868430622782) (lf 918828891648401540) (lf 918828891648401540)) (lf 1414164371814629402) (lf 195720318353506) (lf 8265042148516679974936)) (node (node (lf 86871620378770) (lf 882780299661443080) (lf 86871620378770) (lf 86871620378770)) (lf 112713432342723) (lf 2023669) (lf 128655746220096)) (node (node (lf 15100780689) (lf 107764488896580) (lf 15100780689) (lf 15100780689)) (lf 114912724082829) (lf 3260681) (lf 1130480481410842632)) (node (node (lf 103915728511141) (lf 8191291225207982391364) (lf 103915728511141) (lf 103915728511141)) (lf 134154714382484) (lf 3293521) (lf 1130507970409906202)))) (node (node (node (node (lf 1335443) (lf 1130500274633703462) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 12691900403601361141784) (lf 3424613)) (node (node (lf 14026940557) (lf 1130534363252768862) (lf 14026940557) (lf 14026940557)) (lf 4362592287) (lf 860233) (lf 1277980)) (node (node (lf 10404224882845128286226) (lf 8559955859918876213260) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 126457663258818) (lf 2040055) (lf 105565599039546)) (node (node (lf 15235080355) (lf 855775194571587622) (lf 15235080355) (lf 15235080355)) (lf 14966989007) (lf 3293463) (lf 1130534357481406472))) (node (node (node (lf 11074117765) (lf 1130517867088445482) (lf 11074117765) (lf 11074117765)) (lf 11215908654132681342992) (lf 6241820749) (lf 3375485)) (node (node (lf 12013756563) (lf 909817293809729544) (lf 12013756563) (lf 12013756563)) (lf 12953575613) (lf 893035) (lf 7527109346167288709164)) (node (node (lf 10537312397) (lf 936849887495585812) (lf 10537312397) (lf 10537312397)) (lf 14027399305) (lf 2056429) (lf 123158187999296)) (node (node (lf 7046832137) (lf 1044936280431722544) (lf 7046832137) (lf 7046832137)) (lf 123709085556937) (lf 3309867) (lf 1130494775867523092))) (node (node (node (lf 24740152582149) (lf 134703329247300) (lf 24740152582149) (lf 24740152582149)) (lf 20669939732) (lf 140752589668560) (lf 8633850929201975492632)) (node (node (lf 954848893111279762) (lf 855785093397463048) (lf 954848893111279762) (lf 954848893111279762)) (lf 14161584323) (lf 131407344877774) (lf 9150638997438796218412)) (node (node (lf 14966579355) (lf 909818395200405542) (lf 14966579355) (lf 14966579355)) (lf 113263389532354) (lf 17248821441) (lf 136353133035596)) (node (node (lf 837765199746654370) (lf 1071967774337515594) (lf 837765199746654370) (lf 837765199746654370)) (lf 51133264076869) (lf 3440961) (lf 1130514567211335702))) (node (node (node (lf 1433745) (lf 1130534361105285182) (lf 1433745) (lf 1433745)) (lf 102816351084699) (lf 1892455) (lf 112160387203096)) (node (node (lf 48929945346057) (lf 936823495189987336) (lf 48929945346057) (lf 48929945346057)) (lf 112713432342661) (lf 2007219) (lf 1638472)) (node (node (lf 864778000343957648) (lf 127555698196584) (lf 864778000343957648) (lf 864778000343957648)) (lf 114912724033677) (lf 3244301) (lf 134701181370376)) (node (lf 6936768500368374268044) (lf 1826967) (lf 3473749) (lf 1130525562596212762)))) (node (node (node (node (lf 1089541) (lf 1130514568285077542) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 6375956507) (lf 3457387)) (node (node (lf 1450129) (lf 6124985639985762959368) (lf 1450129) (lf 1450129)) (lf 106115691405487) (lf 16644907208) (lf 109961632350236)) (node (node (lf 86871888846994) (lf 936849886958714892) (lf 86871888846994) (lf 86871888846994)) (lf 44535120437257) (lf 206716307161192) (lf 8633995063081749282874)) (node (node (lf 11544076450) (lf 882796792335859750) (lf 11544076450) (lf 11544076450)) (lf 16040714443) (lf 3244315) (lf 137999716286476))) (node (node (node (lf 13221798021) (lf 134702523875376) (lf 13221798021) (lf 13221798021)) (lf 105564995961004) (lf 778319) (lf 3473789)) (node (node (lf 1946329107) (lf 828753600028393480) (lf 1946329107) (lf 1946329107)) (lf 17248559295) (lf 892973) (lf 7822320301741961707564)) (node (node (lf 2080595991) (lf 999889287296827414) (lf 2080595991) (lf 2080595991)) (lf 128106595131529) (lf 2105533) (lf 112163608428616)) (node (node (lf 10994520702001000833058) (lf 7674728336952530599984) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 941365585509941392) (lf 3375413) (lf 1130507970007253012))) (node (node (node (lf 112709673787525) (lf 16443179096) (lf 112709673787525) (lf 112709673787525)) (lf 12886417560) (lf 7181492323) (lf 105563317338136)) (node (node (lf 1237015) (lf 101164197281800) (lf 1237015) (lf 1237015)) (lf 1859779) (lf 1076488969238724782) (lf 123157785346106)) (node (node (lf 12953313437) (lf 101166882258992) (lf 12953313437) (lf 12953313437)) (lf 128656686538946) (lf 3252619) (lf 126458065109076)) (node (node (lf 1053944579064422562) (lf 127555697705048) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12544200349672429731860) (lf 3260741) (lf 1103509462121775126))) (node (node (node (lf 1695919) (lf 1130534361507938372) (lf 1695919) (lf 1695919)) (lf 9224218816401005428890) (lf 131407277777063) (lf 9150539907251877609496)) (node (node (lf 84122774184073) (lf 5682263784414951669772) (lf 84122774184073) (lf 84122774184073)) (lf 7822338331541218279556) (lf 2056403) (lf 123159530176596)) (node (node (lf 1008911880251703440) (lf 828755801064947750) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1062963875027697804) (lf 3211535) (lf 1130496974085505032)) (node (lf 8707709974640019669132) (lf 66526963769429) (lf 3227993) (lf 134701986906160))))) (node (node (node (node (node (lf 286739) (lf 138002266619978) (lf 286739) (lf 286739)) (lf 7449485359) (lf 66526963769417) (lf 3440987)) (node (node (lf 5435957261) (lf 1130534361910591562) (lf 5435957261) (lf 5435957261)) (lf 12953559213) (lf 1908841) (lf 136349643374616)) (node (node (lf 12416393365) (lf 828743704692031500) (lf 12416393365) (lf 12416393365)) (lf 1646787) (lf 9224480056518695862450) (lf 128658296356966)) (node (node (lf 6644129827) (lf 882806693175001126) (lf 6644129827) (lf 6644129827)) (lf 6376005711) (lf 3195157) (lf 1130507969201946632))) (node (node (node (lf 4630618117) (lf 1130531060959739942) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 1558296054108602394) (lf 3252619)) (node (node (lf 1812111379) (lf 738675010411118600) (lf 1812111379) (lf 1812111379)) (lf 864796144299262110) (lf 131407411765419) (lf 9150539909450900865052)) (node (node (lf 15944730714125) (lf 882795696850763796) (lf 15944730714125) (lf 15944730714125)) (lf 48933703852041) (lf 1153058410315284664) (lf 8634085135074296856634)) (node (node (lf 11678310562) (lf 936849888971980842) (lf 11678310562) (lf 11678310562)) (lf 44535523156041) (lf 3260711) (lf 1130514566540247052))) (node (node (node (lf 110511187370117) (lf 138000521166896) (lf 110511187370117) (lf 110511187370117)) (lf 483379) (lf 53332690018385) (lf 3408255)) (node (node (lf 117108257235091) (lf 7231889363602151653384) (lf 117108257235091) (lf 117108257235091)) (lf 141300197695665) (lf 130307833036972) (lf 8634031084182186917932)) (node (node (lf 6375858207) (lf 792723704705843226) (lf 6375858207) (lf 6375858207)) (lf 5167996995) (lf 7986864191) (lf 128656283091016)) (node (node (lf 129204361732267) (lf 1044931877553242160) (lf 129204361732267) (lf 129204361732267)) (lf 1745107) (lf 3522869) (lf 1130534358286712852))) (node (node (node (lf 112711552966797) (lf 138004682702958) (lf 112711552966797) (lf 112711552966797)) (lf 136352328261784) (lf 15772442787) (lf 8486367048604578218008)) (node (node (lf 152834129715218) (lf 8560145008904202862600) (lf 152834129715218) (lf 152834129715218)) (lf 5704884293) (lf 811059) (lf 112163071557696)) (node (node (lf 12953297049) (lf 1044931881579905072) (lf 12953297049) (lf 12953297049)) (lf 44535388872717) (lf 3178761) (lf 128658296356966)) (node (node (lf 97318390292645) (lf 7674755369545411149892) (lf 97318390292645) (lf 97318390292645)) (lf 134154714497220) (lf 3178833) (lf 1130500273828397082)))) (node (node (node (node (lf 1204357) (lf 138004682539118) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 12691900407449987481672) (lf 3490145)) (node (node (lf 9731940489) (lf 138003608223832) (lf 9731940489) (lf 9731940489)) (lf 1564735) (lf 7047274569) (lf 105563585773596)) (node (node (lf 1269787) (lf 7674512144379207122956) (lf 1269787) (lf 1269787)) (lf 1892553) (lf 8121147495) (lf 136355146301546)) (node (node (lf 15235063971) (lf 999900283486847014) (lf 15235063971) (lf 15235063971)) (lf 7449862223) (lf 3211543) (lf 1130525561388253192))) (node (node (node (lf 11074084997) (lf 1130507971483648042) (lf 11074084997) (lf 11074084997)) (lf 4362477613) (lf 761885) (lf 3539321)) (node (node (lf 12013707411) (lf 792723703497883656) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 9224435015574619766954) (lf 136349911810076)) (node (node (lf 10537361549) (lf 8560036929110215540756) (lf 10537361549) (lf 10537361549)) (lf 15638012101) (lf 893021) (lf 136351925076026)) (node (node (lf 3288653833) (lf 909828291610361904) (lf 3288653833) (lf 3288653833)) (lf 12396644407632502292496) (lf 3195179) (lf 1130485979774369812))) (node (node (node (lf 109961364447364) (lf 1130534360165761072) (lf 109961364447364) (lf 109961364447364)) (lf 12550824083) (lf 15101321425) (lf 7379472332187444281368)) (node (node (lf 117108525670533) (lf 7674638242969750470664) (lf 117108525670533) (lf 117108525670533)) (lf 5033730115) (lf 13503516619794991923246) (lf 123156845821996)) (node (node (lf 1826975) (lf 7674728324857902694426) (lf 1826975) (lf 1826975)) (lf 12175328513094859710530) (lf 210014103650366) (lf 116561923440716)) (node (node (lf 102816082649251) (lf 936856486981271620) (lf 102816082649251) (lf 102816082649251)) (lf 1728659) (lf 3350935) (lf 1130500273559961622))) (node (node (node (lf 918828892453732493) (lf 138001460691006) (lf 918828892453732493) (lf 918828892453732493)) (lf 1414162721943142426) (lf 195720049868868) (lf 8633977029991542095896)) (node (node (lf 1253401) (lf 8191237149027105013768) (lf 1253401) (lf 1253401)) (lf 117111478853827) (lf 2056437) (lf 1572928)) (node (node (lf 15101075613) (lf 114361558663248) (lf 15101075613) (lf 15101075613)) (lf 112713566560397) (lf 3326217) (lf 1130484879457419272)) (node (node (lf 97318390243469) (lf 8781587035567761784900) (lf 97318390243469) (lf 97318390243469)) (lf 1827027) (lf 3342673) (lf 1130514567479771162)))) (node (node (node (node (lf 1597587) (lf 134702523793446) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 12691900407449987383320) (lf 3457381)) (node (node (lf 1187977) (lf 1130534363923857512) (lf 1187977) (lf 1187977)) (lf 4228341807) (lf 136904835915977) (lf 102265050841116)) (node (node (lf 102815008792731) (lf 8781316788803793485836) (lf 102815008792731) (lf 102815008792731)) (lf 1646665) (lf 2023655) (lf 8633977048683239768122)) (node (node (lf 12013887651) (lf 8560145025396877279270) (lf 12013887651) (lf 12013887651)) (lf 16040730831) (lf 3326231) (lf 1103463281961631756))) (node (node (node (lf 13221601413) (lf 138000118513706) (lf 13221601413) (lf 13221601413)) (lf 106114751783085) (lf 6241820701) (lf 3391869)) (node (node (lf 14161240211) (lf 90169081004040) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 7315742797) (lf 8633913990591875072044)) (node (node (lf 12684861589) (lf 7453367392674450538516) (lf 12684861589) (lf 12684861589)) (lf 15638012041) (lf 2056381) (lf 128655746220096)) (node (node (lf 162734700544008) (lf 1071957878195994672) (lf 162734700544008) (lf 162734700544008)) (lf 114912724066449) (lf 3457325) (lf 1130496974890811412))) (node (node (node (lf 9887652997286160605188) (lf 138002266783818) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 20669939732) (lf 1859683) (lf 94568200896536)) (node (node (lf 954846693886673028) (lf 882806691161735176) (lf 954846693886673028) (lf 954846693886673028)) (lf 15235326147) (lf 131407344877742) (lf 136350985551916)) (node (node (lf 12819095703) (lf 91270471680038) (lf 12819095703) (lf 12819095703)) (lf 1053955576194228418) (lf 141303889002688) (lf 8486511196778003169364)) (node (node (lf 1053937981860438178) (lf 114361558040656) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 51133264076821) (lf 3522881) (lf 1130517865746268182))) (node (node (node (lf 1695889) (lf 1130514570298343492) (lf 1695889) (lf 1695889)) (lf 9224227824150620029098) (lf 61029942616103) (lf 8265096191712208519192)) (node (node (lf 48929945329673) (lf 8191291192222633558024) (lf 48929945329673) (lf 48929945329673)) (lf 117111478853765) (lf 2056439) (lf 123158993305676)) (node (node (lf 1008893188419813520) (lf 999903581887512638) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 130306155323533) (lf 3260685) (lf 137999716253704)) (node (lf 8707709976289488486564) (lf 2023575) (lf 3490133) (lf 1130534358689366042)))) (node (node (node (node (lf 872488965) (lf 1130517866820010022) (lf 872488965) (lf 872488965)) (lf 12819226795) (lf 5570650139) (lf 3285391)) (node (node (lf 1712273) (lf 6493920521460625080328) (lf 1712273) (lf 1712273)) (lf 106115691405471) (lf 1925227) (lf 9150485866255372320796)) (node (node (lf 102265185861787) (lf 101164465717260) (lf 102265185861787) (lf 102265185861787)) (lf 57730333745221) (lf 206716307161176) (lf 112162668904506)) (node (node (lf 11074289796) (lf 8191237165519779430438) (lf 11074289796) (lf 11074289796)) (lf 1827023) (lf 3440925) (lf 1130494775330652172))) (node (node (node (lf 7231862348606289805445) (lf 138001058758704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318457409680) (lf 15101321423) (lf 3506557)) (node (node (lf 1946361877) (lf 7010510420318724866056) (lf 1946361877) (lf 1946361877)) (lf 106115557171377) (lf 7315497005) (lf 109962706092076)) (node (node (lf 4228112411) (lf 828753600967917590) (lf 4228112411) (lf 4228112411)) (lf 128107132035209) (lf 2007277) (lf 8265096218100487585864)) (node (node (lf 10994736874783114616866) (lf 882802289893998640) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1008921229322190992) (lf 3391797) (lf 1130514567077117972))) (node (node (node (lf 112711552868493) (lf 134705074077790) (lf 112711552868493) (lf 112711552868493)) (lf 16644571321) (lf 15772475619) (lf 128653061865496)) (node (node (lf 1252017190694215698) (lf 1044936277747367944) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1613893) (lf 974947) (lf 126456320278586)) (node (node (lf 15100797085) (lf 882802294994272304) (lf 15100797085) (lf 15100797085)) (lf 1679437) (lf 3260675) (lf 128657088397396)) (node (node (lf 1417261) (lf 130854232637528) (lf 1417261) (lf 1417261)) (lf 12544182333624451366932) (lf 3342661) (lf 1130534358420930582))) (node (node (node (lf 113261375897744) (lf 1130517869235929162) (lf 113261375897744) (lf 113261375897744)) (lf 9224227823600260169882) (lf 16577798375) (lf 8486511163792654336024)) (node (node (lf 101715094462613) (lf 738671712144621580) (lf 101715094462613) (lf 101715094462613)) (lf 918844288368394372) (lf 2056371) (lf 128657088397396)) (node (node (lf 1008911880117485712) (lf 828759099599880230) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1062962225558880396) (lf 3244303) (lf 1103478674856214536)) (node (lf 8707709976289488437388) (lf 53332287332377) (lf 3277145) (lf 138000521789488))))) (node (node (node (node (node (lf 548883) (lf 138002669273168) (lf 548883) (lf 548883)) (lf 3154468903) (lf 53332287234073) (lf 3490139)) (node (node (lf 3288473609) (lf 1130525566220091472) (lf 3288473609) (lf 3288473609)) (lf 12953559197) (lf 8121032807) (lf 94568469331996)) (node (node (lf 101715094446217) (lf 7010429357724455305228) (lf 101715094446217) (lf 101715094446217)) (lf 15503794371) (lf 2040053) (lf 1884262)) (node (node (lf 11208532131) (lf 909828290939273254) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 3227925) (lf 1130514566271811592))) (node (node (node (lf 4630683653) (lf 1130534359494672422) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715651750) (lf 794717) (lf 3375481)) (node (node (lf 1812127763) (lf 7231817306008113594376) (lf 1812127763) (lf 1812127763)) (lf 105565935485086) (lf 9224444023324234498250) (lf 123155772080156)) (node (node (lf 1279038238836817932) (lf 6494001592850987663380) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 57729796874249) (lf 1121531563521933496) (lf 123157785346106)) (node (node (lf 15436406946) (lf 7674728333653995716650) (lf 15436406946) (lf 15436406946)) (lf 53331750395977) (lf 3309863) (lf 1130517865075179532))) (node (node (node (lf 83572548509828) (lf 1130525564072607792) (lf 83572548509828) (lf 83572548509828)) (lf 417827) (lf 12986944728738600517712) (lf 6862891440528599253016)) (node (node (lf 117108525670547) (lf 828759097586614280) (lf 117108525670547) (lf 117108525670547)) (lf 17248559289) (lf 1957999) (lf 116559775957036)) (node (node (lf 1302683) (lf 882795697253416986) (lf 1302683) (lf 1302683)) (lf 7181279307) (lf 7449862207) (lf 136352864600136)) (node (node (lf 102815948431523) (lf 909831590682116158) (lf 102815948431523) (lf 102815948431523)) (lf 14295916739) (lf 3359035) (lf 1130488178931875862))) (node (node (node (lf 774704907479523460) (lf 1130511271360757822) (lf 774704907479523460) (lf 774704907479523460)) (lf 1531963) (lf 1053968771877191842) (lf 105563317338136)) (node (node (lf 10268893331) (lf 7453367386077380771848) (lf 10268893331) (lf 10268893331)) (lf 5704818693) (lf 679987) (lf 116561118134336)) (node (node (lf 15100780697) (lf 1071953479344177200) (lf 15100780697) (lf 15100780697)) (lf 114912724082885) (lf 3211529) (lf 136354877866086)) (node (node (lf 97318390292621) (lf 909834882774548548) (lf 97318390292621) (lf 97318390292621)) (lf 134154714497172) (lf 3211601) (lf 134702523695130)))) (node (node (node (node (lf 1335429) (lf 1130496976098770982) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 12691792317210304249880) (lf 3514795)) (node (node (lf 1187981) (lf 134705744511064) (lf 1187981) (lf 1187981)) (lf 4362592315) (lf 8121032777) (lf 126454307012636)) (node (node (lf 1946378259) (lf 666609716570521612) (lf 1946378259) (lf 1946378259)) (lf 1892547) (lf 974951) (lf 2031736)) (node (node (lf 11476983971) (lf 1044936279760633894) (lf 11476983971) (lf 11476983971)) (lf 14027448523) (lf 3227927) (lf 1103509461182251016))) (node (node (node (lf 13221568645) (lf 1130511270018580522) (lf 13221568645) (lf 13221568645)) (lf 35737416605713) (lf 6510321749) (lf 3187075)) (node (node (lf 14161191059) (lf 101166076723208) (lf 14161191059) (lf 14161191059)) (lf 21475369022) (lf 9224444022773874507946) (lf 1409068)) (node (node (lf 12684861595) (lf 792714904183635988) (lf 12684861595) (lf 12684861595)) (lf 13490495625) (lf 25502253148) (lf 8486457142587358347328)) (node (node (lf 7046832167) (lf 936849889374634032) (lf 7046832167) (lf 7046832167)) (lf 12396644407632502259728) (lf 3244331) (lf 1130488178797658132))) (node (node (node (lf 109961364504713) (lf 134702926594110) (lf 109961364504713) (lf 109961364504713)) (lf 102266595197074) (lf 17248821471) (lf 7822194189957278826520)) (node (node (lf 702645114753925252) (lf 792708307113869320) (lf 702645114753925252) (lf 702645114753925252)) (lf 1614019) (lf 131407411994831) (lf 9150593961442522431532)) (node (node (lf 10671579287) (lf 792724804888559654) (lf 10671579287) (lf 10671579287)) (lf 129206509478091) (lf 17249018081) (lf 126457528238156)) (node (node (lf 129205167055019) (lf 107764488273988) (lf 129205167055019) (lf 129205167055019)) (lf 1744981) (lf 3375425) (lf 138001058545686))) (node (node (node (lf 1216014783430770704) (lf 1130525565012131902) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 103916399648923) (lf 195720318304324) (lf 109961363914776)) (node (node (lf 13745439023113) (lf 8781532959386884407304) (lf 13745439023113) (lf 13745439023113)) (lf 117111747289283) (lf 2007267) (lf 136352327729216)) (node (node (lf 12953264273) (lf 12349374552) (lf 12953264273) (lf 12953264273)) (lf 130305886871693) (lf 3178765) (lf 1130485978969063432)) (node (node (lf 103915460010125) (lf 1071964470836396100) (lf 103915460010125) (lf 103915460010125)) (lf 1728663) (lf 3391829) (lf 1130517866014703642)))) (node (node (node (node (lf 1597603) (lf 138001058676774) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 103972048137830297449857048) (lf 3506533)) (node (node (lf 11879456905) (lf 5460866824533992112136) (lf 11879456905) (lf 11879456905)) (lf 4228341791) (lf 16644907238) (lf 105563585773596)) (node (node (lf 102814874558611) (lf 999889286625738764) (lf 102814874558611) (lf 102814874558611)) (lf 48933703852101) (lf 2039929) (lf 109963645616186)) (node (node (lf 15235113123) (lf 7453367402570055188518) (lf 15235113123) (lf 15235113123)) (lf 1695947) (lf 3408153) (lf 1130484879725854732))) (node (node (node (lf 11074183301) (lf 1130525563669954602) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 1826911) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 1044925282631090184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575609) (lf 7315742765) (lf 102266124582956)) (node (node (lf 12684861581) (lf 7674728321559367811092) (lf 12684861581) (lf 12684861581)) (lf 128107132035269) (lf 2105589) (lf 136352327729216)) (node (node (lf 162734700625928) (lf 855780692129726512) (lf 162734700625928) (lf 162734700625928)) (lf 1008921229322191048) (lf 3522861) (lf 1130500273425743892))) (node (node (node (lf 9887797112474236461060) (lf 134704134553680) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 2523156) (lf 843875) (lf 9150359763266782461976)) (node (node (lf 954848892909928580) (lf 909828288926007304) (lf 954848892909928580) (lf 954848892909928580)) (lf 1663171) (lf 131407344681134) (lf 112162668904506)) (node (node (lf 14966841503) (lf 1044926384021766182) (lf 14966841503) (lf 14966841503)) (lf 128656686547147) (lf 3195139) (lf 123159530176596)) (node (node (lf 1053944579064430763) (lf 1044949475108126800) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933972254741) (lf 3547567) (lf 137998776336406))) (node (node (node (lf 1433759) (lf 1130525565414785092) (lf 1433759) (lf 1433759)) (lf 9224227824150620029082) (lf 15638257891) (lf 8486457120597125791768)) (node (node (lf 1261056275853246472) (lf 1044909887320686600) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 117111747289221) (lf 2023603) (lf 126457528238156)) (node (node (lf 1008911880251736216) (lf 127554355527768) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1062963875027697860) (lf 3326221) (lf 1103473177297993736)) (node (lf 8707655931444491223180) (lf 135254830104726) (lf 3539285) (lf 137999850700838)))) (node (node (node (node (lf 1409359877) (lf 137999850078246) (lf 1409359877) (lf 1409359877)) (lf 16040452267) (lf 1558297154291384394) (lf 3309935)) (node (node (lf 14027202705) (lf 7231790284410349322248) (lf 14027202705) (lf 14027202705)) (lf 864796144299262110) (lf 61030076604459) (lf 8486421093999130017820)) (node (node (lf 102265051635858) (lf 747687708029403156) (lf 102265051635858) (lf 102265051635858)) (lf 48933166948361) (lf 206716307046488) (lf 9150503897146556252218)) (node (node (lf 94569074278532) (lf 936839987864404006) (lf 94569074278532) (lf 94569074278532)) (lf 1958095) (lf 3490077) (lf 1130496974353940492))) (node (node (node (lf 1122313) (lf 1130507971886301232) (lf 1122313) (lf 1122313)) (lf 105564995960976) (lf 15101321375) (lf 3539325)) (node (node (lf 5704458261) (lf 7231871349203642138632) (lf 5704458261) (lf 5704458261)) (lf 12953559225) (lf 15906726093) (lf 8486421102795223040044)) (node (node (lf 6375596059) (lf 855785094336987158) (lf 6375596059) (lf 6375596059)) (lf 1044949476249731208) (lf 2007229) (lf 116561655005256)) (node (node (lf 10994736881380318609451) (lf 8191237171017337569328) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1008921229322158224) (lf 3424565) (lf 1130525562193559572))) (node (node (node (lf 95118293049477) (lf 138003608961118) (lf 95118293049477) (lf 95118293049477)) (lf 136352328261784) (lf 15504007363) (lf 1245208)) (node (node (lf 1252017190694215698) (lf 1071957875511640072) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 46734412161093) (lf 974931) (lf 128655343566906)) (node (node (lf 12953313433) (lf 909823892758544432) (lf 12953313433) (lf 12953313433)) (lf 44535388921925) (lf 3318163) (lf 136353669906516)) (node (node (lf 26941055131661) (lf 1071984267011932264) (lf 26941055131661) (lf 26941055131661)) (lf 12544200348022960848916) (lf 3162443) (lf 137999716401178))) (node (node (node (lf 1187857) (lf 138002265997386) (lf 1187857) (lf 1187857)) (lf 12953559227) (lf 15638257831) (lf 123155503644696)) (node (node (lf 10268893321) (lf 6124985642184786214924) (lf 10268893321) (lf 10268893321)) (lf 954873085387358340) (lf 1859795) (lf 1736788)) (node (node (lf 1335331) (lf 7010555472807673069606) (lf 1335331) (lf 1335331)) (lf 1062963875027648652) (lf 3260687) (lf 1130500272620437512)) (node (lf 1433647) (lf 66526426865737) (lf 3342681) (lf 16443179172))))) (node (node (node (node (node (lf 548899) (lf 16443015256) (lf 548899) (lf 548899)) (lf 4228243499) (lf 66526963769369) (lf 3318163)) (node (node (lf 5435957257) (lf 1103509466014089296) (lf 5435957257) (lf 5435957257)) (lf 12684992669) (lf 860263) (lf 7527046286976412385308)) (node (node (lf 12416393353) (lf 7231790286609372577804) (lf 12416393353) (lf 12416393353)) (lf 1695945) (lf 2007253) (lf 136354877866086)) (node (node (lf 11476967587) (lf 936849888703545382) (lf 11476967587) (lf 11476967587)) (lf 6375989323) (lf 3326229) (lf 1130517864806744072))) (node (node (node (lf 9463472261) (lf 1130500274902138922) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 761941) (lf 3408249)) (node (node (lf 10134659219) (lf 7674539163777948139528) (lf 10134659219) (lf 10134659219)) (lf 105015844126878) (lf 9224444023324234498218) (lf 9150593952646429409308)) (node (node (lf 1279072873654468628) (lf 828753600833699860) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 57730333745161) (lf 2056427) (lf 128655343566906)) (node (node (lf 15436464295) (lf 882798991359115306) (lf 15436464295) (lf 15436464295)) (lf 101553310987325458780586000) (lf 3408169) (lf 1130525561656688652))) (node (node (node (lf 900803498022609028) (lf 1103509463866605616) (lf 900803498022609028) (lf 900803498022609028)) (lf 417811) (lf 1585320401457348696) (lf 85772107743256)) (node (node (lf 117108525703317) (lf 7010555456314998652936) (lf 117108525703317) (lf 117108525703317)) (lf 17248559281) (lf 7449960551) (lf 9150539918246993887276)) (node (node (lf 1302679) (lf 828753601236353050) (lf 1302679) (lf 1302679)) (lf 7181295691) (lf 210014640652350) (lf 8265096220299510841420)) (node (node (lf 129204227498147) (lf 936853188446388286) (lf 129204227498147) (lf 129204227498147)) (lf 14295916691) (lf 3391803) (lf 1130494776001740822))) (node (node (node (lf 918820095555379332) (lf 1130514569895690302) (lf 918820095555379332) (lf 918820095555379332)) (lf 34638576050203) (lf 1603340847951921220) (lf 7822320290746845429784)) (node (node (lf 10671562903) (lf 7674728314962298044424) (lf 10671562903) (lf 10671562903)) (lf 97926090784102505085681668) (lf 1666396739890462770) (lf 126456722931776)) (node (node (lf 12953297041) (lf 104465954013246) (lf 12953297041) (lf 12953297041)) (lf 130306155323595) (lf 3227913) (lf 136355146301546)) (node (node (lf 95119232770189) (lf 936856480538820676) (lf 95119232770189) (lf 95119232770189)) (lf 1098995421161226388) (lf 3244369) (lf 138001058578458)))) (node (node (node (node (lf 1597573) (lf 1103478676869480486) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 12691900407449987481624) (lf 3391845)) (node (node (lf 11879456909) (lf 138004682096728) (lf 11879456909) (lf 11879456909)) (lf 4362592303) (lf 991337) (lf 128653330300956)) (node (node (lf 3959660571) (lf 8191020978444014092300) (lf 3959660571) (lf 3959660571)) (lf 1892559) (lf 16712130791) (lf 8633941019886220738618)) (node (node (lf 12013854883) (lf 1071957877524906022) (lf 12013854883) (lf 12013854883)) (lf 1712335) (lf 3277079) (lf 1130531058946473992))) (node (node (node (lf 10000375941) (lf 1130514568553513002) (lf 10000375941) (lf 10000375941)) (lf 4362477585) (lf 6510321741) (lf 3219847)) (node (node (lf 10403111059) (lf 882795696045457416) (lf 10403111059) (lf 10403111059)) (lf 21475369008) (lf 1941613) (lf 7379535393577343860780)) (node (node (lf 86322065875085) (lf 8560081965106489327636) (lf 86322065875085) (lf 86322065875085)) (lf 15638077641) (lf 2105595) (lf 116561118134336)) (node (node (lf 7046750217) (lf 101166881636400) (lf 7046750217) (lf 7046750217)) (lf 114912858317001) (lf 3260715) (lf 137999716352020))) (node (node (node (lf 1155085) (lf 138001461477438) (lf 1155085) (lf 1155085)) (lf 2523186) (lf 17248821457) (lf 8264916047727113371672)) (node (node (lf 7822122132367603810436) (lf 8560081958509419560968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 13624713411) (lf 131407411994799) (lf 128654404042796)) (node (node (lf 12819095707) (lf 101166211170342) (lf 12819095707) (lf 12819095707)) (lf 129206375243971) (lf 17249018049) (lf 128656551526476)) (node (node (lf 129205167022243) (lf 1044942878038360132) (lf 129205167022243) (lf 129205167022243)) (lf 48933972369429) (lf 3408193) (lf 1130507970141470742))) (node (node (node (lf 1302673) (lf 1103509464806129726) (lf 1302673) (lf 1302673)) (lf 105015911211163) (lf 195720318353476) (lf 9150485864056349065240)) (node (node (lf 48929945346069) (lf 7674755336560062316552) (lf 48929945346069) (lf 48929945346069)) (lf 117111747322053) (lf 2007251) (lf 123158724870216)) (node (node (lf 15101075609) (lf 122058140057694) (lf 15101075609) (lf 15101075609)) (lf 130306155323589) (lf 3195149) (lf 1130488177992351752)) (node (node (lf 130303739076749) (lf 1044949469739286608) (lf 130303739076749) (lf 130303739076749)) (lf 2023647) (lf 3424597) (lf 137999044771866)))) (node (node (node (node (lf 106663500726404) (lf 1130507971215212582) (lf 106663500726404) (lf 106663500726404)) (lf 16040468655) (lf 6241738779) (lf 3359083)) (node (node (lf 14026940553) (lf 738671711876186120) (lf 14026940553) (lf 14026940553)) (lf 11732417495893935505438) (lf 15638249672) (lf 8265042150715703230492)) (node (node (lf 837756402579759250) (lf 828753600296828940) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729796874309) (lf 1693419988264484952) (lf 8486421110491804434490)) (node (node (lf 94569074278532) (lf 7674728331454972461094) (lf 94569074278532) (lf 94569074278532)) (lf 14966972619) (lf 3195163) (lf 1130485979237498892))) (node (node (node (lf 13221666949) (lf 1130534359763107882) (lf 13221666949) (lf 13221666949)) (lf 864788446912544912) (lf 794719) (lf 3441021)) (node (node (lf 1220629) (lf 1071946880395362312) (lf 1220629) (lf 1220629)) (lf 12953575601) (lf 893005) (lf 105564659515436)) (node (node (lf 846763051944411276) (lf 7674755343157132083220) (lf 846763051944411276) (lf 846763051944411276)) (lf 114912455598217) (lf 2105581) (lf 7822338331533634011208)) (node (node (lf 1400875) (lf 8560145030894435418160) (lf 1400875) (lf 1400875)) (lf 8265082710607389065360) (lf 3309873) (lf 138001058529300))) (node (node (node (lf 9887797121270329483268) (lf 138002669437008) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 136902151184537) (lf 876643) (lf 102264782405656)) (node (node (lf 954848893111279748) (lf 936849886690279432) (lf 954848893111279748) (lf 954848893111279748)) (lf 1728707) (lf 131407076245678) (lf 116560715481146)) (node (node (lf 10671595673) (lf 1071947981786038310) (lf 10671595673) (lf 10671595673)) (lf 128656552321218) (lf 3227907) (lf 9150593983432754987092)) (node (node (lf 1053944578930204834) (lf 1071971072872398928) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12544200349672429731908) (lf 3195205) (lf 1130525562327777302))) (node (node (node (lf 1695903) (lf 1103509465208782916) (lf 1695903) (lf 1695903)) (lf 9224227824150619963546) (lf 16040927463) (lf 116558433779736)) (node (node (lf 10268893333) (lf 5534689831825006821388) (lf 10268893333) (lf 10268893333)) (lf 954875284611965122) (lf 2056419) (lf 1671244)) (node (node (lf 1008911880251736208) (lf 1071984265669754984) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 936861435992506508) (lf 3162383) (lf 1130494775062216712)) (node (lf 8707709976289488486540) (lf 53332287332425) (lf 3178841) (lf 138000119136298)))) (node (node (node (node (lf 4630585349) (lf 1130525563401519142) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 1558297154291384346) (lf 3482023)) (node (node (lf 1204243) (lf 666607517547266056) (lf 1204243) (lf 1204243)) (lf 105565935583406) (lf 13355938164705535475754) (lf 9150503880653881835548)) (node (node (lf 102265185853586) (lf 765702106538917908) (lf 102265185853586) (lf 102265185853586)) (lf 57729259970569) (lf 141303956185273) (lf 8634031091878768312378)) (node (node (lf 11544076420) (lf 1044926379995103270) (lf 11544076420) (lf 11544076420)) (lf 16040845519) (lf 3211559) (lf 1130500272888872972))) (node (node (node (lf 4899151881) (lf 1130514568956166192) (lf 4899151881) (lf 4899151881)) (lf 105564995944592) (lf 123160269275294) (lf 3359103)) (node (node (lf 5704491029) (lf 747672310840082440) (lf 5704491029) (lf 5704491029)) (lf 12953559217) (lf 15906726061) (lf 8633995055385167888428)) (node (node (lf 4228112407) (lf 936849887629803542) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 1941693) (lf 9150539933640156676168)) (node (node (lf 10994736881380318601250) (lf 936845485422542896) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1008921229187940496) (lf 3473717) (lf 1103509461987557396))) (node (node (node (lf 112710479093893) (lf 134705745166440) (lf 112710479093893) (lf 112710479093893)) (lf 16644513944) (lf 15504007331) (lf 136349643374616)) (node (node (lf 152833727062034) (lf 7674701293364533772296) (lf 152833727062034) (lf 152833727062034)) (lf 5167980613) (lf 974899) (lf 1523770)) (node (node (lf 15100797081) (lf 96768029818928) (lf 15100797081) (lf 15100797081)) (lf 44535388921869) (lf 3449251) (lf 128657893703776)) (node (node (lf 1351139265060642858) (lf 7674728344649111994430) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 12544200349672429617172) (lf 3195211) (lf 1130494776270176282))) (node (node (node (lf 1140957193) (lf 1130525565817438282) (lf 1140957193) (lf 1140957193)) (lf 12685107373) (lf 16040911015) (lf 9150593950447406153752)) (node (node (lf 12416393367) (lf 6272559594774731063308) (lf 12416393367) (lf 12416393367)) (lf 954875284410613892) (lf 1859763) (lf 128657893703776)) (node (node (lf 2886000675) (lf 792724799788285990) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 3293455) (lf 134702523547656)) (node (lf 3288719403) (lf 48933972287513) (lf 3359067) (lf 16845832356))))))
set_option maxRecDepth 524288 in
private def p17758 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8e10a82a28f9b03cc07887aa85570a3415547c58a6614c429385290f7307ec0fc87b784220762389c5270a521c4a2e3c6350b8d1ebe04c823c8f5b023c0f58aac8e472aa45624713831a08640ec468f8426068a149c52d0c4e18d4319416f89e613e407f83f481b303643748ad70a4e14a4149816302ba05bc08d86ff086e1fc414ac39b087d0a4e14985270e2603643748ad70a520a543d6814514be046c008816b0f6e1bfc16084370f6a1ef40d5843f0f6201e40d1429581b21c8c14986e915ae03b407987cd05821fbc2938529025e051452f87cb023600440d5816b0f8e1bfc0d1843700f210fc3eb42938d1e036456c8527052a0a4c3748ad70a521dbc097814514be2a443b6811b013e1da40b586ff086e1e043c582c1087e1df41bf80810ab11a3e293871301b21ba456b84eb0a5213e404987af02c60574347811b07ca1eb405f86fa8f5f13ac29384f90e460114015802d07ce1bec05e87ae8e271c4c0978a7c8e2703643748ad7051614cc29787130f72040c16447b981b21ba456b871302021dbc05b87e704ae2b64293870b048609442e185d50c562a340d787df0b721f72389c7130f8a1c8c3dc876f005229823dcc0f10fdd1c8e293865a8e27029c0a380e88b73084c53240d98b721ffc56e87e9109e036412c82c114ed0366294852701b229f43dc8a0f023613ac27c886b07ca1c7c1ea88650e260594391471389d613cc29785270a520fe41fb87290e260cac2904a0f81b213e45074a7d89f202a452f8a0f82a2283a53bc83d15c620023ffca7714fa1ffa546c5090a3129f63f38149151629f4548801100162a340cb4ae38a6614c42938529044e051408f811b15220044005816302ce065c02281f70f0607640d58219102d180631a860095c30cbc1dc4adf8afe01b256ec7e9025e1f3a3e6c7cd025e1f9a2f6c6350bd92b6e12182508dd30aa429385290dd21b7256bc5270a522b5a56cc5270a521c9a56bc70f0dd3149c14686e895ab090c1274a9b90ce0e244384a738a4e14a40eb81d5002201d452f412f829a29ca08ec529015204bc08e47eb811a2a6a31fc6410c7e295a2c1c5830c5e15923f0c7e1093a1faa430ca9714ee20540d581ad0ffe1e04430809300562b4e199804895a3024c07e8044941b28343b74acf8a4e0e7c26a4acd872601ea565c2231593149c26a4a6b844629aa563c15301d11fde03b84d48b73090c2dc45a98c5a16a23ccc7f70f312b1604580449587149c525882e8b43188c2d04ac18f921ecc3bc8abf81da036a55ec08501021da255dc1ab0ee51fde0ee87f68acf188c2b34ab98a4e292c3c24ab7811201b255ac077054d2ace2938a4a94a7294c28c4a3f805228fa4ffc5270e111886317856e89cf139c29689ff0c41298e53185488ac3158431f854895630fc44424aaf87e21e9a556c03100c9167e2cf862f0b552aae0138064955314cc0138029026d2a9e2bd806c954b00440ec4aa384360762550c529053e0ad441d423181120e14118455d8aba0e143c34a9f871a01ea54ec06d0b6f1634311857a8ab301b42bd85590b1a038a2aec203153a08c6036857f046215742db4a9d811202143c34a9b826229c254cc62d0b112a5e10f8a6a952b14a4159829e9527086c1534a9182562a1a546c5330a6214a429381f703f6086c5464a8f83f62a360c381d8951705242948a89842a0adc1514a878a52046a542c0a5150701b4540c57b14ff15642c680dc94fb053c52f4a7b814e03a253cc62f0b0529ce2948a72833f29dc4314199833200340cf4a778a5229d615a829e94e702bc08f4a71805e0192537c527070e29b6525888294d714a4153815502a629a627c8a0e94cf01bc03882a694cb06140d14337805a0cda2a3c50d0a8e298e31f85610c6318c42964a618126011252fc529023d0a86188839b07e90a7e1508075053d171628382ef07c516e613485c50ac216e41274a5d831e06442814a5b8a0a29662498520824f043c0934a578a121522529c6270b7718d42dd44498a5a1124529863294ab062c00b4a538c6a18222dec5070786031c1f2455f8b7a0ab42af85d094a3094451ac52d146a16f22f7c6290bdd17fe32085fe8b37166c527c6290b790efe008801308c90ed61da8073077d29360c48187148d284616a8a1094970e5416a835894930334008819a84f314a413f8278948f14a413c4a458a221492521c2830a8129062898310947f024c0808046947b186c2c74a3b872a11ee188847508f6140a51cc46f146f14b43088a358c5218da0c5c1890316140a519c513072a0c42518c39706b128be2888520945b130425e846d08ae1b3a515c093028e03f40b84a29873e01ea513c50f0a490eae1c083aa944b024c0a380fd02e5288e049817b820e0112067c0f7014e033a0bac17b00de05d2510c44b143f0e441de4a1d847a286e03a8176943302540244a178672012250ac099058208f2509c21709ad28461ca8350941f13cc1fa444f889e1502506c78508321e2a505c3f50a26282a501c2cf1405282e1c7832914130b341884337812e0cdc0244a078296112c1c8843e940b0e3c198831094070d941c6835094030a1c2a049ff8c8218c24fec51908d227ee313860f8c6a183a4fcc4c10a8127de212841e93eb190431f49f3816604624f8c22103450f1e1e283c7002d06a60c682190351) (ReplayFast.packedGroup 6 0x29a408f80a9013e04bc00180d9071212743d987c901da036c2c7861b0afa01b403f8a910f391fce0018a9b0fdb000c53747e1954220cc03c886d0e261f84347c52914d21a3a3f0c00301b229a43f687f310e21f82419c003154220cc3eb807910da29a4293852915d62ac4097811f0022027c05481d9149600f41c7886a95630e3c3f6483380f2000c06c8a690a4e14a41c88833072e1fb443d811f093a00440ec8830954321b4534852915621a3c5504ab180060e6c3eb886d15d6021c03c8a690a4e14a4550812f023e004404f80a903b2292c01ec37f0006036401e806d0af6188c2c68aa5093a1f4455f87ba954b1f6c2dbcabf0f8500f61bf803d00da16dc5604aa18006036429387f314961f8454dca0f0fb92a5e09f87db0fa2294e24e87c890db149c10b8af88417082c406486b800629a403f80870f4a2a443f6468f823e004434742a787260a9a3f8c00314d2149c29487e910562a9408f47d7827e050c3eb812f0fe121a61ce807a908720fc1c38844907b281c44847cf8a12294a2efc39d14c9131609d813909760fc43e744bb827604f4436447f8c5e177a070c21100f5000e00180e108fe021404388691516210a23fc47f152e12ea23fc47f0006131440eca07103606ac42044c59516207426280e10a4e2c345258a9a903b2ac4070819f159612ee00180e110d211fe55880e1097629940cf838508fe2a5c41e820310d511fe25d82131516038455884bb14ca067c1c2847f10d512ee00180e11616067c1c28b0d151612ec1f88aa1103a04e40d587c6903b0e14036857b0c4616340d5881c961b2bac435c00301c20fc43e7886b014a04e40788a8296172ac41538acb01c2205c584c1ab107921a650388689603023c5364af18a4e0d62559c5e307592ac61cd80028977080c106881081c3000c070808500fe021c42184bb04ce2acc5038ab095b3127436e4ab18736149c294887b054e1b7424e888894db084c03d4843940e210225dca070f4a043441840e18a4e292c07044178a4e0e1456c8a6c83030c641d340e181c2099c09d800303020dfc20b83f10fa221f405280f101ba163c30d85af1086299444183850975210e1bf8207103205fc0df84c90356220c153883e882f03840c082670a4e14a41a3872683030384103813b000601b42bc857b0c5e188c2d585df0b1a105c0c083f10fa2029406e80f110f9105e0708207027601b42bd86230b1a000c1cd8417108629962938ad8882f105c05280dd01e2223a421c00307360384103813b00da15ec311858d0a4e20740de84170686210c268484995621f4a421c1ab083706bc424441787e21f6a0dec13b0379060613382070836105c578849d030120ce1c8839f111103862938a4b000629940708385071212ee503887a81c32994107813b000601b42bd86230b1a038438983f10f92029406e80f110650386532800309762c04001813b041e01b42bd86230b1a038440ec3f10f8e029406e80f110390386107806d0af6188c2c683f10356210c3e580f101c12c1e046807a9603000c534821115f70e6c57ac09900f512ee107813b07e212ea532c00314ca220c57a8381140e222257ac8370e260a2c575813b07e206f43ed4a658a4e0e7c5328ad984421352532c39f06862bd440681ab104d2986100820b102115561cf813b07e22bd425dc1bd0f910d0e1cf82a78a4e29820dec0a50ab1000e2938a4b15f60a9c448887f0006021403f88450f4e2a2c436810d106a12741338ad8821b08445324003854e21fc001886d021a2a5c40f410d854e12ec1a1400395f60a9c44883890276083c03685790c5e165c2d585df021a1c4c41a849d04ce06f40df80030221043657d82a711220e2409d820f00da15e431785ab103e043441a849d04ce05fc0df410d854e207c57d8891071204ec107806d021a0d0e0d58844821b15e431785550aee18b42b682a70a4e14a41088a6503aa07643d381db02fa006c4338053068604340044871871a027403d419f833e21c2153c52714960a9a433c01b00ad0a9e20c82a71602219c10f821515fd2c0620c8afb16012c16039823c854f106457d8a690a522c0415388669603151444145ad8ace16b257dcb0115f6085c11088450356207a580cafb0832149c5258b009607021403f879e9603088410b8aff907e06ac40c4afd8bc60ea257dc52715f30e7426a4af784460a9a57ac5270a87087426a41bd8856099c24e841b15e206060de81bf0696150c0c04af391221064536447f95e6081c104847f10e12bce389882b08fe139a2abc6230aad29b62938a6c95872b0c54ac419106929be06c87e10fe5139e1038a6e89772a5442e41838ace179a0c0c183030212ec273447f8a4e11fa578c20704ce001c1a481be95df15dc036484988ee2122576ca4b10cd2bae575820d041e205a575c825041621c2534c147029629a22d2c07509a916462d286070b22038a574c14b0fe10a5e133829695cf01dc03a8ac888ff11fc26c411d803600743cd811d0f6129be107883687170e2c5374ae580de01d411e4ae38dd21c3a56ec57f03722b5e30385b0955b2ab43f94a0f830e283a556c267106d29f60c381f694ef029c5634a658a4e14a40f281d494c3085c26a4197830e065a52fc82704ce20f2507c5270a52078c0eb486580fe014c02087ff8ace15c23f7c2670371)) (q (ReplayFast.packedGroup 6 0xd04036822f02760a5a1a0ca07111613ac293852909f20d1c1a0871906620dc451f887507ce1ef41ea871e807b165c2d5858d007915fe50384e68ab7099c0288a61027614cc29885270a5207dc2ad81dd01021acc20c8347103e01b40bf8adc8977281c25d4555940e2a520dec02714450436028810d037a20341338555004e288c40a45559022203440d85330a6214a40fb83790f360d7c0ee86b0837b01440868a610276163c1cf843f037a009c2aa826702fe16bc0ed85910372288c2d886070afe215c2dbc381156d16be01380930a622aac034816506ea0cb40234591944620ea2aaca61104e20c40448554837b0e7c21f8441086a298429985310a4e14a40fb83790b22099c0de88410f4a077435983450d6106f61c085af0f3e02240de8aaf0f2d16be1c08267012604ec294808306be01b40de86b10aee077431687cb0ff6178c07e802b074e0c4c023459194c2209c3ce8831010215561c085548b1f298409d84f7152a099c0bf8419110a0e040498845011201b42bc862f0b2e16ac0dc858d83b62aac3f581210f7a1626051811089ef14cc29881f706f22a54133855b09ee1064442455b88321e9a2acc02b144513de294835f0d62077425dc41910890436530813b00061ddc3c387790efa02241c0826702fe01b42bc862f0b2e16ac0dc81db03ba1da43b980310fd602343b5806501460484088405189e613e4028810d15d210d4239c14707e9043608680030f06213c08382c104b104360288075000613dc27985270a52156c08687851032220c25d882f03b21564240888108e61c1225dc52904ce1b7a086c051029604321a1c49d15c50436279855b00a201d427b85270a521624507810d03b200541a184e70ab21204502434389ee13cc1a18559090212ea2c4cac304ce149c29486dd0af71274579455b95ce0142262c5270a521b741a286d480a3014450784c5068512ee298837915e612ec26389fe8ab302540068ad28aaf0e3c03d44c580a214a4293821103b2003404a807b060e012225dc5270e060d1437a4391813a0e4403d441b81061562004c0090aae15c21a1c0030ee501460288343098a29ba1a1c41b0fd20d0c3eb441b868612ea028c003083615ec537858900a21e0c42780950582038e083817115520112028c19f0a4e14a4133805110321f44441817f014a1b742638591034101460cf82670b6e025413385270a521b741a387ab093a0d24052882502fe06f4071858f0b1a186c311855b0b5e166400481b90222006402881db024201943d445b78006149c2948ad90f2116262bd8a6f0836067c415882f0f9220dc1c48ac3037a281c1cd843f00061de404a85311062020c3ce80270b120dd42d1c32d00911626013809500ce0594391457b842e0e7457d821709ce15b604a807a89cf000c506441b8836105e07e84168837000c1f88a0c882f03a40058ad0871703e4022420b804e2b120cfc19f040e081440b419f841620aa08ec85308322172076c217047900f60dc817f1032106440f40038a4e292c01e8a690a4e14a408e811f00222a8c076803d000603640cf88610af9067e535803c823b00f45348529152600f4534852915ee1fb2076ca8b007b149c01e8aed000600f43f4852914d2047c00880d901da205c389882b093a27c40cf40ed8b122c2401ec5271496000c06c841b007a1c4c3f6812f152e106c01e87130fda14a4534811f0152027c2c485a3025e139c08e87d10f7603b4540806d06fe105c1c5887b140e21fa08ec41b007a1c4c3f6852914d2047c054809f0b12168c09784e7023a15b4036411d8006036438987ab0af6188c2c6811d093a1ec208ec57b0c4616342db403d8b12000c53485310a521f7c0978a87023e02a401e813f0fae1f441cd843f140e2a440b287d306f21e5c3ea835f0f9a19c201ec58915fe106c57585890fbe04bc2d1852914d2047c008809f015200f43e3811d0adb0e1c1c48381107a222208eca7303b614a4534811f0152027c54381210b4604bc03685770af618b4311856d0b1a1ed40d5811d00a61e6c0f387f48f6b1f2c55f87b48f8f14a4534811f0152027c0098a87024204bc419886a8f632afc3d947ab94a61f6a2bec83f104e1274425403d8a4e14a403c81d90079106e1ce8a65073a16240018a690a521f7c0978a87023e04840548ac9043a106c09f81430fae1f2c3d587c9003a2a4450387d50f2e21243e681dd0646219220dc5890fbe04bc53485a30a52047c054809f14c21f8420d87c70f62206407680dd0b1e186c2be87e300d9106e1ce852709a206ac20d47e38b120e0440e441b8b12106a3f0c589073a1f8440887e308ee06c441147e18b121f7c0978a690b4614a408f809f14c206ac3f047e38a4e13423f0c5890f96210c2ac47df80061f8c0d587de8b4729a45488b028b13000c06c852710da16240cf85a3093a2bb22d1c5890fe20844415458994d21f842c4821315e916262938a4b10da2bac3f0800301b229a429487f3025e2a1c08f8af50242004c04f80a9042221ac438849d10321f443dd817f003a03b443e80df0b12163c316861b0b02168c06081a107aa11c4239887306220cac4404871825e20bc3e4813f106521ae3ed87c3106e209409f801d01da05fc552888f0b12163c316861b0b02168c06081a107aa11c40d7887906220cac44948338a52) (ReplayFast.packedGroup 6 0x2a6406e45c9895e28b22e1ca3307e916de16a8a3a8303021c0c045b58a0a29122d9c035149116c604c8a1c8b5f141451745ab8c52184227bc63509ed169631185f88b0b188c2c2459d8c5a2bba2cbc62d0bb916462ea85d28b1f17542e1458d8baa16d22c4c60d0c1515fe30686048afb18342f9457b8c1a16722bcc61f0c3115de30f86128adf190430b455d8b9617f22adc5cb0bd515562e585da8a67181c30e452d8c3617ea292c62f0bad148e31e852c8a4318ec29644f78c6614b2273c6390a59131631b852c8977143c52d44ad8a0a289a255c09b1441129e29384a684eb14a413a44a98a0a14821f2c50707c9129629384aa87d3141c1f443e38a0e0f8a1f3c50707cd10e629384a88837149c25644178a4e12921d5c5050a490e8e282852284f714a413d42778a5209da139c52904e5036e19f80da8007000c55c438b805628621c3c0030f110d0e00187848683000c3be430980061daa154c0030f1d0a9e0138ad084cf051c07f80e88463051c07b8a7a845f118400b420b8c3e16ca0dcc373089d067e26081f282f7051c20b412f8aa20a0c4fc411d8126043601481010089036e545803c80db00a41c5403d80da214c01e806d109d00f601e810b09e604bc03680d90a5e036c29982c9028a2a4429884f9021a0de450383f480db036c01e80030a52051408f800b14461e143c18145150e04a40908a91025e000c3be876d157a1da43b58201027e008408e80530ade18bc2bc85b700da1e1c1c38a070f15047600181db03ba29cc3bc40e383f2023c11e40db81b61a3c01e40db807a14a40a2811f0022036c29385290f6d036e294803d028a047c00580990006067c06d811d0f05036e2948145023e027c0058a8701322a4408580d9025e038c0ae8049008a03ac0b1817b066214c41bc810d11061f4443d87a3027e036c1c28083153905ee294811f013e042c06c812f0a62085c153807b06f20dfc1cf87d7021a1f4443d841b0f450576001878081c70264160817b000614c43c28779068a12740718791054e0de2086c34501c70aa4371403d807a1c4c07185df14dd038e086884f021a038a08ec045020e213a086c15d007a06e4086820b023a08c4431411d84422b3c08e420b812613ac279852f020e01340228aa902ea05c4131814b0a420cec228410d8372024c01e810d0a6614bc1648107009a011400684eb09e614bc12f8a59034906e601e8713041606e401e420b80061e1425d87908373000c4f881850ee5057601e8713021a20a40018779012620bc41385330a62041c2ac804503e600a40138aa9005a1ecc3ce8799105a0dec09183610d0d043601e87130a6614c404c822f021a06e42dc820b03f2009c022810710c60574118c26710a5057601e8713037214cc2dc8531041607e40138099008a084c0d3804902ba0c24536420b8132084c11d41b98132084c0dc823c821b026401e871300061de410580270219082e01e87130b72026410985330a62082c01e8713058220a2117c5df0079082e0fc823683af051c03d41bd802a0bfa0dcc00305821e02086c045020e20a201ec03d0fce000c3b785590fb900f601e884f01c7000c3c18559100101460158048807b0144001813b14c200f4086814b140e038c3c2883f110621ec1c2808900da15dc31685e3037208bc049817102f22aa422082308373000c3c285330a5e06f416440e3807a01440868a070296298409d820b01c60d040dc86eb0dd2215c1a280890b6e15dc31685e30756110414a41b98276014401e810d140e06e4071834103ae14a414bc28d0dbd075e14b81d6868310e441d42a9851a1312071c051007a0434503820b0372038c41482678a4e14a4133834281c7281c0a581b90976024c07141b994c204ec425882511120e04044806d0af218bc2cb85ab0372218c00182970f2108c60238313075906e60018791012604ec41b8aad02fe06e40ed81dd0f522aac3f581210b121f0a105c52f140e04ec29982a905920e8c118843903ae041c1058559020e024c29985310a4e14a427b41d78006149c29487770aba076c0eb8187157508c6530852f0a660b241d18341140e12ec2ac8107055204ec10587990462201225dc0030a4e14a43bc826715b10d0629385290afa297c393410d821a000c3c288030ab2214a086c003021a10643c5885d052f024c2938529020e156425d8044821b00f40868297083220d4133849d0dd20d0214bc4191121043602880030a6614bc164810d0f0a06f62ac8802821b14bc0288533059204340de85330a62149c294829700e2139c083855909ef07ec0eb800d008910e600185270a521df404981070ab210e425dc00d004e1f140eb4439800601143be410d8a5e014429982c9021a06f60de84e68747000c3c8855910150d0629385290af61c3a14bc5330a62149c2948a8f03a900f614b8527007a08743fb42978a6214cc0288527007a087429481d503b2061c0fd808d10d100f6293803d00ee1692086c051152a156c25d84f6807b0144530813b000600f43c28819105e05fc133810d004e288c429422f820e214a086c82f107e000c3c285330a6214a40fb87a303ba02040dc85ab0c5e15e4036843910fe281c43d83790d620e8c1b186af065a21ca01ec051021a281c2aa84bb0ab615fc25d82670136281c530813b083200f431785790b92))) (q (q (ReplayFast.packedGroup 6 0x27f431384e31039137e26f881881eb00fc07a4a6580be0bd41be41d3948e09d410d81d294c3261c0d588d694bf0a2c13b4a5b89fe09ca52cc03705f5294e16d80b7145a1e8a3f0c7e104a9292605b83e4948b00e401a83e68ed3295c0858768948710943604a3b946e1fc228ec4270a391fd629487f4946b00e417e44b5896a1482371c0bd0dc528ce0858276945f02340324a2d8fbe0952513c07502e120b641685228d7f12e425b86be8f9b00c403346e38f9a1b8a511c2d506ad28860a2814904ed2876139814f0231286622b84b1142f28dc2344a0f80c207da506c5130a051c7e294871e94130e341de49ff86b20e341be472385ea1c8a4fcc2830f010ece1d9807a93e314142a68540934f055c03d492f816e042c09b461587ba15f430a47cf8f9e2b6a458c14d015e0462371c51b0c4e16ec2f686e29137026c1de489387821072448c01704960f2e1e58502911f123c4fe488b801e066a3c0c5050f0122261d88450910b00e41be488387662206178837c90ff051403d469b87ee0fe434d423d842208f23e5c59b04a90f7e1ef87cb04a921f605480d490f705140bb46e387b21394128451d8a121b8a149c2930a3921e612d8858908b12c4422483b897e20ea161c0a305851f5621387d486e702441b9461b8106186a43ac09d0f4d1ede10a87b6884310942104633810618ca3f7c2070fdd219600d8864831f063c0d2487382a20462438c21714291e8e25887a290cf01fc433486d82a202ca435c54d0f8517d601385f490d3095c3de4863916206ac4ae485d890e12e43c148538426069a417c0110016066a13dc01104f620bc139484f830a069220dc41b094d212e0aa843e834305fc0d04849806a0352422c2e30f451d3e25884b70e9d1906045864081af054406b41278856049a421c50305a2210622f8016907f11dc40140b38166047a41ec0af158d134e25e8461069e105a268c4d100f2134a41dc1c903e520de0168339008d119e25b8466906b04ac0334833825604621ebc42707820f5a2eac0a101b90b1616285d485f31db417c4831826a1502161c0210246030215dc2c3057520be1408118905b163c12a482b8972095431fc7df08dd0d0e31f8a8c81b7036c1a147d3884e1f4a414c45508cd209e2dd8254904b1304031837c90470c4c24c481f82722a1240ec5bb049d206e05e83de90331f7c12748178a4a0b9a408c92f113606bc492480d83562562405c27f04e92016013808b008d200e1ce831090030dac3fdc2cf06a11fde52e81a28feb0a042a047f3811a04ac03241a1840a06822fac08b009115462a88a4287b700a4025430185c20c041ed84e109ca11b42f8c7df04a10c062f885f50aee163c18047f188ae119a3e6c4dd09be1f323f6c1490f211dce52785ab0ee609423f5c537069a0de220ec425086e10723f4c2870982018c0fb47e792f2261424e898e8fc7153c2d74589898a293c12744478b12111a3f0c4690fbf15dc2df47dd946a2b523edc6270b762b523ebc45708d11f561fd87d387820f623e8c0b7026d1f361ec82510f97163c2fa47c989ce15dc23347c7886e107a3e2c01b00821ffc43347c38a220e8a3bbc77707ad1ef6288854f0745151e25a84c70a8d064e0c981950a051eee0d8898c822f053c13781168f6f02643dac14900f51ece16082388f6302643d5c14b00f51ea6108823a8f4f0e3c1dc47a5934e08444dd45fd812617f231fc63f0c490b661e483ef05b2140a3d1c45708d91e7e1af835d120d1e7648680f111ed106e20d84bd06a11e6e2ae856a8f3309641d14797806a034a2c4c5890a41181e01286068f23086c03d478f897a129a3c5c44d087d160e18e83d50082160c060437386e60eea3c4c0b1023d1e1e0a482a48b33052403882a482230284091813914fe166408847858072005a3bcc3950ef108fe24f828b036e09ca034c08f00d108e611f80710471174652785d08f07115423447818a9e150206bc0a9022d034606b800b01a11df610d82a48ef30b54188430184a6138c23642f785ee003c18047778afa14823b9c4e308cd1dbe2a884508edb0f0c1f2476b839209e23b4c28b04e9108621b84208e47032c1f344458742111238fc27f0a811c660b4815b00f51c4e06383e48e1f072425347038526145a37ac1c904e509ae121826a8dd3061c0e946e38526146a36ec03300cd1abe01a819a8d1f116c20b4641804e019a31ec4c106f518ee0168a168c7302a40a28129022d08be231822e88cb11942814637842a0a9216bc2d905ae140a163c637057f0b1c15f85408c6f04d4227823d047e01e403183ba856f0f0c1f14237842a026415b82368c6b027411e42bb85761502319c01b06320d8c317c0410c5b1ffc02a40fb814e03ec0664629897a1292311c2b7042a1eba30fc209154d0ace159821504790a6e14d807a872308540aa83908c3b0f0c2e2461b86c6015230cc5630c2f2a640fa4613802a066a1dbc18b033507be1c783b683db07bc0f685408c23005417d460d8b3a2bf2305c22309ad181e1ea80c08c0b0e7450445d3810a0c8c2e945fd805601120fac139014a03720f8c1f50a7e07c22fdc2cd06560bf22fcc4bd0a8117ce51b846c8bd70b3417d45df859a0bf22eec4bf03ed176e15a825885a7026c0b942d185a60b4428145d7827a16722eac51f04b5174e1c283a88b97) (ReplayFast.packedGroup 6 0xac42a046bb81220e341b48067001e0d4233cc6790b9d1ae622d865686a7128c1a946798b8e09a612182688cdf28dc233465f84fe1bd232dc6570392296a32bc4bf0e1d18f6031863c8ca312c43f8464b84fe20ea321c32f10e909ee124827a858f0244163463f8632007c0204235846a08cc03d46318852131230dc029008d166e093859b15b5183610b87b084a30944290460389621d9a2ffc02d009517c62c4823a8a93090c14685488bdf0a3432b411f828a047a2e8c017022a29ca2e2c60311250d0643083408b1b0f0c39143cb8a260f2a2c4c211042e129a0a6c0230c3503a60a680af01d115fe16780168af312740dd455f95e200f22a4c55f049d127e24f85488adf23644d781ab1311136611184d88a8f0e6c1884521851a0ab222bc4570dd91476456880d129d146e4db88e30356264a28bc5170cce101c39d451788020fe433445038e8219bc3ea875689bf096c4ec44dd91b626c40d5898c89930f1c00b80c507c912d60318378893f14343834485849a0b4222bc28d0dc1112605580ad0a05111e0b089a685bb0b744bd81af118910863ed8a8c855f0e9415742dd835a06c445c42af85ba0fdc4f3429b85320a6a0efc4bf0a4e15420e9c00902d6077c23681d300120abc2a5850914d220620e9c1df03a600240b286fd080219721ecc3d907fa100432543d98d72102432641df83be1c321d9c3670a810a3e2898480845b18fc12741d38766074c147822d0a020f94063851504ba092406583d8855f0bbc1d885c507d20f14157853702620df220fc49913b10abe228813114620dda147c28f055e074a1ecc19d12d90abe2a58766851f074c004854d045a140427a87130f3108b60e9822d047f04a43b6422d80120a040ad86e283a7074c236851d0eb614241168485091a1d64185873c83a708fc0e98009051e1d7421383c10a4215f41ec80bd02ca197a0e9c00902d613d42a681d3074508fe157823e876705ac004423f8ece1b4c3ae828f0502109c1e0877709ce0b842bc823f0e8a0c2c3b242af801205ac0efc00910d6074e0b282588013077c3af8009048214040e982ae8523109c37c41df884a0024120846d0b11074e1f283e3016e0b6c2f887a28103115c25882908013077c37f80810786002422b84b103be074c1d9848d13fa107626f846887671bcc30e86ee8693144c281834788ba2102004c1df00121d82040c1df055e1b2425c808105cb14242478818855f115c258808105231424447424585da0f9a0efc28103be1094122840707f20abc21b82910d861942148c50909720a42157c1df084a0a0421b850909620a4653184c50a420a2c527857f04ea093c08584e5083d09160ef828108da10dc28484250a360784270888e83c3189c312860113ea1da420f41df81020f0c2128009051e074e26285ab149e095412780b709c60ecc1f3408180121d8400486d3048a0204120842d00120a3c2c44081848a00243858009051e10b414081210c620a442ff8081036e074a040c42d09ce15dc3d182e505c218c42b785230b1a115c24f81e103be132404080550aea156c1d4843708910a462168844851f12e425886d0848f02241d4424580121d72116c51713f61f5a105c2e305c21ce2004c7010012153c282820b045a109443485110a9e13142f782450df60adc254876d05b6120c05b8772848b151c32d420b884a12c4434854f041613142f786fd0a8e1972116c4af0fe9002600486bf05021bdc3e887088417144415b84a905b6120c51d41d3886e10941398a470516042c53184dd13ed0026140846d0a220d6c0e985bd051e1c242de86fd0d5a115c2128281024212d429184e7083a10842bf858d0aee0d2424e87c70216082c3d181df03c2091c12282e5045a002402a428f884a1ccc35b872f1432115c210852309ce1074241849d0b1a15dc19f84a903c21e8c29b804f05b60dea0e9c46d086e10940e98681088e0fec202875b0c3a1d0a0e9c46d0ba210dc212828f03a6194c1fd844683a70f3422b842508da0a0425a841d084215fc24e87c70216074c120820a851f10dc212828f0ca61b1430e8447080a1aea147c437084a0a041ad84e7083a15dc1a3828f056e0b6c3d1428f89ee173c33b82ad051e0a442238449055e1014116860c8ba31094332873309ce13142bb85ef0f460b6c15b85470e5d152e15b8a530ed9108621b842509ee18c432185ff0ade152c3e3849f05161082236c4b110390ece16d846c84a3174412841d3850219e40e943af875e0eca361c5bd0d8529fe049804c8d7f12c435f4845946e211214ac29507e91f56202873e8c07180c2f783d68f0f0e9439e477d806604da371ca470efa09d210dca4704361e1a33cc00d002219e22a3c0bd0fa9116620086e2847f151c2638459047d1f1e1e087c68e831d043374a3387f20ff420086688e830fec1ff87408cff08c4505467981a628ca337c67f0cde0fdc33c4a7b94be09ca519c2811466052413a4a7384ea297e124824b002d28ce09b808d02f127fe4ff837a8fa30d1420e44a18c3a0ef2210c1b71465107621286310bfe139c2bc84370842107408584e109ba128453181b714bd1bce21486f28847042c211420b898a139c527820b04a6078402787d094df13dc535c5cf055d210e29480170492210a1abc2cf06ad29a62468742903b12e43674819951a)) (q (ReplayFast.packedGroup 6 0x244c106832f0656242c4838181027a132c2ac8895003e242c383838500f60fc410a879d0f4201020c0c39b027b243c1958907121a0c4c2ac8895027a06023adc47110a508ee2ac8895035e1d6c47e41e3920223ec10881e2841308ec0ed82088eff1dfc48083930996156404d8895035623f4110807a8a2f0b3428b477f90e2240a2bcc09d0af104f60a0813d028623dc47c89050efe03ac41e477f803e060e22183830305060622183830e0e16742f181810efe1f161ad8a108f43158c2ce89030f3f241409f813b11ed1dfe38383a112121b341c083a68af3085c5664209841215e2383c0870efd132e3bf84cb11fa01d40d5870712011e160c981d88f030d941dc477f8ab222520f1c1e304751d7604c89008eb716e447d473b8132075a39cc38105960d2a299c7390349132e03a81a38e72068a17cc533099500b601682f8840f081c55342d185a21e1239cc18511f51c1e3d786738582240a2f4c0890759176e196864a8a6714cc2f445599206156447d413b84ce03fc05788f90276176c4824517865620fa281c5030a2e28cc20484030ce51b9e0d889748db71b9c14686da8c9b0fac1f78a5c89bb09fc26e43fb8c9a0fea073c0e702111b663cf89348d9b1b3449b836112151b361b1835d12111aa603f87c481ab00bc06a46a78a0a21e20c1c08706460eb40c180408d47141412d885e8d330b3c17e465992e2253c0d788ac89bb09e40a7827285bb0b7426e45ef8bde196233cc1af116d19d614686d88a17204428588a1035624aa285c50b035a2262210c75d084219d43ae84211155186e04b861a8ceb06b4454464b805a0122322c2fd002a1b3231fc00d002a0bf2309c3c31419142e0d781b1124913be0ee892088e71304500425184860942210c1af036225321e7c015002609321a1c1c904fe192c0f0c1f9011e019a06fc28d0cf2148205cc3190ce902160f08781016e037c05c80850bfa0422042c343010a02e4164c505079d02160f081070592037c07587810a0a1e343ec8847003a021423940b983c21e040b6810704c61e3400e878103c2037c28280b902da0b2407587d90842221c04384738082158c54c87c710de0ad412d442189d213bc1fa839b11350d0e28282c104b50b2606f80b903c21e0427484ef06260fd41cd816d020e0d0c3c683231136221a145ca6d090105b6282849910bd037e0f0878101fe217c1a181e101fe03f43bf801d01d6037c42a8087008215a4296816d07aa103422183f110b505b60f080ff0f02184a06fc1e101be05b407f80fd0efe11cc14581990ff90a2e29e853504660b2441c821f0356204a06fc1e101fe03f43bf878110be037c14583430a16215404384210c25142e0f080ff0f02217c0b080b908e601e419783bc884304840f080ff01fa1dfc00e80eb0f020ae402080050aca15a4292852d05ce1044207c4b703790d0e28288228517078407f878107aa184a06fc1e101fe03f43bf801d0f02051c05c80eb02ee01f4046809b0f42215419180410aca29e406f83d50c7e191206fc1e101fe03ac16188b10fc902e60f080eb0f02141422080b901fe03f442f877f003a184c1ea831d081a14b42b48041010e1a9c42a40b98f0207840b284e909de0fd428580b9037a12c425c843506861084145853d0a0e1d6c36287390e4102e63c081e102ca142c2828507088203ac20786a30bee02e454c80df0fb20f3c24c450b83c2059428280bf0d5607840b280bf07aa1e041fe850b0d320c2c354461390be18fc13144e38072184c17e424f89c6093a353c32f09311a6e38380408c8b141428380bf0d361a9c1fe873a84c7141424c41e18f02098c0f045fd8666217a131c09304c601320f0c1e101e6141412f877e879f0c2c24a42638bfa0ccc40441e183c2141434141e18a0e19dc1fe866d07f219f405f83d3079e0f543c084f10a7a1f4421a826308422a340f0864484c71e041ea850502d6098c31f47d18a6a1f44228450b88aa142c28c86270c1e11aa33ac877007219d239dc73b017e1a5a3eac3710db91f46194832f10ed1f2631080548f8f04fc2ea47a388aa1f2231fc85f065621422abc0870c7d11ce23985568ea700b42ef46758a0e177a239c4e909de052c23944078ea6101c33a467b87f2100433d4781891e12443bb87808f330c2c38747818a0a1d123bbc30b0a0a1c3a147c28f0ee70c2c24c47698a0e2802308c1c504f118360068610873f0e7c306475d916a25540d589628eb30054006828114f51d5e28484b910311d0e2af82cf00791d063b6803707c51ce60e4827704e602c4439473392e225640d6894e8e1f123c24387648893112406646af83161aba0e8c19303a11c2e1cb87fa8e0f15a4296840c8dff006c02046fb8332225a37ccadb0d69121600a801309091bd62aa85748de70a1c25f89f08ddf025c19d83bd0bea0ed41c6837a8433063410c81a289b7085c5828a12883b08840d341bd9032136c20e419d807206f40ce43a987020ea2366c03903391b1e2a685ae8d830e5c1a846558a0213d41fa464d8d82193c1fc864c87f71b1c36683fb0ca91b0620384010d811bb629384bd0f011b861e383e28da7153425446d1839a070400446c9828a026c54f46c3898208e235fca5d034918be0a085d483ab0c741b0862e832b07540e88195082d160e0578872857300742c142b18572) (ReplayFast.packedGroup 6 0x26ca1aac37d06a9238e038807502e5236e46188ed093a239218fc31f11b60c9418b88d291b7236c18c89ce91ab01e455a48c581360eea448c4c711210c7e4ea88d7063e272a3e9c32b056d1c263be886904221e12040c0810e11108e27083dc87af1f4c1eb80b70845230646a88dd093a2302336c3fd0cd922b60e28a7a847b1df411e8868915312544ec48a1835626a2277c8250afe08ea05dc4ef017619da448c4d113b5075603f81d48caf022432b40b9862602e2137c14f04dd0dfe13f837e848b0f1412246ab8d56129a138c529112109b613682708d1f10b434741d58046075215cc0f3057102e619280b8868712fc1a1489980be00ea1fec3fd081219da211c2db08451fee29b853903e501a60f580688fef1c041fc86fc8f5324f407888d089eb140427a87f70ff51cb61f287a90f290c1619e830505fd198e39684010cc50a6e13e829a9127224c0f942b389820aca44ac7950ed91d8e2138a4289671d8c259874c81b7036c01e48938f9a07da244c07300ee05da203c2eb09910d062448406832b065421c40db81b60d02014c02907cd1f563ea83e507c60bb43ca47d5878a0f1c3ca82f507d1117622f84fd08ba1e541f2420583e608140fb42fb8faa0bec15b465b84fe196a34cc23b104a00e434c434987920d2214dc29b14f5223e2e1830d0ef1222626684cf00f5220e0388a1a82e301cc03b817090f3047c09b487585b620aa434c28710d1038e07181f290e312643a2888c8e231f7c388486f898227e2436c0bd1459108e14380630c7a04dc19f84228ddb0a1437648698982018c0fc437f8392296c1bf4861897e150242dc2ed07c509be137811a847b026411e4845897e129a3bec28700c613040fd466f896e1154337471b839e291a10ec0370ef9074620b84a5043a074238ac715074a1c6a1efc52b07bd21060148048907f12744d5483d90be1d1624784910e8920ee06f81fa841f080c10789b4906b09fc1394735878e0f9a1a3c4fd068d1cae0c285588caf0e141d645598056066a04ec63500f20272128c37f0732195a102c031033506ee2ac872b04a21cd20bfc17f040a06ea416c4bf08c6071c25345dd84fe07242ee4823886602fc416435387320d4a388c4550e21207623084630f29206613e827289df02ec05f864681db13bc0764811853e271a406c2391359027604e83bc8ffb21b406b83e48ff713d427f84808e63018c26089fe8e23121c23546ef82a2046a07ac40501e90cde19b86ee8d17024c0284351817e02dc093c76d0df9043e1cc835081bf049c14380df04fe1b7a06fc691021e037a093c68b050609fc143876d016e1c4456d85c1024e1a52345c28304fe0a1c38886950dca15ee05f859a824f15ec09345fb807217ea344c689051a1a2a390c1ab12510d1e05a83468ab3156434146938e4202fc34944b189621c22340c4b10d0119d633a87308f2b030c064801680131e5400446138a0e184a123c385048d1eee0d587ba8e730d7439c47078a4e1c1a379c5270de51bfe03f86fe8c5f03bc31747f58a9a2222381c1290e051f561e187408ba302443ea449f8502174213dca57093d06360c6827a80b3016444147f1865207ba3f2c5bd02311f6e04688348fb300d452a461b820a186a3c0c38d0f011f5e10e84a30dd10cee19d83391049087e10f81a6801300243e8c4c10fe909c62608271141e297a3dac0c90f570bcc1f347a985d60f8a38fc4c10e3d19fe3b683c30cfe0f8a3b3c493095911a623487df15b5131e3b284c70ecd1e861c983bc8f3f041c026467f8cfe11420bcc09902f10f3e1e782d68f3b28b43c145eb87861db41f180370bd51e5625e87f48deb008c17386f500a91dfe27385230aee163c3bf47938972183c2dd877f849e11a2105c20b0e7a0b7c3a5422d848608b223cc47908391d760388a268573028c15c475b806a00c409b429d829205dc038829c8e0f12fc4fc47038152051408c46c3805e019a355c4a503f20e64400412f89d213cc09746438c860952347c3f90e0519ee015804a8cf312fc0e4827f03f119ce4bb867912ad119e17184668c871f7c23545e18026003c06640bb817a02ec35044078cf6101a2d0c3970f55156605d86aa8a670ec41be44cb89820ee225ac2ef07d10dfe25f81c909490cd625e84c100110aee02f82f506f50ace28385408477130425a420d8706050c2ce420984461ed20f4c4c106f9079604781e50f5101ae1b4806a83470d3409dc4bd0d1d03b6076813b11f903b60768559112a06ac3ae413b81da01c40d140ed81da04ec47e8559035622520f1c38d041904f623e8496827703b409d89110ab206c444a413b88fa14ca076c9010476244407688fd08fa214a076c13d12162404265813b01da0e14489821700f503b648080ed03c623fc102813d12161c1c0f482bb154d07a6481890105661e7a09dc1e311fe05fc1028903027a242c383890100f20dfc1cd8395073a243c484891303d204ec0a088f683d32b7c56b8208827b2404265823b12220e3c53688fd027a0cbc1de86430d8608e43ca88fb03d2240c4f8825a827b08ec488838f0efe244c26580e111fe190c1ad80ed027a0d9c1b78909120e0e2424e82cb0696178415dc5a10341083619a8780830308642dc81f8827b1e543c982bb120503b611d891108e2125c189875b11fa08ec488867301da)))) (q (q (q (ReplayFast.packedGroup 6 0x202a023c00b05f900a60238837005109ae24a870f055109762fa8376848b209411d82db067e1712119c37b076908762f08244826708cc09940cb819608741f3423381961eaa107c761085e1d420f0c3ff1035074e218866e83a30d0c2c684c8837b11542f941b788aa11a20cac19303c105a6444848082c722243c7415b812e0df20acc52710c104ce20386e0822b0f1c3964113897a0d3c17483748217036404084bd06a2149c28a810b02260a1c08a83b10932123c351844e822b08f425e88250476017c1a6834f105e066c11781c7105a062408a87e90c26136a08ac4bd146a056c38c85890b3d044e08580d906a2145408981150762126424785bd04c206644b841158226042c06c8081097a0d4428a8a650b7a09840b48045037a1bc424c81b7063e04cc47b411382c6042c08a811307620ff202fc05f1109044e08a81630a2a05643cc8351021605a40ad8163022a0564040851503a20654140811283a3116c444828f04321e3a0dbc3430216020425e83510c521db41e18231026211342e1837882b31bc41ec848d0ead044e06c80810216058c1a884bd02f2056c372815908a2065452f81130dc5065606c85090a3218ac2c886270c1e065427b81b710520f4436b82ad0e5d06de33186db055905e602f888082b3042c21e843b01b202041a881590a1214643138435032a13dc21380d90a12146431289f50a2a1b5c13d41638216036404084bd06a2149c28a8179050e018c11e86a708e604541308163076214cc3f582ef05e220bc3cb81b710f106f617784b5026214ca0bcc51501b204541308239021602041a8816306260ec40ad816902f21c3c454417993a626bc1ad849b08e2116c444813b0f1e276c1a687ed041e0e1417c824682c7145424c848f13b10456085816506a1044e1d886e5097a04ac08a85330fd60bc4089415994be044c08a86e2822708bc269860b093d042e28a8113091a042a089c0d9010212f429383510a2a058c12e8159022610042814113847a20bc031861d050e1e5c09b8879022605e42ee41b7839217741e287b714f5056606c851502c609740ac81b70c3a107a0dbc15902c618743b686f1056e02dc204840305b620ac32741958a5606520acc16307f60564149819589721e1422c86c482c70d442de87f706a2058c28a80d904b603ac0ca806303b60d6c24c83130676246c35488d8832b036428a84de82c70d440b185bd07f217c20b1c3510b7a1ada0acc7570ec5036624780d882171e6437840d986a205ac1a881bd02c6141c0ca84c100c60a1454686270c1e05640b381d105b60bb417a80d90a4e0c4415f87e9038601ec23587eb069a114c1c9841681b3183c32885c706a206f40b18507032a1304031828503a604dc08580d9057e1fa43be81b7030e09ac00b81150e4d074e05b882683a30d440de8163032a18f4412838d0c3a226a0cac35102d6058c28381bd050a065429481d3066a0ac40e884fd08c21c8c24f41d182d611920cac35102b2058c28381bd050a08cc16d82ef05da0a5435984bd0786065422d85130c2607443c4836b026d1ace54686270c1e19443c986ce852b06f41a8816b151a189c307823305b619440b182ed05de056405b823107c21acc25e82950a260652359c7930f9e1aca336c38d113508ce15b816386a206f40b1815910b61cf428a866d04be140c3688233046a0ebc1ca823a8da31fa43be882f0f72061c00b82f10e6119b60b1815904be140c2cf8233046a0ebc1a6823a8b3f130403187e90efa071c0e1819b05e2167a2f8c5090eae19b2232c51502c6097c0b38159033212f42f884650da2107424a873289a7134c3c781cf002d1b46444846487f714541fd4465897a1e3c20b86d108c9216e1a881630a2a1cf41fd86b78eae1d8c35b829287f71d5c1fd47b9802a222a39ec16b06a1127e39e849e8ed312e450b4351891e1a4454686270b760d4412a42a583920a9239ec1cf14f506f647e81bc8487090c36f402f805e1ee2365c0bf04a918a62838310878b11843144343878a216a0e8c52703a10b9647e82e483bf0d0c47c83e883b3141c0ef402f805e0762347c03b002d19b6362868f0d9510062a9876886870d0c019867883b30784361807103b10ff633683fd08021cf20e5c1cb05351c760d7897e8d57071c355459f875e0df21a2c3450e3905fe2cf817e8d3f27cc45883f488cb0d3403d442b83161192034c03100d110a621584290d3d0d1e27f83468cdf0b8c33748fd896e1bda47dc1a7084123e61a1802f0cf103b6076891e8d6f12e435643f9907e12e41fc86c48d6b12e435a4291884a0a4230ac4b90d6d119e171861508cd0a9613982a5029f09cc0a78a468c0b1de4302841691ef1db42ef483f89721b2a1bdca0906f51b9617484bd069e0ec41ba44d780e201cc26b41f3896e1d420f0c1e103e51b5e372828d0dad1ea63d489c890070ec425e837c8bf315341d143118a4e17e20cac31110061de403c81948c530d3c31447858972194a3a3c1f103f612fc3c2450389321d14281474385be0b843a343558a62149c01e874306a91b6641f87e68a07140c4ec43cb85c219da1a4c52708b60f2c1a480168d9b1b3436c89328c27149c22d861285fb004c17e48ed931203c449d45f1813217c2460c953116606ac4af42d3889e0b4a41fc83f0356230241fc9a1107e) (ReplayFast.packedGroup 6 0x262067c987131a0e3c23d40a5863a2622011c023026102661ad836b01320e9a011c11d0046260c0148129128e029402a40c7930e031c45c40a5814a112c4c5841914062612052c0a5027201142e58987117201142b186ff018f0c8c4c44023804601fc08e88b880db0e3c570402380460156118893a8047008c090806d0ae601541ad8361072501b6022817280530114063831301a604044c1806d00520484067835b06d2245c01180d7066222e20b9c129147a065a06bc6ff00fe18b2067c0d303fe01b2014c06d01a6015c01483690d8500a602b8029014f043445c4029922e00a40548947018e0c4c02286ff0ac62a64053820c805300a4424894e80db262403689170052035c067806d0261033e05380d480db015c01480d700da040445c8983130a01140ea8121129e00d406740d781a6031c197898901ae00d44a740d781a6031c198893b130a031c1898029008a22e40b982030ac62a640fa80d6840722e402286ff05ba19643d6891682e704044c1804502420754098c131122d04060698329018d034e0808983130e031c01480d3127605cc195832d011e0b72069c037014e034a0e5c12910f905ce0b9898b029604044c18037130e031c0228057059a0cb41cd88b9010e01ec0fe881f128e02a4094863910f6072c00b4173805205cc49d80a70202260c01b80d381ee034a0b9c9871312031c11488b9040605ca114c10113060cb40634173862605ca101c04504dd05ce043838308862aca080c229055a262c4c4898702e624ec22180c7062600a402281f50b2628f42ae85690826155c45c810106662634185834082e7015c07b814700da05cc10188b8855b04741f8893b130e01141b188b88407011409081310c66245a07cc4990e8a2632063c0c701f2260c4c488b903af0c743784125908222e206bc87d128d031e01b80290bbd01263f3866a805302dc02283cd03ae261c4c48203005224ec02483531172035c33480c70d2e10342fb852d153215a40fa86ff0f96049206bc399059a0f840eb898706a622e44c48203005224ec024804500ae204c40a844313160e6c0a585471482035c4a381f5147a15a437f8917129e04c4156889502e5035e01b81290152210c06b439986a622e40eb8987005224ec022898306c7155c2b1826f953209ba1a9c20301f3015c420404980ae0c541918983117200dc0244029840626240eb898700ae0d4c18a83210646260c4c688b907c203e401443539312075c4c38203008a0fc44c5844301ee19a2137c1f504531c0c4a342038fa6080a106c1f51275080e18585b50e1e2632100c55706ba0b2c40b856483af075c15b41ff80ae0e341dd41d783ae015c3f841d780ae0e3c250419783ea251a02dc81f12750116022805a81d7085c1cc81d680b722e402d8988815f0c943784045808a00ac4a7404581d60112047c3850706263c1cf898a808b015c022408b86c61bd2039c0570099016e47680f30462249a02bc20d012622e402b808b011e260c02d807300ae01c43d8897b012622e44c483c50136261c37f86a90ac615ac0ed81dd0b2e156c4a789790ba61ba44c7849b09461ce44c2408f80b601cc02b80710f6225ec04988b9078a023c35481db03ba253c4bc8039032d02661c08984811f015c04988b901170fc4476405b86b6015c04d898706be26141b1870b1305015e04d89871316016c02b407d9316016e221898880af262c02b807d130a0b5404c89170116023c4bd820303fe263c4bc835300b61f5c28e40999316026c4c38383040215d42ad80af013108064c58057075e01f44c2809905aa080c0ff898f12f20d4c1ad822910cd01f604d8987070601f42f286210402026604c897a8403026c4c38201040607fc4c0898f12f2023448b826f1306145c3dd83ae84df053420c812104de251a03ec3c50136261c03e83a706be245c04785e912f5015e02b820d811a245a057c3c5013617a44c340578136261c4c58383078a01f402b893b02820f4202bc09b130e262c1c1807d00e601c4049873b117225ec1ef85d7041a251c4c080af1172006c4bd83c50136261c03e87bb07de1bfc2b2856b0c42156c02b865707b10fbe07580e887bf0f1404d898700fa178c1d386570f760f661b1898f0a2e260a1e8c59d0bc60e9c1e3c35b06be0e4a1e2c09b130e262419183af812622e21c9ca1113090dfe0cb8978822f1aa40ed81dd129e1f5c4bc405780ae01540ee8121022e25e21bdc7c10f7e15020b8c481073a150a05ac1710eba21fc0eb80b484d30a3403185210b9e16ec2e38adb125e09a2136c2830cbe072432d837f078a09dc1cc8a1304d90de614184bf0392196c1bf839909ae284c449437589820ebc0bc84ee86ab15f4211434d892a1c3c4ee4301817a0f7c180434381261e7a007c99d137e06ac4784003801e0d0c0ae800f068614a40018a750079000e19f8002868714a42fa804900e6025c533835483a321a40e281d0867716ec3654335812618ea18fc51b063e06c40d7897c863f231c0d688ba85fb02343e642f9890616d217ac3390bfd0bc64da8991035623820fcc5390a6e08e457280e103f10bbe1f5847a80bf017c0cd42ed8e222b52174c29f00790ab61f783eb03150a5614a86490456194a154c6c504561cba14ac22b0cc90a4e03c8b04850b06b4466427b8432214c0f8421b8436)) (q (ReplayFast.packedGroup 6 0xb2c45c801d05ce15542b584190dfe251c41989168043001c4c1802511720004493804507e20fac084898907ce0f5418e8666800f009c01288b90042261c0438005130a001c28b898f07120b340008927003a011402b835b13120c8c020856b0ab6091c1d3897b0886262c0a583f10736151c08480e102760122013c0010eda0bda010c057071e0ee440a881300ae0e3c002898506b60dbc010893b07e2262c1de844f0832251c09688b08043015c0168917071e00144c280070a2e263c1c480c7004a22e403f8001124e00740228141005217544a3858b02461f22003c0251172015c4c68021130e001c49d802d122e009c00089270142009445c80450dfe158c54c80dd0f8e05044c0898b07220b72016c3710f4d001e012814707e2001c016857905b900b64c080551315001e1c78025000d00864c68001124e009445c801d000a26140228381010e0c94020856b0ab6008449d83f100fa0eb2010c045004a22e44c683250002249c00e80870082158c54c85670742015c2ea81f50282251c4c5839b004221fa012c08b131200b44c38005130a0004493804513060094165831506ba0f5417385d90a5a00dc199898d091e104201bc001124e260c0028985005a261c1ae898907aa0c5401b825d0e6d00de00083e8805b0cc402b8051129d009e19389888047028c4a3402180ea261c45c808700ae001c4c0813f05ba023c070820712f1001e3db82dc800b001448b800713060dac5084007804e04840108007128e00b44c58001124e028c00289171312011430380230b01009e00289170042009c016898b13120004493804500ae019c1b4836b130e260c18a844307aa103400089270bee008e54c862f006d0086016898b000a245c19f8021004500de153893a805b253c0028917005a0e5c409881503da052c3c5402d8332253a011c09f130d004e005824b0ed60192003c005122e015c016898b072e054403d8007024221cc08d80110016004c058806700ca28c432f836d038209fc10a8204800f008c4c38989000a245c016898b072e20044c183150002249c1ea802502a2015c03d8045006e24ec05086070b02161c2d485551422292c1ad82e7000e013c09586ee809f126c0fe8265039a06fc4bc4037805a262c00289170256160a016c005122e04ac0168005122e0cfc01189870042262400089270c820dac4c183e907aa1a82016c005122e0cfc01189870042262422183830002249c02281210c820d6c1b5898307aa0c5401683a70bce16941a88414805b008c4c38005122e0484044897b0f5a253a010c8b9010e0082011c005122e04ac35d4005867e008c056898b0296015c2d083971172262400082d5005a251c5258a07000a04844f981190236160c00580b1039a042414d80b4805b01fc000892702460ae401b802d1305008e4c48001124e011402b881305aa022c4c183d5009e0cc450280a700e624ec041894700460b0a041ca4b08b6051436480cf02c6073408f404f81160e540278001124e204c4c380050242048c4a38145018224ec0698083131628445258803087d020e04183830051034e08c80cf8ef2004400580b10692292a063c4ab131503062c18a2b0ede2892039c0fd00e502b645c807f0041029e1ca83b8813f0da450840219312261400089271172007402280210306261a04cc8b91312261c0008927008a00740c14021931222e402b838d00420eec0008927003a011402b8813102a0d6c1b4836506ce245c4c1831d01ae0484091894710f60afc158897b1302045c02ac545131d008645c805700420ca43c04021888226240008927003a01144c1831d07aa1a6a002c02112f6026445c8005129e00e402280c710ca076c05340218132031c04c80ad03b622e4002894f007200044938055014224ec04f898701060084022805701ae1bfc1ad835f0ace2614167857f0d82061c4c58979070603ac11b898f1302050c30f40ad91720114063886480ab00044938021008a001402a802d013222e437f856514f203041e6886503b6035c1ad819d129d029e0ee837e8133022c0024055800a011400089270042261c4c4898506be015445c808b80ae176a02ac32301ad00164c38983000a0c544c44005930e260c0228001124e26240a685710b0a020c1ea8607000a022a01bc001124e008402287c501ad00b618982cf00ae00dc0168781130d00b61d08313000200b406340378626015c1b2864b018d00a60008927008a015c0508141150607f443f40238c2e1602000c0550046011440988150052004c05580ad0152251c04c80370002261c05386190405029e1c7832f08f5000601b88b9005202a44a380011306011430c8556813302b405580130002260c4c48813102a0c4c18a831b019d00a600089831312015c0148313063a0492014c703128e26240148441008a015c0fa8593147a15742b4840d079a029c01180450dfe035448b403780ae0432000c00111720cb451f4001805200044c3832910d603e2000c001122e0f1c022898906461bfc2b5855b00fe00a422083a7070a0e044c78985022e023c4bd40019312008c022805714e21b0c2e8836b06b6261c4c28381006e22e404383230132179c2f2856708fe01044a780010f5a079c1a582dd0a2e1b6201bc03700ae168a04cc0230ba2261c02b86c3131200a422080870646) (ReplayFast.packedGroup 6 0x96c4e282ed009101ee28985110eca16f430e842905b606f203bc01714be184200ec149003a0cb419580df00ee00440c48185030e1f945238a890eda040c16e407787861cb200ec61d0b7a0c1c00e807707861ed408a83c30f6a0bac52f8011038a1f9413c407794ce2a2436e879103e1007630e82e5060e0c2c26c832d06560f0c0aa815307ea1444263801c80cf14a4293861d056e0d5c01e829f00160c2c196826a805f00bc006819480b7083c5284055892e16d2026c4a7021e129201fc455090e1da2014c14b14510086475899b035626f200ec67310a60082005c00b010600a43de82570a1e153c25484930a0a00741e18a49016a120c41385a7036606d41e1876d0b661d0423a8abb089100763de825701a202ec00e820b05ee227433d8922803b1ef412b80bb01a200fc00e8531009a0c2201fc6f105c21bf200ec7bd04ae120c37880bb003a034424187bd1056209c2ca82570a0a03d412a85bf0b8215dc2be85c900b629fc2a886fa803b007432340298a9e143c25484930f7a095c378803f0cb9007633b83cb08660282005c0bd0a9e16bc3e980bd0a9e16bc1998083017a019c00587bd0a9e095c06882c1003a00a415e85af09061444282830900aa0664063841d0352063c0d281a705ae00340c8807500f2238c517841b01da11b41ac807707620ddc16d86f90b7e15dc4144077945e034417f84c305a61b34343859b0d610156041800b0f7a02f42a7806704ae0344160801d005216bc241805500ee12dc3ce40778daa23f40db4055861221ba00ec26702f60072014c7bd0582095c068854f0b5e1444014807500ee052c0d383f509f20f24199832b065e031c0cc80d300f500a63de82570a9e16bc06882c1056a0ccc195832f06060c1c014884f033201540cd803100f71ef412b80d10d1a1c1c1ac81e90d9a12cc411874880ab153c282818700aa13441ac8225160e07a4366869d0e9215ec38b402986120c1c1818505018e10740d481a5034e1934006819100e2238c03287f50836292c04886cd01da1af200ec011105e0694063400b8f7a020c12b80d100ce02f42a785af0a22141413e801d01820cac1978303060e0ad403d800b04ce035408c8029160e07a451186cd0e9903560a581450caa09d2060c7bd0a9e066412b80d1018100763de80d704fa020c12b80d100ce153c05e85af0a22141406e80d500f60074199832b06060c1c063800b046a038413b883501d2054432a40e1838a0794347401d80f609f4294854f0b5e120c288850506560cbc070850107d6007413a40e18f72062c215819b048200c412981e90b7e1d3c2bb878281bb1ef42a781990183035c2d783330181035e0d4818f043e2062033c0830f7a095c05b876d01750196032806701be067a069c031145e21bc17e40c18582031a04cc3230de1020e041816b0a9e144425484bb09061ef412b850501821bb40048099056e0b6c06b85050a2212a424180990de200fc06984050a961d7a04cc0090de2037401f809901a503761e580d78d0208b433040c18a9e12ec37887bd04ae17ac1da82f701ae030433882af0ced030625d85eb0de2101406e874b0f0e030206ec6f1080a082c18040d78cfa1d543a180990601020e041870481a729fc0698473033222ca060c4bb06b60b7c2f583b505ee279a041c08308e202f62a78511092e12a2041c0830fc61f4c35687bd04ae11c437e865d10da0302041c0830a9e0ccc2d740838f7a095c2a785050fc6120c3e9808308e61bb452580da81071bf422a865d11fa1bdc05e87830fbe020a06ac2b50f79002e008800b077e09c2069ca7f070d033e41787968007000c2af40c79242225c0d5891c8183217438240b585ea0f6c1f440b18a4617cc2c7824e8107094c2728082815b2b5439240a78e9e1d9441485ab0c621d42052c4550ed1028e05f80a184aa190c1aa85c0813f12dc217877e813310141ff875480af153402b4091909e09ea035c09100d5023e26681a281170b541ca8af10b6d022625f86aa810710c4233407d8072191203dc26d06f100962f68601004901ce13f82a480d30f0c099404d900a01342ff815a80b71d5414882e103c1015e2a7867480ab0a0c0ac404f890a2962024c3450e51011645088d0806f1504278827280671f5410e402d91121ae2014c27d03820a6413b40278102154c0ac402587820f5a011c8a3128206ac4a1402192ca25dc0d888b6803b051434f4007917e0a1447a400580e2085c1454001800a00044c540058042260c0038329004a0262000c00106b600844c180070652261c002898506be245c0198045004a22e404387db128e0e0402b814b073601ec1f881fd00b5000602280251172001c1898001124e007401089830652261c04380410ad6156c00283a9130900864c48007062600044938025117200740028985008a204c40a83d50402261c1c7832f129e00842b286ff0406245c16e8135058e01a40dc837280430004493898907aa011401288b9000a26141658007003a0c4c4a780570a4a29e4173835b06c2245c3e681210256008c3034007804a22e40038983014a001c4c18025000a26140008927008a015c4c483e907aa199c08483f300420d6c013835d03de261a013c35b0bf20b9439f4021808a000400383e9124e260c4c483d50cce009408480e501ce00144c280211316))) (q (q (ReplayFast.packedGroup 6 0xf0c3898511061a03dc1fa80650ffa032c15b40658786144407b83f50016016c00a830d0f2a0c3c06180c90e2601dc14f855f01a6031421f80df00ea01bc572806501c9005606483c30e26007428880b7002a0a8407d805481af23bc20c88f2816f00742f5405b816e1ab408185b5090621d415b401d803a1f4c2d7401d856e14bc00e85110332002c11c83c300b61d9c2da80cd0672147202dc52f003a144402d8199001608e41e1851f020a0c2c066842080b7002c02d82b6804b1094075802480bf187426081d101ae066c02f866d0575035e06b854f0982018c1438249038a00bc3ac814f0c6d029622a810d0149045608a870480830c4c02040f9862603e208dc3190de1045e19086f0822b122c378411389221bc2087c3270de103ae1fb86f0817702ec075400580ea001206cc4fb01b1043629587e081cf1f7439240a98f7220bc07380b9049901863e681de802709fc008806106d6005c39a80a9002500ce1d286f0802b005401940f981f21042085c0f90e1901ee2fa838b00f5040611586ea810712f40bc8113010503f625f845b03861624267822481f303e408586f681f3123c20740f581be025a078c0bf0d8903b6452841911c900a601483ce811700a404540eb80520bba074c0290765039e014842a81cb00a43a340e180520c4206ec0290691036601484f4801300a400440d780521f4206ac02905a1034e01486ae81a300a423940cf805220c2066c0290d7d032e0148842818b00a40c940bb80520b6205cc0290315025e014854081270e3c44d408585c21bc201bc0290e3d004600881cf0492287405d400d88c60044006882d09a60a22014c037005202e429e85350a0a14ec08e809306160212049c0b9066600da042c70f010900de28282630e8a032c05c80370c3600a429e85350a76021201bc6f10052141401b82630e8a21dc18a88868053141443880b906661414446870f005202e427684e909021cac4034029805202e408380ce805300a4164877710bd00a601480b90126217c04b8855018a216204bc0970f41024e378803710a20c6c42c40378172141c3a940298172141c066885500521bc401b83170ea6214201bc16d005302e42fe80371072033405c853508a2024c0148221035a0002066c0b90662032e28284990a0a20f2062c0b90a2e0ccc42880c1862a1bc205cc0c10172141406280cd0eea032c3b9878c819f141412f40cd8a0a06c40d587731041031601b80b90182141440780cb0ee6211a060c0b9006e141424a870f0f1a211c0d588208173141406084950e1e06a440480370a7a14ec0c280b88183030423e80c51011030601b853d0a76030401b87f9036200dc29e853b01821dc2042c08506f5032e01b81af035a1dea062c0370a7a14ec060c185043202e610281988103040c0674037810200dc28284990e8a0312040c30b018100de01b829315ca030410a856d0c6a0c2c05c4037852614ec06084ed006e16243d740378a0a096c42684ed0a7a13ac29a853b0102115c01b82190a860a3a05cc5050de212643a288870f1a02e440440c18a0a1254282870f01820316160885e8183141438786a2804b10dc01240bd850e09a205dc2490e3502d656a869304a902ae13f8883091221fc10d40a782fe0682048c51f11e9020e140849e800f020c00340898e2a1c92043c4b90efd020e04181ab0362267a041c71d138501ee017855880cf0ffc3784025804a09143048444809f03442838448809b14a4174403d87860f94033807b007a0f0c1f1804f018a0132033c04f003a08fc06f83c301960f8c25f80c5045e1812026c0df0786141c2898613009a0932027c07b003a16f451f8067009e09840408683053e115c11887a8809f0f0c1f182cd00f60f0c1f1803d018a007428380830fb21c240274083803a020c09782fa810708c41e180df047e032c062801707c600740438a0b111e020a043c3c301be08fc06580c5002e059c1f1801d1462287c041c23b0c1901ee1e183e3018a037c11f80cb059a01da034c0630466209201ec5bd078613cc2938529149600f453b829f11aa0fd40b5884a80cf00741e185070016019c294852f09f60a7c2d7808b0079019e15b876d0786144416680c501be08fc065801d0a0e005c03b87d9032621a4027404d8316118c044404981be0acc00e85ea804f03c44e9401d86160adc179801d0c3a019c01380d900921db405b80cd015602a403481d90ed607cc0264049856e0bcc175861d00d20124264406980ce009c06c801d098e134412f834c805f29f40fd4027804e019c00e8261056e18741e6808300f60adc175861d005e01a2041c4410626020444884c709a2102c2d285e706ae2744194832d13ae23740438381075901ee3b6801d056e0bcc06680a906a202ac3b581ba804f019c06f8507004e1c34033c2b7003a002c02dc511065609641d5404d8486016a00ec01d056d012600a802f897e118c017401d8eda0074175881d112a007425f82eb0c3a00be0e3804c803b18742de82e5003a002c30182db05ca002c214830b0eca1c3c3d1401d803a0bac1e187b501be020c456876d0b7a187403d82e5003a0b6c03380df0786141c1858049005e0cac29b85af0e1e029a024c61d06ae0b9416d851100921d92041c2eb112901ee03383c30f6a141c1db85110102180c03d404988ae) (ReplayFast.packedGroup 6 0x3c00280d301ae01ec29c8537020e14bc26a80d9090202ac22f808d013607ec41780d5067a07a43a786fd000e208c352400781d6001a007c001001e001400c803d00a601cc038807b020e009400b831e801f0004029807300e2001400c807b0206041c01280cb002e142c05f8126800b00940298073003201c40b08157001e03ec31180f914da084400280fd09fe117441a82910dbe12c43ee400f80a601cc012801700020064081802500a601cc07f802d025601741a3806302ae05840838071005612041ce8209087e231400a805300e614bc29c834702e209dc0148a2300a601cc038874f060a0bfc024800e805b00640ab805300e614e40b080250a6e07dc10c802b02e21174185800100a601cc29c8537004a07ec0178019033600e40fb821902c2055c015810700e201a4119874f061e111c0e08049009500ae029845b02d1009600a830b00a601cc038809300a600040398071004e0d0c012802b01ee1c04075804f015e00b2027c00100e602440cc86e68057009c01286fd0e0203ac4f781b111e10096012802b1382043c465402b8132045c4674025919a26fc05789c28027227c390892c802300ac00885490dbd004625880250d2200ac257801304fe072400886fd040a0cec1138a6a804b00ac05c80630e0202f436f805f0bba1bf40798623004a196c2bc8082808b12dc17180b0806b02140518483022a014c05b402d8332044c45a4019803e000200bc5390a6e086401682130b72038a005c6990331000605085370a7200040058219002e00b407d8b010301005e0008019027a0284297800100aa01fc066805b0016069410f818d002a0a4429b8219003211e427e84a708da131452780ad086e069c03c843f0209002e03a8001003211f40d340018002005c079806f014214e400a814b0292051c0a2865504ea002c044811d00ae0144022400b802e02840a2814b028e14e432a814904ea000407980190666002c02240178032005c19980190906016c00a82910efe005c04a851d009e028429b853900fe14bc02a88fd006a20bc03187e9005e066c1ba875b0386070405980a8806b028429c853700b6034c06b8035160e00bc0cd805911f9013e04a80c4802f0274060804f002e016c04940c1813a025405085370bea0304345883a8183066402d80a10a6e006419b801712da03044b4409d80320cd400a809509c6147204ac0a100b60054061809d002e025402784e305ee009c077805b00f5025607d809481870064241805b002a0a443bf802b023e046c28680c3044e0a3415585cd086e1582061c07f0186009c08484b10cb61b7a08fc05b0e01046e03f8704820b06644b7407f806201fa04ac095071617d408240898ade01444b6404f809e030404c88d2809f273408d88d880930a44044400f8092013c0eb800e823b25b402b8966821720fc07340c58332147202bc05701d60312044c7dd0111037e07588c0809700f402589e713be031407580de809700f402589e103ae237a025c0850189012602589e88017002c024410180160402071c00b01c5004e005801280bf017c085400d80160032055c00b01550246048810a809b002c026405780ae042a086c00b052904260058636820b002c0fc40fb80160a4a07cc00b0f5d03de00582a881e7002c572409d80160272077c00b04790396005861481bf002c33a40d780161222069c00b1105032e00586888193002c14e40c580161b5a061c00b09b502e6379810a816f1b4c08540a18f86042a03fc4ad021501ee00585b080ef002c14440738952042a038c54d02150156288810a80a7143c085404380161cba020c00b0d2900f6005829e806b002c0bb40318926042a015c00b0dd5009e0058238803f002c12c401d8a7e0df200dc6c70215005e00b896a803316d408540178216005402a85110032275400b885706560ccc4e588d70036066c05c83ed0396274c013893102120f5433b401b803e01544e98027006200d448c893100fe0f54020879b01f1006617c810a802f042c2da896b0f7220bc0cc801900ee005c0be8187030a268c00d833300a9006e00581db00aa252401388d714c226b457281eb054624644e3807f00361fbc2d680408033015400c89d31292010c01c8031006a235c4e58919003a24c403f82b8803301540138071007a076c13f896b149a066c0158019006200d446b8919003a01fc02987ff008101c600580270bde204202ac10b00aa01c428783a30a6e14e44b5807b033101c600a810b00aa12b44e988d703ae272c2fd896a80ab0154085403d80e2009e01e802711ad00f608e817b126224fc07789d2804f009c49f8231007a24c2038c00b052a2032032c00b02e9018604280a080b721ac085400b8016042a027c0d7114d012e4f184191295012614b86ea805b08140c287fa8027072425f827f009213fc12584a5005a09dc025801300de0462025c2490a0219e4522819a805b072402484ff108a094425f84a50b32182c016801315ca1772009c01300c101260e484bf04fe01cc32f84dd00e218dc11188930bba10e4009c34f0025005600a810a807b03cc4e9401d923225240918930802b1db42888015003a002c1e1874104b2012c0ae85b501a6125c23a847d009e00f411c851c802b0074005805b002a15342f5867f006e012421d829f0005005600a80c30192)) (q (ReplayFast.packedGroup 5 0x5437e8009085a000402286f6800300042168011000e1dfa000c1990002001e24380068003006c00a800105221dfc04388fd01de1ab2000c019000601ec069800111f5002600d8700800f000c3824005800a120c00386ad002a009c0cc8101007e029437e83d312bd001e00a86fd03a61bdc00884270efd0016243801b002a0a4401f87010d5a027c3bf80110ded0006083800080070054000800700060014018834308e20bdc23b847d00120034009800f002e009c50a80fb0f6e08440ed80fd1446002c46188db014d002e04c89eb134a002c4f14017919202644dc4013932e026445e400f8002002400280310686001c17b81ab115e00040028031000e0bdc1a1800900262274001800f11cd004e0408000801f006437b86fd006602fc38081650d2100360008009000a00c41a1800705ee11f44748999001a06ac4dd400d80020014018800705ee11dc00489ed08fa26642388227004e285407d87b70f4a076c07e8a2313ca002e24e80a680130014018820b000f000400280310686001c27c84fb0116036a003c005002a001c004800b0dfa00c42418085016a16fc2e085770afa11ac23784e10a560f7401a86930a920102005c001000e002400a800500620d0c032807b0206032437e8031001603ac23e82f1002602fc065400b8e4a15ec3524009800200140188015058a120c01b80090dfa021425c846f0aee1a4421984e68013120c34286fd086603c403040078002001416280070012059400f40078002007c0008005058a001c00a8031008e18fc068807d05b605941268291090600f40858a39006211b407286b5011e0a3421b80bb12e5001e000801f00020014018834300060b1406880150206002c44c80070fe604b41bb80e11495001e00081030006001c00e8136800f000400282c500060594004801501a200c40058343019e12bc148847d004e00c407380df000d000e00a8005013601b4000809b000a00c4162838f001a132c01b803d000603d2006c001000a1ecc0188343001a003c0cc895f03ae22aa007c001000a00340cc80310f66026c1c7889b095625844ad81e3008e00644ae815f02ca106408c8942801b03dc0cc8001000a00c41628085095611dc3d9809b071e226c23e834300a6003c08680ff0206057c0b2830d07ea19544f9801702de078c03580e906b200ec00680dc802f0134063801706e20dbc04b807704ca00840118419122a044449c402190c6254200bc945004203b420c81ab1329003e03388c0800f010c07b8a6e800b014c039853900e20094002807b01ae034c00780070bba07245108b06800f0004029807300e200640128017002a) (ReplayFast.packedGroup 0 0x8007000a1c12000c003092e0002003c0310003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17758 : (runProg 6 (evenMask 217) (s17758,get4 s17758 0) p17758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h18 h26 h27 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h120 h127
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u45 := (R (R (R (R (R Z5485 u27 27) u56 56) u91 91) u109 109) u120 120)
  have u50 := (R (R (R (R (R Z5496 u27 27) u56 56) u91 91) u114 114) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17758 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6368 u18 18),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1137 7),Z2258,Z3735⟩,⟨⟨(R u7 Z337 7),Z6668,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u126 Z1536 126),Z2661,(R (R Z4898 u56 56) u120 120)⟩,⟨⟨(R u80 Z583 80),Z6890,(R u80 Z583 80),(R u80 Z583 80)⟩,(R Z1764 u114 114),(R u121 Z2963 121),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u1 Z828 1),(R Z7588 u28 28),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1981 7),Z3412,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6442,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1174 71),(R (R u45 Z2319 45) u61 61),Z3833⟩,⟨⟨(R u1 Z389 1),Z6746,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1602 u91 91) u127 127),(R Z2744 u61 61),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z652,(R Z7084 u18 18),Z652,Z652⟩,Z1835,(R Z3118 u108 108),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7633 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z2030,Z3501,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6516,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1235,Z2454,Z3881⟩,⟨⟨Z462,(R Z6819 u28 28),Z462,Z462⟩,(R u80 Z1649 80),(R u126 Z2818 126),Z5270⟩,⟨⟨(R u7 Z723 7),(R Z7307 u18 18),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u45 Z1873 45),(R u126 (R Z3210 u110 110) 126),Z5691⟩,⟨⟨Z1051,Z7725,Z1051,Z1051⟩,(R u57 (R u45 Z2089 45) 57),Z3569,Z6164⟩⟩,⟨⟨⟨Z292,(R Z6564 u28 28),Z292,Z292⟩,(R (R Z1445 u84 84) u91 91),(R u121 Z2550 121),(R (R Z4823 u56 56) u120 120)⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),(R Z6852 u108 108),(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,(R u50 Z1726 50),(R u57 Z2945 57),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u80 Z795 80),(R Z7519 u18 18),(R u80 Z795 80),(R u80 Z795 80)⟩,Z1931,Z3341,(R (R Z5850 u56 56) u120 120)⟩,⟨⟨(R (R Z1101 u18 18) u30 30),(R Z7787 u108 108),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,Z2171,Z3665,Z6248⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6394 u18 18),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1145 7),Z2262,Z3759⟩,⟨⟨(R u7 Z344 7),Z6688,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1547 u90 90),(R u20 Z2675 20),(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R Z596 u108 108),Z6895,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u99 Z1797 99),(R u63 (R u57 Z3019 57) 63),(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R Z7593 u28 28) u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1993 7),Z3422,(R Z6016 u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6456 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1183 20),(R u62 (R u45 Z2356 45) 62),Z3861⟩,⟨⟨(R u65 Z418 65),(R Z6793 u18 18),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1606,Z2769,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u80 Z679 80),(R Z7103 u108 108),(R u80 Z679 80),(R u80 Z679 80)⟩,(R u99 Z1845 99),(R u126 (R u121 Z3157 121) 126),Z5582⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7688 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R Z2053 u56 56),Z3517,Z6100⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6528,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u121 Z1279 121),(R (R Z2478 u16 16) u64 64),Z4771⟩,⟨⟨Z481,Z6831,Z481,Z481⟩,Z1654,(R u63 Z2839 63),Z5294⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z7357 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u45 Z1888 45),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5712⟩,⟨⟨Z1058,(R (R Z7737 u28 28) u108 108),Z1058,Z1058⟩,(R u121 (R u107 Z2123 107) 121),Z3608,Z6188⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6584,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1470 u30 30) u61 61),(R (R u50 (R Z2582 u18 18) 50) u58 58),Z4842⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z6859 u108 108),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,Z1739,(R u121 Z2949 121),(R (R Z5439 u27 27) u91 91)⟩,⟨⟨(R u80 Z799 80),(R (R Z7523 u18 18) u28 28),(R u80 Z799 80),(R u80 Z799 80)⟩,Z1954,Z3355,Z5956⟩,⟨⟨Z1113,Z7809,Z1113,Z1113⟩,(R (R Z2188 u108 108) u110 110),Z3694,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6408,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1158 71),(R Z2266 u43 43),Z3778⟩,⟨⟨(R u71 Z364 71),Z6708,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u63 Z1563 63),(R u50 (R u20 Z2682 20) 50),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z620 u5 5),Z6899,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u99 (R Z1814 u67 67) 99),(R u121 (R u107 Z3047 107) 121),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z7601 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2012 71),Z3428,Z6028⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6476,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1206 u56 56),(R u62 Z2365 62),Z3873⟩,⟨⟨(R u65 Z430 65),(R Z6800 u18 18),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u80 Z1635 80),(R u62 (R u50 Z2777 50) 62),Z5224⟩,⟨⟨(R u80 Z689 80),(R Z7132 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u99 Z1851 99),(R u126 Z3197 126),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),(R Z7695 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2067,Z3524,Z6120⟩⟩,⟨⟨⟨Z259,(R Z6538 u28 28),Z259,Z259⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z2501 u108 108) u110 110),Z4780⟩,⟨⟨(R Z489 u90 90),(R Z6839 u28 28),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u65 Z1694 65),(R (R Z2872 u120 120) u127 127),Z5308⟩,⟨⟨(R u71 Z746 71),(R Z7495 u18 18),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1919 u69 69) u109 109),(R u126 Z3306 126),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨(R Z1070 u69 69),(R Z7758 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2147,Z3616,Z6212⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6600,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1490,Z2613,(R (R Z4856 u56 56) u120 120)⟩,⟨⟨Z555,(R Z6874 u108 108),Z555,Z555⟩,Z1751,(R u121 Z2953 121),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u80 Z805 80),(R (R Z7529 u18 18) u28 28),(R u80 Z805 80),(R u80 Z805 80)⟩,Z1963,Z3375,(R Z5974 u18 18)⟩,⟨Z1123,(R u107 (R u99 Z2233 99) 107),Z3712,Z6284⟩⟩⟩,⟨⟨⟨⟨Z35,Z6428,Z35,Z35⟩,(R u71 Z1167 71),(R u45 Z2310 45),Z3806⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6735,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1581,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6996 u28 28),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,Z1831,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5538⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z7608 u108 108),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u71 Z2019 71),Z3445,(R Z6048 u18 18)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6494 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1230 u84 84) u120 120),(R u63 (R u45 Z2415 45) 63),Z3877⟩,⟨⟨(R u26 Z446 26),(R Z6808 u28 28),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u80 Z1642 80),(R u62 (R u50 Z2790 50) 62),Z5248⟩,⟨⟨(R u7 Z716 7),(R Z7212 u18 18),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1860,(R u126 Z3203 126),(R (R Z5660 u56 56) u120 120)⟩,⟨⟨(R Z1044 u5 5),Z7707,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z2079 u120 120),Z3563,Z6136⟩⟩,⟨⟨⟨Z286,(R (R Z6554 u28 28) u108 108),Z286,Z286⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),(R u57 Z2518 57),(R (R Z4800 u27 27) u91 91)⟩,⟨⟨Z493,(R (R Z6844 u28 28) u108 108),Z493,Z493⟩,(R u99 (R u65 Z1701 65) 99),(R Z2877 u127 127),(R (R Z5424 u27 27) u91 91)⟩,⟨⟨(R u80 Z787 80),(R (R Z7512 u18 18) u28 28),(R u80 Z787 80),(R u80 Z787 80)⟩,(R (R Z1923 u69 69) u109 109),Z3322,(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R Z1075 u69 69),(R (R Z7764 u28 28) u108 108),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R Z2159 u58 58),Z3637,Z6226⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6628,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1498,Z2646,Z4866⟩,⟨⟨Z574,Z6885,Z574,Z574⟩,Z1760,(R u121 Z2959 121),(R (R Z5466 u27 27) u91 91)⟩,⟨⟨(R u80 Z809 80),(R Z7568 u28 28),(R u80 Z809 80),(R u80 Z809 80)⟩,(R Z1974 u110 110),Z3384,Z5984⟩,⟨Z1127,Z2254,Z3727,(R Z6358 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6380 u18 18),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1139 7),Z2259,Z3737⟩,⟨⟨(R u7 Z338 7),Z6672,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u126 Z1541 126),Z2666,(R (R Z4901 u56 56) u120 120)⟩,⟨⟨(R u80 Z584 80),(R Z6891 u28 28),(R u80 Z584 80),(R u80 Z584 80)⟩,(R u107 (R u99 Z1793 99) 107),(R u121 Z2964 121),(R (R Z5499 u27 27) u91 91)⟩,⟨⟨(R u1 Z830 1),(R Z7589 u28 28),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1986 7),Z3413,Z5996⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6444,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),(R (R u45 Z2320 45) u61 61),Z3854⟩,⟨⟨(R u1 Z392 1),(R Z6765 u18 18),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1603 u127 127),Z2761,Z5019⟩,⟨⟨Z657,(R Z7087 u18 18),Z657,Z657⟩,Z1836,(R Z3120 u108 108),Z5568⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7647 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,Z2031,Z3503,Z6080⟩⟩,⟨⟨⟨Z182,(R Z6520 u108 108),Z182,Z182⟩,(R u57 (R u26 Z1242 26) 57),Z2459,Z3882⟩,⟨⟨Z470,Z6821,Z470,Z470⟩,Z1650,(R (R Z2821 u114 114) u120 120),Z5273⟩,⟨⟨(R u7 Z725 7),(R Z7309 u18 18),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u45 Z1876 45),(R u63 Z3229 63),(R (R Z5702 u56 56) u120 120)⟩,⟨⟨Z1053,(R Z7728 u108 108),Z1053,Z1053⟩,(R u121 (R u107 Z2112 107) 121),Z3570,Z6168⟩⟩,⟨⟨⟨Z293,(R Z6568 u28 28),Z293,Z293⟩,(R (R Z1446 u84 84) u90 90),(R u121 Z2551 121),Z4833⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z6854,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,(R u50 Z1729 50),(R u57 Z2946 57),(R (R Z5432 u27 27) u91 91)⟩,⟨⟨(R u80 Z796 80),(R Z7520 u18 18),(R u80 Z796 80),(R u80 Z796 80)⟩,Z1937,Z3351,(R (R Z5863 u56 56) u120 120)⟩,⟨⟨Z1103,Z7803,Z1103,Z1103⟩,(R (R Z2183 u108 108) u110 110),Z3689,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6400 u18 18),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1146 7),(R Z2263 u43 43),Z3762⟩,⟨⟨(R u71 Z361 71),(R Z6692 u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1553,(R u20 Z2676 20),(R (R Z4953 u27 27) u91 91)⟩,⟨⟨Z599,Z6896,Z599,Z599⟩,(R u107 (R u99 Z1799 99) 107),(R u57 Z3020 57),(R (R Z5504 u27 27) u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z7594 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1997 7),Z3424,Z6020⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6460,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1193 20),(R u62 (R u45 Z2358 45) 62),Z3864⟩,⟨⟨(R u65 Z421 65),(R Z6795 u18 18),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2770,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u80 Z680 80),Z7105,(R u80 Z680 80),(R u80 Z680 80)⟩,(R u99 Z1847 99),(R u62 Z3191 62),(R (R Z5584 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R Z7691 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2054 u56 56),Z3519,Z6104⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z6532,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,(R u121 Z1280 121),(R u80 Z2489 80),Z4772⟩,⟨⟨Z484,Z6834,Z484,Z484⟩,(R u1 Z1666 1),(R Z2848 u56 56),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z7372,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R Z1894 u5 5),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5714 u56 56) u120 120)⟩,⟨⟨Z1060,(R Z7743 u28 28),Z1060,Z1060⟩,(R u121 (R u107 Z2125 107) 121),Z3613,Z6192⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6588 u108 108),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1472 u30 30) u61 61),(R (R u50 (R Z2584 u18 18) 50) u58 58),Z4845⟩,⟨⟨Z546,Z6860,Z546,Z546⟩,Z1740,(R u121 Z2950 121),(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u80 Z800 80),(R (R Z7526 u18 18) u28 28),(R u80 Z800 80),(R u80 Z800 80)⟩,Z1957,Z3359,Z5960⟩,⟨⟨Z1114,Z7811,Z1114,Z1114⟩,(R u107 (R u99 Z2226 99) 107),Z3696,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6410 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1161 71),(R Z2267 u43 43),Z3780⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6712,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u63 Z1568 63),Z2700,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z628,Z6900,Z628,Z628⟩,Z1818,(R u121 (R u107 Z3058 107) 121),Z5528⟩,⟨⟨(R u65 Z854 65),Z7603,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2013 71),Z3430,Z6030⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6480 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1210,(R u62 Z2367 62),Z3874⟩,⟨⟨(R u65 Z431 65),(R (R Z6802 u18 18) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,(R u62 Z2780 62),Z5231⟩,⟨⟨(R u80 Z690 80),Z7146,(R u80 Z690 80),(R u80 Z690 80)⟩,(R u99 Z1854 99),(R u126 Z3199 126),(R (R Z5647 u56 56) u120 120)⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z7696 u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,Z2069,Z3531,Z6124⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6548 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2507,(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R Z490 u90 90),(R Z6840 u28 28),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u65 Z1695 65),(R (R Z2873 u120 120) u127 127),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R Z7497 u18 18) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1920 u69 69),(R (R Z3315 u120 120) u127 127),Z5769⟩,⟨⟨(R Z1072 u69 69),(R (R Z7759 u28 28) u108 108),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2149,Z3619,Z6216⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6608,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1495,Z2620,Z4861⟩,⟨⟨Z561,Z6875,Z561,Z561⟩,Z1753,(R u121 Z2954 121),(R (R Z5457 u27 27) u91 91)⟩,⟨⟨(R u80 Z806 80),(R Z7536 u18 18),(R u80 Z806 80),(R u80 Z806 80)⟩,Z1966,Z3376,(R Z5976 u18 18)⟩,⟨Z1124,(R u107 (R u99 Z2235 99) 107),Z3713,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6432,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1169 71),(R u45 Z2313 45),Z3823⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6737,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1582,Z2719,Z5000⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z6997 u28 28) u108 108),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1832,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z7609,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u99 (R u71 Z2021 71) 99),Z3454,Z6052⟩⟩,⟨⟨⟨Z87,(R Z6496 u28 28),Z87,Z87⟩,(R (R Z1231 u84 84) u120 120),(R u107 Z2432 107),Z3878⟩,⟨⟨(R u26 Z452 26),Z6809,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1643,(R u62 Z2792 62),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z7217 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1863,(R u126 Z3204 126),Z5665⟩,⟨⟨(R Z1046 u5 5),(R Z7708 u108 108),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z2080 u120 120),Z3564,Z6148⟩⟩,⟨⟨⟨Z289,(R Z6558 u28 28),Z289,Z289⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2544 121),(R (R Z4809 u27 27) u91 91)⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z6846 u28 28),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1712,(R u57 Z2939 57),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R u80 Z788 80),(R Z7514 u18 18),(R u80 Z788 80),(R u80 Z788 80)⟩,Z1924,Z3323,(R (R Z5783 u56 56) u120 120)⟩,⟨⟨Z1076,(R (R Z7765 u28 28) u108 108),Z1076,Z1076⟩,(R Z2160 u58 58),Z3641,Z6232⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6656,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1499,(R u99 Z2647 99),Z4884⟩,⟨⟨Z575,(R Z6887 u18 18),Z575,Z575⟩,(R Z1761 u114 114),(R u121 Z2960 121),(R (R Z5469 u27 27) u91 91)⟩,⟨⟨(R u80 Z810 80),(R Z7578 u28 28),(R u80 Z810 80),(R u80 Z810 80)⟩,(R Z1975 u110 110),Z3385,Z5986⟩,⟨Z1128,Z2255,Z3729,(R Z6360 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6384 u18 18),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1141 7),Z2260,Z3739⟩,⟨⟨(R u7 Z340 7),Z6680,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1542 126),(R u50 Z2668 50),(R (R Z4922 u27 27) u91 91)⟩,⟨⟨Z586,Z6892,Z586,Z586⟩,(R u99 Z1794 99),(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z7591 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),Z3415,Z6008⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6448,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1177,(R u62 (R u45 Z2351 45) 62),Z3858⟩,⟨⟨(R u1 Z398 1),Z6771,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1604 u91 91) u127 127),Z2766,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z7096,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,Z1837,(R Z3121 u108 108),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7662,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2041,Z3505,Z6084⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6524,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2475 u64 64),Z4737⟩,⟨⟨Z473,(R Z6829 u28 28),Z473,Z473⟩,(R u80 Z1651 80),Z2825,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z7312 u18 18),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u45 Z1879 45),(R u63 Z3231 63),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨Z1054,(R Z7735 u28 28),Z1054,Z1054⟩,(R u121 Z2117 121),Z3589,Z6172⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6572,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1447,(R Z2556 u114 114),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨(R u107 Z523 107),Z6857,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u50 Z1732 50),(R u57 Z2947 57),(R (R Z5433 u27 27) u91 91)⟩,⟨⟨(R u80 Z797 80),(R Z7521 u18 18),(R u80 Z797 80),(R u80 Z797 80)⟩,Z1951,Z3352,(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z1105,(R Z7804 u108 108),Z1105,Z1105⟩,(R (R Z2185 u108 108) u110 110),Z3690,(R Z6254 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6404,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1148 7),(R Z2264 u43 43),Z3763⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6694 u108 108),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u63 Z1557 63),(R u50 Z2680 50),(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R u45 Z606 45),(R Z6897 u108 108),(R u45 Z606 45),(R u45 Z606 45)⟩,(R u107 (R u99 Z1805 99) 107),(R u63 (R u57 Z3029 57) 63),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7595 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2007 71),Z3425,Z6022⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6464,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1196,(R u62 Z2360 62),Z3866⟩,⟨⟨(R u65 Z422 65),(R (R Z6796 u18 18) u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2771,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u80 Z681 80),(R Z7124 u108 108),(R u80 Z681 80),(R u80 Z681 80)⟩,(R u99 Z1848 99),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5612⟩,⟨⟨(R u20 Z977 20),(R Z7692 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2055 u56 56),Z3521,Z6108⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z6534 u28 28),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,(R (R Z1282 u90 90) u91 91),(R u80 Z2490 80),Z4774⟩,⟨⟨(R Z487 u90 90),(R Z6835 u108 108),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u99 (R u65 Z1689 65) 99),Z2863,Z5296⟩,⟨⟨(R u71 Z742 71),(R Z7490 u18 18),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1900,(R u126 Z3302 126),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨Z1064,(R (R Z7744 u28 28) u108 108),Z1064,Z1064⟩,Z2136,Z3614,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6592,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1479,(R (R u50 (R Z2585 u18 18) 50) u58 58),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨Z548,Z6862,Z548,Z548⟩,Z1743,(R u121 Z2951 121),(R (R Z5441 u27 27) u91 91)⟩,⟨⟨(R u80 Z801 80),(R (R (R Z7527 u18 18) u28 28) u108 108),(R u80 Z801 80),(R u80 Z801 80)⟩,Z1960,Z3372,Z5964⟩,⟨⟨Z1119,(R Z7814 u108 108),Z1119,Z1119⟩,(R u107 (R u99 Z2230 99) 107),Z3708,Z6276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6412 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1163 71),Z2268,Z3782⟩,⟨⟨(R u71 Z366 71),Z6713,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1569 63),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z631,(R Z6956 u18 18),Z631,Z631⟩,Z1829,Z3071,(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z7606,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u99 (R u71 Z2016 71) 99),Z3433,Z6032⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6484,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,Z2401,Z3875⟩,⟨⟨Z436,(R Z6804 u18 18),Z436,Z436⟩,(R u80 Z1638 80),(R u62 Z2781 62),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u80 Z692 80),Z7147,(R u80 Z692 80),(R u80 Z692 80)⟩,Z1856,(R u126 Z3200 126),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R Z7701 u108 108),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,(R Z2077 u120 120),Z3534,Z6128⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6550 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R u57 (R u50 Z2509 50) 57),Z4782⟩,⟨⟨(R Z491 u90 90),(R Z6842 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u99 (R u65 Z1698 65) 99),(R (R Z2875 u120 120) u127 127),(R (R Z5420 u27 27) u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z7499 u18 18),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1921 u69 69) u109 109),Z3319,(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R Z1073 u69 69),(R Z7761 u28 28),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2151,Z3620,(R Z6220 u108 108)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6620,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1496,(R u99 Z2642 99),Z4863⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z6879 u108 108),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,Z1756,(R u121 Z2957 121),(R (R Z5459 u27 27) u91 91)⟩,⟨⟨(R u80 Z807 80),(R (R Z7562 u18 18) u108 108),(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1971 u110 110),Z3380,Z5978⟩,⟨Z1125,(R (R u107 Z2238 107) u108 108),Z3715,(R Z6352 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6436 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1171 71),(R (R u45 Z2316 45) u61 61),Z3824⟩,⟨⟨(R u71 Z370 71),Z6740,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1600 u91 91),Z2735,Z5007⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z7082 u18 18),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1833,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5540⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z7623 u108 108),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u99 (R u71 Z2022 71) 99),Z3456,Z6056⟩⟩,⟨⟨⟨Z141,Z6500,Z141,Z141⟩,(R (R Z1233 u84 84) u120 120),(R u107 Z2434 107),Z3879⟩,⟨⟨(R u26 Z456 26),Z6810,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u80 Z1644 80),(R u126 Z2806 126),Z5263⟩,⟨⟨(R u7 Z720 7),(R Z7248 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1870 u108 108),(R u126 Z3206 126),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨(R Z1047 u5 5),Z7709,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R Z2081 u120 120),Z3566,Z6160⟩⟩,⟨⟨⟨Z290,(R Z6560 u28 28),Z290,Z290⟩,(R (R Z1443 u90 90) u91 91),(R u121 Z2547 121),(R (R (R (R Z4810 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z6847 u28 28),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1723,(R u57 Z2940 57),(R (R Z5427 u27 27) u91 91)⟩,⟨⟨(R u80 Z790 80),(R Z7516 u18 18),(R u80 Z790 80),(R u80 Z790 80)⟩,Z1925,Z3326,(R (R Z5786 u56 56) u120 120)⟩,⟨⟨Z1079,(R Z7768 u28 28),Z1079,Z1079⟩,(R Z2161 u58 58),Z3661,(R Z6240 u18 18)⟩⟩,⟨⟨⟨Z334,(R Z6660 u108 108),Z334,Z334⟩,(R u126 Z1530 126),(R u99 Z2649 99),(R (R Z4886 u56 56) u120 120)⟩,⟨⟨(R u80 Z577 80),Z6888,(R u80 Z577 80),(R u80 Z577 80)⟩,(R Z1762 u114 114),(R u121 Z2961 121),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z811,Z7579,Z811,Z811⟩,(R Z1976 u110 110),Z3386,Z5988⟩,⟨Z1129,Z2256,Z3732,(R (R Z6362 u18 18) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6386 u18 18) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1143 7),Z2261,Z3756⟩,⟨⟨(R u7 Z341 7),Z6682,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1546 126),(R u50 (R u20 Z2670 20) 50),Z4926⟩,⟨⟨(R u80 Z589 80),Z6893,(R u80 Z589 80),(R u80 Z589 80)⟩,(R u107 (R u99 Z1796 99) 107),(R u126 (R u121 Z2997 121) 126),(R (R Z5501 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R Z7592 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1992 7),Z3420,Z6012⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6452,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,(R u62 (R u45 Z2354 45) 62),Z3859⟩,⟨⟨(R u65 Z415 65),Z6774,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1605 u91 91) u127 127),Z2767,Z5040⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z7097 u28 28),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,Z1838,(R u126 (R u121 Z3155 121) 126),(R (R Z5581 u56 56) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7663 u108 108),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,Z2052,Z3509,Z6092⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6526,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2477 u16 16) u64 64),(R (R Z4748 u56 56) u120 120)⟩,⟨⟨Z479,Z6830,Z479,Z479⟩,(R u80 Z1652 80),(R u63 Z2836 63),Z5275⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z7322 u28 28),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u45 Z1885 45),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5710⟩,⟨⟨Z1056,(R Z7736 u28 28),Z1056,Z1056⟩,(R u121 Z2119 121),Z3591,Z6184⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6580,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1461,(R (R u50 Z2581 50) u58 58),Z4839⟩,⟨⟨(R u107 Z526 107),Z6858,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1734,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5438 u27 27) u91 91)⟩,⟨⟨(R u80 Z798 80),(R (R Z7522 u18 18) u28 28),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1953,Z3353,(R (R Z5869 u56 56) u120 120)⟩,⟨⟨Z1108,(R Z7808 u108 108),Z1108,Z1108⟩,(R Z2187 u110 110),Z3691,(R Z6256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6406,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1149 7),(R Z2265 u43 43),Z3776⟩,⟨⟨(R u71 Z363 71),(R Z6700 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u63 Z1562 63),(R u50 (R u20 Z2681 20) 50),(R (R Z4962 u27 27) u91 91)⟩,⟨⟨(R u45 Z609 45),Z6898,(R u45 Z609 45),(R u45 Z609 45)⟩,(R u107 (R u99 Z1808 99) 107),(R u121 Z3046 121),Z5517⟩,⟨⟨(R u65 Z851 65),(R Z7596 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u99 (R u71 Z2010 71) 99),Z3427,Z6024⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6472,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1199 20),(R u62 Z2362 62),Z3868⟩,⟨⟨(R u65 Z424 65),(R Z6798 u18 18),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2772,Z5223⟩,⟨⟨Z683,Z7126,Z683,Z683⟩,(R u99 Z1850 99),(R u126 Z3195 126),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R (R Z7693 u28 28) u108 108),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2057,Z3522,(R Z6116 u18 18)⟩⟩,⟨⟨⟨Z247,(R Z6536 u28 28),Z247,Z247⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R u80 Z2500 80),Z4777⟩,⟨⟨Z488,Z6837,Z488,Z488⟩,(R u65 Z1692 65),Z2864,(R (R Z5307 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z7491 u18 18) u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1903,(R u126 Z3303 126),(R (R Z5747 u56 56) u120 120)⟩,⟨⟨Z1067,(R Z7746 u28 28),Z1067,Z1067⟩,Z2140,Z3615,Z6200⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6594,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1487,(R (R u50 (R Z2586 u18 18) 50) u58 58),Z4847⟩,⟨⟨Z550,Z6869,Z550,Z550⟩,Z1749,(R u121 Z2952 121),(R (R Z5447 u27 27) u91 91)⟩,⟨⟨(R u80 Z803 80),(R (R Z7528 u18 18) u28 28),(R u80 Z803 80),(R u80 Z803 80)⟩,Z1962,Z3373,Z5968⟩,⟨⟨Z1121,(R Z7844 u108 108),Z1121,Z1121⟩,(R u107 (R u99 Z2232 99) 107),Z3710,(R Z6280 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6416,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u71 Z1165 71),(R u45 Z2304 45),Z3801⟩,⟨⟨(R u71 Z367 71),(R Z6734 u18 18),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1574 u27 27),(R (R (R Z2715 u84 84) u114 114) u120 120),Z4995⟩,⟨⟨(R Z646 u69 69),(R Z6961 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1830,(R (R Z3092 u58 58) u64 64),Z5537⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7607,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2018 71),Z3443,Z6036⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6492,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1229 u84 84),(R u63 (R u45 Z2404 45) 63),Z3876⟩,⟨⟨Z440,(R Z6805 u18 18),Z440,Z440⟩,(R u80 Z1640 80),(R u62 (R u50 Z2789 50) 62),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R Z703 u110 110),Z7158,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1857,(R u126 Z3201 126),Z5653⟩,⟨⟨Z1023,Z7703,Z1023,Z1023⟩,Z2078,Z3550,(R Z6132 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6552 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1439,(R u57 (R u50 Z2512 50) 57),(R (R Z4799 u27 27) u91 91)⟩,⟨⟨(R Z492 u90 90),(R Z6843 u28 28),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u99 (R u65 Z1700 65) 99),(R (R Z2876 u120 120) u127 127),(R (R Z5421 u27 27) u91 91)⟩,⟨⟨(R u80 Z785 80),(R Z7500 u18 18),(R u80 Z785 80),(R u80 Z785 80)⟩,(R (R Z1922 u69 69) u109 109),Z3321,Z5772⟩,⟨⟨(R Z1074 u69 69),(R Z7762 u28 28),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2157 u58 58),Z3633,Z6224⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6622,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1497,(R u99 Z2645 99),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨(R u80 Z573 80),Z6884,(R u80 Z573 80),(R u80 Z573 80)⟩,(R Z1759 u114 114),(R u121 Z2958 121),(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u80 Z808 80),(R Z7566 u18 18),(R u80 Z808 80),(R u80 Z808 80)⟩,(R Z1972 u110 110),Z3382,Z5980⟩,⟨Z1126,Z2253,Z3725,(R Z6356 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6440,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1172 71),(R (R u45 Z2318 45) u61 61),Z3830⟩,⟨⟨Z387,(R Z6744 u108 108),Z387,Z387⟩,(R (R Z1601 u91 91) u127 127),(R Z2741 u61 61),Z5010⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7083 u18 18),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1834,Z3115,Z5547⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z7628 u108 108),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u71 Z2023 71),Z3500,Z6060⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6512,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1234 u84 84) u120 120),(R (R Z2451 u109 109) u127 127),Z3880⟩,⟨⟨(R u26 Z459 26),(R Z6814 u108 108),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u80 Z1646 80),(R u126 Z2807 126),Z5264⟩,⟨⟨(R u7 Z722 7),(R Z7252 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,(R u126 Z3208 126),Z5670⟩,⟨⟨(R Z1049 u5 5),(R Z7723 u108 108),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z2082 u120 120),Z3568,Z6162⟩⟩,⟨⟨⟨Z291,(R Z6562 u28 28),Z291,Z291⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),(R u121 Z2548 121),(R (R Z4811 u27 27) u91 91)⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),Z6851,(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,(R u50 Z1724 50),(R u57 Z2941 57),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R u80 Z791 80),(R (R Z7518 u18 18) u108 108),(R u80 Z791 80),(R u80 Z791 80)⟩,Z1928,Z3333,(R (R Z5847 u56 56) u120 120)⟩,⟨⟨(R (R Z1098 u18 18) u30 30),Z7771,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,(R Z2162 u58 58),Z3663,Z6244⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6664,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 Z1535 126),(R u99 Z2658 99),Z4887⟩,⟨⟨(R u80 Z578 80),Z6889,(R u80 Z578 80),(R u80 Z578 80)⟩,(R Z1763 u114 114),(R u121 Z2962 121),(R (R Z5490 u27 27) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z7584 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,Z3388,(R Z5990 u28 28)⟩,⟨(R u7 Z1132 7),Z2257,Z3733,(R (R Z6364 u18 18) u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17758 ok17758)
