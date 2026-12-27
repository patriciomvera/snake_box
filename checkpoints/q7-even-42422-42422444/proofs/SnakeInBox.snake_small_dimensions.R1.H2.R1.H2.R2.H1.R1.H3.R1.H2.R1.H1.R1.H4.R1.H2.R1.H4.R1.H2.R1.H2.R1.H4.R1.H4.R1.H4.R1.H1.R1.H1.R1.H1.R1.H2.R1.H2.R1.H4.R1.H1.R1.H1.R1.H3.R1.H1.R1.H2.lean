import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37729 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235573788) (lf 7231799298206673846292) (lf 90117)) (node (lf 94569074278532) (lf 864776894657544220) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1130500274902138922) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 1116992772206690358) (lf 828753600967917590) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 8486511196778003169364) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 138004682850378) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801187861) (lf 123152416636939) (lf 127555160375328) (lf 46732801187861)) (node (lf 136902151184537) (lf 900825483422728244) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 137998104789004) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 12348293128) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186389) (lf 864774698452910104) (lf 8191291208715307974694) (lf 103914386186389)) (node (lf 14161584323) (lf 7822338321638029361206) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 1130525562596212762) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424615) (lf 999910174259494920) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 1116978477548142603) (lf 891794094777696276) (lf 1204359)) (node (lf 126456052375686) (lf 8486367050803601473564) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 981890278997311552) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 1103496269726875696) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 136348502523962) (lf 130854232965142) (lf 647185)) (node (lf 106114751766673) (lf 8043645201829859950636) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 8486529217773582450784) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 765688905285599240) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 8043483061248158040088) (lf 127557308121120) (lf 84022336846697872777953286)) (node (lf 105565801250972) (lf 954875276826345524) (lf 105565801250972) (lf 105565801250972)) (node (lf 745549) (lf 1130485979774369812) (lf 745549) (lf 745549)) (node (lf 3391803) (lf 127554354970632) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 954846691000483864) (lf 7674737344151785357360) (lf 4228112407)) (node (lf 117111747289283) (lf 1026920777712959542) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 134704133701664) (lf 128108608643239) (lf 128108608643239)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 105562176487476) (lf 828759098391920660) (lf 2483134469)) (node (lf 94569476931722) (lf 8265096193911231774748) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027697860) (lf 9150539933640156676168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040055) (lf 138003608961118) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 954873081225707592) (lf 6125057707475405668378) (lf 2214731789)) (node (lf 169328347856932) (lf 8412670155297269645356) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728711) (lf 16441933832) (lf 1728711) (lf 1728711)) (node (lf 3293455) (lf 855765297221763080) (lf 3293455) (lf 3293455))) (node (node (lf 10268893333) (lf 83566776451096) (lf 1044931881579446308) (lf 10268893333)) (node (lf 105565935550622) (lf 1117012562409111604) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321423) (lf 138004279754772) (lf 15101321423) (lf 15101321423)) (node (lf 3227973) (lf 909820588183601160) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820312) (lf 774704901707366428) (lf 127556637884486) (lf 87046201075363972919820312)) (node (lf 8412670170696942895236) (lf 1026930672914726970) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 1103489671851704356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539327) (lf 6493947545257412608012) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 136348770959412) (lf 1044943975133790228) (lf 1237127)) (node (lf 130304007577771) (lf 9150620974244193681436) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 8412697194487219961932) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1130512371275055172) (lf 2056411) (lf 2056411))) (node (node (lf 5570207763) (lf 1008922873824018516) (lf 7674737332057157451802) (lf 5570207763)) (node (lf 135802505339063) (lf 900819985864507444) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843401) (lf 134703462531080) (lf 1843401) (lf 1843401)) (node (lf 3326235) (lf 891795194289242120) (lf 3326235) (lf 3326235))) (node (node (lf 8043492070650799079562) (lf 9150404799263056248856) (lf 7305703377987562766374) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 100062672142390) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 1130525562327777302) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 15570763784) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 954848888547082268) (lf 1044949475913236548) (lf 12013854883)) (node (lf 44535120453701) (lf 1008926169741606970) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 138001058676774) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 918817895927611416) (lf 7231916387398939181068) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 286731) (lf 900805696441352220) (lf 6125012668180596998164) (lf 286731)) (node (lf 125355869642884) (lf 981870486714007580) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 8412634137495366893632) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 1130512369530224682) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479126669) (lf 105562444922938) (lf 8191102048734865047574) (lf 112710479126669)) (node (lf 4228243499) (lf 864785690750566444) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 9150611997831264501844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 138004682899536) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 1117018059967332363) (lf 114361557975072) (lf 117108525670547)) (node (lf 136351858475160) (lf 1008911876090232884) (lf 136351858475160) (lf 136351858475160)) (node (lf 6107521051) (lf 1103478675124649996) (lf 6107521051) (lf 6107521051)) (node (lf 3457325) (lf 111055640723464) (lf 3457325) (lf 3457325))) (node (node (lf 103364630364308) (lf 8412616101106624823320) (lf 1044931881982099498) (lf 103364630364308)) (node (lf 15235342531) (lf 918834386655871030) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 134701314785312) (lf 130307766132901) (lf 130307766132901)) (node (lf 3441003) (lf 127558247759880) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 94567328596012) (lf 6493992585651732906004) (lf 1335435)) (node (lf 3288637449) (lf 7822320292945868685340) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 8486529200181396406336) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 138004279984176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 954868679756480519) (lf 1044942875756363798) (lf 1187979)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 891789696731021320) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 702645111867277336) (lf 7010510435711887654948) (lf 10256632915856606773254)) (node (lf 35738356244511) (lf 1035940071326974004) (lf 35738356244511) (lf 35738356244511)) (node (lf 794653) (lf 1103473178103300116) (lf 794653) (lf 794653)) (node (lf 3244351) (lf 855775192826560520) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 981868288764755992) (lf 882809992917844030) (lf 12819095707)) (node (lf 125907840344261) (lf 900825483422728250) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 16443572256) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 1044916486805815308) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 109960491499572) (lf 1071953478269927444) (lf 4630814725)) (node (lf 1417261) (lf 9150539909450900865052) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150593976835685220424) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 16846274744) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 109960223342664) (lf 7305649328194964455450) (lf 3288473609)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 134701314785288) (lf 1826967) (lf 1826967)) (node (lf 3227925) (lf 936830091722391560) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 954846689523826712) (lf 127555698196516) (lf 1269787)) (node (lf 12819284126) (lf 1117015860944044084) (lf 12819284126) (lf 12819284126)) (node (lf 1843297) (lf 1130493676490096662) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 882802288551657480) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 127558248497246) (lf 2617548835)) (node (lf 56629748359235) (lf 954875276826345530) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608659657) (lf 1130514568150859812) (lf 128108608659657) (lf 128108608659657)) (node (lf 123154362793995) (lf 7674539165976971395084) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 79791760533807327459983364) (lf 900819990092513334) (lf 693636808134836246) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 864785690750517292) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 8486511192379956658252) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 134706147917892) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 116557561544788) (lf 891802890870751264) (lf 12013707411)) (node (lf 105015642841239) (lf 1008906378532012084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1646745) (lf 134704133701640) (lf 1646745) (lf 1646745)) (node (lf 3244321) (lf 127553415331848) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 954846689523875864) (lf 882806693175001126) (lf 1286173)) (node (lf 1153027620231151792) (lf 8043645207327418089526) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789635) (lf 138004682424342) (lf 15369789635) (lf 15369789635)) (node (lf 3211615) (lf 909831583300042760) (lf 3211615) (lf 3211615))) (node (node (lf 8338730055520019054755) (lf 1035913683047710748) (lf 1044949476315889738) (lf 8338730055520019054755)) (node (lf 1477224663142154308) (lf 1026943867054456890) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 130307430383788) (lf 1103490771497566246) (lf 130307430383788) (lf 130307430383788)) (node (lf 1008889888475185176) (lf 891813890684928012) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 7674539170375017906196) (lf 548899)) (node (lf 3691372583) (lf 85769020981276) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 8043735284817523802176) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 138004279935018) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 116557561364538) (lf 7674638250666331865110) (lf 112711552835717)) (node (lf 401455) (lf 981879282807029804) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 16443621608) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670533) (lf 136347495776267) (lf 891817184522125344) (lf 117108525670533)) (node (lf 34638576050203) (lf 1116998268757737524) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130507969470382092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 15972171784) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 8265060162915189489688) (lf 7674737340853250474026) (lf 1302559)) (node (lf 46734412161093) (lf 954863183674900534) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 16443179040) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375473) (lf 666609712812425228) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 8191093040436098662420) (lf 1597603)) (node (lf 1400875) (lf 7822338307344378200092) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1116998268758081600) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 138001461477438) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1008911878707740736) (lf 1044949472826228758) (lf 1302667)) (node (lf 3959857203) (lf 7822338316140471222316) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 1117019159479009382) (lf 5704818709) (lf 5704818709)) (node (lf 3195149) (lf 127552744161288) (lf 3195149) (lf 3195149))) (node (node (lf 6715326495144419672198) (lf 7084324427007554584600) (lf 7010528450110397169700) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 1008922871206674484) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 138001058529300) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 936839987327189000) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 1008889886529028120) (lf 130854635896894) (lf 14966841503)) (node (lf 125907571875973) (lf 1008911876090232890) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 1103473179177041956) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 6124994649384040972300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 123154362794036) (lf 936849887495585812) (lf 11074183301)) (node (lf 26941055082509) (lf 981870487788011548) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1117002666804592712) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 1008918473160097799) (lf 828755800259641370) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8412724198492798189612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 134701985955848) (lf 14967005383) (lf 14967005383)) (node (lf 3277079) (lf 693636807732150280) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1035911484024455192) (lf 1044943976207532068) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 136347495776308) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510223393) (lf 134702523662358) (lf 6510223393) (lf 6510223393)) (node (lf 3457353) (lf 999895880608120840) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 8486276978811053899804) (lf 8191237178713918963774) (lf 3422871587)) (node (lf 12027736542807803314182) (lf 1035940071326974010) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093924) (lf 1130525563267301412) (lf 136355080093924) (lf 136355080093924)) (node (lf 83572212269080) (lf 891789696731185164) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 614411) (lf 981884783653765174) (lf 101165136347158) (lf 614411)) (node (lf 103915460010125) (lf 981879282806980652) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 9150621000632472748108) (lf 5436465225) (lf 5436465225)) (node (lf 2007229) (lf 1130525565549002822) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 1008926172627337306) (lf 101166210138144) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 105557411708980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239449) (lf 16443572232) (lf 15101239449) (lf 15101239449)) (node (lf 3260711) (lf 882790193923571720) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 1035911484024504344) (lf 999900283486847014) (lf 15944730714125)) (node (lf 4765294659) (lf 9150449851752004452406) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 1130496975293464602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490145) (lf 999906875724562440) (lf 3490145) (lf 3490145))) (node (node (lf 3557138469) (lf 7084369465202851627036) (lf 3557138469) (lf 3557138469)) (node (lf 14027399367) (lf 1117018059967332410) (lf 14027399367) (lf 14027399367)) (node (lf 1958094) (lf 1103496269055787046) (lf 1958094) (lf 1958094)) (node (lf 83569997447179) (lf 7674737324360576057356) (lf 83569997447179) (lf 83569997447179))))) (node (node (node (node (lf 1204357) (lf 1026906486276390940) (lf 792714901499150356) (lf 1204357)) (node (lf 127005875298467) (lf 7822284264148849655836) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 954868681233039424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 1103489672657010736) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 125353654517818) (lf 891813891356016662) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 1116987273641410604) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 9150612001129799385178) (lf 1745107) (lf 1745107)) (node (lf 3350935) (lf 693631310173929480) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 702645108646051864) (lf 127556502716448) (lf 954846693886673028)) (node (lf 1414162721943142426) (lf 1008916274136809524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126021967331803290) (lf 1130517865075179532) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359031) (lf 101166075904008) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 8043735262827291246616) (lf 130854233178160) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 981884781439172662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1612353544697692230) (lf 134703328296992) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 100064886702132) (lf 7305658332095684329492) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 8486421093999130017820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 9150503904843137646664) (lf 130306155323589) (lf 130306155323589)) (node (lf 974951) (lf 138002266783818) (lf 974951) (lf 974951))) (node (node (lf 1695903) (lf 1116998269764829248) (lf 101165404782618) (lf 1695903)) (node (lf 12282388643) (lf 8486421102795223040044) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 137998641561608) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 738671705165299720) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 8412490000317058220056) (lf 7010555471708161441828) (lf 18143619768329)) (node (lf 4228309039) (lf 1117009263874179124) (lf 4228309039) (lf 4228309039)) (node (lf 12913153249393756454942) (lf 1130514567077117972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522881) (lf 792726996127137800) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293661) (lf 9150620972045170425880) (lf 127556503666756) (lf 53330676293661)) (node (lf 125908377182341) (lf 918844280247222330) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 1130500274499485732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3383707) (lf 1044917586317459468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 9060565044) (lf 7674728321559367811092) (lf 73735)) (node (lf 1351106279510409228) (lf 1008892085552283676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 8486457149184428113996) (lf 14027448519) (lf 14027448519)) (node (lf 17249018089) (lf 1130525565012131902) (lf 17249018089) (lf 17249018089))) (node (node (lf 1204243) (lf 1026932874287022156) (lf 999900282681540634) (lf 1204243)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 134702925594632) (lf 1843413) (lf 1843413)) (node (lf 3162395) (lf 765694402843820040) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 7084369463003828371480) (lf 1044957170347261988) (lf 120407194837147)) (node (lf 106115691389105) (lf 954863182198292534) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 1103490770423824406) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244363) (lf 108863999754248) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 85765799706652) (lf 7674737355146901635140) (lf 11476967587)) (node (lf 15503777987) (lf 1008922871206674490) (lf 15503777987) (lf 15503777987)) (node (lf 136355080077512) (lf 1130496976098770982) (lf 136355080077512) (lf 136355080077512)) (node (lf 83566776221707) (lf 1044925282898968588) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 1663115) (lf 100062672109575) (lf 6125057705276382412822) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1116987273641361452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 8486484175180238897236) (lf 53331750363153) (lf 53331750363153)) (node (lf 25636552766) (lf 138004682817606) (lf 25636552766) (lf 25636552766))) (node (node (lf 1220629) (lf 1026943869403299936) (lf 127554489204768) (lf 1220629)) (node (lf 9076653868811560468630) (lf 123151745237044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950537) (lf 1103463281961631756) (lf 16711950537) (lf 16711950537)) (node (lf 3457321) (lf 90162369658888) (lf 3457321) (lf 3457321))) (node (node (lf 2214830101) (lf 7527136356769936703512) (lf 7674728331454972461094) (lf 2214830101)) (node (lf 5570617411) (lf 8265042165009354391606) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 1103490770692259866) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 999907975236206600) (lf 3424613) (lf 3424613))) (node (node (lf 29140078338053) (lf 8043600157037493141532) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 3014704) (lf 134705745018918) (lf 3014704) (lf 3014704)) (node (lf 85770967089180) (lf 675621310113693716) (lf 85770967089180) (lf 85770967089180)))))) (node (node (node (node (node (lf 155653) (lf 864776894657298443) (lf 7305586274501646270484) (lf 155653)) (node (lf 125355869642914) (lf 900805692213379100) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 7822338327135587500096) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 138001058709546) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 1116992772475125814) (lf 7231871356900223533078) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8264961094718503436332) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 1008922871877861460) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 1130525566220091472) (lf 17248821441) (lf 17248821441))) (node (node (lf 83418980732527781374738436) (lf 1117015861950873696) (lf 104465953177632) (lf 83418980732527781374738436)) (node (lf 105565532897432) (lf 918839882200645684) (lf 105565532897432) (lf 105565532897432)) (node (lf 6376087627) (lf 1103473177566429196) (lf 6376087627) (lf 6376087627)) (node (lf 3375405) (lf 104457765650440) (lf 3375405) (lf 3375405))) (node (node (lf 103914386186381) (lf 9150449835259330035736) (lf 1044949473899970598) (lf 103914386186381)) (node (lf 15235326147) (lf 8043699250522946633782) (lf 15235326147) (lf 15235326147)) (node (lf 130307497681093) (lf 138004279803930) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457383) (lf 999913472794427400) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 936830091722489876) (lf 1335431)) (node (lf 3288653861) (lf 864776897476165660) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 1130517867491098672) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 136347495383051) (lf 7305793441184017317910) (lf 647199)) (node (lf 105564995944592) (lf 8265006130714777223212) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 1026943867457142880) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 792710503452475400) (lf 3383707) (lf 3383707))) (node (node (lf 10256524826167014998022) (lf 8264843990133075312664) (lf 127558247759904) (lf 10256524826167014998022)) (node (lf 1564735) (lf 981896874993221684) (lf 1564735) (lf 1564735)) (node (lf 745501) (lf 1130488178797658132) (lf 745501) (lf 745501)) (node (lf 3440955) (lf 765703198936973320) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 9150539907251877609496) (lf 1044943977012838448) (lf 6375596055)) (node (lf 125907840311491) (lf 9150611981338590085174) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 138002668584992) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375481) (lf 7453151215494289850380) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 105557411659787) (lf 7305703368091958116372) (lf 4630618117)) (node (lf 11544125578) (lf 8412670146501176623132) (lf 11544125578) (lf 11544125578)) (node (lf 1062963875027697804) (lf 9150566955237920948296) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130743) (lf 16443572408) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 6272631660065350516762) (lf 3288473613)) (node (lf 169328347856916) (lf 8486457131592242069548) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728663) (lf 16844587016) (lf 1728663) (lf 1728663)) (node (lf 3326223) (lf 882786895388639240) (lf 3326223) (lf 3326223))) (node (node (lf 12416393367) (lf 864774695634239512) (lf 882806693040783396) (lf 12416393367)) (node (lf 12886466742) (lf 1026943867054456884) (lf 12886466742) (lf 12886466742)) (node (lf 14967070927) (lf 138004682407956) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 999892582073188360) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972919820304) (lf 7084324429206577840156) (lf 999910180299456586) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 1035937872303685690) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 1130511269615927332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 83571943604235) (lf 828747003226963980) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1368199) (lf 100064886734902) (lf 7674755343157132083220) (lf 1368199)) (node (lf 95119232770189) (lf 1116978477548781596) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 981896876067078220) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 1103496271069052996) (lf 2105595) (lf 2105595))) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 747687700647411744) (lf 1812127763)) (node (lf 101717107859607) (lf 918834384642424884) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 138001997414408) (lf 2040033) (lf 2040033)) (node (lf 3522845) (lf 909809593067159560) (lf 3522845) (lf 3522845))) (node (node (lf 981871590655615114) (lf 864774695634288664) (lf 7674638259462424887334) (lf 981871590655615114)) (node (lf 869299194305118384) (lf 1116992771199549494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181475939) (lf 134705744887830) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 15973416968) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 981870486713958428) (lf 130857454567492) (lf 15235080355)) (node (lf 40136939708425) (lf 1026940568519524410) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 1130507971215212582) (lf 15906676941) (lf 15906676941)) (node (lf 954846692946640920) (lf 7305703363693911605260) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548875) (lf 918820094950866972) (lf 6272586620770541846548) (lf 548875)) (node (lf 1368103) (lf 1008892084880883740) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8486421113790339317824) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 1130514568553513002) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 109960223064122) (lf 7305676347593705472022) (lf 112711552868493)) (node (lf 4228243495) (lf 900814488306401324) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 1035944469642133588) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3219847) (lf 134705745477726) (lf 3219847) (lf 3219847))) (node (node (lf 86321931657349) (lf 1117018061242564708) (lf 122058139484192) (lf 86321931657349)) (node (lf 1116998273120780440) (lf 1026926274868150324) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232909905995) (lf 134702523580428) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522861) (lf 114354578259976) (lf 3522861) (lf 3522861))) (node (node (lf 103364630364300) (lf 8486403077401597247512) (lf 891813892698193962) (lf 103364630364300)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 137999849668640) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457387) (lf 15973810184) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 900814492534374444) (lf 828752501322055700) (lf 1597579)) (node (lf 162730942447652) (lf 8265042150715703230492) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436448837) (lf 1026926275271098432) (lf 5436448837) (lf 5436448837)) (node (lf 2040053) (lf 134706147754032) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 954868679756480523) (lf 7674737329858134196246) (lf 1187975)) (node (lf 12886352016) (lf 8265042159511796252716) (lf 12886352016) (lf 12886352016)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 909804095508938760) (lf 3260681) (lf 3260681))) (node (node (lf 12282175639) (lf 9150287705672744402968) (lf 7305658340891777351716) (lf 12282175639)) (node (lf 4362592315) (lf 112157300195380) (lf 4362592315) (lf 4362592315)) (node (lf 696397) (lf 1130494775867523092) (lf 696397) (lf 696397)) (node (lf 3277119) (lf 882796790993436680) (lf 3277119) (lf 3277119))) (node (node (lf 14966579355) (lf 9150566928849641881624) (lf 891817192172601406) (lf 14966579355)) (node (lf 112713432342661) (lf 918839882200645690) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608413863) (lf 16846225440) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473785) (lf 1071938084570038284) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 116557292929076) (lf 855785094202769428) (lf 10000375941)) (node (lf 26941055131685) (lf 8265123215508996046876) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1026930673317609544) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 1103489673596534846) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1117002667811340360) (lf 828753601236353050) (lf 5435957257)) (node (lf 34638307680295) (lf 8412697176895033917484) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 137999849668616) (lf 2023623) (lf 2023623)) (node (lf 3162391) (lf 999880487445102600) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 981868287690702872) (lf 7305766427282834440228) (lf 50029725442067)) (node (lf 1581121) (lf 1117018059967332404) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 1130494776001740822) (lf 6510338129) (lf 6510338129)) (node (lf 3260743) (lf 891809487940616200) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 8043555121041219354652) (lf 130856783380574) (lf 2885984291)) (node (lf 56630151028807) (lf 981896874993221690) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 1103496268921569316) (lf 136904835915977) (lf 136904835915977)) (node (lf 702645113813434392) (lf 765688905285763084) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 106507) (lf 900819990360948790) (lf 6051225692985136201750) (lf 106507)) (node (lf 130304007577765) (lf 900814488306352172) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 1008918473831350348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105581) (lf 138004682801220) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 1117009264881107028) (lf 936838887815544864) (lf 14161191059)) (node (lf 100617327796375) (lf 1026920777309929524) (lf 100617327796375) (lf 100617327796375)) (node (lf 2039961) (lf 138002668584968) (lf 2039961) (lf 2039961)) (node (lf 3277089) (lf 84664543035400) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 981868287690752024) (lf 891813892429758502) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 8265006136212335362102) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 137999044313114) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 936853181466918920) (lf 3277151) (lf 3277151))) (node (node (lf 1351717) (lf 85769020932124) (lf 1044957173300052048) (lf 1351717)) (node (lf 1477224663142137864) (lf 1035951066443415610) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040902862) (lf 1130512369261789222) (lf 16040902862) (lf 16040902862)) (node (lf 1026904286984699928) (lf 999900281742016524) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870490002604060) (lf 1044919785877618708) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 1116978477548388380) (lf 6912663591) (lf 6912663591)) (node (lf 120410282221763) (lf 8265096213702441074752) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 138004682588202) (lf 2007219) (lf 2007219))) (node (node (lf 112711552966797) (lf 119856096297018) (lf 8191147084731138834454) (lf 112711552966797)) (node (lf 4362477615) (lf 1008900880973905964) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 1008926170412744794) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 16846274792) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 136348770959466) (lf 891820483057057824) (lf 702645114753925252)) (node (lf 1414164371814629418) (lf 918844280247222324) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410684874907) (lf 1103490769752735756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 747687700647411720) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 8486421091800106762264) (lf 882806693846089776) (lf 2214846491)) (node (lf 55530505183301) (lf 9150539923744552026166) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 16845832224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408241) (lf 6051198665889813790732) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 1026915282100977708) (lf 1044925283435839508) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 8043699236229295472668) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 7822338331533634011208) (lf 114912724082829) (lf 114912724082829)) (node (lf 991351) (lf 134703329247300) (lf 991351) (lf 991351))) (node (node (lf 1695883) (lf 1026926274868150279) (lf 1044957169407737878) (lf 1695883)) (node (lf 3557187619) (lf 8043699245025388494892) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 134699569741832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 675621309442588680) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 7379472332187444281368) (lf 7674611236765148987428) (lf 1253401)) (node (lf 4228341815) (lf 1026937269984591924) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 1130507970007253012) (lf 6510338139) (lf 6510338139)) (node (lf 3408193) (lf 999890383049900040) (lf 3408193) (lf 3408193))) (node (node (lf 999903581552459926) (lf 9150593950447406153752) (lf 891820490707484740) (lf 999903581552459926)) (node (lf 125908377247941) (lf 1026926274868150330) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 1130494776941264932) (lf 135805726941383) (lf 135805726941383)) (node (lf 3219847) (lf 6493929530858903093260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 123154631229492) (lf 127555698065428) (lf 13221666949)) (node (lf 1351106279510458404) (lf 9150566931048665137180) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 8043735291414593568844) (lf 6375989323) (lf 6375989323)) (node (lf 3080313) (lf 1130514569895690302) (lf 3080313) (lf 3080313))) (node (node (lf 11879456909) (lf 1008918475777507404) (lf 7305703371390492999706) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8486511174787770613804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716423) (lf 138000520839176) (lf 16577716423) (lf 16577716423)) (node (lf 3293463) (lf 82465519747080) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 83569997676568) (lf 1044946175230820388) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 864791188308705334) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 138001058545686) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490121) (lf 127555160375304) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 774704904928591900) (lf 7674737351848366751806) (lf 6644097059)) (node (lf 12027736546106405347334) (lf 112157300195386) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108541542600) (lf 134705745002532) (lf 128108541542600) (lf 128108541542600)) (node (lf 819738704125280280) (lf 936825693675978764) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1155211) (lf 1008906381149601846) (lf 882787994900365334) (lf 1155211)) (node (lf 130303739076749) (lf 1008900880973856812) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 1117004865827848268) (lf 5436448841) (lf 5436448841)) (node (lf 1941693) (lf 134705745281094) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 1117012562409111563) (lf 882796790993436704) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 109955995090996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711852233) (lf 16846225416) (lf 16711852233) (lf 16711852233)) (node (lf 3309863) (lf 891797393312530440) (lf 3309863) (lf 3309863))) (node (node (lf 1946378261) (lf 83569997725720) (lf 127555698212902) (lf 1946378261)) (node (lf 5033730115) (lf 7527172402059630149686) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1130500273828397082) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 127556502716424) (lf 3514795) (lf 3514795))) (node (node (lf 6778363941) (lf 7379517370382741323804) (lf 6778363941) (lf 6778363941)) (node (lf 128107132035271) (lf 1117019159478976570) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040902862) (lf 1130517866820010022) (lf 16040902862) (lf 16040902862)) (node (lf 1116976279532273688) (lf 1044943974596919308) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1335429) (lf 85769020735499) (lf 101165002129428) (lf 1335429)) (node (lf 100066766635142) (lf 8043645193033766928412) (lf 100066766635142) (lf 100066766635142)) (node (lf 981897982156300426) (lf 9150539929242110165056) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 1103490772168654896) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980976582794) (lf 9060565050) (lf 936849887629803542) (lf 7527046286980976582794)) (node (lf 532529) (lf 7379562415175108132908) (lf 532529) (lf 532529)) (node (lf 14698586323) (lf 1035947768177016922) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 76967961526280) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 7084252369413516525592) (lf 936857579513495584) (lf 954848892909928580)) (node (lf 12953559213) (lf 1026930672914726964) (lf 12953559213) (lf 12953559213)) (node (lf 1126020317460381850) (lf 1130525561656688652) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424567) (lf 855774093314916360) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 8265096191712208519192) (lf 7305793455477668479024) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 8412724203990356328502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1612353544697692198) (lf 134703462531104) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3539313) (lf 828743704692031500) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 9060171828) (lf 7674593213570546450452) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 918820093004709916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 8265096218100487585864) (lf 114912724033677) (lf 114912724033677)) (node (lf 974903) (lf 134704134553680) (lf 974903) (lf 974903))) (node (node (lf 927828394321723526) (lf 1116998268757737483) (lf 855768595756744730) (lf 927828394321723526)) (node (lf 12282388627) (lf 9150503889449974857772) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 134700240912392) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 747678904554258440) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 8486276976612030644248) (lf 7231916400593078714404) (lf 18143619751945)) (node (lf 4228309023) (lf 1008926169741606964) (lf 4228309023) (lf 4228309023)) (node (lf 15101321435) (lf 1130517865612050452) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 101166478606344) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 1116976278525526040) (lf 909835988728627270) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 954873077803057210) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394310) (lf 134702523777060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408255) (lf 6051225687487578062860) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 9329000500) (lf 8191237155624174780436) (lf 188423)) (node (lf 97318390292645) (lf 9150593952646429409308) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 954875278302806092) (lf 14966989007) (lf 14966989007)) (node (lf 17249018041) (lf 134705745215550) (lf 17249018041) (lf 17249018041))) (node (node (lf 1543675923) (lf 1117004865827602443) (lf 127555698114586) (lf 1543675923)) (node (lf 101717107957911) (lf 9150620983040286703660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745097) (lf 138001460477960) (lf 1745097) (lf 1745097)) (node (lf 3195163) (lf 792716001010696200) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 7379517368183718068248) (lf 130857454305316) (lf 120407060603027)) (node (lf 141300197744825) (lf 981884780365168694) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821457) (lf 1130512368188047382) (lf 17248821457) (lf 17248821457)) (node (lf 3260747) (lf 111063023042568) (lf 3260747) (lf 3260747))) (node (node (lf 12013838499) (lf 864776894657495068) (lf 8191246189211708604484) (lf 12013838499)) (node (lf 15503843527) (lf 1026937269984591930) (lf 15503843527) (lf 15503843527)) (node (lf 199018786078794) (lf 1103478676869480486) (lf 199018786078794) (lf 199018786078794)) (node (lf 900803493189844999) (lf 828753600296828940) (lf 900803493189844999) (lf 900803493189844999)))) (node (node (node (lf 1155085) (lf 100064618692662) (lf 6272631657866327261206) (lf 1155085)) (node (lf 8707709976289488486540) (lf 7084369473998944649260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416017) (lf 981901274113589332) (lf 5436416017) (lf 5436416017)) (node (lf 210014640521278) (lf 1130517869235929162) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 29139004497941) (lf 1026943869671735392) (lf 792726996127137824) (lf 29139004497941)) (node (lf 106115288719513) (lf 125351036928052) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101141145) (lf 1130484879725854732) (lf 15101141145) (lf 15101141145)) (node (lf 3195179) (lf 91262015504392) (lf 3195179) (lf 3195179))) (node (node (lf 1946329101) (lf 7822284261949826400280) (lf 8191237165519779430438) (lf 1946329101)) (node (lf 6644359235) (lf 8412616117599299239990) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 1130512368456482842) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457381) (lf 127556636950536) (lf 3457381) (lf 3457381))) (node (node (lf 55528894341157) (lf 8264961085922410414108) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 8412616123096857378880) (lf 15638012101) (lf 15638012101)) (node (lf 24696717360) (lf 138004279902246) (lf 24696717360) (lf 24696717360)) (node (lf 85771235524636) (lf 6124994653782087483412) (lf 85771235524636) (lf 85771235524636)))))) (node (node (node (node (node (lf 548869) (lf 864776899690758172) (lf 7674521155976508391444) (lf 548869)) (node (lf 1026915284114751620) (lf 918820090991296540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 8043699256020504772672) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 1130507971483648042) (lf 811059) (lf 811059))) (node (node (lf 86321394720901) (lf 105562176487482) (lf 7305658333195195957270) (lf 86321394720901)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 9150593983432754987092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303889002688) (lf 134705745363024) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 86321931657363) (lf 1117015860944044043) (lf 107764488110112) (lf 86321931657363)) (node (lf 136352328261814) (lf 954868679756480564) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087579) (lf 1130494775330652172) (lf 6376087579) (lf 6376087579)) (node (lf 3391789) (lf 107756703186952) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 7527172385566955733016) (lf 1044957170481479718) (lf 103914386137229)) (node (lf 13624729795) (lf 8265060179407863906358) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 138004682457114) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 127557308121096) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 94567060111404) (lf 127553281196052) (lf 1597575)) (node (lf 2617548809) (lf 9150449837458353291292) (lf 2617548809) (lf 2617548809)) (node (lf 5436448843) (lf 1008911876761583680) (lf 5436448843) (lf 5436448843)) (node (lf 1859763) (lf 1130525564072607792) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 136348770959418) (lf 7674728322658879438870) (lf 647215)) (node (lf 12886352044) (lf 8412580083304722071596) (lf 12886352044) (lf 12886352044)) (node (lf 1728659) (lf 9150612004428334268512) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 101164465094664) (lf 3178761) (lf 3178761))) (node (node (lf 10256632912558071889926) (lf 8412417942723020161048) (lf 6272640672762163413028) (lf 10256632912558071889926)) (node (lf 35738356244535) (lf 1008918473160097844) (lf 35738356244535) (lf 35738356244535)) (node (lf 794709) (lf 137998641659924) (lf 794709) (lf 794709)) (node (lf 3473723) (lf 792724797103849480) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 8265123213309972791320) (lf 1044949474571059248) (lf 6375858207)) (node (lf 125908377182403) (lf 9150620988537844842550) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 134705073340448) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408249) (lf 7674512144379207122956) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 109955995041799) (lf 7674638249566820237332) (lf 2483200005)) (node (lf 94569476931722) (lf 8486457122796149047324) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 8412724213885960978504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023655) (lf 16846225592) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 1026930675263766600) (lf 6493992588950267789338) (lf 5435957261)) (node (lf 1387137825643986964) (lf 954857686116761644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1827015) (lf 134701180551176) (lf 1827015) (lf 1827015)) (node (lf 3178773) (lf 891794094777597960) (lf 3178773) (lf 3178773))) (node (node (lf 12416393365) (lf 900803493190074392) (lf 891813892295540772) (lf 12416393365)) (node (lf 12886466718) (lf 1035951066443415604) (lf 12886466718) (lf 12886466718)) (node (lf 14967070879) (lf 1130488178931875862) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 101166881308680) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 7379472334386467536924) (lf 127556906319946) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 109958276907066) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 1103490771363348516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 112159246352395) (lf 7010456379322219577356) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1630343) (lf 864791188308672519) (lf 1044949472692011028) (lf 1630343)) (node (lf 103915460059277) (lf 819749693805723692) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 1130517868833275972) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 1026937272333533268) (lf 792723697592205344) (lf 10134659219)) (node (lf 135802102669463) (lf 954863182198259764) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843353) (lf 134703730999304) (lf 1843353) (lf 1843353)) (node (lf 3178785) (lf 936831191234035720) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 900803493190123544) (lf 1044931881713664038) (lf 981870491076804746)) (node (lf 9445602264933595545776) (lf 7379562420672666271798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 138004279771158) (lf 7181492323) (lf 7181492323)) (node (lf 3277139) (lf 882809985133166600) (lf 3277139) (lf 3277139))) (node (node (lf 12013887651) (lf 1008892084880834588) (lf 1044949476047454278) (lf 12013887651)) (node (lf 44535120453641) (lf 119853881704506) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 1103489671985922086) (lf 15906676909) (lf 15906676909)) (node (lf 954846693215076376) (lf 1044931879968833548) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 286739) (lf 918820095219302428) (lf 828747003763834900) (lf 286739)) (node (lf 3154436131) (lf 1026906483658801180) (lf 3154436131) (lf 3154436131)) (node (lf 58829979607107) (lf 918839884214009920) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 1130517867088445482) (lf 2056437) (lf 2056437))) (node (node (lf 95118293049477) (lf 112155286781959) (lf 7231916392896497319958) (lf 95118293049477)) (node (lf 1450033) (lf 918828887084318764) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 9150621005030519259220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 138004280361054) (lf 3227907) (lf 3227907))) (node (node (lf 117108525703317) (lf 1117019160485757030) (lf 15570763808) (lf 117108525703317)) (node (lf 136352328261784) (lf 1035933474257109044) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 138001058463756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 122052099178504) (lf 3375413) (lf 3375413))) (node (node (lf 846763051944411276) (lf 900803495471939608) (lf 909828291207708714) (lf 846763051944411276)) (node (lf 8338874188302428700867) (lf 8265096208204882935862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 138000118136864) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539307) (lf 5534689831825006821388) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 7305649324896429572116) (lf 1335443)) (node (lf 162730942447624) (lf 8412616103305648078876) (lf 162730942447624) (lf 162730942447624)) (node (lf 44535388872717) (lf 9150611986836148224064) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 138004682637360) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 954868683447631936) (lf 8191246163922941165590) (lf 1302673)) (node (lf 1466419) (lf 8412616112101741101100) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 9150621013826612281444) (lf 5704933445) (lf 5704933445)) (node (lf 3326217) (lf 936825693675814920) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 774702702281457688) (lf 7674593222366639472676) (lf 12282159251)) (node (lf 4362592311) (lf 1117004865827602484) (lf 4362592311) (lf 4362592311)) (node (lf 696349) (lf 1130496974890811412) (lf 696349) (lf 696349)) (node (lf 3309887) (lf 891803990382395400) (lf 3309887) (lf 3309887))) (node (node (lf 12819095703) (lf 8412724187497681911832) (lf 936853188446388286) (lf 12819095703)) (node (lf 125908377215173) (lf 954868679756480570) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 16443621408) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506553) (lf 5682272791614206427148) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 116557561364532) (lf 891813891221798932) (lf 11074117765)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 1130511271360757822) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 954875280248963148) (lf 7305658335394219212826) (lf 3288604689)) (node (lf 34638307581975) (lf 981879283881033772) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 134701583253512) (lf 1630359) (lf 1630359)) (node (lf 3211543) (lf 127553281097736) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 1008889885857579032) (lf 7674728330355460833316) (lf 50031738724379)) (node (lf 35738356162593) (lf 126450951569460) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 1130496975025029142) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 909823886718533640) (lf 3293511) (lf 3293511))) (node (node (lf 3422855203) (lf 8264916049926136627228) (lf 15973810360) (lf 3422855203)) (node (lf 12027628456416746422278) (lf 1008918473160097850) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835899593) (lf 1130517866685792292) (lf 136904835899593) (lf 136904835899593)) (node (lf 702645114081869848) (lf 101164465258508) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 747680004065984534) (lf 221195)) (node (lf 103915728511117) (lf 918828887084269612) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 9150593979034708475980) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 1130514570432561222) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 127554354970656) (lf 10403111059)) (node (lf 105015642742935) (lf 100062672109620) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239497) (lf 134705073340424) (lf 15101239497) (lf 15101239497)) (node (lf 3326241) (lf 747682203089190920) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 1008889885857628184) (lf 909828290939273254) (lf 18143888236557)) (node (lf 1153027620096901296) (lf 8412580088802280210486) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 909834881834975240) (lf 3318163) (lf 3318163))) (node (node (lf 3557072931) (lf 1116978477548339228) (lf 130857454665808) (lf 3557072931)) (node (lf 114912455614661) (lf 123152416636986) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958118) (lf 1103492970520854566) (lf 1958118) (lf 1958118)) (node (lf 1026904287253135384) (lf 127555697999884) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1106053) (lf 1008892087498440732) (lf 747678904554356756) (lf 1106053)) (node (lf 30239724199971) (lf 7379562406379015110684) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410416439491) (lf 8412670166292385923136) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056439) (lf 134702523875376) (lf 2056439) (lf 2056439))) (node (node (lf 6346382602072256233604) (lf 123154631229498) (lf 855785094336987158) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1026915279751823404) (lf 4362477613) (lf 4362477613)) (node (lf 5704933395) (lf 9150593986731289870426) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 666609712007053320) (lf 3318163) (lf 3318163))) (node (node (lf 7822122132367603810436) (lf 6346382606463792283672) (lf 936856480001851424) (lf 7822122132367603810436)) (node (lf 1414164371814629402) (lf 954873077803057204) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331868874) (lf 1130512367516958732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3506485) (lf 765702099425329160) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 918817893981454360) (lf 891813893100847152) (lf 2214846487)) (node (lf 55531042054213) (lf 8265123229802647207990) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 134702925594656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3441009) (lf 6124985642184786214924) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 6494001592850987663380) (lf 1089541)) (node (lf 58827831877675) (lf 8265060165114212745244) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 8265060189303468556360) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 134703463465030) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 1035933476472012864) (lf 747682203089240090) (lf 1302663)) (node (lf 3557187603) (lf 8265060173910305767468) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 137998104625160) (lf 14295916741) (lf 14295916741)) (node (lf 3260685) (lf 693635708220506120) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 7822194189957278826520) (lf 1044928583044513828) (lf 18143619768341)) (node (lf 4228341807) (lf 1035944469373550644) (lf 4228341807) (lf 4228341807)) (node (lf 6510338079) (lf 1103490770289606676) (lf 6510338079) (lf 6510338079)) (node (lf 3440961) (lf 127554489204744) (lf 3440961) (lf 3440961))) (node (node (lf 35736342732825) (lf 1026904285038542872) (lf 936856486981271620) (lf 35736342732825)) (node (lf 117111747289221) (lf 105560230330426) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 1130496975964553252) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 126452897726516) (lf 130854232948756) (lf 13221798021)) (node (lf 1351106279510458380) (lf 8412724189696705167388) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 8265096220299510841420) (lf 6375989319) (lf 6375989319)) (node (lf 141303956300009) (lf 1103496270666399806) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 1008918473160097803) (lf 855785094605422618) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 1008900881645305900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966907031) (lf 16443179016) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 738672804676943880) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 1116976278525083672) (lf 8191291207615796346916) (lf 85232590957989897477251082)) (node (lf 106115691421881) (lf 900819985864540214) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321425) (lf 1130507970141470742) (lf 15101321425) (lf 15101321425)) (node (lf 3162443) (lf 104465953177608) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 9150359765465805717532) (lf 1044943977952362558) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 1117004865827602490) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425608) (lf 134706147655716) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 83566776221703) (lf 828752500785184780) (lf 83566776221703) (lf 83566776221703)))) (node (node (node (lf 1269899) (lf 1008906381418037302) (lf 891795194289324054) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1035922479140732972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 8265123246295321624660) (lf 6510223437) (lf 6510223437)) (node (lf 1153058959936815292) (lf 138004280164422) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 891803990382395424) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 116553870164020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295834777) (lf 16443621384) (lf 14295834777) (lf 14295834777)) (node (lf 3326247) (lf 909811792090447880) (lf 3326247) (lf 3326247))) (node (node (lf 1946378253) (lf 1116976278525132824) (lf 130854233096230) (lf 1946378253)) (node (lf 5570601027) (lf 7822320307239519846454) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542276) (lf 138001058578458) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375461) (lf 130855037599752) (lf 3375461) (lf 3375461))) (node (node (lf 3557072901) (lf 7527091322972686172188) (lf 3557072901) (lf 3557072901)) (node (lf 15638012103) (lf 136347495776314) (lf 15638012103) (lf 15638012103)) (node (lf 16040902862) (lf 1103503965637296166) (lf 16040902862) (lf 16040902862)) (node (lf 1116976279800709144) (lf 1044949472155140108) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 1597573) (lf 85771235967004) (lf 855765297221861396) (lf 1597573)) (node (lf 126455045701766) (lf 8265006121918684200988) (lf 126455045701766) (lf 126455045701766)) (node (lf 981896882577490058) (lf 8265123235300205346880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 1130512369932877872) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980775231620) (lf 7114014731) (lf 999900282413105174) (lf 7527046286980775231620)) (node (lf 401425) (lf 7527136367765052981292) (lf 401425) (lf 401425)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 738667307118723080) (lf 3482023) (lf 3482023))) (node (node (lf 954848893111279748) (lf 7379400274593406222360) (lf 127556636950560) (lf 954848893111279748)) (node (lf 12953559197) (lf 109958276907060) (lf 12953559197) (lf 12953559197)) (node (lf 794715) (lf 134706147459084) (lf 794715) (lf 794715)) (node (lf 3522871) (lf 882795691481792520) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 8412670144302153367576) (lf 7674728336952530599984) (lf 4228112411)) (node (lf 117111478853827) (lf 1008906379203444790) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777123) (lf 138001997414432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359091) (lf 7010429357724455305228) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 3892740107) (lf 8191102047635353419796) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 9150503880653881835548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 8412670170690432434248) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 138002669437008) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 918844284206678088) (lf 891797393312579610) (lf 1187857)) (node (lf 100067571941522) (lf 8043735273822407524396) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098995421161226388) (lf 137998775795720) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 792714901499052040) (lf 3244303) (lf 3244303))) (node (node (lf 1261021641035644936) (lf 774702705905336344) (lf 7305703376888051138596) (lf 1261021641035644936)) (node (lf 96111964126363120197550110) (lf 1026940568519524404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 1130525562193559572) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178821) (lf 882798990016725000) (lf 3178821) (lf 3178821))) (node (node (lf 87045020344130017658339344) (lf 774704901304713244) (lf 936857586492899398) (lf 87045020344130017658339344)) (node (lf 7822338331541218279556) (lf 981894675969933370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 1103486373316771876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441023) (lf 6125012663782550487052) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 136348502523956) (lf 7674737328758622568468) (lf 319495)) (node (lf 103915728511147) (lf 1026906484061798428) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 9150539935839179931724) (lf 16040730831) (lf 16040730831)) (node (lf 16712016057) (lf 138004280098878) (lf 16712016057) (lf 16712016057))) (node (node (lf 1812111379) (lf 981901273039798279) (lf 8191210137324945391642) (lf 1812111379)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040021) (lf 134703328296968) (lf 2040021) (lf 2040021)) (node (lf 3244315) (lf 101165136265224) (lf 3244315) (lf 3244315))) (node (node (lf 120407194820755) (lf 8264961083723387158552) (lf 828755801064947750) (lf 120407194820755)) (node (lf 141300197744817) (lf 1008906378532044854) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668560) (lf 1130514567211335702) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342667) (lf 114361557975048) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 900805692213329948) (lf 1044943978355015748) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 116555346772026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 199018786078762) (lf 1130500274633703462) (lf 199018786078762) (lf 199018786078762)) (node (lf 900803497418096664) (lf 7305658327697637818380) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 42334217805837) (lf 100062672109579) (lf 7674584207470803320854) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 7379517379178834346028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 9150566961834990714964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25636356158) (lf 1130525565817438282) (lf 25636356158) (lf 25636356158))) (node (node (lf 46731190542357) (lf 1035951068658057312) (lf 882802288551657504) (lf 46731190542357)) (node (lf 136902151184567) (lf 7114014772) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950489) (lf 1130485979237498892) (lf 16711950489) (lf 16711950489)) (node (lf 3244331) (lf 93461307195400) (lf 3244331) (lf 3244331))) (node (node (lf 10477894764999764770828) (lf 8265006119719660945432) (lf 7674737338654227218470) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 900819988146356278) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132963) (lf 1130514567479771162) (lf 130307766132963) (lf 130307766132963)) (node (lf 3539301) (lf 130855171833864) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565667) (lf 8412535038512355262492) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 8486403099391829803072) (lf 15638077641) (lf 15638077641)) (node (lf 24696717360) (lf 138004682555430) (lf 24696717360) (lf 24696717360)) (node (lf 819740903416971292) (lf 6493929535256949604372) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 155659) (lf 900805692213133319) (lf 1044917586854330388) (lf 155659)) (node (lf 125355399856260) (lf 954848888547131420) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060803) (lf 8265060184905422045248) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 1130511270018580522) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 105557411708939) (lf 7674593214670058078230) (lf 95118293082253)) (node (lf 3154468903) (lf 819749697295401004) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 1026937270387376212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 134706148016208) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 1117015862219309152) (lf 108863999754272) (lf 117108257235091)) (node (lf 1116998273120780440) (lf 981890277923356724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6107586635) (lf 1130496974353940492) (lf 6107586635) (lf 6107586635)) (node (lf 3440941) (lf 108856349032456) (lf 3440941) (lf 3440941))) (node (node (lf 86321998758028) (lf 8265042148516679974936) (lf 130857454321702) (lf 86321998758028)) (node (lf 14161600707) (lf 8412634131997808754742) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 137999715434528) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391851) (lf 130855843004424) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 819749699509993516) (lf 6125057704176870785044) (lf 1204363)) (node (lf 3288653833) (lf 7527172387765978988572) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921869) (lf 9150593972437638709312) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 134705745100848) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 8191237156723686408214) (lf 81605370723245044590002182)) (node (lf 11879678096) (lf 864785693569187884) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 1035951066711900256) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 882782497342062600) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923078) (lf 8486204919017992585240) (lf 828753601907441700) (lf 10256632915856673923078)) (node (lf 35738356244527) (lf 1026932871938015284) (lf 35738356244527) (lf 35738356244527)) (node (lf 794701) (lf 1103472078591655956) (lf 794701) (lf 794701)) (node (lf 3522875) (lf 101166210138120) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 8412697165899917639704) (lf 130857454403632) (lf 10671579287)) (node (lf 117111747322053) (lf 1116992771199942710) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777063) (lf 138003608223776) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424633) (lf 8191020978444014092300) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 109960223064116) (lf 1044931880505704468) (lf 4630683653)) (node (lf 11476942986) (lf 954848890023739420) (lf 11476942986) (lf 11476942986)) (node (lf 1062963875027648652) (lf 1008916274808094792) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577781943) (lf 16443621560) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 1035937874518523976) (lf 828752501724708890) (lf 2214731785)) (node (lf 169328347742228) (lf 9150539918246993887276) (lf 169328347742228) (lf 169328347742228)) (node (lf 2023647) (lf 137999715434504) (lf 2023647) (lf 2023647)) (node (lf 3195157) (lf 909808493555515400) (lf 3195157) (lf 3195157))) (node (node (lf 101165338640532) (lf 918817891967991832) (lf 936849888569327652) (lf 101165338640532)) (node (lf 105565935550622) (lf 123152416636980) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 137998775877654) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211591) (lf 855780690384781320) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 7527046286976412385308) (lf 127557308973136) (lf 1335331)) (node (lf 1630279) (lf 1117002666804314170) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 1130512369127571492) (lf 136904835916005) (lf 136904835916005)) (node (lf 116557292929035) (lf 7305604284502109274124) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 4899151881) (lf 864791188308672523) (lf 1044957169273520148) (lf 4899151881)) (node (lf 103915728511141) (lf 94561892728876) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 8412724216084984234060) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 134705745264708) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 101166075904032) (lf 10403094675)) (node (lf 105015642841255) (lf 981884780365135924) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040009) (lf 138002265882632) (lf 2040009) (lf 2040009)) (node (lf 3211553) (lf 999881586956746760) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 918817891968040984) (lf 855785095410728998) (lf 981871590588432522)) (node (lf 1153027620231151800) (lf 7822284278442500816950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504023779) (lf 134706147541014) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 891817184522125320) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 1026906483658752028) (lf 130857454583878) (lf 15235113123)) (node (lf 44535120437257) (lf 1117012562409111610) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 1130511269750145062) (lf 15906480301) (lf 15906480301)) (node (lf 981868290710913048) (lf 855785093665898508) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 7010456383720266088468) (lf 548883)) (node (lf 3691307043) (lf 1035913683047759900) (lf 3691307043) (lf 3691307043)) (node (lf 99739700883462732043010058) (lf 9150503900445091135552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 1130525563669954602) (lf 2007267) (lf 2007267))) (node (node (lf 112710479093893) (lf 116557292929082) (lf 7305703369191469744150) (lf 112710479093893)) (node (lf 4362477615) (lf 954857684640153644) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229187940496) (lf 1117009263874359380) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3252619) (lf 138004683014238) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235077) (lf 1117019160754192486) (lf 15973416992) (lf 117108257235077)) (node (lf 34638576115755) (lf 105560230330420) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 1103486371706159116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 15569518600) (lf 3391797) (lf 3391797))) (node (node (lf 103364630315148) (lf 9150485864056349065240) (lf 1071961176327831594) (lf 103364630315148)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 138000520839200) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3285391) (lf 5682263784414951669772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 7674584206371291693076) (lf 1597587)) (node (lf 162730942431240) (lf 9150485866255372320796) (lf 162730942431240) (lf 162730942431240)) (node (lf 114912724082885) (lf 9150620994035402981440) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 134702926594110) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 981890277923356679) (lf 1044943975268007958) (lf 1695889)) (node (lf 3691421747) (lf 9150485875051465343020) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1117018059967381604) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 999876089398525960) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 774702702684110872) (lf 1044926384021225508) (lf 12282224791)) (node (lf 4362592303) (lf 981901273039798324) (lf 4362592303) (lf 4362592303)) (node (lf 630813) (lf 134702523645972) (lf 630813) (lf 630813)) (node (lf 3350935) (lf 909818389160312840) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 8486511163792654336024) (lf 127556101013566) (lf 14966579351)) (node (lf 117111478853765) (lf 981890277923356730) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 16846274592) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 675616912067182604) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 119856096297012) (lf 909828289731313684) (lf 13221601413)) (node (lf 24741897609229) (lf 8486484144393913319452) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9150620998433449492552) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 1103490773108179006) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436088337) (lf 981896878281670732) (lf 6494019610548032061466) (lf 5436088337)) (node (lf 65424633159703) (lf 9150566939844758159404) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023575) (lf 138000118136840) (lf 2023575) (lf 2023575)) (node (lf 3227927) (lf 130851815981064) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 1026904284635496472) (lf 7674737337554715590692) (lf 50031738707987)) (node (lf 175926223028272) (lf 1117019159478976564) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 1130500273559961622) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 936845484885409800) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 7305793463174249873470) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1026932871938015290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 1103503965503078436) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 83571943833624) (lf 855760899175350284) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 352267) (lf 954863185889493046) (lf 792716001010778134) (lf 352267)) (node (lf 130304007577741) (lf 954857684640104492) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 9150611993433217990732) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007277) (lf 1130517868967493702) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 792724797103849504) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1116992771199516724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950549) (lf 138003608223752) (lf 16711950549) (lf 16711950549)) (node (lf 3227943) (lf 101165404733448) (lf 3227943) (lf 3227943))) (node (node (lf 2214830107) (lf 1026904284635545624) (lf 936849888703545382) (lf 2214830107)) (node (lf 1597507) (lf 864791191127326774) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3342687) (lf 936856480001851400) (lf 3342687) (lf 3342687))) (node (node (lf 55528894275619) (lf 819740897981153308) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595147973) (lf 1117015860944044090) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040902862) (lf 1130514568285077542) (lf 16040902862) (lf 16040902862)) (node (lf 1035911486239457304) (lf 7674728317161321299980) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138821) (lf 1008892087766876188) (lf 765693303332274196) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7527136358968959959068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 8486457142587358347328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 1130507971886301232) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 125351036928007) (lf 882806692101259286) (lf 7526974222789667537028)) (node (lf 401453) (lf 94565114003500) (lf 401453) (lf 401453)) (node (lf 12470404363979179180050) (lf 1026940568922259546) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3326211) (lf 675616911396012040) (lf 3326211) (lf 3326211))) (node (node (lf 954848893111279762) (lf 702645108243398680) (lf 999906875724562464) (lf 954848893111279762)) (node (lf 1414164371814563866) (lf 981894675969933364) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1126021967331868826) (lf 1130514566540247052) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522869) (lf 792723697592205320) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 9150503878454858579992) (lf 127555698294832) (lf 4228128799)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 138001460477984) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 6272559594774731063308) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 828753600833699860) (lf 872488965)) (node (lf 58827831894059) (lf 8412634117704157593628) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 138001998348358) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 105560230330379) (lf 765696601867157530) (lf 1695879)) (node (lf 3959873587) (lf 8412634126500250615852) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 134700106678280) (lf 14295916693) (lf 14295916693)) (node (lf 3326221) (lf 81366008102920) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 8264916047727113371672) (lf 828759099465662500) (lf 13745439023113)) (node (lf 4228341791) (lf 116555346772020) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 1130512368053829652) (lf 6376087631) (lf 6376087631)) (node (lf 3473729) (lf 130853024088072) (lf 3473729) (lf 3473729))) (node (node (lf 53328528777241) (lf 9150611964845915668504) (lf 999906881764573252) (lf 53328528777241)) (node (lf 125907840311429) (lf 1116998268757737530) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1103478676735262756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 7305586270103599759372) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 126453166161972) (lf 7305793440084505690132) (lf 1105927)) (node (lf 1351104630041640972) (lf 8486511165991677591580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 8412670172889455689804) (lf 14027448523) (lf 14027448523)) (node (lf 16712130745) (lf 1130517868430622782) (lf 16712130745) (lf 16712130745))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 891813891624452122) (lf 14027202705)) (node (lf 105015777091763) (lf 9150593961442522431532) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 16845832200) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3490073) (lf 747680004065902600) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 819738698957897752) (lf 1044949473765752868) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 918834384642457654) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821471) (lf 1103489670912180246) (lf 17248821471) (lf 17248821471)) (node (lf 3195211) (lf 107764488110088) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 819740897712701468) (lf 1044949475510583358) (lf 11208532131)) (node (lf 15503794375) (lf 981901273039798330) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 138004682539044) (lf 136355080093896) (lf 136355080093896)) (node (lf 83571943882776) (lf 7305649320498383061004) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 1400971) (lf 1035927979182309430) (lf 127553415413782) (lf 1400971)) (node (lf 8707709976289488486564) (lf 94565113954348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 8412697198885266473044) (lf 6510223433) (lf 6510223433)) (node (lf 25636552798) (lf 134706147934278) (lf 25636552798) (lf 25636552798))) (node (node (lf 7748434236364146507923) (lf 1026943867054456839) (lf 936839987327189024) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 119852807700532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711852185) (lf 16846274568) (lf 16711852185) (lf 16711852185)) (node (lf 3424553) (lf 936833390257324040) (lf 3424553) (lf 3424553))) (node (node (lf 18143888187405) (lf 7379562404179991855128) (lf 7305793449980110340134) (lf 18143888187405)) (node (lf 5033746499) (lf 8043681236124437119030) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 1130507970409906202) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391845) (lf 936857579513495560) (lf 3391845) (lf 3391845))) (node (node (lf 6778429477) (lf 7822239228152575868956) (lf 6778429477) (lf 6778429477)) (node (lf 14027399365) (lf 7527172407557188288576) (lf 14027399365) (lf 14027399365)) (node (lf 3014736) (lf 1130525563401519142) (lf 3014736) (lf 3014736)) (node (lf 774704907143184412) (lf 5682272796012252938260) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1138823) (lf 1116978478555529244) (lf 882786895388737556) (lf 1138823)) (node (lf 1035927981061849222) (lf 8412580074508629049372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 8412697187890150195264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403))) (node (node (lf 385041) (lf 9329000506) (lf 127555698081814) (lf 385041)) (node (lf 4362477585) (lf 7822284272944942678060) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 1117012562409242714) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 747674506507681800) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 7822122132363240767512) (lf 127556905418784) (lf 1237015)) (node (lf 12684992669) (lf 1117002666804314164) (lf 12684992669) (lf 12684992669)) (node (lf 745557) (lf 138004682342412) (lf 745557) (lf 745557)) (node (lf 3359035) (lf 909817289648668680) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 8486457120597125791768) (lf 8191237171017337569328) (lf 6375596059)) (node (lf 125907571876035) (lf 9150593966940080570422) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643271) (lf 138002265882656) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391859) (lf 7231790286609372577804) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 9328607284) (lf 1044926382947483668) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8043735265026314502172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 954873079279550536) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 134705074077790) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 954873077803057159) (lf 936833390257373210) (lf 1140957193)) (node (lf 29140480991253) (lf 8265096202707324796972) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827027) (lf 137999044263944) (lf 1827027) (lf 1827027)) (node (lf 3260687) (lf 101165002031112) (lf 3260687) (lf 3260687))) (node (node (lf 101715094462613) (lf 9150359763266782461976) (lf 7674638258362913259556) (lf 101715094462613)) (node (lf 106115691372703) (lf 119853881704500) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 134705744871444) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195205) (lf 891806189405683720) (lf 3195205) (lf 3195205))) (node (node (lf 87046200935750735069642768) (lf 6715389547731715719196) (lf 999907981276201030) (lf 87046200935750735069642768)) (node (lf 8412634141899923931268) (lf 1008916274136809530) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1130507971080994852) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473791) (lf 6272586616372495335436) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 136347495333899) (lf 8191246162823429537812) (lf 581639)) (node (lf 97318390292621) (lf 9150611967044938924060) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 8265123241897275113548) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 138004682752062) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 981901276328181844) (lf 7305793443383040573466) (lf 3422724115)) (node (lf 105015777091735) (lf 864791188308672564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745049) (lf 138001863180296) (lf 1745049) (lf 1745049)) (node (lf 3277083) (lf 882787994900283400) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 819738702179123224) (lf 828759099599880230) (lf 711654513434574986)) (node (lf 106115557171377) (lf 1026920777309962294) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 1130517865746268182) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 122058139484168) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 918820090991247388) (lf 8191291225207982391364) (lf 11476983971)) (node (lf 1646665) (lf 1117009263874179130) (lf 1646665) (lf 1646665)) (node (lf 199018785882154) (lf 134702523793446) (lf 199018785882154) (lf 199018785882154)) (node (lf 900803493189845003) (lf 1044928581433901068) (lf 900803493189845003) (lf 900803493189845003)))) (node (node (node (lf 80999653353768227677749252) (lf 100064887128118) (lf 1044925283570057238) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 7527091331768779194412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 8412724220483030745172) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018081) (lf 138004280197194) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801155093) (lf 123154362876000) (lf 891809487940616224) (lf 46732801155093)) (node (lf 136901614297241) (lf 136347495383092) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867118911640) (lf 1130488178260787212) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260715) (lf 96760244731912) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 8412580072309605793816) (lf 1044943976341749798) (lf 86322065875085)) (node (lf 13624713411) (lf 9150485880549023481910) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 1130517866014703642) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359079) (lf 936859778536783880) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565637) (lf 9150404801462079504412) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747652) (lf 900825485704495168) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 24696717360) (lf 1103478677137915946) (lf 24696717360) (lf 24696717360)) (node (lf 85765799510027) (lf 828744804740546580) (lf 85765799510027) (lf 85765799510027)))))))
set_option maxRecDepth 524288 in
private def p37729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82400c929f264a4ca41139313198632f40268051031632d465c8177026a2452992d3250d1508263458209264b4c94998c34905f60d12992c6150c3e02e40d681b10bea089c67985a509ad08269928209265301840d6932884134c943458323044e4c4c6618cbd19e64cbc09a8cb90cba046410484bb19be17b48ff85c90b4a2abc67185f107c21174675532fa3fe197449f532d817217c2992c02d26494cae22485f0a6530b7c098532785624c0a992c20126254bde97b8d450326351a991c12101c6036c69153218aaa151a98fc6611c1648c4704531d806e020298dc7a10ddd4c66071868ea62f35346968ccf262b04dc09053138446089c66353118dd21aa63d086a8a61f089c65f530d8cc2339c9188ce2a61706b416f8348a6130b24347530780b6048a982c13903791a3e02d868ea6070b049228314a6031ee438f52ff81720d2297ec66100f248c420d8d15086639ba97dc0cd0192330a97cc2c124b7496c32752f7832a066c6b552f58e1e0b02358c7b30d614bce8fd8774a5e3013404a52ef8f661bea976c19302da029c04092eb8d721ec4357522388ae488a34cc74f014e1a6436152e98d7a029a973c7a10e914b9602e805f1bd5488e039866124454b8e33386630c42185417a836d06854b861bb83d4a5bf00b4123528d80ea4a3296ec6cf02414b6e03c845701754b6696a80a6a5a74b4c05352d78f421b3a96ac6cf0f421af2969c6bf24560482347c0a70d7a1a3c3678128a5a34b246c081a31a894b260cd819f1ac14aae036806f1ae14a8e06880c919d54a2e3d886caa4ff016c9555267a5161a9236fc78f0dbd370e6e18cc707c6371a345c6670cca4a8c345807324ce49fc96492cf84ee4b360ef8246a59349fc9598e48a577072c037843b086639ac740804906e6004a959c35905ba0d0a93fd2671bae37f41128cf6a4cf1a2c95182691c5a49fc03181d724ce086a94cc19b02411a1e34386cb02454a461138e2c8d171a2c05892988d17347c6d780c100d64b2470992bb253202d40d881ad03523a3c6b48d8502da1a2c09c8cf68d17038c02d928525224acc05382871bfa086c16481210d961b34343868b0dca1b6c0df853302a54a669519299258d4aee95192c725764a6694c8344a577347c9518daf005a4a7c6c2816d2592384c333866504fa075c6fe828700ba00c4060929100d6198405c81b1035a107c7478d691d024a14071850d25754b2e3d986daa593347c95192c71b5e0304948806b0492198412d82471bae00b40188041253e36140b6807f0d5e1a1c36c92c9068a02e40d881ad083e3a3c6b48e8101c614340a952c9a5464a64963c6670cca4b1613d827f258701dc0ec8246a43b10843309231086e10cc73c8e6b1d12017c226837107c24afc74784610a8e152490e52c18f621d1295fc44d00be067c95ec0a70d7a1a3c3a483cca577054c05392b98db64ade3d986baa5474a8c724475b8dbe1e3c3ad52b58dca06fa959c0e300b64a9a958c34501760d2c22481bd014e4a2c37252af8cc24ab603a8162a5134a240b680731a3d4a06310861500c2018c17a9280a5474a8c7168359068a02b415152a3a52e384c6d78cf700b20334948828100de4a8c0d881ad03523a3c6b48d85250a04e4955c0e32553029c953c6bd254b1a3c3678122a5470d2416e92a1844e37f294fc1a924d549fe93f8dfca53b1b443c786f0a5371b2c3d886a48d8f1ecc363529986b2392294bc0770485488e219841a8de701e491146958d2a1bca94ad23109ad4a4e3dd87878f6a1e1a946c6612519080e101801b04114a460c88661032606546c28d69251f01d4946c0ed02cd4a2e3d886b8a51305a40b5816d1a86347c943c04b01294a16330845508a64a0e73c92311d014a0605a8348a4ff089c67b527da4ee375a93dc0ad069149e6031927783ae086a93ac4bb02311e5e3df85f90d3b1a743cb52738a621572938c01d24df00c4100526d88da1102935c66124d301d40b351ff8c6647fa933c2dd1c911c7632482fb02560ae417946a18d421c72351c3150d461c7a922d2450e3d49960f081e30c51498e92592618d461eda92fc12b05e94976319867aa487490c38f525b8f4a49663da870e8d371e9c34d8735069d1a8e35192578f46194292ac0f90585494e3198650a4a34894019524f8d461cc2926c5251581492e31d867aa49306ec1a852478f721c62388c71106a21a6c39a52458f721c3236bc2af05851a7e34f86d6a4871ee43d152418d361c6c169523fa47618a291ec7a90e2148ee016802f0ae148e62f183b30881123e33b85f70f6e1ee43c84485890a02bc24752378c760cb41685235803200bc1de424180ee0764120523381d2044a90bc385242d48c603c845f070a107a917c31b0ce948b63a5922b8f1e1b42914c06508be16a61ee859f0b5218a2913c0b3016e00ca912c1db03ba18a2911c461083d488623480baa43f116c246521d879a486e23e874524331ec43af521780f2117c20b45598ab219d290acce70a1a33ba909c6830ce9484603c837f085e115c20b520f863e19d2906c31d0ce9482e327857724131e943bbc7b50eed481e30f8611240b179c33a520381d6480607a8188a3ff193c33c91fd8f4647ee3dc87b6a3f318dc32851f7893a127c01951f5853217fa8f9c2b7064a0c4a8f8c213045547be239847718d9) (ReplayFast.packedGroup 6 0x1bf417187a11a8a1b3c99142cb827635aa104cd6f044e35ca0fac1f501f603fc52341f59342040449441c184120b2c199866710f60704691820926aa4d7c331832306ce07d40a18d4512be32fa0fac209174e070443d8d230596354c09d8cbe8383198c333820926aa4d7c191836710f60b2c19981f50382101c3988d52880f0c049b941c1880e06ac93580d900ea19840b1816904120b2c43d8ba703ea0ccc43c9355032e04d409086cb0f621b944af81bd0382033c2a4854708b633aa203c209059621ec5d381f50666101c69e895f2709101e3308b990a662e7444d84e51a8604d46a941f586660cd43308b99251a07d420381ab1ac214cc9be8d68880f198c333935526be0c8c9c0836883eb19845cc887d10f24a3403a86630cce4d549af832306d2352457681ed03ea07c4543938702c649ac0c78093005e036412f8b89083a35346ae823b080e1c04009876d0d254e1e9468718a6f709a4153535b837a4b3e95286e8a4ef1e6437c52678b56135a5d3c20905960ccc5d35257814e499c0344ba790f635ac692928d1a8e330c4afc0db0cce08249aa935f0cc60c8c1b382cb066e0cd443e8879026e257c09083010da22bb45d3878f056218cc32886ff0f4a1ed4387872105820c640f681f1047521ee10482cb10f6198492b8075251a4d24073926b017206ac9678d5326f649dc09c8da706662e64299937d1b5d49de3338665196a4e141668ccb24ee4b346638ccf04fa093c9ad538599de19845cc853319ee4df644d8b9ca6f7185430f8cbd00ce135c1998b7d1ad20f5c2fa52cf8cce4d549af8663064605141b3525784124d549af925701f235d418092ce90f70ccc43d52cf85964b3c9b9caed174e4dae158935985864d4e38b930f8e761ebc92952cf85960ccc10452579aea360c32e83089aa70ccc4af46a38cce198c09f836685971a8c1658d4526d60b2c3308be50a6214cc6c28bed1137198c9a1855c85974a3435182cb01ce49ac38cc0b90be235a2165c6a30596137426f83091aa50b2e94686a31a422d8431d820926aa4d7c5ee87190596354c57e80ff12e60c045fa86510f4a32f43da822525e91c665ee928d0d46348457e86a316c218ec104935526be0abc07f82d51aa625cc38c83010f72495c5fa46a38cc22f9435184df0a3e2f72351c97304124d549af83230d464d4c6b546a392e619845f286670cc61a8c073926b03560d9c18484e709c62f145f680670a6633ba351c6a312e61cc6692813919711a8e57e8973026e03fc5ee84dd27090826351820926da35dc718889b1a661cc44b981351b2d1cc6718889b1a6613ac3988304913719845f280e724d606ac72c853317da051427183088e6338c46cb81350e6225ca104c6a315fa226c44f8209269a4b3a398c66117ca0c043988bf4a59f199c6918189142203ec080897309be2f72104c6670cca4cd46ba8c9b1ae64c3c6b681f1044608249678d6ea61f4cd464d8d7324ee4c3c6b74c9b86b20d0a398d2530f461ee43db925d0a6613945f646a38e621a8c64d934d26b14c0e15881f126054d666b5866117324c2c1a48d45036236042998b9d09ca4d4c4af4c9ba6e61cc671886a315da1a8c306861d0cca0ac418a871f0f721c343d182c103d607dc5d0858f24a619745d346a38e620adc64d81eb0d464c0c58746a3a6fa4d641a49359035206b40d88d6b1a8a3604351830926a64de2351c63b0d454d6664d863b26da35dc9c38e171b2e4e040d58e5926b21a8e18086a326f54d669ac8308a70301d433081672702058a9acc1ab1cb24d649bc53818cce00b400c80e7270208029c3c6670cc64e0e1468368a70309a40c74c9b8c760adc9c19381062a1c7c39187270f721ea439d870d0e361f0416082d103ee08941098c9b0cf64dec9c2c30919ad326e925860d0c3a19949c393850cc2326c29984e3194d4e1e3308c970a66138c65153858b8e163a9c0d38316a24e1492593810f754e163308b3f0a66138c5a353838c76193c3d293818f6a1c849a3537f87e61222351c2b70d454df67189373a69a35d2398d373056e1cc29bdc661193e14cc2728caaa6f319844d4853309c626c29bbc23b02424dd696b86fca6e72bb41588731862a1c7c3dc873126e30a6c1a7536f8f521e9a360c6c1014d4db66bb928d1aa94dae2648d80a6d3496c1614d539aa64d9e9468d748ecf1ed43b3536585620b0a9b1c2b106294d6609c8cdaa6ab0d2c9ac9354a6c32a5c1958aa6a6bf4d645da535ba6b62a5a9aec3591ae94d6e1998a86a6b30ccc1958b6ea6af0c54927c34f249e1c7a9aac32d16c14d4e09c8cbea6a30ac4160534f80ea090a9a6c1a906914a360d3928ca69301d43309348a69701d4330803700723444699934981ce05fc0b25347856e0ccc18a5345827204dc692534388ba17c29a0c7b90f6e497299fc2b10d454b8e345820925c637841138cd6a42b485465f533d88ea102473d52e3a5c60d2417685ed0c2a187c2db84d7266711a42f852e384120a3430a861f017206b40d885f526724b8a997c45d017537ee14082831bb10826104930b26660c8c99e82dd1a96362c6658139265e37ea99ec68b26774cb41a453398b6e135a99bc2291b654cd6073929ea6671a2c9969330a50f02b40589286a64b4c949998cfb02d633fa999c17702da348a992cd251ad605c468042098cce)) (q (ReplayFast.packedGroup 6 0x1aa4359433781c6048211dc311047107b6037823883831edc9294163859607040f683370fe208ec17d928d0c42185492987a50f561ed43cc870f0df226a40b181a905f2082c14d822a82c70b2c0e083370fe24a34310861502c64cc417c41638e42226c0e082cb03da199c03a866102c649ac073818f04c6036419b87f105f608ec92987a50f6a1c3c4d487ab0f321be40998249251a0b2402c820b05ba08ac1478d1b1a8e36346cb806f03420cac09093750479346e1a691fe93532ed49a88b0e913707b4165928d0e4201d40e086670c421854332833704761fc4319889b05f2082c9668277051a19443dbcd3d0f551c860f682cb03821c8411d83370fe20bec44d934f1b6a36fc9b087b71b720a549298bb5161e1e9418788b78f6a4bd23dbc0750cce198415180ad01a6058c3d3d26b01ce063a390c2cb03820cbc100928d0c42185401681d7253e0be229bc29506a50cbe03a86670cc20064028804d031e05920f6c23b04520b2c0e092530f4e1ea439a833703da1fc417d8afd161e0afe195834e84770b2c0e0833704761fc417f8b508477070419b82cb0fe20bfc17d8c3117ea0cac4d441ed83e208a40f581c1066e0b2c3f882fb251a01d433386210c2a199492981ed0f4e0ac415f87a9176a2a5c39a834f06460be496688b704fa4d2469641ed83820b2c19b87f124a61e9c3d487350f461ee43db87a50f6a1c84387863303e207b411481eb05f604cc02c928d00ea0b2433086210c2a0b0c07c92f1018e08ec1a78323032e0cbc195936105f22f9444e88b70a6e029c35e87a10d9e4b346a680db262d14de29b8676916f19943338d1a8477198445b8c21176a0c6418a82890476065c37d87b30dce148c0de52f185964a340e082c91a8e0d4c06d88b7176a0c6418a92f105124dda927c3531b074c3c39c4d3d8f321be41154d1b846209dc13e8b9981a60aaa4d4c2b1264e0c54114924e913706a499847f1a51a188430a8147266a0bca19bc2cb251a07043108615173206a417c8337251a06ac05c86150c3e1fc43518dae8fe34a340d580b90c2a187c09c8d690d474ce42fa433785962e640d581a9032202e40e083370d460bf41a5928d0cc226a44a989bb1b061fc46b085331362226c6b447f192e61fc406d936a8fe3031c33089a90fe225cc02c82cb00ea0704164860d0c3e048436586d10f621e3c37286bf1ada07140b4853302ca396401780e7066a107c69e80a71cfa05dc0fa84030896346c25e899508763a0a6c1c6611352369c29989b1113636ba5ccc1c1066e1a8c17e834b00b20b2c03a82c90cc2058c935816901b2039c4da89731352254c4dd82b1173235b469292f11b060482978c1a30342497418a92818f7636ae3da87209b0700e436587b10d8a147c0814d6d80b2031c0ca81bd0242351696b86e897330cdc35182cb136a254c3f88973251a199c3318d47018e2e646a7836904520c8c9934b9985964a346a380750cc2058c0b481c10696188430a835927020be49b68d49032e0cd40f681f1259a06f46a68b990dd526d693580e7251a26d2351c33705964a3403a81c10cce198431086150cc60db417993350352058c9c0818f0d4626d69a28d210e3f04ec6a346a381a6188430a82cb251a0704179928105ea4a7c016821d005e006403a86610352058c30683230cc625cc4a982b1062a1c7c3dc87a324a626ec32f85cb0b8e16ac4c689b5054e07dc04983bf1b850cde165928d0382188430a833705e61a4e0d48344866f0b2c3518337130235141a782290d26254a6a2c9730e661cd439c87b50f521cec39087a70f820c54301867b26f219444dd46a3a51a1a8a67fc0ad05551a8e35193231b551a8e09c93231ac90b2e0e086670cc61a8c6b982cb1ad632fc1138d751ade0b741718d7706d2351409c83368e63169c2f642cb8596348c0a28d748d4732fc398935d0e620b2c0e086210c2a1a8c6a282f305f60bf46b5813912e626ec9b589528d471cc41658d230d46039433392f11ade08946b680510226062c5d3c0d326f51cc60e08ba719fe04cc6c192f10c42185439882f0a647197418652f183820b8c6ba4d83974e33fc6a281391ad5354e39786b6974f354c02c81c1059235ac1a28ba7018e06440d68d45027201a435287b10d96049a6a9c2cb1a46019c67f8345036236046ba814526f20c3267fc2cb1a46070431086151aee0cdc0a2814105e52e9e01b803b19fe257e6b6887d81a609a415142cb9aea07046b582cb032e4bdc16f8d76859721f46b9866701f206246ba81c105960bec4af932510f635b4069807302660b245d38d771aa60b8c6a292cd0546016c9918d7125560924368828903962e663c78b989aa735bc1128cbe974f21f46b9866701f206246ba81c105960bec4af932510f635b4069813305920b7416f8d6f1a8a0a8c02e81c92646092412f86d11ae24aac3c7828717331bfc11d495f93d6288c50882b106564d5a43ec66701f206246b581c1059635d417d887d13d6288c508834d264e35dc11182dd1add21f60bc8d6a90f701cc069826925e121e69b78734859735d41658731861a19746c1469392e62604203c32b264d0cde4b9832b13010b2e65f81c11aea0bf407c82cb12e61fc44a989bb066e1ed43d29252866f0ac402c81c105921c3c39082c1062a0c640f681f1044a0cd419b823b1ade) (q (ReplayFast.packedGroup 6 0x35b4365816902da1ec40d98d110d4a01a443d803b1b7d1a8e6928687064e0cbc05c86a30be23612351c19102720a2c11280b900b2199c33183370d9e1e84351872906d20cf42f883110e3d3496343832f064e04e40c880591ade378c07183371a4a35b43678d0502d205ac3d08d2b0e524a1c6a58dd90512353e188833c8d0f0c9c34392f49a974c9413193371bb934961978d6f00da0c9c09c80c7032202c402c816d037a257c37583110f1e376435a8243049200dc03f495f81c601b46924687865e04e4063819100b20b346bb80e30d0e05a49ad4687859a047c3434327823e0d2c19382c90686352c166895f0d0f06cc3438037007634446df887b27191a1e1978d7701c604e4063819100b201a434386a48367047c19781b307be36cc72b8d4f1c9a0f8c6c34db387ca361e2628e509a9f0cbc6bb80e300da04e40638191017202b402c81230d961ec435786e51a9e06fc2a48487084210ec98e8d109a9f02b4058816b02da34cc688804b0876025a4afc32f05920d0c1668d7701c604e4063819100b205a44af92cf037d257e333832f03160b241a182cd1aee038c08f81b30272064405c80ad00b2152409186cb0f621a944af83df098a39441f183e51c9a395c21d848692bf199c197818b02d20b241a182cd1aee047c0d985310272031c02c80690076089c4af937c9a970d2c19382c906860cb46f14d2582a2340695286dc864f0d2c09c80c7065e06440568059064e1a8c6b7806d066e1b2c36887b10f1e1abc35f930f014e34946d9803b045237746f082a3268a09246808d049a4b0cbc6b7806d0696031c056828f1bba21ec1518d05049200dc68046a3865e02b411386a3055635ca351c191044e04e402c83370da21e3c3788cff044a1a8a68dc5970be934060b6807e8e3f384c44d8dd68d4702e46dc81cf050e085c2cb85f51c590c9e1a5832f0cce062c193871f00da199c197818b00b204e40c8871f066e089411386cf0f421b7407181690d46054c0a8850d12be36e471282310362346a4afd32510fa37446da81b126ea36fa38fc32f044e08944af46a38272064402c86a30f1e1b4409346a38272031c355871f0d45257e4af8d728e3f1afc333832f0316031c0c880b901620164330803d0e3e48c420d9223086e024c7308e65048611347038287014d1c7e01d8dc9044e1c7a351c667065e062c0c4805900d2089c11286a31b921c7e43e8e1e8d47012c05c80b10cc248c420d841f086e370c049926e864f199c197818b02d204e4063811f032202e405880590cc235bc03680e3066e1b2c36886cf0f621e3c3d086a50d7e1b740a88153064e37bc918841b244610dc6f58df31bce0f9401e8068864f01b40c886210c2a14346fb81b105f2378c9aa83270816029a197d38503564a3405c89a9270e1a8c9bd832e8d47198430a861f00de01c494a8e0a865f06ac946832f135202e430a861f0d46384a197cd4b03524a340c880b100b219849708d4f0e3e04e46cb8d011a4a0a2401b80e7014e059435c81690f621abc03f8249049e0cbc6c3534985120a0470b4d4f835606a494681910172016430a861f25c2353c05382890d46397a6a7cd4f1a96064402c93890d79340668093491a494b8605c92e0865f075c1978200a7131e843678126a70f06ac05c85f11d1d499e05c84511ce23a3c746c5b70be9353e93381ab1a9e37dc7468d551d1d499e93393859a9e4bd605c92f4a4cf02e4933937b8be24a12933c1a924ce397c6aa8e5ca4cf26a49338e111aaa384a933d2670e921e8435e8191017201640378289014e4b86063938ea4cf4b8416481ab251a02e405a80b10cc2185430f821b044200c420f92671cfd4b8616492e0a4fb0b2405a927ca5c302d402c82210b2e4b8473a8e791d2716ac7494e758b6e355473a4d658b2e08726a5d28d1a9e352c6b28d551ad14de61a582aa9aab02e42d385f49a9f06ac0d4928d032202e402c938726f2351c6aa8d61018e0a2c9c28d4f2712029c35e87a10dde08946a4889b1a9a073c10b85970bea35a26a7d28d26f2089c6a75379a6f64de49cac0c725f6363a9bcd37b270e06ac0c880b900b2089c1128d8f1b724de43c79394a6f702b49bd82aaa72f19841958b5aa72b1b440c8938180b204e4093537b844a4dec05c834b27024e542f88dd6a72b226c05c85f11c254e4e3c7872aa723363444d8d86a6f702b406380bf1b0e4dec6805381a70e06ac0c880b900b24de43c786d10dd64e049c7c5f11b5d4e060c880b100b2198409c8121037a03649c05387835202e49c382cd0be2397a9c6c22726f94e2e1a5824905454e26037806b1a9a4c9467e53858cc2114c22a8d5d2462356a9c0c16902c94df670b82cd1a9d4de614381cf00de1afc37880a7042e165c2fa9377a50a3a3a9bac0e3033601bc18882cd02a20cdc9b9d2d70db94ade00980a7256e1a22380c76d0e0136e66dc92c31c014d869b08d849137076444d53618622384a3a0c7a10e814d7e0ec827aa6af0394994534f8e5e1d3a9a2c0d3264a37641448de326730d64155532580e6097c121530f88924bd62f88dfca5d74bac05352f1809a098c0ec8200a5731aec05352198622029c95c81509a7b029c23e92190d71346e70083111c2d26a603b92cc913701dc12d82448e3f04dc38f47b786b20be2390c2dd06d11c3e18881508df3) (ReplayFast.packedGroup 6 0x38c065844f014e1ae435d86bd0f621ecc3d0875f0db61bec3a486ef02a201f42fa8597151239b47468def059a073c10b407d9cf6113c06580b3016e02bc2338e6d07ca026c03e8238829f143433086dd029e01e42318025083d06ce9a18061003e053c144895f0a1a067c03680591cf6032c22780a70d7a1e843a481b30bea165c5448e6d0b4a39fa544c44f00b20f941e941b380da143473d80cb033e016422780a70d7a1e843a486bb0f661bec36d86b90f621d7c03080b3015e119c73683e5013608e403e8151001e0f3204dc059038e00440e783cf1aca37ba03ec1690cca092403e80950136013c220407d9cf6113c68b807d0a6611f20a7c50d0dba21ec0d9931e803f05340a78a89003e35840a58d071cb20d241a282c9069635b46d34d25804a02ea00fc95f003d101612592e2803f007c2868a89029e05340a5823d1ca60d241a282c9069635b46cf401f8a1a198418884050046007c01280b7048e3742544ca891a0e3964690d30b1c81341e1888e0f00ee340696682471a9637da544c061080a1434387895f88c617c2387ce53261638e2202c50d06221c3c6f38077259a091c0ec840510f701dc12380310cc2118c20f4405880a37ba387c3110e1d1ca603c80ba8e1f4d0c0d9c50d0296198433286dd00f2118c20d841f00620dbc1bf844700f61c3c394824703651ca603680cb07ca4afa387c2850176091c0698e008dbb382c03b92cd048e37bc0ec8405844a3722197cd1f24463a220d9ce0f1a0e383428692231c15052e97081b3065e02e46a4814b1af63a3495244038622055a0a5c1910e5206c40d7932d02961c3c43d414ba65a1ca40d781b10296352419781b313524aac0c880590cc2257c2018d691cbe038c1888be502ae1b746d792830f4205b409c844b080a1a343678d1f066e3a245e592bb24f9100e4af932d017206cc6a487290362100c0a5832f13524aac0c880ad00b2029c35d87b30db61bec37e495fa65a21ee0d989a91c251ca60d98729265a02e46a4868b08051ca699681b31a922a240a5832f13524aac0c88059014e1a2c35d87b30df61b6c95581910e52055470983111cbd1ca60c880ad1c261bf66d78e5f25120c441248157001a08e2361c6c3014d08f66b0850d1ab9052e6a481b3032202e494381b1035e052c37e823d1d1a1c3e72f83111ad236bc02c895e847b06bc0d88d49065e06cc4d492ab032201646ce8d5b047a038c09c8d008dfb26a47048e8d1c25100e20182891ca23a3472f4403935238147048e8d252908f66ad8e091ca2038c387414b90f64cb46d781b3135235247098729065e4aac056805902da02940a5814d25064a2468f844b0816100c12482691d122f4c11e8dd725761bf43d0868c90f74a1c0d881b3135239d443d8cfda52a397a43dd2871cea0cbc0d989a92556064402c80a70d761af43d987a10df61b3c6d7814b029a05a40d78729065e06cc4d492ab032205ac0b6930f1a4233f443d8d249ceb35240d980b91cea17d2544c0b90cc217c49428e7124ce2a22943cd49265a3a3c28692838cc24a0a6f3d31f0a1a383a6a4cd49036235240d68e4c9a93379c9968e5e824704dc0914d259a9a33f46a4928703963492987c0590272048a6f3c1b313524cb4709932d254a0cbc0d989a92556379c0c88059252a029c35d87b30df60c4498c823904924c3a98cd32d254a0c4419781b313524aac6f3819100b24a5405386bf0f1e1cac39480ad016a071c4d4929504360b249bc833ca61f1ca497ac0ad054d4b7611082a305920d2c19e52cf80b2029c35f878f0e561af43d087490d761ecc37d83e306e20f3c2cb821d0442071c164823927160cf2952c32f1b094a561448e12a4df14c4726c3c71c53185430f84d69c0f0b2410d4de7a65a0f1c0d989a9065e064402c8455089a36cc6c28e130d163a3c74492231cbe06bc68f83111b5e35a40b6895f8272257a6e8c41f1c151d863548760881b05b4501423f85120c44007801102ae103411f47298e5238a439481b31aaa38b2394c0b90be21ca46d74dc3a6323532544d2311cf91ca614d81b3017217c434586630cce0da414b89a91b1e0cbc3328e5f1b0a384c544827703ae06cc4d4832f26c236140c880b500b2086c72482c905c60cf46b487290272038c6dfc7a125b935b609c8d6c9b7304e419b4db39cf211447404d938d72029a544c34d06222a226c7d349050a38120d9c0b90be206ca6c5ce290b4a3872365c31117c106ce0d981ad0d96361e6fe828b1cbd1b2e38c81b3035a1b2c0588dfd1b5e397c7478d871c26091c0ec82251bad361e1978d8500da064402c9285014e1aec3d986fb0db602e405680b10cc20c440e7823904924a240a88155001e000c2868e812462106c20f8e7908420dfc9768e6b1a3e0f8c91192bf1d11352e0ec82251ba12da61128db88e33031c6d741b383661c62365c1b3035e1c620d9c1b30d962da46a5832f1ad6089411382cd0516064405c80591b1e4e440e78311067a1ca43d086ef042e346c6d74d4b8366365c0d986cb015a089c6c993391b1d1e7e3da879f0c112da61a586cb03662da2695c1cf06223496124823896d302b411382ab1b1d1b2e0d98d8a8d470cb49cb46878cc22da41998bae836706cc05c83278be21a2a0d9c3270272031c197819100b21a1c69282270d4635dc70b80e3066e)))) (q (q (ReplayFast.packedGroup 6 0x378436e846302960d141ac806d00220a1c04d8e3906ee053c0a5834506b2007c03687470f661d5c20784271c064c94686401182960d241648059014e1af43d087490dde026c0a88011042d1b7637e92230dba1bf472b845d1a0d1bf636e86fd0892379c2f8874e9ce3131433084490296151c2aa8e6e8e9f1984224874e9bcf4cac9bb474f8296379c2a346fd833a01b402c874f0be2361c0538d870dba1aec3d986fb0db6067400f806d1d121c7c06b83110dfa05523a7c6dd0e9e361c7384e7f9cf211647444e71833a01b402c80a70d761ecc3ab86fb0db6007c744871f08ae3a04730c3111c4b08fc6e3c1551aa714bc207474f833a1b74036805908c611742338e7b1be639bc1bb828b014e1af43d0874901360f5236ec74f0dba39fc9114d158e8e34163d987568e9f1d3c205c449089a112c205474f8dba1d3c2f88d87098a3412688c077017534162f8806d033a016405386bd0f421d245448e251bd5106e03c841a951301641f28a888e9f067436e806d00b2119423484611b0e029c35e87a10e921d3c6f58e711bdd1d3e3a783e51c811d3e036819d00b2029c35d87b30eae1bec36d846908ca118400f874f1cda3444682840e8e9f01b40ce8059014e1af43d087490d761ecc36d801f0e9d1b7636e92230dba17c436546dd8dba345472884671a0d345636e8059003e3454224806d033a361c0538d2b8d761ecc37d86db033a01b4941871f047e1aec3d987570db6067422480af0166007c03692830e3e103c18884210846109c0aa8e6b1a3e05a402780969a2b067422480b300da118c2338e6d1bd60a2c05386b90d761ec43d986af0db61bec3ab8d11081e001411f8e09264a090c68a82490105344614580af016601b42108423084e398468a9325009e382469580989a0b0674036823f1c12089444d8dc68dbb01b402c844d07ca1b742f88d871a2239640cf8d049a231b742f88d8707ca11340368059033a341605386bd0f421d2454446cb88da198c2ae801f0cc23a3c6d7871f0a9e1b2a544c3cd06de0ddc90e8e808dbb1b7472c8de3033e341c226801f00da01642318e5306ee2a2404d814e95131d1c3a487b30f421d5c35e840f014e109c1438d11264a381236ec44d00da01640ce86dd1b0e029c35e87a10e921aec3d986db033a0f94226801f00da01643a7c3cd001e055c188871e8dbb118c0ce80b307ca113403680592522029c144828b0dba37641bb932504860f3468282490e9e109c6a98a88a523016435d86bd0f661e8436d8749079a4a260ce801f00da003c1bb815706221b72943c0a70d721af43d887a10d4a1d240348005079949f66f18e17844e385a933c14903264bdc6cb832f85da0d2200fc01f065e488e2f88d06a43b1984741c079083d007e197801f1cff11a46834e75844e37ca738c3e500b210326fbc0a70d7a1e843a483e5081b0ddc1e6432f865e031c206938e9b93018c05d440d803e118419780cb003e116c2848e7a865f007c6fb840108c20cbc205c5f125050cbe6e4801f1bee102c1888289089a0cbc23085f0865f01e4330801f08c2107c1bf814b0a8e106c03681490cce39ac90e832f1d120f8c2408daf031610326e4c661003e052c6fb84610a8e152403c841f06fe0dbc20d84212462102c144819d00da016405386b90d7a1ec43d086af0ebe1d246e48e61007a352470e8e6525fa09340414e6587ce11f26a4c0790cc2107c1bf8025083619946928d49017538966b284c91ab5372602c8dc9079a0f8c2aa8e649bef007c6fb8e25089217c46c54e258cc2052c224854708a211347124df7803e37dc28484c51cd9362e2628e788bd717ac1138d8a9acb06740368d649c8311942348e789c4b155473d4e1f815e0a9a6fbc01f1bee4ccc7404df788160a24036819d00b2029c35e87a10e921aec3d986fb0db6007c11f8dc9029601643308dd10a8e0f542cb85f51bcf15547444dd188b611a47444dc980b23722205c01f0cc2102c03c8461083e00c4123895f1c2536764d4805906ee37440a580590cc2151c1e683e51b39374622d8e0d1b930f941e6440b803e4ccc19186210c2a384c7408077259a37f46e48db30816135417c8d6926aa038c1668daf16c205346b64dc99c2601dc9668dfd0646361c0ce806d00b2029c35e87a10e92372473c84d51aca35a26e4c14b0cc20ddc6e483e51d12116c9904dc980b20f3238fce1300ee4b346fe82250e3d36e66dc8e6d08964d0c7374db988a211349a18e7a9b3f0a141458ddc9b3b15547064d6581c6352e166868e803f007c2828e8e9a4b01e43308d249a93034c2234d2588ae035c690cd25083d345e1a482ed09ad341e3458e5e9a034a446fe4a89806e020a387c0af055508f61138e3906b2387a00fc95f2686007a0d9ce25044e37da00fc01f0be1053e225805906ee053a0a8c059029f0f941e7401f803e39f474180b308ce39c40a88e591a02383c0a78d212591053e0a5834907ca007c73e8377089601640a782c91cfa112c065806d00b21d243a587a10f1e1af436880a7050e37dc1768da71b7208f20a8c01f08ce39c41f283770166112c065806d00b206746808e0f0512029c35e87a10e92053e1e7809b8b2e17b203ece01044e376200fc5f1003e143430a861f08ce118c38784d6803f4d0c4af814f051206cc286819f003e01b402c823d1cf6) (q (ReplayFast.packedGroup 6 0x4d0c00f8d6f051606ca37ec075255e059c01080e70d0f1a1c05d46a38022052c02c86611af64a340b38d5b005a03640738d37026e381c0904699a51a059c6ae80d91a951a1e069818e8bd70f943a28068881b4b0435244038022052c3308d7b08063822205c011029619846be8e0b08074b7c0b3423d834206946b0928d1b0106ce04d807d80b201c434c814e802301f438c801080fb4d0c008801f8196031c6d14011802201f434540118022007c33386610cc606cc03e8e2d047a0c441b48daf065f0d345d7423d80fa397a0d9c01100fa05567168e1300ee4b34950407da6560554345815500fa052c1a4823d03660a042059343059201b46f982ed1abe08e6071819b0d1d06ce11e807d2686383403b92cd1ce905561978d070bd60cbc03e840300da016411e8011036626a46c780a70d761ecc37d86db003e1984188889302ae055400680dd02d208e4124824d04963a246a18d1f1bae014420645eb836626a470181b313523814201823d0022363c00f86670cc617ac35183690d0d17ae4d4806d05920b8c6e1432f80fa100c0368059047a00440d989a91b1e029c35d87b30df61b6c19785eb1cae11742fa85a71cb917ae03e801f00da1984188889302ae055400680dd02d208e4124824d04964d0c69d8d191b9a17c402880af01290cbe4d48e0d08ba17d42d38e1083670cbc0d9440d81aa0252205c2270479100e0ce81931b2d0cbe9a1832e866b1084244432f847a01f473a423fa6a60b0211ec0111c5a004403e93431c4501f6205823d0d1608f403e89a919fa01b402c823f1a0e067405386bb0f661bec36d8149065d01f611e8d07047a361c03e8e791bfa13346b28d68865f384c9b0832e847f0044716823d80fa052c11e8349066a17c416e8d9c847b01f4008801f00da016411e8403135217c46c7846908c6119c36e8e6d1ca2382405386bb0f661b6c37d8757047e1094207440380fa0cd611e85f108ce089c6f5423d802238742338e8d0bd6377203ec23d0d1608f4686823d00fa26a4008833480fb08f403e806d00b2361c2018d0d014d100e35e87a10e922a2211ec5f100fb08f4686801100fa26a411e868b066b38b467e806d00b2029c35d87b30db61bec709832f0622341a197c01f00da055c0068297047108f603e814b08d208f436e832f259108f6234807d078e052c30a861f1a2e118c008806d00b208f49a480a70d7a1e843a483e500b24a442068e52847b118c03e89a907ca0cd20d9c0111a0101f60088d01002211a403e819f036501f6008807d046208f4193cdfb050e377211ec14b064e0d142318403047a37ba201c06d00b237da03ec0b3002201b403e824703b21bf42018283266d100e00884028e8b1a943d8874507991bf62318059014e1af43d08749080617b42cb8227029e37ba201cb691bb90c9e231801124fa0f94008806d00b2367c1934335802201b402c8e011c0a0a14193d291014d00460a58011064e112419a84030be24a147388e8e88070cd422483c708a2100c69285f11b65100e6a48e7a866b1124226844b25063a346a48e6c864f00440a58403064e0cd400889a900c6007c0a586cb0be2341c70986610e9d1b2e73f845d08ce39ba193c6cb064e1b2c008814b06920bb437e868a8e3f029c68286ba8dfb0f1c30a861f0df91b2e36585f11a0e004419a86cb0be2018c00f814b0cc21c7c3a7c311112602ec06b8e888d970cd400889a9003e01643658cfd1a0e01b402c80a70d761ecc3ab86db015e0cd40088063003e198438f8311259e055c0aa8e6b001e3a249088d531d011b2e036846308ba39ec72b8e0d06ee0a2418880a70d761ecc36d87571b8d0cd6008814b066a100e0ce9266866b100c19183352445100e19a84030d9617c46c58e8e88070cd400889a900da01641f286cb0be233f40538d070d7a1e843a486bb0f661b6c008801f00da052c02c8e8f1a920f343a7800f08051b2e6958d070a621b2a695c5f1066b004419a92b31a561a2c6cec4671c6d34ae19a868b0c3e0cd4008814b06920bb430a83c70dfb11a426b43358dfa0cd40ce86dd08ca394219ac3351a0e00444d4833519fa01b402c80a71a561bf619a86fd1a1b067468346fd866a341c00889a9066a33f40368059014e1afc3c7872b0d7a1e843a486bb0f661bec36d86fd015e018c00f8d0d0622055c007800d02a208e42cb824925b934364d48e0f08c21d3e35e87a10e9226a46ce8e0a8dfb0f9419a801100da016405386bd0f421d243a7926f0dfa38c23a7c06d00b2029c35d87b30db61ae43d886a508da0f1c298846b07ca02bc059801100c6007c330871f06224b3c5de815502ae39ac0b480d9000603741bf80691a8610740998053074e045237ec06305c608842cb83d2866b00444d4801f00da0164234846308ce1b7419a8e511c1239b41888289014e1aec3d986db0df61d5c71246dd833a067c72c433588c611a400889a900da016419a86dd014e365c1448d8c866b11b400889a9003e01b402c86630aba1b7405383350a9e39641448e0e866b19845f08c93046e0cd470246dd81361af43d087490d761ecc36d814f02a24a2472940118dba004422483268023004419386dc8023004434586dc8023052c36e834506b2117471e86dd08d21bf4233814b068a0d640088e368dfb067c0c98da680231b740a5834506b2) (ReplayFast.packedGroup 6 0x1124091801f2556058c3d986bb0e8e1da4053850d08ce4b942249343002233ac671837702aa14e20b1c4490eae1bec36d850d0022398466d415588f20f320a5c0111986033c67541238022333a00fc01f05120a1c6f1401f8e9e3812008c123003e052c1a482dd068a199c331836d02aa048c0a5834905920d141a586cb002211a434541558246082400fc15502461a2c091814b068a0d241a582c92666004633080750296059c06c92af02d24a34008801f1ada068c6d3401f9a8e06646b04011824600444af868a8023048c008801f26861a2a008c1230366052c1a482ed05ba0d144d486670cc60c9c1b68661080601d40a5816701b24abc0b48123266a0d241648345069600440b186670cc61b2c4da87f10d46063c11b82330d1625ac497934308d2024c2ae8967267a25b2201c4030be2185430f84690da10c9e09181b302960d2416e83450cce198c193836d0cc201d40a5816701b200b4957816902460d2417682c9068a0d2c4d4806300b21b2c4da86a3015e112403792b1014e102c6a34327824606cc104c14b06920b740088d748367048c31086150366082494693950d264d341ac82f48413031c0088d6a8367048c0a586610c4218540d9834506920d2c164820900ea4a34957816705ea05a401680d906b2091c19386a28413048c0a58345002235bc141935d1ae506ce091868b2656055433080750296059c06c802d255e05a4946812300b20d141a4824706960b244da86a300de029c35c86bd0f621e8437286cf037a04846a341558412048c008814b0c4218541a2834906b24d9c17a41238022052c33081231aee01d40b3802f02aa394c20f84631a0d0556008812326da35dc33080750296059c0738d33026e0364010802d03664e5403881551bc626a438c8d070bd61a1c0d193331cb11a1e02c840b014d17ae22484511d1a3942205c05916d105560d98e170247048c4af8661246201e40a586150c3e102c0aa8402881700449468d8482ab059c017841f08c2135a091c69908064a343a4869902aa26a4201866100ea052c0b380e701b206cc9ca928d252a102c02c81231cda357469c8e0b026e01bc2f580a7250a131473e45eb80b24a9a091c69902aa26a4201866100ea052c0b380e701b206cc9ca928d252a01640388123014e36cc22984c51d1d048e6b486bd0f421b3c02c812282ab1a646c381b3081608242f5823102a917ae6c5868688171a640d9840b1352100c94693950e924a54201866100ea052c0b380e701b24a341e38db300b217ac03880a70d7a1e843678d690247048c6a145eb80b2382c6ae8d3900de04dc954440b8d32100c946874503661a646c384030cc201d40a5816701ce036401686210c2a4a3417c9395081617ac2a384e10aaa13944da86fd07ca3a222f5c6990bd5102e123840a8e8b06840cb8d468d331a642f842098022082238cd3491b1e380234cc1b308d21a6494686150c3e1b4623384d68d330044234823d08ba007c233844900b235cc6be8d7f1af60a140388df6836706cc34c8d068d0f004411e866100ea052c0b380e701b24a3402c8e131d1e1a1c03792850da21e3c35f8719014d1a6634c814b03661b2c20146fd92b60ccc4b246cb8cce198437e46998d3202dc0d98403251a1984059814b02ce00b406c92af02d2086c16480af05560d2c6b48d6d1b5d1a8e6a68d6d1b191a663518dd10d9618541e386a30022052c30f87451a4a1a623a2c011047a06cc6c380b302961984201928d02ce00b406c80e7048e1c6420546a3889202dc05981b30022052c02c866101961d14720823d0d4626a494a8403251a059c01680d901ce0874544840124624c7c6ad8d3700de04dc0538b6984361af41648dbe951311b4749846a8d4700443a28e41047a06cc6c380cb089202cc0a580590cc2100c9468167005a0364073824708161004918931f1bd6356c69b806f059a04dc969440b889201643518449016601642058dd91a9a01c416680a725aa4c5a3a2c0b7016606cc0a5866108064a340b3802d01ce091c94a8745043a165c54484610e920f9406584490166016403e840b1aba34e40378039026e495a544c1b30bd717ac2014745816619840a58167005a091c07380d9251a1d143a4c1a11ad11d1694a80cb0892016470986a380de029c35e87a10d9e1a1e6fe80591ad2350c16693148bd74a347264403802236120d9c0110296199c3309343003e06cc6bb8e5700ea4abc0b3802101ce1a1c008936d1aee198403a814b02ce039c699813726960164224846308ce394c72883770bd506ce2f893430022185430f846908ce100c0d986998d3235fa201c01108d208f42338449016e02cc9a1801f0296016433084031af601bc144928d02ce029c6ad80d901ce1af469b87a1026e1b3c09086a3059a37aa0d9c01108d2119c23186150c3e06cc6be8699a51a135a0d9c69913520044234823d089202dc0599343003e052c02c866103664a340b3802d01b2039c10e8597029e01f43a582890f1e353469686d1024506ce34c89a9002211a411e84492686007c6b8828903651a660088469047a118c22480b32686007c0a586610e8a37bc2058d7d051601bc34c4745802211a411e84490166052c330874502ce00b4123874905121d3e1458dd88e930ddc03883e52686007c02c92bc8e8b0044234823d0892))) (q (ReplayFast.packedGroup 6 0x135a179c64905e5375e3ab87029ba30ecc2c94dcd8e4648f49b24dc78a62145a6e1c56b006536fe1d484469b731e943284db38c5a1afa6d7c29b0bfd369e08884bc9b4715ac2b480329b3f126c28a4d9d8942145a6cbc07100de177a43cc87906a1095614c82549b270ac418c4d8d80e201bc6c64d8fa6de1e226c6c5630bc1362e00c82009b0f19cc2204cf3837a33cc03f4d81809e025a6bfc051040d35ee35887469aef4a2c3574d7582ee01fa6b9c62d040d35be01e83e3079e35ae20680689ad3150c6b2c4a10a2935860d380ed02bd357e2f384449abb02bc2f84d5b80fe33cc0df4d5383420b340904d4f894214ec28a4d4d818a010c21680829a97057c95680f50a29352606b82a68b67024c0c545ad8b5a16cc3144d478ae218a21c4c26d0ce90e1e1c483870c51351603782892431350e1ac8d329a771e841de4d3988b20f72544c26f151134de1ab82a89a67035c1554d2d87de0f72695c58b0bb134961af86749a3f00dc1f3842d00d21be637c8080827f0144072813f0225346694592b49a2f06b41ac82df068134361ae86749a0b06c49104d0186e20f3267bc1bf010233ce35886e699df1b243594ceb846e054a673c2b10625338e216808099bf0b0492c8733069d336e22c848699af19742ec4cd384e609c433a435b86b60c32667c5970bad332e1ad8674998f00c41df4cc39a8a4c1a65fc755256932f62aa848c99734c1c9b98152996b008c1004b6986e20f3a544c43d013126d60d6896b81ca04c213cc19b01c64c1a13ac2790ce609d2497c37d07de0f023f8c75f08f91ee62c583c08d6b038c0c986b30d6a4b5c3758121037a0b241a583408f6b035421d80988f670df41e047b18d661ea696b93068f430e0c1c086288f3b0134139843f01311bc6378922b02511e6609c87448f1f19742eb478b8c920be217bc64905e10bbe177861b05ed1e1607181288dff1bfc9c9833c841301ac10447838c6e4cfa3c0c0c125d916a603285a880fb114403e477f870a48a211dc06f04751dee0658e648ef30a2c6b2414b832a052a119c06504651dce0ca930e82a311340a84771802248523b7c051040101a602c8068810701ac041415380da054a0abc06d02ad0f4602f83d0879f017c1e7407f80d601fa1e6c05f07990f5602f83d487a7017c1e9421780ba085a094c05b0251049602d8124824f016c093412180b60482207c071081d020603580808edb1ea43c0471b8f521c6a37bc7a90ded1dae3d487788e0b1ed4382468d8f421a32364c7a10d911d563d88d928e771ec43aa47398e761ce2393c73b0e4d1c5e39d87168e171cec38546e38e761b8a3b4c7730ee11d4e3b987528ecb1e643c547638f321e0a3a8c7990ea11d763cc877a8c131ee430447578f721e123a7c7b90efd1cbe397876e8e871cbc3b1473f8e5e1d0a24bc78f092d1bae3c786ea8d131ecc34446978f661cfa304c79d0c11125e3b2849680271a5c00946918d22004a346c68d00251a2634480128e930c440ce828906791d16071805b25311cc60289232882f01e420b409d80e6027204cc0730131163e316858e8437018c10d441980f2106220ec0790839087e031821e843b018c10e422180c60882122c0770489145e33085168a33198428c451b8cc2146a28ac6610a290f7603283dc82630184098409780e6025a04ac07301291636316858c8b2b18b42ca45918c5a16422c9c62d0b2512f631784bc8cbf18ac32f416180ea05820afc07502bd059603a81648e5b10041a2424780ee091a395c01126191c6609f93568e13004467746fd802233aa37dc01119c51bbe0088cde8dbb004466546db8022331a36cc01119851b460088cbc8d9f004465c46cb802232d235fc5e30ce91af612482008d7710ec24446b98e261a8e3cc87088d33179c13b46878d060c6c9024337833a0cdc6a281bc866f067402e82cd066d17ae2a384a10a350dae3b6872c86c70dac336836288f31cbc3ae43458136007c1ac8cff068908de3d886d88297036c09a8120803f007c008814b19ed071e03a81ab0365052e398840a8137004466b401f846e026c00f40a783ee482a04dd28d00ea00446658ce7198632f41458197059a33dc038805d00224d0c675814b0896029c35e87a10dde026c10b81c7039e091c667401f803e0bb220fc1d7040d007e0b19333003d102e0088cf2803f004400f8cda847b029c35f878f0ed614e200fc163003e26a49a18011199e0c4411e401f803e0bb60088cbe803f08dc0b1801f05da01dc12381d908070c9c008931319950bb6996801105da339a193c01119a50bb6176845d0cc24c84193432f8d7e029a193c6630cce007c1b480110cc2333c6698cc3242a0c4419742ed803e367c0ce806d0022332c6758ccf19a60174068844b014e1afc3c7872b062206740088cc3047a0d346a782cd099232f2121c05d26e908f6331855d0022198490a8cef19d6330c2a78be0846f004466d423381ae116405d41b381ae116c05d401f82c6004465f85f108ce004466d806d03664d0c00f807704860924992889b25ca36e40088ce70022332c6758cc7196a0a2c0208427018a08269758082803f007c0d98d0d1b0906ce0d98d77266608f20d9d3330db9059e4f7832d1401007e00f8163802233da00fc5f1002232fc234801102aa007c67741558022339a00fc46725ca) (q (ReplayFast.packedGroup 6 0x204426c88f09027204440982d300f201dc03a881d046a4344284918c905b1fdc058882d06920ccc05980770be2382a416c8e90fee41a4296882c909b47ec33c482d903a02cc0588077069217c4414c3331c15208e92d93648ff714a4426880d10221fec28e88128ff720440398075063a063407c851d109e1fec8fc480d8a4a147486a88de8ff71e9492c93648603330c0e242d39f7a0b4c18088230ff62034414481981fe4da2406c80d0fef41a43fb852d103220b2417c3a7091920664088523105d203640690690ffa14b4291886f102221c2406cdb90052086c1ac828d1f8241a480585e7101a21dc8e588110a5e148c467480d8c6e2064406881d0c9e158c3d287ab0eee1a742ba842b0bfd402e18d8fcb80e6005c03b8029040e09f27e0cdb906c23ebe18d8fad8c5a22262f2867490ef3f2c444831110ed36e618d889980e601dc13d82750bca3f12431c577107f1d7438948298602208c43186371b721fec414883f05a60c04411886320d2200418d863700e601dc01480750eee086c32787ab24ee1a747e081eb113209ec14683590456222443b82cd1f5a05ac0b88fae913f0abc07d82c29133179444f8e9311313f06039807704ea3efe14685f8907f41a440091cb1022148c44947fb8602208c3fd88630c6e20fc78dc1f1055e4be243ac875109b1494426886e9d1f0ccc8ff487780e601d47478888902f18dc31a88768ff70c0441190690ff63c6c7df900f102e3f2c0a691cb1022463a40bc0770ffa205c31b82970c9e43ec3d585511bf53efe11a8fbf03e2216a7dfc87f0c6e194442d8fbb8f4a49649a84f1b8492005c0148fbf201e3c6c1008fba9f7f0924054807300ee01d47df906b2186094415390ce9e3701cc03a824f04963f023fdc301104641a478d87fd0ff618dc0f88ff7a4b64d4278dd00b05a641a42918ff70492005c014820106be0d5410d91cb102221c478d884ea0171a0c12480b101520d247fcc2a706d13fde7e5823501620d2485d88889f9701dc8058fcb02da05c480b4fcba01601cc03b8f9702d63f2a7dec0b100f20d2400f4301a0d20c0278dc07703e23eec7de831122523c6c11391389f7b44c483d82cd22492136408851d10e10c0626e8300902301e403a90b486030c043e68fbd0ffa1f96296886e8fa3353c43847cd8f9a20443e881010fc9204607e80fb10991f363e687fb01fe20427dec0791f7a14b428f85251026353c40b4fbd804e0c0400b81130052086c169881106021f947de81b709c6238a7ded0151d6e3fe41668227203a0d6480c4fad9fee3e340b68ff8904722941698fad20d2208c0a68fbc9f7701cc03b80751f76430c12690c4a16b126c28d5069863a3f227d6cfad20d24c0c4304fada0d2220c0148075216a086c7d681f110c142d6124906b802e00a41005069910620dc19990b49f5b4304166906a9d1f3a3c1668ff720d205dc7d650b5863601cc03b8861264e07ac0fb827d0bca242a804c2ab04e916762ce86289f7b435447a4e8f80e601d485a900902ee3ef2169c0b1004e04c416990d5216e3a3c2919204a42b1d94392520589d6208a85bc4eb11e9402e039807700ea3efc85b8177201542ee199887e9f9f159c3144fc5802e00a41034e938ac615da444c07300ea1a867498fc485a72224058802702620b4c0a1814109be3a3c35090ba85a74354444811f10e20adc199863705a53a4e749901d02e23f3a85dc51f102142e692087bc9f8b3f1485d4fc384d60a9a350c14d00e601d485c8fc302ee4032169c2d30ca21a843d751cb804e005c08d518f8a5223c2873c48d0885435603c8075218f128428d4e8f804e02c474781309fab0c740c54fc980e601d40c54889804e02c4098888910023a3e03980750282061a44ac17702d63f22444ce8f11123f5405980b100f201d433186830bd617c444a8519112614cc8e54fd590c602c4013813109d6229431b811f1faa0c8c32787a3248e0b4c157883ea01f09247f3c0a9054d3f5674788891faa20fc00b802906ce0c6c414820103e2439a7eac073002e00a403a8367063620fc414820103e23f540b690c69f8b403c0bb8fc49d2705ac0b68f9c9d1f009c058814302612226444886301620d040398e8f065a3f9c0b691029d1f01d419690d49d1b077c10e4e89a5360482740c04f013139fe334866303cf07940f386289cfb01bc14086c09cf7075c10e4e799bee0c7c04b4d2d86fa34b273acd9d1d05030e06180cd1d3539c60d4815e9cdf18e433c4e6d88b21222735d3410f453996904864e9cc3158c2bc48d99cc222f41ca88d89cc30e5c1c888c49cbf17e472ec69d0f5535ae6b583cc9cb311e40094e57806e109c0404e538a1a103a728c0510231393606d80e31f1d390607992689c73016c9544e3780aa162c1034e2d80aa00ca712c56d0c8e18a2711c5930bc6179404e4dfd88be37f270ec19525b2049a70bc1a90681384e30086769c23136427083bc9c1f09bc706c0d301311cd691e87349c1708d48c74e098666498a703c093031d38162b085769c071a0433a411d81ce057a08bc11d0032045a700c7650bbd37f61c283dc8f1315d43b58788878b18142bc43bb877600741e24dfb8d3a17fa6fbc0d5013137ce027843706fe0ef26f7c49b097937ae195831684ab01ac03782549bcf126c6f1c3b3097937760958dd98c92) (ReplayFast.packedGroup 6 0x4c5623b83df016e02ac1f19315262f12348f05315a6164be41ef865725754c2e23b83df016e02ac985930f891a41922e1d259058d16fe2e186170b7d4c2e23b83df016e02ac032930b091a4172985c47707be0f8c85a90592616195c2ec530b80c640ec2c5930aa61b1ee4985c225205d4be623b83df016e02ac97c848d20a14be623b83df0cae02dc055806525f213fc25d848d260746f497ec3e323694be623b83df00c6137c97283e325d645bc8da92f7a38e1ee4976c225228d4bae1ef90b48f73009400a87b8a20343ec88052e5816e02ac032848d23794b8601080150302046a96fc58b216d42f6035803701021acc35792d70eaa08440904cef82ee33ba7e3cfc7217a05c47e84fc782ee05ac7e352dd8272444a96cc06500c241d409b9020a5ab158c4498652a59f12646f152cd8c6619da964c26d05453876166828b1c394afe2f38093088d4af60a384fea577051425d84fea4bb0cac92e52b586ee103a93fc19b24fd4ace05a802124d14ac605a92af86aa0d1a954c31d021a0c1a953c0b7016a19842a38708a54322dc3d2523389be0c32892c1f726a1434616692d2a17742ec74d81711dd542ee0bb816b1d3141c60fd857a99df020467781029eb701ac03887c51d4a10dc7ad4657a1a2195c919865d20e21374055806500c644948b582ab217544961ef80ab00c6009400a83e507c23c9c7ab83c10b160aac89251298cba008400a84eb0fd2498c89483e507c249d47ab50cfa5223d62838d0cf2466197432b806300c2008400a813324c603e483882ef02320c8c279888b114e481442391038e224d92838c4e7016a195c09992330cba018c030920510d243c483882cd068e440a919c65721a248cc27384dd0266008400a8119254e4a8478792a5026a3b32953c0210266005408c92051182211c07f9024a54b018477452a180ca01841f290af02724472867c4eb09ce1f7232bc4eb219e008400a81330cae197426e92958232498a761c0651d860f941f390569d87019476283e11d85498e0309262a5230f941f391b29af735ec0405161804a00542c383c08caf1fec27386568ff7190c17e87fa8caf1a0486892910cbe018494a83e51dd20f847b98657004a00548b090c3078212ec7669299826a3c3a8b0d29500c60f948b08f34a52b01940338f7a8cbf190432f5291a52221a2444c889040d4a4609980630042005432084dd1182211c08c80ff207e211c00a80230426231c86188c5040e07dc819528988ee1fa266fc2af19bd49be14d8352a2c311dc9374d6f86e235ba895c06500c63cb4895822922c1458e0318f31225a08a48b148e78a4a239a436c52510d94a0e41f82c0a4fb0c8c17c526f90e6084c47e52639ffe498c75f806124cf04d476e526380c23c047ffd263027204ec7ff5263a03604dc83850d1a466139c86846f18de2085a92bc021002a0462868d0d10cba42d47c2912100c204e485850d1816e02ac24690d0a48301847738f0d026a3b2a919c4eb219f1fa426e90cea45f0d2c8e55229865a492c911c34f24431ce43e05219863e381a902c8c30fba06ec45351f181b638e28e5c0ab0555405e80b8f0e90971f3c9a887d68ff31fe4425483383e207dc419483b911e20ec07f87d6a31f018c8c6cf852273460c1129156a263019c780512980ca018484c8f590272441a892cf1904463d12880c0631e4e457c1149126a1f7089c1129136a1a3018484d8f5d02724422867c5250fc543161128f84a187019403185670b8143060328f59044a451285dc0651eb2089c8ca50b7802a008c10350b5816e02ac246507b8d561d2c1f283cd000a01a280ec6230c4e07a23acc44b0846103c1cc87410eb1406691383dc88cf119c1ee5017a202089c87c501586fe105a287c50f24d1403e932821aa01714340ab478583361e127e0c4a3071618a27dec287042d382e0bf811c825306840944db9882235a265cc19b01c605ac09a8cb8920f06ec47ac8790ca523be1c5841891d30524200851891c7238c474892501fe290a474c0fb02022672471c94f13ce03f4599484b8f961f8c08087ce8ff3212c3fc80ff101d212e07e80fb1095237e031821d005202ea449c7a50eee15d2448c6350c99220e24c887f8c9218a243bc683245d21d630282c490e30e54437c5630ae9215e25085151bfa135a427c3930ae91ff62b387fc8f13158c3c485da907315942ed482d863e179c049827a90530e7c1d88032904f0cb41a8409d809e02723f2cfbf06c917be3e885ef0d0218ac18d8fbd11121f9240bcf2722d20f8c8b547e585a617bc3f286410bdd1f963fd84e70ba517be3f287d106360b4c059807300ee209c2e885e50bde09ec13e828d03d600a410d8817121e220c1099174902f205c32787a50f56496493b9351107247c442b482785a6207605985ef2399204e3b58794901b0f5c2e048018c7e1fee340865e8fa31f443f2d0691002148c29688911022224a3e8c7fb09c61f443f280b3016201dc41b83490be220a448947fb8fca1fec40689071022147447a480d8fca1fec483852511dd1ff62e4858c8ff7137486a87fb11c6147c47847fb89ba20323fbc4730bed1f4643a82d30fa241a43fe814d1026209a3e8c0790fa11f9616987f720d21fec3fe87e5102221c40a6881380ee01d4868823510fd1fee3fb9069105a204c29187fb105a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c021824d0411010666782cf230201047c18f5f07c2051485e8f7080830b3c4698ccf23020f7c055806300c2155c46c83e1008204cc0a284f101363c9c76e8cd51eae3c04885867525c23bbc0718083050e0a2c1418f3b1eaa3d1412e8d3681070f847ab83df004a00541de84211eb6033c0308edd032a113471c40418106010485e8f568107018c85e8f2a8083008400a8083008249d40c04239880a048a0c0c8e5004200543778f730cea197498c40418156005411c8f730cba17642f185e50b12026478e80411d4d020e030818104723dcc76f8f05032a033c32e844d00ae0e2479e806f050e1d5435785d9016e02ac01280150bc617942c4809908323c747538f6d049e109c0414389804609142f285d8847312ec8854181804608e420582470cba0604091423991ca08e433a865d03020e22472c021002a46da1c4c021002a008c92b811309760c7c1228f3c847342f47b94181889a08e4472919f237e060406280cf1d3633041c44239889a03440c086ef09761ee49894181850e01bc0308021002a0464089862f097619d476f818125523bc41648238a37f02ac15351b78c5e04628cfc0b7004a48741a248e5a17a3d2246ccccf059e234c8a68f5c919b2364466839311c9460666788d3059e01947ac914d828a445a667c8d3059e333c26c914ca2ab02dc0558431091145361f183e7071e01948a68555206246fa8a6c065004200547b79302999f234c16783df00ca018c6678555229a051427891552042458697b916ea0430f7c032806307ca40828aad2912369453616788d3222f136492b510b804a00541e085e30779436688483e5220d427688983e52229333e6679117213a42f625d9256a13b05148855067897640c2667c0650042005466791db237e40b625d8f6f828a0462667cf6f07be0f94816855b09b2333a81ed1d11a86467a667cccf236e40c60a292569fd712242f185d8999f031c008806300c2015c012801507820ef431685e3084210bc21d92570cea051497090d922e242748e18feb01c6066c667502d80c6477c8c091eb09761ee411291549edf008400a813324ea01940308f6f07ca4b748514f6f9ede429409c91149edf15548538139222d3b2e1ef85d691a740b48a6865712061f2416783df016e02ac03080571d96234c1c792bb09764c8476e84ff1e0204cc2468f5d08f6113470e91fe91a74534167902d1d960f7c05b80ab11a63d5c1f0933c91a74534167902d207a3b2c32b83df028a419c85a8f6f08e6234c81885d8a0cf0b3c8a6902d1d960f849a0503d9d96195c1ef80b7015640f47b983e1091a3e1281ec3df25763d82765c3df016e02ac1f28ecb262e12348e34ecb87ca195c1ef80b70156018c76592bb09761ee424692ed22dd3b2e1f283df016e02ac032848d26060514765502d859e40b481e865707be019427f81451eb24a44972503da07a453426f8ecaa0bf0c7c418503d859e40b48a68657207a01947bd905b87be176281ec06507be3d640a28f7b016e02ac2468f7708e6234c818c5e30042005401192f904024afc089502d859e12ec32b83df00ca018c95d9021a2d647043dc90c0a0071e9492c86d69d6b0b348e942cfa0060b3c0328ec5229a3b2c16780651d6a417426f80651d8a4184761806320720f7c8105003859e01947628eb520ba4184761806320720f7c80184f120431ee4816432186960c82801c0651d8a0184801905f204204e426c87e30a76147c3f3502f8b1640b6112902c9d6b0194167905f098f155497542cf87be02dc05582cf07ca131c8328cbd20cd131e16783df098e42d41f183e51d6a4162765c0670fd13ad675a92df205d3ad603182252075131e1ef82cf07c60f942634ccf88a21de60b690bc898f018c26c84c7207a416c3dc82252061131e26c80630aaa40ec9869058859f0b3c1bdc4e30cad0de62468ec8859f453476580631d7601847598cb71d7e1b3c1ef84bf098e0b3c29d84d90aaa155c75b8ec9032a033c7618ecd089a074c8b092b30cea3ad403680e30ef21a3c76082c925610b3e1ef890325d63b24766844d06f20dec66787c9059e23f21bdc0cf1d6d0de60308eb3032a3ada167cebf03a6018c75d80611d6632dc3678057059e3b3c156859c83a7018c75d80ab05160a0c76093391d7907460e981d10c110b3e97492e707aa003c1bd83790d1e0b3c9a4c64d0c121e8a8a6c54922994d1633a831d022545368a6847726830f7c05b80ab091a17c47c3533fa63219d299ec48d1eb9207e294881ea66f194c3f9532b8ace163a990c0631e4e4aec795530b828a0c323a9c65307d61d4c3d652f98bb2175c2b38592a54f02ac2ec85e5054d453623b83df25f24c2c8a692a707c6195c95d80b70156018c246822522f14c660899315863a0c32953c0b701560194031848d044a45f28a6d30b07be195c97c814509fe18bc98a8477254e02dc055806500c6008c8a683e3263235fc3b7830d0b120c6c33a8361091a4c7e8be931d844e468298cc0b701560194246914ea29b4c2c1ef865725f24aec23b80b70156453498583df0cae4be40a284ff0c5e4aec98a847726314536246914ca6334a9c32b80b70156018c0118d7f0ede0c342c4831b0cea0d84246919d044e45e298bc3df0cae02dc05592bb26320f8c98b531588ee4c541ef9319816e02ac032848d23c9) (ReplayFast.packedGroup 6 0x3b147998ea51f8606147c04f338d6e02dc0558057004201ac06080430d860a2c2448f55084202040b4816d1ddf39c47774ec580ca3d6422a80b7269e0f542cb85f31ec5074e1f4804107be01940e98ec51ef614c47994fc38ab63dbc33a41d389b2074a7b7c0b7015610f424441d3808214c41f481d307be40c476684e31d8d3d0e03280630c8a1702764c0571d661b0c06180c11d453ace1418f429c53115429880b7269e0f542cb8eb30be63e2a65bc0611dbe0f8477241d380820aa41f48cb71c52074c33a855b229a3b0a466c3df11993b0e7618ec89c5314c403280611c5132de01080150c5e3dbc65b4ec78cd63b1c2ae4f839cba17da7a1c2871e713ace05b80ab0cd6157424485e30b9d124e1ef80610da232ec76f83e11dca3ba42ad865d0925074e03081d31d663ba40a28f810cba4c520e9c455033214c41ef8f831f863d0c33886670ce6015c00a80230cba3ccc74a81d3040201ac0608877065e0c34182922b02660b240934fc3802a008c13882009f0719cc1ef8f430cba4be27a1d14d1d993cee6928d329a970fa40318f27229a3aea472c06319921b7424943e9808214c41ef806500c6352c1f4916b20723ccc8bf44939d8e19d21f4cd4b0022019424983e91e76156c472904d1c6a19d47a18f818042005408d84f102253d0e00a8023063e080486048e58ab600440328021002a239473990610cea051492b811309de4c52472c55b00ca23947c08d35002234947a14f819a663d0e113904291cb19740088021002a0514472933e9e774bac1f4c3e907ce352c020853107be01948de905d23ca3cce32e814500ca01840108015023212dc2eb864509ad124e24983e9007a0f9c6a582a900820f7c05b80ab00ca018402b8023260642648aa81a3091246ec88384210bce10f422980c7048a3fa48c582870412093415391948927352c24980ab00ca089c11291a31f864542249c3e907ce352c1ef865d254e124c763c0b701563faa249c06526390fa66a582a9008201948d9905707d23b1c8898065236647642279057028a0184851813909253b1e03291d9028a0184851909d0a9e04e43f44ec18ace16321f4c2a91a96019403090a3222604e423691b320ae05148ee83e90cba1d443f987ab0ca5352e6a583e30552018476090010272407a760cec11a9604cc88b4ec19a960f941f182a907be01847608139216a4292760d0b52229352e1f283e300820aa41ef80b7015601947608d4b2606123422a84e50925352e1ef82a907c60f946a5814509ca42d482c4d4b80820f7c15483e307ca3b0422a80b70156124c246905905520f8c1f280b701560f7c02084551d82124c24691e1092b14c47638d4a8927068c2a484e309b21fcc3f186530f4a1d9c259849509263b3e9838ecb8a721cbc36a4ec780ca018432284d7096e40c2760c061212e4004854865d028a1fcc32987a524b21f3c9b287d69a97197476542a987be02dc0558025002a3ccc15483bd0976352c76083e51cd64192760c3df004a00541de84bb1d9939ae70884869a970f7c012801505520ef426f801507be00941548e6b0cba0ef425a80410a62019403084d70c920c22154ce6b0042005481682a88ef301840cc81a31da50de60318f31019e3bea154c42100823ccc22a8e6b07be060429880b50156018c02b86cf1d9e0de479d81a31d823b34832903f010610bc21d8fa9204a1de41139013208e349415492191a953b060208f331cd63b3c1bc845507be3d0c7648ec708763a5475b80c11d8213643dc8eb89e8739ac1ef81810cba3d0c1ef85d90b163e0403182270452409a7c0c063206a08948144f438d9e3d6a79dc6cf07be060403090050106156c33a8f3b06be3ff279dc0611d66018c1138ffa86f33b3c73583df06f23cec36783df030242d432e8f43208a3d6e9538f51a39634961b08d249e87018c113903a9e7702dc055930e86f302dc05583789d9f010479984551cd60f947668f431d8e162c75c847b1d813b1e03580711d2a10dc7634ec180c63aec0e481d300c23acc0d1805725d24c6c767821704460b3475e8f3b1d813b3e05b85970be63b3a7a1cf3307ca39ac7668f3d8cba416a799ce6b1e66019476290610cba018c81c83df205e176279dc35923953cce8338e6a9e3b08d48f94ef180ca0184311861709ad1de609c80c70ef139ae78e8e6b07be3bc485a84e524ad3c7673583df004a005477883bd085e010405b80ab00c2413c246814724c6353c95987e70a1a4032778ce6b07be02dc05584d9091939ae0328e6b09763afc82683e520a139ae1ef80631cd645847ae4e6b808239ac1ef801500420f9475f8f01019e153c77884e502313bc678080611dba009400a83bd08423d6c0318f2708aa015c92b813309d638748ff89029cd701948de806520423d6269bc6270c36135a3bcc0e30ef1333e41f857a91b30f7c05b80ab0911020e05b80ab0105234e14682272255101673592528713057c779435f86be34ca167d19f064d097692d86d68303009400a862f0c5a0f02041c4390911010646982cf07be333c02085550ab63d7c7868f890e1233b432e80831ea234cc9538d24810701847738195028a1c2467680b70156008400a80cd0302122485e8f7101064d120c0c65d2615020e21080631e660a0c0328f7900ae008c8aa85e7087a3e041228eaf08a2)) (q (ReplayFast.packedGroup 6 0x92465a822521d10a8e754806500c241d406d806321ea03e496c803907be1b2496b82250206354c87484ab222244743dc8d4322260f9c88d42678712090c0318065044e43d2121c38900ca018c030846f087e090c1338195210a089c847426787120194031931f0712010409d80c700720f7c032806300c20f9c23b81bf0dd21b2446982a3044e42148bb826722fd0a8e03280612336468c84782678f72036c25581028487099c1c4804100ca1bec07c80ab00c6090c19b82a31c6a45ac7b39291031e43043ce921310f90a8e19b847707120f9c121843f008204ec063803901f20f7c055806500ae009400a87cb01b606542638359037e1ba415186c925ae4864081814b09560b241de8303060a477427e9128898f0f7c0208389087e0cdc1f3889b0f96036c91784c69137019437d83df00c637a435a917e8f97019437d80611ab242bc35ac65d1eb5131e09d80c7007201940ca8d6d037a0b343748225239e4754364914b020612ac3dc4337887e11bc1c4804100ca018c03091bd22fa42ac06d91cb06960d6475a8d6c848710fc2378389008204ec06380f900ca018c03087cb028e131c689917d21564384121834b06b20cdc8e94243827600e403080652156018c8be80c7016a02ac112914f054609a444d82491fe2464403f82430d6a474a689c389008204ec79f8f76898f008405a815e887f11bc02080b500ca00840b4816b087e057c870443f804205a405a804107120f9c0af816b02d2019437d80ab00c600546bc8fc7219a435c86f8097087e3d4411390d284cf11bc1c4804100ca1bec05580150ce619b433882670aba344c0b4816b098e3f1c04a827121ae3d444694d138712010409d82671e7e0c7418f80ab1de5131e29d92b284cf11bc1c48041027600e4689807b02ee131c79d847700c601948be8f6f044e32d413391a09a2711bc7b38f4b008203e40328d13030e3f1c7f88f7788ee2052689c6710cda19cc1c480650df63dd44698d251a253dbe032806322fa08948a74f4b8712019403181831e963f747b782271fc53dbe03180651fba19c433986fb01563494151822504ce3f5a7b3c46f0712010409d80f900ca01848de814725113d2e02081770306131c1c4813b007202d40108f3b08ee057c031806522fa02ac18f831d044e0a8c8d04f3b832a031c0558d5b102a092418e8ef3854632d446944c780820194030909921563edc23b84c6830702d4010818302bd131e339806500c2008c0bb8815063e0914418908b049a093c779446f88de065403080650332131c856446f87be02dc055846f09193cb696b80db0296083c3464ef38ce2019437d8cb51e0e44f2763c0db0ee5344e05592c891a7234c0328f2c88df0e24020813b01f20f7c0558065002a3b1c3748d1308de3bcc3398e7908763cec3e5809509fa09b413892f911a6468a79dc0ab00ca00540119219054e080479d4ef38276019403180611de6421406d87a89de7019437d83df044a3f0c0328015004635cc6e24d138712010409d80f91de6063c6898f3f89ca1f2a779c3890082031c01c86e70d620f7c05b80ab1d523bcc19a80809e77234c796d12b044a44f265ac01519693c1e0558d2505453bce338867300ca1bec0318fe91fba089c79d8fe29d5302d4032802102d23aa2763c5490712010409d80c7016a019401081bf02d211bc754c15f1f8d344e0328041071211bc0bb8fe907be344c7f985550cba3b1a689c0651a261bec2abc55b0ce911be0b58169016a02ac0108015012e10cc23785571a9e05822abc0650df60f7c6bc8fc288df02ac0b48015012a05ac05a806500c60084138815f21920894866438980ca1bec02083df015601846708f591dc2036c7838135032a4c1c96b86e9071211bc7bb8557018203347548f4b1f863dbc69292c88aaf152403280611dc2065409a8ce10df606fc7b381771f863aa2237c54900ca0184770819501b604d498392d70dd21b543978ce10df602d40558021002a033c0df8f6702d205dc0b58ea91de6025c04a81610bce140433a85571ef2113c29c438980ca018477080411e0e065406d8135260e4b5c37483df216a3ddc0678477037e05a40bb8ea9019e01940308ee1032a036c09a93072456018c79680ab00ae005404a83891e7e097c23b84711e961f24141832e8713033c03280611dc2065406d8135260e4b5c37480631e5a02d4010806f050e38e42378389037d3df60bb8f7c9ff701bc0e786889f0f00fc7bec0c101013d9e03280611dc2065406d80631e5a02d402b8f7d037e1ba496b814b1aa60b249578f669efb02d4032802102d20e260b5838899ef05dc67b4f75802a008c669820099df00fc0608cee9d8716340e9c623097901061ef80b70156074c246804087d313fc154c499097901061f482a900ca01047ac8f5707c23d72020c2a907d23e0476181d3008214c41ef806500c2051432e84ff096e135c3228ffb1efa0aa41f48ec31f02051432e83df008214c4032806103a613fc25b84d70c8a3fec7c383e11ee93fee05b85f29fd701947828f0b07c23c1a7c0c0651ef63ade7b983e11f093a9e1f08f309a973ab41f08ea6892b3d241f08f4e83a70fa402081d31a963adc24a8f0e9e6714c47634d4b83a60fa478041d39a960fa4154804107be01940cc81d30136335475f8f591eae11541f083711eba) (q (ReplayFast.packedGroup 6 0xfc0318efb0506015c104825125be3be2066c0a1086e10841ef8187098e04cc02080db0486018c0668ead1d3e3a8c226843e819b0654099804101b603320c3c42f0d91028626380410486234c180818701424baa066c1770f623e1a050c1330f8a084406d85490aaa12541b8804711b206542108433019a028422a8cf71d5d03360318057019a3c9410a8ea2819b065406d8063019a33dc74f8d431d5d12560ca80631e563d247b88283019a115471c421181b60f7c0558063002a330477d8eff0506084485a85551e1a068c22a8e39018610cc73c4211a2aa009405b921d015633ca0c3c243098e0c043e288d30266010406d806300ae061c24a845106ee08447958f051e923d941418195019a4342108c0db00c6015c02382111df63bfc78182830342354c16692d30d9a030c3448ffb03923bf49788ef88423011c06d806300ae06541088f471e4a354c166828b0d9a4b4c3448ffb0182072479c8ea325e23c5a108c0db00c61d14794828504211d1606d843e892b0f7c7848f4d1ed20654066834d198607142a490b4830f090c26383010f8a234c099804101b6018c02b8023030e3c247978f6d1e9a06541b88047019a125435886891ff607247a08f1f048a09241318d751d55061e10687c70486131c18087c511a604cc02080db016a015c228837711ca19b43388355030e060c405804706820b247ba88cd0d9a052c3a28eea919b018c02b8689119a352c0e781cb1e25352e0318f2303923c52466c02304cb0994122480b88a2036c031880a887f065421f41878ce61f1409980db07be02dc0558063088a121c2aa84f1030e202e7958f4905063c14108c1950421061e3398445016a008400a8023119a061c959851502be188c18f82010b25061e07c90bb030e203c1c8880a91cb090c10687c7098e0c043e288d3026601041ef80b70156352c24687c70f8a04cc2aa855b09e213f4472819503463c32472cd590cea0f7c01188d90842357c12288e51e1e3ccc78648e580c635e44728f349af30ddc2288057042a3b247148eae9ab319bc3168cdd088a23326a5c45101b60f7c03192eb0aaa3f0c6768cc1199233446a1c1a3087d1f1e05a9331003d1f1605b802500e21f1490e81548f8b350c43e807107be02dc05587c5086633947e1848c8f8b21f41ef80b70156121c3e284f11f861f1c1c88cdc9a8721f4038806b07be02dc0558cb30d963aac8aa8cf38aae123243ec06d00d601bc05a8021004621f474c8ea1048a0c7c0af487d80da01c40558015030639e42198ef4892b1b3498343018486131c46984951fd603340ca81330082036c6a1887d08ee0c0243ec87d1fd603340ca813301b602d40108cf31aa64b5c37481bd02d205ac0af8ef699e73fac0998f6b032a036c6618cf30379350e26388d304860a6c24a4d1383da1c0473e4cf3804205a40b58e711ded234e263820d0266090c02083df0d1a3fac7c081950cba4a9c8df91cb25f209241a582691a9600fc0bb889b818233ca43ec0631d4e3caa3e5d19f016e02ac32e8d33254e12342ec82a70c5a21da3d4d19f07be3304787865d1a664a9c69246c9816e02ac0128015090e13c41de46bb832a036c35d92d70dd206fc0e28177069634cc7f046bd8a92065406380110156005410786bb25ae1ba40df81c5044a05a41a5809505563864669913a8d770c0c6a9903c898f131c346c3df09ca42d2263c24307ca0f8c0208011041a0f7c031846f098e1aec346918322f219747ad92df22c51a361ef83e307ca11bc11386bd0d92197400882250d191b261f2918e8d7b089c1ef83e307ca11bc00880ab0d7a47843ce91a504d23c1a35ec3df07c60f9423780110cba4b7c7ad822723391aee1f183e50d761af47f792df1fe91af60bb80c7007200540118ec70d9a1ac435e807e8d770f9403191390cba0f7c1f183e508de004435d8f5b22c51aee32e83df07c60f942378011044a089c346cf5b227d131e1f183e500ca018c84e90f722424b7c11290ea88df0604731443f850608460668e38841b010407c9263041a08447ae8243089a01040308edd01b603e40a38f010f86065406784770f52018476e819500c63c9c02b80210dd24ba40df828b02d205ac7778f548423083412182111eae0dc421f86d525d615547628f5e887f083402080611dba036c7808195260d085601f806b01b606547be80c10d661abc96b868d0eaa0854090421184221084020820d07be083c752803f00c23b7406d8f01032a1ec47be421187be02dc0558025002a39aa107c0b701561aea106c20d018e02fc12183e307be02dc055820f09123f3421d9104841f019410680c721b1083612183e500ca018c106930322de471c11292df228d083612183e301360f7c05b80ab00c608347199169044a089c8a19193054e34cc13588770919083604d83df041a083c96f9100841f020c0c080b7015634cc2468877054d08361ef80b70156009400a820d238a10bc735420d84860104031917300c2427c06d803900ae01c42288377041a1b34886814b032a3cb410892e8841b018484f806322e6015c344820f041a4b4c0ca910c8713065419bc0db260d0c0e0d193068547094403f4267a3ba0f9c8f24243871201040328243220e099c87f82a3237e09bc0328d9b0df63d42151c06500c643d401c8fd1017e3aa415186b300fe) (ReplayFast.packedGroup 6 0x4c0618243041a1554773877908aa3b4c02083df007e03040bb8ee900c2018c76b80570f963b6c14192b90d620a8c03f8ed5049232d2180c3df0ce6020c249426583a202ac0308057002a060c04c8ed1086e03747718ed306ee064c95b41d180c2008c037806b1db2099474b40c38026030c03092a5048602840e892df1da90746030801301860f7c10686d1048602840c092a50cba13940e88edb00c6088c76b40c387be090c00980a100c2083403183e52162421c32e830109e21ee406143018026090c03083e521620f7c05081810da2083418081d121210c06009806104860f940318227210d061e84392df0187089483e40a180c232dc1f183e52149004e106824301860f8c1f28013030e478432e83df08de018c8bc80110142089c8ce81d1a54e08420c3c3df016e02ac2468041018604dc12183e30026036c10683df00c615242ad8555030e065406381d122f6089c35e86ba83a3152402080c3026e090c05080db08aa0c0c26c86d50fc61cbc21f418780c643cc88c87cb044e43f2061c0130142010406d820d048603e41ef81d1026a1b640c383010796156c2aa8f0d19821ea47788eff1e1e3ccc06185d91eea164a061ccc101850f2e020801303a204d47f543c9816e17c2061ce9b01860f2a180c0f907be061c1f441d180260284106824300820f7c0e883c9060213fa1e4c0f905510c061ef865d216a3ada0e8c0a103a2138c3f941d18142004c02080db048613643f181d107c2113428f85490fce14ec7b881a31d9d074605080130ca61eac3a887a524b21e8c02084d90fc61f0c06d824300c6015c1f58371008e0e4425783950fc21fac2f1863303a23cc42aa830083a347ec0e8869124560c0c6a9867a86033bc424a8592802702841068041071e004c1e4865d060204d43f98753041a0f2432e80a100820c0409a819501b60f7c01c83d509fe12ac98386cd0d8e05e408143d58a920c040638041041a0f2432e80a1026a065406d930725ae1ba40e2834b06190c0610683c90cba004c1c780a1048601041ef806306021fcc1ea87b90ca61eac3a8869d07d617f4113822921c50f5610683c90cba028402082430026131c180c65d07be060406d80f9016e02ac03181371df63c2c041820f0f963a6c77f80c3079613fc24383b304460c021e5c0631df60a0c03586d90aae155492081a308aa1a3c16482cd25623c0a1e4c04107aa0f2409b8f0e87930f2426e83c901421f8c27185250fd10f2605087c307aa004c1ef838f0082036c1218025002a1fcc2a983c1077a13fc21a86510f561e8c3a8868d21861fbc1e483cb07d600e429c81a30342101229cc54900c6015c98386cd0daa1cbc3449121085e155487c9123223e074428585388d1b02843f98025002a0f7c2a983c1086a442c32887a524b2185c24a858e8aa702841ea8013098f010406d806500c212d426c87e9266e1e943d68dab0ed2154c29881a3060614a428e84d70d9a192496587d302a64d1c3eb43d58026028402080f907be02dc055801500460f542a484c709fe1a349678207105e463a346c3d5008204d405085270fc1131e1ea85490cad12560f5884a87ab010409a80a10fd2138c020813501421fa41ef819501b6090c01280150fe613641e087e3260e1b54397843507aa115421fc51f0a7110d6318863521861fba1eac0a1008204d43f980cda4c219da009c0a10082009400a8013026a11dc3f480cd1c21085601f8cf6819b02840208013026a11dc067819501b603341d9930725ae1ba40df81690ff103360208013026a02841ef84770fd2009400a84d90781004e12183e507be06040508041041a03e400986d91e1e19747ad84ff1dfe03349678214860342dc77c421584860f941068f3d1e1d03360318efb004a00541df858b04463be2009c0cd048608340208025002a38441f28e9b086e018c77d83df1e1e197423685d92472004a066c24301420834066830104290de679a8f5304463c8210ac3e507be009400a86d91e1e19741bc83bf0b0e08521bcc46d24720de2180c243041a03341f2830107663c3c32e837987ca416c787430187be0c0401280b7243a090c10680a1019a00541df84dd042b0f941ef818100c63bec787858b0422085477c4301816e009421a84188423349418640cd80f60f941ef8181016e018c01280cd243a084432e87b91df63be47ad821584463bfa108c3e51e1d061e32e8f0e819b0f7c2368025002a0ef488584428143090c020820d098e02840668187089a11b43e383df0302018c10883791e5e3cd423b80710cba08547ad8f24842b018c77d81950266036c01093071c724b5c14286e91e5206fc0b4816b1ce23bb2108c4e50486010410684c7014203340c3844d0266036c02b84df09d6004c0ca80cf08ee4c1c3e4890325ae387471c86e90506071434d865280270f7c22680db016e015c7848f0f00e20ddc3dc8ef9008a0724009934f07aa346c78841878d1a1f1c1ef81811e16061c7a786b51f09061e7bf845100e2018c79881330e89033605083df004a005406684df077903361ef80a1004a02dc90e8181041a10d47a880a1086e0f7c0c384c700c603340358ead1d3e3a8c23b8eb10f9213c43dc82231d390336050843708420f7c0c384c7048601040668f0b1dfe3a6c2268f0f01a208440d1819b1e1a3bac28892b28423)))) (q (q (ReplayFast.packedGroup 6 0x3bce07f8ea69de3147c2928c929ddf147c2928a4a9ddb0abc9a44eeb83e6482a773c51f0a56149462f4ee58a4a27ea3a7c74f0f45370e2ca858f076e370a771c0fb13353b7e3248fce9dbb01ec12c43c5858e0b0425883c49d6b3ad48fc4ed9837206d44a64ed583f63b4e15782c09da33b447698a310a4e2902769c5290a5e3152768c52b0a4a14b451a4ecf949214bc62e4ec9980614bc50c4d53865a354a763c38b0ae13b160ff80329d83115c20c4eb7870a117c20c4eb5855e4a82758c5671d5f19143144ead88ae1232755c1b9036a26b2754c6530f4a49649b282c3055e2d82753ccf30ca13a967418457088d1a2603c803302261a223fcc7f9143d3a8e0dc89289d430ed46d3484b90961c8a74fc31b11a53a7607381129d37004c46548a78026229a43cc32d10f1232600988c89d334be42ca4e97817204c2745c02d048d35d605c8d749cfb05246c94e79805e007408c4e758a3a304a738c4770bed39ae15782c48907120c05d4e6381fe0b0a72ec62b0cfe19d2714c63b065a19e2704c0f902920632701c6450b89363e2b28635269136169228ce69afb118c6ba4d7987160dfc2c64d75848e00c474145398c6a14e441c4d719a3e356e42587bc9ab30ea43fe4161834e03b40b04d5783d6164a6a9c7110dad352e2e38ec09a8b1e1c6a1c7930bed347e31c86769a37158c2b04cf7a47a0b1a679c5c30f49338e2528628998704b465bc4a501ed32d639a83529513007410348e58046091a46cc2a104fd234e3158e02919b0cac5f848c180aa111a1d5c3ab088d224e80191f891071d943df867890f321e48fc487d876e21ee0ff859290974dbc9294847876e111a417c0ff0202248a40ac013108d202e319920a9013190431447f9836e25fa3f7c01310111fae6c785de8fcf004c46047e188ee17fa3e5c1bb122d1f261f985c50ba11f1e0568247005a057a3e2c56710ad1f0e6d48e8b0a9e3a123dcd2810cf11ec60128f508f5b18ec70447a9833a35123c0c4631ce9085606082148ef3032c83d475986e61d6203ec0cb00f9099e23682668ed3067c805475b8c5e220a3a9c0c519c51d1601f8d748e5f031468f423b851208ea102c0550409083e225820e83a306ac0e8471b807e3df2364c32d24951b1e0d883468d7b035473c46bb81aa2a220a5c05b02951ad603680711afa01bc6b8887b1b090b3e3308165005e4ab405c8e830352007a012c023048e008405a926b2556018436882ed01c6019437d80250cc202dc741815508a20b3c03186dd0506066c00f92fb26120d2207ac1ab01e902862d080a08d1b106c20c849b0d130dfc25e467b80da01bc6c945fd83f6095a2b0c1f70aed156e0168019040d002e9438001001635aa2a9c1d7043d14e66c786508a1f18942e044c78bfe397432944afa53601a21e8c37107a1125623185f4892711a4237c1b10a8d10fe0e78fbc87ab147c1ea4435872e39821eac52d0a5628ca133c3e504cd0f2e32385670b750cd640985f881eb03d4287420584b6162c0ec82048603126c28b42a383560472132c6290f42090e2b78032819b18cc066420f86e6108c207420d8b4a119a0e8c4610a22151a0e4c0ed2651061e0c389bd03ee273a0c3c1f103e6279a0c0c6450b75030e33c87bd0e361db416886050b35028630b860f0c3a188c041d265043901161b8844d1a9a1acc97383cc808318d42b088930c9d004e0308013041a090c04180411da60f7c05b80ab091a0f7c1f1818107ca018436880630142421c85892df0cba3d6c83e822321210106041806100261b44106824307be018c02083e307ca060485a9087216219747ad822721210106020801300c2030c74b8177008a020c07c83df016e02ac0c78f77091a3b92061c01300c232ec04186d1041a090c02083df25d6028477292a508ee19747ad8edb030e030c0bc8814830f4a9403080631dae0f7c0128015077e162c0c1c2231da9030e009806107be32ec106808325d63b94952865d0da23d6c76d847701260a5c41840458106004c12183df016e02ac022838f07c6123465b404581060184009824300820f7c05b80ab00c6015c01180c31dae3b4c0e88edf008a3b94243820f084210bc74b8ee3007e11441bb8f7d0d5e1cec207850125663b443c08287048e3b62022c01300c2018c76b820d0486010422692a508ee033c96f8ed5008a07240c38edb05060a8c74b818304ca3b4418f816b10290a8e23b804102ee094482f8f76830f19c433980610da23d42061c06100c60f9497580a1030e42c2041c013041a090c02083df01860a8c1f180830ce60c02041c181007215542ad854900c21b4405b80ab0cea3f0c0419073214e3ed4063813b03320cd467b418180c206046ab43018aaa0f7c031806106020f2c0cc90b321121f2c11390928797018403183ca860301841ef806306020f2e83690770f96089c837430187c60f7c031806106020f2c84190a90f96089c84643cb80c2018c1078fb91f621f2c1138fb2860304ec06386710072152403086d100c605dc67b8d5b084209247838cb50602089c114907886030f8c0308025002a384484642a38186155403080130da20834121804107be32ec7698ee70ef20c042ab83cb10fa0a8c74b43cb88aa01840558015041e39e40c18edf084210cc76883711dc603740b5850d081e1d6c0a942a380c2) (q (ReplayFast.packedGroup 6 0x1914671513fa4d2062a88ec079223942b633090ac8db70cac18a4239864e007c11c86daa27b2a7c2928aa2a277149c60150ada1d61e9a43fc15b21591e9e250887e8bd719d43d3818a8a3317ac28c5139846a0c4a895d29725c60934091475380861d4a894c1a701da04c2891c1a924d1362e0168d8aa23f00940c5818f00ea445c073933500a6007c88ec37f0065446e20e856906fe164a87bd0f714f108e694b8238a22f00c4016866124d24a7c05c9115a43a007a388c7110581444e1958350a2233f0c39a9350a20f12a40ad910722173f8428d51078a2a145c20c815b244d44160ac8516a193191c875862896e343245b8510186562d5287dc03900d13d160dd85369e333d1478c90fb224d43fe0f89350a1fb306c1958bdea1ef2bfc11a8b50a1eb192467150eb857243aa3dac04f0f6943ce16d8628a1cf133c26186289e8b439c7a250eb857600ca874c30d01352dc65db833316e1439e11482231e4d43867b09197044e45ca3c5c649094a0aec31444938926151c0d7878aa1bf192492f50d98126110a86bc12b05dd37766ee84fe9e8b457c87d8f44a1a70af43d0400b80be002a868c053023143365d6833316cd4326196832b16c543060ac851a81d704bc6ec40e981d203ac314463f8b8e18fc2e0438d89460e326c2d3510656361285ec2b1055e2d727ddcfbb24a542ee1099236a16f0a6c91450b3865639ba857c087031542b62548516a157170c3c94cdf864a337a632c4d918c9429e274830890c707ec43145bd8c8a16f2667cccf0581213e5808563109d4296009882aa13b08c484e50a3935614844cb509d8802178284cc5630bb534862318d20a12f47fc7be83232705423e1cb908ea1271ddc6a150918a3e2a82632cc650a3e148462e4c6598fa14ac632508f872a30e2846c52718dd422e28e8b3e9d2f40b474b50898a4e2cb2843c6450c52090e2b68242a10b0e8425e4eeb8ac63baa730c38f25063982841c4a30ada3aba83ecca50a4a322239dc62503011abe39d86aea0f341e43294d138502344a776c6371dd941ee3269079a4123a4a426c51f19211e464268790a0eb2b2428f8abea0e70a6c19ac3351d2541be047818e9a4301e4690506d8a4a321a731c2af1cc5419e0a48188a0cb20fc2b050618cee4bcc7494e139c26177282fc29b0bf13c262928f089107220c82ec5630bb9415e0fb90568e173a4c385877ca0b3149428e8c76a0af3b4c41f8e92a09f07ec826d2831d2540e681c834ea08b4924821c735058518f62928b368907159431e82130b3511fe23f8482a07f062481ec18b2077012c08c50398d3a1cda818c29b098d2a6e14d8a9aa05f1004936502d88c2106a810c2970bf11f8614b87e0a03f128c314501388ae106a806c47520170a5c26345038a0614e2802c401071e11027e6cfcd0a4a14745975003809e0632800c8290b193fee14c85f89feb0ec42c84ff38cd60db27f8c5250a4e2c827f4cb310a562c927f1cfe91fc53fbe31d86769fd314947f44feb894218a27f4c52718b93f8e642852b18d93f862308418901b19144064fdd8ace16427e6cfcd16613b9e095878a9dbf006c01883bc98ab3b9c62a85270a3a314a61dc62d1dbd30ce619852718753f5e28f85251729211e2f1808f108d3f4631d86789f8f178c00e808f076e3a927dbcfc71f6d3f3e14b8f7c9e0f0a5c78340c38c76030a168c2af0c6e0b427e6c51f16753f1e292851f19293ede7db8c849f870a541a74fbd8a4a147c60e4fb980e601e405480b321cd1f7600987dc9f6f147463e4dfb8c9a37ec3d54fb188ea11dc5894f3f9f623cfa7dac5650bb93b7676e84469f6711d42fb4fb18a4e14745914e97a462106c74b84d69707149c28e8b829d4b3a942224f6f9ede2b227c3c38d00653e0e1d9837f08313dde24886071eed3e0691186789eff07c41604f7d9cbe494a281d2530f4647ec2818d1e9ab3178c6ac4c759f06494a62acc750a4231527bcc0f926d13dde92a84bc9eeb2e542908b849ee348941004f6f8a422ad27b6c5db0c0219e27b5c1f11da53da67b485250a52291a7b4cc830a5a29627b3cf6718f7149428e8c7a9ecf3bc46414f6583f622de31988b69ea33d44294852714753d7e1bf841c916f494c90587a50c0a22da7adc38f055133ce67986529927324c293851d18c5324e649852118d53d4e191869a9ea331ac2978a589e9f149c28e8c609e9b03ec0da8d529e973d2c290851d18d93d2e64a852718c93d262998d1e9e8f191c2b786289e833d0464a852314b53d0628e852914a53cfe5928f3d8a422cea79dcf3b13ca148c59d4f3b8a3a14a44f14b97973614745cb4f399e72301c2908c1c9e7314742938c049e6b319c2908c909e67286c28e8a1c9e63014c1df4f2f984e3cb62948a249e5706ec4954f298c8a0992431c863058d3c965a48f238a5227b278bcf171e3f28f42938a5a9e2f14bc2948c6c90f30cb48fc88790f4615348fd924a9e273c4c2938529146d3c5678a8c070a5e287278ac5270a52285a789cc670a5e2952788cf11164a14bc4f24f118a4e14a44ef4f0d89363c2e02a805109792e2e5c5851d17193c2655e851d157d3c1e0f882529e0b3c1428e852314813c1663a8529147d1a6e34d864e9e070cb466f4e659cca21ba77ec8392526347a777c52d1ddd3bde28f852b18c13bd628f852b1645) (ReplayFast.packedGroup 6 0x6fa99bc4bb07814cc61e183fe9b87178c6e1532183ee33ca98fc031005e0af298ec5e30b19074e1d981d31ba14c6613e931791ca344298ad3151416149450353158a524c462968bd8a61f00bc2538edb8a363b6c28a45618ac2276a986cc130a522862985ca490a4a296a984c5290a4a290a981d2f70a46147c50352f794124bce2968bd6a5db4bb45f0852914114bb6291851d14151e262238443071e10043c44f339e6614a42918c1ca5d7104429e8514a5cb149c2978a0a90f717941dc887aa5c709f40698096a5c315ac0fe8dd091d70cac4759112a5bf33c496f8e848f670f941f387b31ce54b7e1f28e72a5bb032c0648e20824b036c09252d9968607cc53952d383ee07c456852c98c0a0b0295bc62d0c561762206c40d12194ace21980d508ae12223d9ce6700aa1eca39ed2c10e794ac621b83c2a55f10ec6c052ab819635aa3d9c62d0c5e1eca954c95503f626da953ca4901fe27b2952c9b901fe2d3a950c64705f14a6615882350631380e2de8e0307ae1762949c1f71f754a268b9909f059a46ba385c70b04a50f2614683c8a50f18bc907528383e63a4a93ec51b0546145293ac6290b8a499493a4cc78036331a93ac2e7043549b60fb88b6a2cb17942c7512f88e617fa87ac29708e6131a770d0f500650de61bc8ee1044e08948a04ee1a25e08a48b2465b80b23b821adc65b06b53b8602d805f1dc1499e02c80c905020cba930c673031535fe0eb8d7ea4bf18bc92dc6610ce9495629992cc9bef01346fb5245a22a0dfc00f524186660adc18952378bc6165286ec1930332065c86e5221832e033c3614827a442209a917c1f103e62d2a914d22915d607c4542522983ee07cc5325227807601a2911cd8b0225484e0168112a41348946bf51eb81c6054a8f0c1e7048940562308511202922860ca81391141477e17782bca3bb0b3c17651db85161d521e7c37708a20f3a8ecc03700d1475605680b90911474e2008514a3a3057c869c01921a50c5615b83149db706ac0af48f991f23b6c75e50d3805e0efa39fc031005e434a35bc73f0d6d473e2b385c70b1d470e0ef821a9cdf39bc14d9222a37f0e2c28d85170b2246661bf8fe085ab016c02e82d48717188c28b851b07163f823f2d0931d25166670285990eee0c8c3c987e49b2f11cc1c985f7102615d26c7cbe906662e6a1b2c67906460d9237fc33f06c5166673792f31c09103e17d836283db18cc2b2925323fe03347be8fcf0f4a1eac0d2829b05220a743c387630d3a365c41c85dd0b32166c2fb845300be0ddc10986c303aa11e46c7850b084a103a0eac30f03aa1bfc0f643c98ac61d743b283c90aed42e698083149a8b35142ed4dbf812636fa7fec05522393de631d90b924953cde932821e9aef068c19b490d88a20ddc1e6490381ba064c0a9414b8e3635dc0a548fd81aa115c2198097003a105a47cc13b02723ff2475c8eb0e651ff61d685e50ff923ae6d5936291c3040436b48a1818e06f4988806890db05249a3463187c64782020c86d0082190426d8e9a808321b432280130082136c46340418c9221b445080130c62136c43482af00823de415440418026136c02b80410a4e22f2020c38f00260ecc02088c49143136c40a480f8a52203a440c52511d521b632286490c8221b4486885d11d63a6c27487f301fe2204450936506661c34447d1fb1cdd21b602b864910da230c747888e9187149402b48b1826e4a62439c6250c2e0bd2428c2b10c1120c692c82b11eee18221e4d05d03d608c413b40578792015a3f4c1f7101518fe2b3806500c618fa1b2c28d06c9015e02b89030026139c461405791623cdc47e86350c9e1e8c8fd87ab0d3a1d8c3d2878724b2004c461806300c2347c73781a506463f3c4188057066621cc17782fb10a21fa49b2935101fe03e40f581f711c223e41d688ff8bca074c2c9405780ae23fc31a88390aca17742fb8f7d08a6166c0e791989e6f01940318f371c0546660688d129e6f18cc00988c300c601942df85c911f2157c9058f7d0452088c79b48b191620a6c8cc806300ca16fc00988c30b963df44815199916202ac15588fd2332240c8ddc6350c9e1eac34e905ea3330a6c8d3865d233146de0f38246871304d41c451b38126357a782c6830ab93bbe7778f0490fb179c43e4dd18bc637423a2c0c10e8945de2f291769c3b017470e51a580b64b4a6b5c3e7007a01a23bcc1390ef20f949158773001e000c6b54cb5996a4d928d1c2a10175468691a90d0a33f04049b2519d80a60ef28cdc2b1232b03ec9b45043a086444a8c9c24704f9236604388d8a3230cac7c0518b80e601e4222518180ea01e428d4dfd9bfa34e4220517f825a0bd287ad0eb21e93ffe7ff8c050a5630428bec5950b1e15a41de4edb827604d476d45b58b6a18a28bdc31d031d255e19589569ad3145428d8d69035602ea619cc330a4a14ac61a51798c8e170224fc49b093e49a28bbc56b03fa163a8b1c18f0316039c728410582b604140c65161857649a28aad0d5220e00ca80fd27d0d353d4e324901e9dcf3d4c7734253846a094a8a8c53b1b393bd677a8b2f0a422c827ffc51f0a42300a780cfff1e02499c75f4f2989323ca2895c32722561b2a8a7c2b10db544460f89110a29b0e9424e84bca297452c5f085211799452e28e85271795451e1258ce699c7))) (q (ReplayFast.packedGroup 6 0x3e840ce8f8f0016112422a84511f4e3e8c2888e828017087c7d38311033a3e3c0048fa102ae3e34010800b1f32071c7d284af1f21002e0e1800b00123e840ab8f8d01b200b474a83e51d16165c1e9874b2456086c16481292771002e10f8fa70622055c7c68fa51f22065474a8139043e3e9c0ce8f8f00123e840ab8f8d02a2036471c800b00e20f8c7d18f9f0a224842188c021004e064405e8d550176116c7d2421f9f560c4410f8f90862300b4037929a843f4ea40ab8f8d0346054406c8e3902723a520cec21f033a3e6210fcfab02ae3e3403680091f420544010802703224ea410f80bb01ae3a547c88fa50272113493f421f9f56055c7c6819b00da00247d0805b02a21124231845d0d863e8c7d2934f06ee4e641e6419d833a070e9c98f94833b05249db8157005a067410f400982ae3e3400481c31f2a3e6c1668f9d059206449c98f9906b20d020e1c3110013055c7c6815101b20024224846508be11647d38fa31f4a068c0388d550d1d002674a80091f3200bc0e183dd044e418c7ca400980123e940138191046500269da8d55005e070c1ee8597094a055c7c6815101b233ec67c81a3089e1a3c03680091f1e3e5407985b8862300b49d5419d857632da0abc6d51f2a055c7ce8e95044e3e6c68b8f9882af03b47c780d9005a3eac23386df02ae11a423187691f4d055e23386df01da3e3c0ce80d9005e00b49d281571f46091c3798f970a021bc20abc0ed1f1e067423386df01b200b41238f97062214240ab53a581da3e3c01780f108ce1b7c06c802d1f4e13543b4cfa30ed20c4494d44d58a2e3a0a233cfab275203b47c7819d0daa3e5402e806d01e203bc0a8802f065e119c7d393a5089a13547d053a5805e03bc0788fab01da3e3c0ce806d02a21b547ca805d27520cbc01380210322119c7d38fa503664e4c7cc446799f633e422784551f4216b49d28466a75300840138191017a355405d845d1f494a6e1238f968dab4e5c36a45b98b6216e43144e8b805a087236ac02d043505467d58151005a4ea410e45b58b5e16d20a8cf95050e3a2c7cb4005834204e4002929b0143355467d8cf900d20f947d08fa901421302002c1a1000a000c01d81211f261b5473d934f0b2e05447d090638b6e3eaa726cf9d032e3e423c7cd5508da3e8c831844b08f906467d481911f423eac2d28f9b07ea1e3a6aac0cb1d29070e1fa8fa8832335547ca8e4d1f1a06b47ce828b0322069c7c7806d03863e947c880cf00ba3a541f2844d25d24b9c05c93bea7830f8468053bfa78a0f4a726c1c31f4a3e44067844d095f1de474a41c39d2a070c7ce81ad03523e447c68e4d095e48ac3b944af9f52070c7ce81b11f4e4efc0d68f8d035239347c880c7095e4f047d093c71f1e01b46aa8f9500ba06441128f9327860cba9e3c4531f564f1c7d153c39aaa3e54143828327854f060e18f9d03523e3c0368f91018e06c47d381ad1f1a4efc6aa8f9508aa089c93f8f99050e3e5c11293c11f2512be1ef83f91f3e00f42578302a78f0e14106435f844e3e520e1d3c71f1a3e4406381a71f1e01b40d78fa71aaa3e541458fa900ba064405c80ad19f633e41fe8f9b091a15242668fa108aa0cbc375835f1f320d340b781c286bf0ff48ea80b9015a12341af82a70bce155a9e3d3c702723e429e3cd551f2a0b340c881271aaa3e5416680b90da61a5411282271f263e646a4825b1f2e10fc9e2c5970be63eaa9e1cf971f324f0612d8d48a77f06b49decf9102723e329ddc42f09114ee69ca8f9ca7374e6c2d5821ca76f4ec47d453b5898a3e9a9d9c4cd1f414ec62d38faa9aab3ea46aa8faaa75f3a5493c9390a75b096c15353ab8592086a94ec2851f323eac06b845d1b911bc618881568013001c00486f08f0b085c94e8784a753169c7d4529ba5364e029d3d39d1d294e961f88fa4a74705a40af53a180de0a24974539f9f360b8c7ca4e2d8f4238b29bcd37903894e761148f98a5df0d647cd52b98512057c95c92ef1f1d4e6e67c8cfb03c60784260539987ca3a529cbc2e31f354e5616e8f9a9c2f0b2470b8f8ea727089c74a538da71a3e6a9c8c2291f254e3e0a18f9aa71b3e440c98f8f028644a29c5cdcd26c5168e13487b48b3b168c2ce53898b92179497c5387863e021c0c748cd9f861cd47bf44d3919a30b2260c4cb098218a2268c4d109a649929c2cb6b06662ec2982c0c726094e0e274830c922b24549c189c901fe26f29c1c0fb01fa29ba48ac935122a04044965063a706418c2148fa4a70710b42118fa29bbb19a4315862f0c2215746ee4ce599ba4ac4672441f8c5a107a977d2ef04754df602a83c2a6f718ac1868d0aa563013c316862f25614dde029811aa5630dfc95853758c560c3469753738c560c3466a536da29245cc1128f60a6cf249c52280ff13d1255e4ab8958a6c32ba454181fb17354d76195832d16b94d6e2a3851901754d5e079815ea2030cb488053558376410a9a9c3e507c23dca921c52d0a5e3162757c4991d5d23c62f188f0a3e747e492191f291e30ecc8c548d7a1aa233e47888d70a3a233a478c5210a4e23c2413c8270d91146633080b3016201e403a8518a69701cc03b866b0cda09f2907c5e7241d4d260b78710a0870ac482153458c5a4d062f28876a67f4b9c4864fb98bc63ee41d4918a8a1f186c287533d82da) (q (ReplayFast.packedGroup 6 0x3f408089508da7267c07d8b34882f115c20b468788a6394a29fc18b00960622284c051009a0632268c2351f6912be2ee9215062512563bf84cd23bd119e29f910488cb182c30a868687e70fcc2328eff044a43ba232c22904463bea1f9d0e51df2089c87143b59b4616421afc77724b221d42bb434da30e456c1128f8a86830d0487691590a9e455a1a0c341069a089487c854f23090d36787854f1f110d06862918285e30ed425e42d38ace17247fa42cd863e0622143d065058109860338f6084b740e42fc425186fe3a0a126c02f003a044a10fc21f147e03ec597421f81fa03fc4f141f583ea254a001c0031fca3f641258fde842f12042234205a136414409b8f5c83c306ac93441df8d060c741b341cba6661a2a0e1c0d7243d06ce24d8633097a0e3c73241a1855e46520cec5e50b2506461c784012365054611a924082530cb47e1412184520faa05ec81f00ad0296985852d0a523212050c62f0ce901f62f390d88053189430b82f08017113c0d28754801310dc7af400792ae0cb41998962800b0c741b440038006462412791408007094412691348003000474a80031f2a0a0c1458287044a3e647ce8f971f263e6c1ac815080073e4400080a500fa02a474a819100163e74142929d1f323e9400280a0800300047cc8e95044e3e540008f991d2a000c9c84001800201f406b8fa5000e3e8422793b4800f04a47c6844d08aa3e947d580291f4d000e0eb93b70439000600080031f2a4e540948f8d00fa02f474a822124f23e4c1148f991f52035c2d58fa51f221de47d04003800204a47c6807d017a3a5402c8227044a3e647d48f931f36035c1ac8fa51f2204e40ca80090eaa1a9400380031c7100260948f8d1f22065474a813900da385c090400780fa02f405780ab01523a540048cfb19f235ac0348f9f07ca162c02a8fa1125e1974696837d09be0c2c8758f28800304a47c6807d017a02bc74a80591f3a06840038f9901ae3e947c8813900023e5416682251f52070c7c94001800e3e640008f9d01433a5493c8f93007601f40948f8d1f2204e406b8fa5034202f402c821b238607847cb93a10d520282003c0011d2a08a411380071f26075c7ca40079d2a089c10d8f9480033e7403e80ab1d2a00240d98f95033a01bc0388f971f46077c0008f9f1ffa3e4c0e58fa501ae4e72000c19d000e000416481291f1a068403e80bd1d2a08147cc80d71f4a3e441f381391d1201a2102c19d00da3e3c00382c902523e3474a800903223e441a693a31ad9067616481291f1a068403e80bd1d2a01643aa92e90dca4b5c0e581291f1a068403e8e95001206447d280d71f223e643cc834d0339072e1308e9483670b240948f8d1f3a068403e80bd015e3a5402c81b3044a089c7c98fa91f32035c7d281c382421d5497491a50d4a4c6c001800d1ad601a410b8f9f07ca165c6968fa0824301f406b8fa502523e3405e8e9500de001c7cb8121040a48ac7cf86ab1ad506ce74a81292779055e273830c82a3096c1524129a7660544960807d0252035c7d28e9507ca113448683d31f563e8c2cb849482a301f40948e9519f633e40a88f9502ae1914261926504364e7c0a8c75f1d2a08947d48f931f3601f40948f9101ae3e9405e80af1d2a00240c88cfb19f2133426184cf099205447d092251f4e0f942268e370a9e11f47cf842111de1e3a094cf99038600240c8938f272e04c206cc457025101f603e81c31f524ec403e821f043901f67cc807d01b206cc7ca40d981b23e947cc807d00ca06440e582d308961192169c3f303960d047cb828700de3a547cd80d91f4a35547cc807d00ca0d7c02c819125d24c6c21f82c905560b4c05d44658e523e8a1f9cf9b1f324ce472641cb83963e621a0ce95044a0d0206ccf9905563ea403e845907e633e467d83f9054d01f67d48cfb19f2072c06c807c87f31224343848c82530fe49dd407d83963e841af81911f4a12bc7d181291f2e01dc6888dc91f2a13440308f8d1d2a119c03e828b08c9119e0ca8f9082533e841af8e951f4a12bc7d1814f0e9a1a5415581291f2a0a1c21f846700fa0b249c68f8c8253072c7d4819102523eaa257cfa5095e0aaa268c19123963442257c1cb032201e46e48f951f420d7c05d802300c23e3494d8467889a3a546aa80591f360d647ce8e4d059a4e8498d843e88cb4bbc7ce426ba38649e413e4261800a3e420e5c2a708923a5402c8009032209242328673055609841358f971f2601bc0e58f9b06b23e440c78f9d018e065c95c4465855633ec67c8d251f350d7e2cb85ed1f550d067cc93ad1f250c4622683e116d1087e14681d7274e3e4a0d9d39b1f51067698293a31f1d055e1108f9101ae3e94002cf9b05920b8c16e82d91f1a00147ce4151828604c426184cf21e504a62d388de81b30ff42448f9b01ae34cc69285e7054d028e06b932e80533a5401480d91f32018c7ca8f9b015633e41128f93054e09ac3d84029805206440d980a2805300240148017005601e47d18fa908a23e842d283f320310366031835e81473a547cc82271f2a04a47ce93af0aaa0b247c8834d1d2a028c224819119f633e42a380d90c9212847c7938124ca1b4c1b587492535036667d8cf901b104a674a822700163e5206cc1d11f4611447d085b709a20872005c191272a0d22004c02f0012) (ReplayFast.packedGroup 6 0x9c42948ee284e33e9c1588a41123e09b40dd871103d6473c0fb8a4283eb3e9c0fa8a4126aa247a0fac5291f4a266a0e1c31f09ba13ac18d84e70c823e2427188570a62070c863840103e909b67d58fa683eb07d4138826d01f63e9c7d2931484db283c1368fd884e318f477e89e884db0ac407f82c31f4e1494386832b111e295a0fac49503ea14b44cf41f59dfa14b44d041c3880e138c320831f1f120c6c27388570a62151427584dd094219c43338fe526ae18a40e1827104da1ca40fa897b0a5a246a0fac5ed022e0de410581f5053641220fac6d303ea347c3de876d0c711ca618f81170e5219f414d88f88387144418f86731abe110c2c281c30f8e487a394c31b063e3e9a33ed025116241da203c31f09ce190425086710cce19cc26e8f8909d6138c32e8117080e171c42b85451e02195c394867d0a224d5c314857f1b0e1114045921e8cfb15142988db9063e431c33e840109291ca618f8f470942460433886670e521a863128cb88cfb0c6c1a180070d42022c9ad440786360c7c2034495924e3bf4494440789c613ac26e81170cba3e242738db91e8e190425086710cce174c78084070a62367428a84d70b5216ac9ab80f3015a06a424a82ab244a3c62203cfa7080e19f44b64407a0723e9c2038529100140e64a4852512993f969ab923f02bd2006506867d85360cac33e4407880e20047f28a0b20330ac47fac1f720993f960fb852509ba41341588a069003284452c81f705620cac38884eb1001101e7f2852917da07dc158832b2692101a7f2c52903ee14b426e904d05622f627efc2b1209927a65a2852913d13f665238efd1489283e5088efd141d3eae19593149f5314b457a4fa7a61a14b42928a1c9f4b06d482146f38ce2199c336867307521bcc66984469f470cac7374fa18716164a425c84b229d3e7e33886670b720be26e3ca550a5a31fa436c63b0666101432885310f4a36746d5886c97bb18dc32887a50f4636ac8fd8333268e371c925491997ba281c07f891897bb040407d89688db72f7431e46c9864a0adc36d86c897bb28440808bdc9f3b16e417a4f9b85160a248ae47c78f8e09d27ccc1eb080d3e5e0b591129f2b0cac2024f9383524d5a7c8caf924ba2c227c7d1d502bd3e3629d855c9f1313246b08d9c904f297c6528c2d104e2e8a6e3c1491b8d3de630d86131ef13e1e30d8f798c42189c8db4d6d820e043c0194b2b83262caa31cc6391ad93d8e0dd867e9d5f18bc7574f4788264c3a794c19526093c26037926696a300b45a848d9863a2362765c4512569385e06b8e169d8b11349e04ea3a58e44aa745c0bf23b1240e0b589029b7f069c9474d8381aa4aba3e4c7c90bb101161f080449ad312846b44d0d8636464a249c46909252d4600c9106969b199c88f47a78cc21e9a5a3c2b91e8d2cfe7658336966f01449284b2b81824cf2587c04f06fe10dc1df4afd88ae4eea1abc3571a192bb686791bc94ef0444084824293d7178c240885b87521102400c801036e06ec51148019d46260233fcd83222518f642d867f0c7a20045a88b47161e06ec32987af0e723a2a4a9ceb71b3d216e784895290b315cc2e848018cfe2d1c40086612115200653b863d16a23ca44f58b2b0cfe2d1c42c885b1002494c3d28dab15fa2d3459f8d65094221fc28b841302924d1c5768525166e18bc75090eb210d2d3633f851d168d29de57e8f63169a3de431e8b5116563ca44f5866b0bda47347e785d10bae29dc1fe8dbe969b192431e8b510cfe2d1c5a688910f4647ec5958f2913d60c7442c885b1ef219ac334836110023f3c92a8a77167e024c90c882d1aca128443f827f03ce104c76292089ef318f45a88f2913d62cac18e85ed1f9e29dc2f386750c5a17447484f638c7a2d447478aec96572cac33f8527168d3ca633f8529168d2c7610e8e7b0ad6163a400c5310c662c722e5c5cb1001209e0dc88269e1319fc5a3852509be2cda2ddc567266616ea31ec67f168e137431e4b1d8cfe2d1c7848b3709b62c7423b848e9e1f08640f44f098cfe14945a34eff8bce4a1a72fce5f0c9d3a2607c90668cff136459b851f1d1219fa74ac5671ba119fe74a8683161e0a6c33f8b510c66193c3d78739057e2bf274ac4e316a23a5463a4efb8d3a17da77cd16304fd3a56236855c9d17444c57e4e898a762cfa729c5c70ff533e62bb883f19f1393688790a102723d8a71bc5e308260e8c2224e1788ba12326b6c5650b3535ae2a291049aab15bc1234d2da12621ba3c8c7910bed1bc625d86f09a2f014c99b4d11a63e0e1a67dc053097648d408c4cf985620b12667c4bb21a1271629489c49973020c17a4cb7a1e2420409c8f2696d314a44e44b358a4e2ac24b1c5491e11255e15b879e8d6f010c1cc86b7010123be0fd881f8eee496496485768a9b0cac92984050f5e153440f487586561ec4202481f8e72444a36dcf790f761f0492c8dab0e721b6c9b247b18a6215346ce814911d51b6e8898cb90db51e5e0a49298829740cc8768fd920fe454c8ab8427029519f63cb867c8f332f7c2928bee8f1f044425d8f868ef30bec86f4769889a1de23aac195037d1d2e07d80ff14311d261588cce8e5318b443e90ac8443169c11046f3875248da128c46104a105960af816503561452378c0531cf20f0236acb13072e2c52369d3670da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e2948711838602f418f8711134a148c491471183860c7c41780f9017a03ec5208a4b093212f43888a5507661ca62908a348e234a4c36946f3940603ec4b246d3817a0c7c0e192ec8d9314b44fe469385360afa344c52d122d19fe4d1852d125518e628f8a52860f0c1c48b45ada2ee40022d4ca1b0a5a3042079c0f30a5a148c60843518c960c120e1c4e50385087e02a858b125d059e0b3832b066627c20e1c0bd063e138c26c81c306a20a8c2d4821f1242147c48f45a994a6147c524421fa60618cc32887a524b24d944258f950a0a087a1a8c1c309c6136405e831f06a216a44a5851f129116a60da85a90b5a147c57b45ad836a148c33f8b408b532ce433f8af486a30d440da80fb20864c0a1a8c35102de040448c884b029a26621a8c52d13464dac4b442a393c6147c4f041c389b2138c05e81c284130c8c9c541c386360c7c15180f28367030410440f39436147c50c40bd863e0c6c0e180bd09b203cc0d98351144a28044ed891b05621d2c9ac435189b20a8e296897b160a2eb460d80fb26d506ce27280bc81e702f427284d922a2052418f80f3036616a41518351060d0a8e07d82a28b5316a41a8c84b123106ce07980bd09ca138418f91511ac206cc1a885a993b2125619591fe86a30c7c05e9151029213940798d6109b213840d9853b0ce2494c9ac884b0f4a181c15682af140e280c3b384b313de0e5432487a70f8a28320d9c4d922a205240d983070a5a212c4b443078a5a25220d9c4d903660a8e0da867f1f5106ce0da84d90a76128429692530cfe354c9ac87af16b20ab439c86491bb20d4442b83231f3d03ce18f81c3017a136427284e122a2358429d831b094203cc3248dd910ae0c340d9416f82de4a9c07e80fb167106ce08b8d6103664d5c0d482ef0b6e4154780816e81e7045c1a1830716e2412c079816f934624ac080895481e7412c6b09095026e3d5205ec31b063e070c05e864901e612540b782a30a52153443c89ee854705bc18d831f038602f432480f3092a16a4436852913e105be18d831f038602f432480f3092a0a8c0b78bb11d1e2daa151c31b063e070c05e864901e617d424a416f82de0a8c505416fa17a4d740b78b5d1e9a137c4b6416f8b5a4d94821870d02de42e22d6c17902e623aa24ac4951692296c6138b9f1e9a1bca24acf231e5a140429485ad0f62284a079c1c306360c7c07984950a5202942928a0710ea286224ac529092917d657c8e8f15d103ce18f80f32622282a079c0bd0c92070c18f80f30a5a296c151ce8f13f503ce05e8649038632147478b8c817b03cc0e1831b063e0a8c05e8f2e8b5b284c4f686c913fd02f62d686670ce20c7c0e1815f0942145c29890c7230214047c484df017a3c5c7a385f51692296c4d980fb1f4917d619584010a5227b44958a6305621b248228efd13fe03e453082f1168e1a2487580f68b5b070c18f80a48b5314a450044eb89be3e9a151c4a101e6145c0fac531019903ce18f814901e614c415184eb0c660c6c18f85a90a5214b429785ad03ea2ec460982b109be46544be45ad8636356c7c841f58c6612842d69315179a12f4967838f03ea39945f645a98b5227945058a1d0b5b4974940914e8b5318cc25085270b52285c7d384bd259e0e3c50f8e65144516a629285a913b227847b184df122d16a62938633094221d498a8a05097a4b3c1c78a0d1cca2842275c31f0292070c18d80a509be057c7978f2506564d8c4758723247a4d940bc8f2b14b503ce18f81c301e6136c052831f01e6136c18d8149262a3e9c2a6884b080e2cc222fcbcd0a5228120afcbef0a52284a0aec527136503ce18f8d6110ae057425084d7063603cc3498f9e81e7128418f8d6109ae145475b815d0ce2199c42b8b47070a01948c0935701e643ac7c380ad0122057c25084d70a2a117c246449589d627b20afc31b0ce6057a0d9c6710cce3e720afc44705563ff413a415d8942145418f8d6109ae3adc18d831f0686128428a8d6109ae117c0e1815d09b60f5c27485f5022e0c1c78080072361057618f84a102be057428a8d6109ae0e1422f8149038619c43338857092a16a415e92250b5a06cc792863915d221b457c4639863e0c6c27541b386360c7c0e181b28b5b0c7c18d938925c20c149bb92bc892b0c7c6b08857063612840af815d0a2a135c1c280650292070c8c08673092a16b40d9c1b30c722fc465288270f6230b231cc63903eb2fa44258c2283671b4c0fa90bd0c664da407c8711262a06cc5f64711909621b45b541f58942309c5f78a5b11d607d40da8c850de7137c4d946d38a0214a431c8a1313fe28943d886c88c7314a431c86370ca21e946d58529268e21e4500463993de212c4f845ad86360c7c1a18d610292070c25086710cce0c1480785ad24a613ac3d28ae915f22c246d58325062916b69448aee89d714a44ec854d13b512566e1856722ee3ff42c6415f8942145418f8d6109ae070c18d86710cce4d5c0af86291d6e125442b877f0b5a0c148e6449587ea0f5c1f886f3247507d6255852d03ea212c05241f5944a2f744f841c389c60c7c0e184dd1da1070e18f831b0ce6137427584e303864c540fa84070a5a3e9c2928a59105e09b49b287130e1a1d948fd9301229e052486384011ed9101e296852513c907d60fa827193c214a459841f583ea) (ReplayFast.packedGroup 6 0x22869348fd491231b5c445c0f92431222639f83be910b0b0c440cb190a4e2c4a434d0790c79018e18f8062816f2f046268bfb16f602dc58d485da252062242dcb130a422c5a009c013125121560098922894f004c25348418026249a41dc013166d20ce0098d6c8b5b004c2d64829802629da3c7c0130f1d0ed600983b48487004c12148258026421a40ac01325b5203e0098e2c8fe7004c7fe40a38026028a3f7c01321911f9e0098da28fbb004c8d147d7802645523e9c0131ad11f3e009911c8f6f004c8564759802643aa23fc01308fd195e0098dc284cb004c13245f1802620a2273c0131a09071e00981c68177004c05d4033802600ca1f9c01323ed0f2e0da835287931d642fb437b836a03ec881436183d63a4a0c1d1d50ab9055e1a78231051a20b205bc3250c6e0ac49b487830d3603e40a48299059a2ab2055d26d15e501962f38e9e80c7179c049827c80c31a741e485f880af2eec28f8bbc804b31048478c4c8047035c6e440138046138c00940238cae004a010c37107310056341831d06d9004e0118e9b0306008c00980610266008400a830902322212009c0130046018443491f90f4a496401290a51ed62052012c1830026008c030886909b2015c31b80b7015600942468527117a0ecc95f87ef03422052012c0230026231426c806502ae0c6c030886923f21e943bb86370bb200940f5920b1c0a157c7a188c6804b055c012806326da0de41b080a080cb015c009802300c221a431b90b50bce179446488bd118a176483d847503d6463a030c183004601841bd8065093207d46ec437b80261f9c44588150c6608fe07f88228307008c3ee84e50306008c02b85250fcd060e01184df0fb9008e26d8022826b088c66440238046138402b8525101d010618483628047008400a802309d2046418492630fe601043e940b580762282020ce8f0fad008e27484e10042005408c804107fa02dc0558063002a008c2459219054e139a020c157063a0054010811909c240fc0208057016e02d4032806300c2008c11f813503d6081c41292690942376429885f10796060c17c82ad06f6239c44086530c6a1e947fb925910760b121bdc85d1ae221520c1c32306b6498c420413582ae0c740c780b500ca018c030802110661edc1bd83f3000a0c8c93484a11bb214c442088f9026a04ec0c147b782ae0094031806104de19d430987b70f9d20ce0ab806300c220cc1b0835d05dd20ce33588e504ed08fe0ab831d002a008408c818f207e0104055806500c6018401182a70402026411f837906f620cc1b482f90cd6189c6ec81d107f61102419c149016a01940308021064649a441d84a1264e376441981d10bc6216a1bdc06306f6222475d82231d79222611282292069210620287f28fd3158c3f4482582ae0c6c0128015004635cc44447cf80c60184309860b05e90dee03190271d72089c814423f81560a9c0318061002a008c3e78201047e23e41f9423f852e20920abc37b047e4c8c0ab418383063b5a273c20106f1055e03180ab0556055c11f837b09ce018414d830d202e210447c415786f608fc0ab87dc905711341e6465d85260bfa31fc5e5250d0d4629d885685ff18d472f423f89d2004c0558023102a08fc0f581f103ee20ac46285e50556091c4be423f86f60d4440a82ff1d36004c11f863f118e22443d2925926a2222a31fc0130c8e430c93688c4847f139c1bd8351102a0bfc74d85d70536191c11f806300c20ab4301901e86a3004c27483511196197405580630c7e0aac1bc463f802621a440a82af09ce005401181eb040e3b4c31f870d118e491c85d465d8cba0dea3f1c31f0126179c13f435186a20dee45a88b906f6229c3f1437b89d20dea461c199037d22e61bd84e1118522d60998021002a4a54453c4db06f72214010801506f61f9c453811886f7139c40a837b1d36004c26c84df240a22e445a88689173018c03082ef064623d245ad1f90f5e1ce475a835303d60a344f448a789ca230a442c061028e3c043ee484189ba495a273c8a71082139c45c4841908227bc45a89d90156018c15588911e321e940f5925926a222124f7c9ef13b202ac03182ab21c127be055801500461724155820713b227a60318f1893b3229c27393828c63014c801426784ce3e1431891e484cf099c9a98f7a9343178c1d98ec2933f11c42fb487590ea17da4cdd2d325b126664cc817102da408a4ccc00102d63f4a4bec0bd04ed24be2958c388e7b10b402183e106e20c4439e839a925347dc25e49279ea63b82491c6610c52129e25484a7006524862f382168397072c00f491f8c9e1e943c38e5f0496177248cc04d040d23ae0a288d18976045a447c55509090f2e2e483ca90f302b405c848c90eb108c2ed486da3f247f4714484b91a208f2417c52f0a5628a2413cecf0a5a14ac51e428180de0a04974480181ae12323e2cecb1a2a24323a4c1ab08c249ac017921c8e23093434646d383d64d420e1c1f70e9102f618f80bd03861b4c7a081c3017a0c7c388431784620c5a388c4dd1ddd1b4e3e2871126d61b4a3e3c4750bfd1f1618f80bd03863cea388c1c3017a0c7c79d81c3017a0c6c18f87111e651ec62e4932a8e97159c0ce471183861c4426f80bd063e3bba388c6d30e223d8c3a5477f8a4e28e23a5c31f0e961c4405e851d1241)) (q (ReplayFast.packedGroup 6 0x3c744b741ef8dae24c407d89c281c301246c685630c6e0abc36b81ef1dda0b541ba80e10d22125c28390989f4b0f8c7b04ed99616227c50f4eab95ca2e3c7b28a80946b41ec2b18e65146707ac1c78f9c8f973b643e549799d6a224c0d081eb01f2074c4bc4925946a28ca3fcc9251d561fe461145b18c2e16c2175c61b05d53e7e18d90ae8f670f7c3d94769818e1da232bcda30cad2d460178b509b4715a46d1449d893a42123c7c6670cca464a144c4b70f1d068631b81a083ab0a240ea4f9d80c642748d94f4f864a2a5a492ca1f124a06ec52a47cb8f96279279ac47323e93aa643689da96cb3aa431e4a77803a02440298ea488333d3c79a411d94ee106405c811d16c93e5692980610f552bde05c8af6897318a43d084b923393e462b18e65095a182275dc66121aa3aea128c01f2462094426b4f87971e14945cd4ef1a49a2b4263dc96318f63bc411a8a1a98f731ec11a8bd797ae14745ec4b8b9fae2e2a7bdd05918fd31ee63d8c8286cb1e4c3dd83650bf13db6540852d137d318e6318a510a4228ea631c5230a5e318a7b1d17b01ce3f52074c6650c5203a49004f53821a0b327a6cb9115ca2a0494c8b589e8726b42948924903314945a1881913593b864ce852d12493836335866d04ed06c60d8834898c309a4706413d9dc214bc630411f823e04f2796c0f91bdd32062918c52948b2914292852d14ad29166408529148928d628e8a3497773d0c9218bba93bf3cb44f0852b13bd3cb6296852f1641291e7968a470a5628ea796c52d0a5e316a5c3cb870a5e27f277bcc870a5a29726a9c3a7088d315e77b8c570a4231da5e7cbdb0a562f3a5bbcc230a4a3052521cf2d14852cde3118d530fcd28065008b3718cd290e5bb8a429e87490c5224f2f93ea3ad47884b8d9fe23fa25c0cb81170a14ac5c64ec9973a14945c84b818a4e14945c049f593ea14a42978b84942f3b24296852b142d3ae675c8b8d0a5227da796c52d0a5628da795c333137d27d64fa852713f53c8e7918b810a5e27da791c52d0a5627d26e3d3091b8d3bf63258056941f4b342ef8531141d3b962f380a08f2f208c32880f90f4a06246d587969dc7159c6b645458932145428d8a410a8a4d5a770ca4d0a4228da630c52318c13b5e5f48527179d3b3e0a4807b1fa93b0e027917a9d7b10ec5a68d6a9d7712844124eb98a5a3b92751c23523e5206631b82af10313a6e5848527160532163168585190938b68b082f89b870c7c7d6496392c641d26d1c3a32639045607481149b3f1f7418d8368880f0134028818e84e3101c1384d87821204441da4d5b874a356a6b6c3b326391f5e31687a70ad61f5a474c235253223a42ef4d6b8d064832634c4a70a292ee65dc8c690a5632026b4c53123a5357e3308fac8b5b17942d64ccb8c9613fa1aac3551995356e2b383b9145528f651e801e9aa7042425e4d1595f20cac5844d05825a0be23bfc77f14ae14bc634477f8a521dfa642c4b50c5131663ac875a986b189430b8b1d05e92f7692987af0e721e946d5832b1f76451c15f4bbb8a5628e25dcc5250a4e31625d4c1e704ed2dde2978c5696d7126426b4b658602118453b4b378a5631fa598c4a11ad51c7638e821c95ef37bc8e88300951739e408b8b5102b240f253bc49b24f929063178661093618a251ec3451d4528ae31783f30fdd0bae31382eb09ad28a605e827c944f09dc48c827a9437147c2928be0942314bc2908a3e8b63188c2d884d682f305e49b24a0f8802367a39ad3510e6a0afa503c53d0a2a4bac78284151d812816317866109362d1c25e83af074e0e745a8803294073a8408480329403149c2928c5693df0cfc05d49e98a522c624ecc4a3104925f614688bc92af02341df492989be0c2245ec32311cd1e0e2968b748de70c7c2d94315945e02ae29486f280af015c0558c4d16fe2c7c5e38783188602dc3869124816f0ccc8fd9301249614c405b83148f071474379c4d9189102de0a48300815702ac02b80b71d1e02dc57089f326d6231407d84f112b502de5aa8af30c6e0abc9b488bd09e21bca055c0b701561e0c7478928924f149c5bc4783863a2dec58d83330f063a249b540ab81562f023b5cbbf0a4e2ee205bc76b016e494c3d191fb124e255c31b867892af494c3d28dab15c23d949b5936314fa03e40a482cc924f494c3d192470ed62d545798ba90c6e22dc34dc2d104461a6a473c6830009015e02b8bc716fe0ccc31d8c41124e310c47c872711cd249e28f8c4082e705cc9b548cb82024da202bc0571195248e341836c80af248c493897d00ae0ccc3199253080a1e942988dab268e052428b849112ae158c949863c92fb249c4918929a5262b82493c92316f62c6c199936b0f0602dc07c8149063a0622491cbc117762d54579863b055e3d942969369151614ac50180f924322ee247cc7c10cf1239e9a381490a4a454462448cb919618cc92987a323f6239c5ba88f5866619e2473ce8f11cb14b44f948cb977614b450148c98f7619e202bc8c91d1e015a3d6c5050f5923265ba851f16ed1dae8808b6522020ccc5d447118e223f82391c27b244a24622bcc5630e461c943b586a30eca15e42fe84290bc1231e3ba875720b923164f9852916f122f65018529177d22e64f9852316ed22d645a852f0a5230d245aca2b0a4e289a453c2b1209d) (q (ReplayFast.packedGroup 6 0x3ae47c38563101628cc4374375852e094a192c0a7000e137c5c0416797063dd2053c167014e18f431b864f0f4a49643d192470f963dac55343079dda14ac3b140a790da213c0b386370c7a0abc05383070d364da436d86370c9e1e8c92387a524b20c941ba469b82ce21b431e884f014e0c1c15786371122288a183c2af0c6e4da434d8eb4814f059c31e82af109e18dc003864f26d21e9492c84df060e0404053430794ba18dc32787a524b20c1a448c8cb183121b64278167000e137c523484f82ce18dc32787a524b22564448863c8ec7149463544eb98321494612449783a60ecc97081ff0025059e4368166867301dc039827c82cf001c272800709be059c31b864f0f4a496419c852516123dac55143398c6e193c3d29259153e3dac582416792b2001c24b84df09d63e9c2a486370c9e1e943d587a324b21d8c8fd884f067214b40b38678867318dc32787a323f61eac34e8a19115622a45fc8fef0cf2267c72f85f706760ce429180d10479213e6ac884e89d7001c272864b000e256424b84df09d63ef405e86610d0a3eb2275c637160a0abc4459368892f001c24b84e509d5125e00384e5000e137c4ac86370c9e1e943c38497146a25e224bcc15092e304a4bdc5631cca28cc74949798a4a308a4acc00709ca21b400384df1237246c292852b180d246e89d8c12909b3dec82c884c919f204446749178c96175a483ca6f0a4a29ca433c5271791219657a852515f121764f489dc909f217442788e10906305a42ec4831441213e2418b0c8ff3178c97c92368d8b33ac36244978c6e19343d2878724b228d42928496840b126c8858300800f001c10287e996de12545b04205800e08144c086370c9a1e8c92387a524b225cc19283750c79081600382050c6e19343d192470f4a496431e832d06e91f2e1ba8f6b1e9d0d4e1a18e30814f029c64342058c6e19343d29259000e08145538f6b0c79081600386370c9a1eac3a887a524b20d4c31e8e630dae3b4c60c80f903d623fc0e9838f075a30341028bfe86a718dc32687a524b230ac183c63d014f07dc7694007800e029c0f78958814f029c00381ef15be29ec32987a524b243fc5a940a783de029c0038adf13e203ec9b58b52814f029c0f7c29b1ef9029e00380a716da194c3d191fb0f561a743d2925910ce219456f91ff1efa4b3414281a50bee0a7422786c106d60cf49a881eb060d029e3f48ade800f07bc00380a710da0d4a34dc1eb01f2074a1a9c91b0a5e0d4c296897a86a725e44a141ef90da001c34d86370c9a1e9492c81ef06a51a6e00380a70d36136431b864d0f4a49643e5889f1fad1f2e50c8e6313b51a6e7d386370c9a1eac34e87630f4a4964325830b09061a6c3fe8f45113e28747388a148d37288444f8b0c81fb159c757400781fa001c8ff43758c6e1a6c76940fd90da03f21a9cfcf14d103f607e91ff06662bc207ec0fd0c6e19343d292591cc643348ff40fd89b203f4325830b0c6e19343d787390f4a496414d834f06a60c940dd837515f23dac549437585360d4c0dd834f064a0dd457c43cb88e622021bac6d701f20c7c42e8f0081fb136407e43078c960c2c18f85e51efa0a3478c91c304ed0816033847307d503f632580a70c6e19343d5869d0ec61e9492c848301fa2c245868e9b1ab239c458040fd86163dac36b8ed301f207ac0e98f390cc22d446f783ad090a2cc434281310c7e081455184751539029e07e80a706ea3b8431b864d0f5e1ce43d29259120e238c14d86d70796279a053c0fd0c6e19343d287771d260dd405381f7060d029e07e80a70c6e19343d287771d2607dc3d7873905360f2c75440a786ea18dc32687a50eee3a4c05381f7160a21c42708efc8ac30ff42ec40fd90da03f21bac4d9014d03f605380fd09b2241a07ec6370c9a1e943bb886f071e3a4c0f585630f0e49647d58f9d03ee2c0c295884f09b62c12053c0a701fa3d0c93689170a52253207ec64b0616029c31b864d0f4a49643bb837510da045c76c8fd90ac6158468d81b7160a03f480d43758c960c2c05383750f961fe463f47cb8c960c2c93687cb18ff443440cc4db0bb10dd631b864d0f4a49643bb8ed90ac615842948fd881c32f2423a8bd8814f192c18580a706ea03847f243758c6e19343d787390f4a1e1c40c8eeb24da0dd44964819935a40c42a8926e86eb49b451a894d0a4e251a070c0a70c6e19343d2877709b620641ba8e9301c214944cd48198c6e19343d7873905360d4c0dd8fe1103231fa7f0c64d0f4a1e1c9368a351fd1029e31b864d0f4a1ddc325830b1fc2029c7f2cefd0bb209827f0c97f1a36250a053c4db0c6e19343d2877724b23eac3c380a7120f241c60a4fd99846346c58440a7946a029a7ebc52d160907be7b581ee9e8b276c5848943160206dc8984a95822204243f3469183a63744088810911e21f9a1bac6370c9a1ebc39c87a51b560dd43488a951e8a2fa27e9d2bf0f9e01f2053c5630c6e029c74d484f8ac6029c4278b029f573eac5528f6b16153eae7498fa983ee07cc5344f1d8a4a4d82776cc5b0a4e320a751c4771569270e54f8c1709a22eb2498c525180d241e31b864d0f4a49644bf8e6316151a467518325120e2b42070c6370c9a1e8c92387a50f0e36ac92c877710de3a4c0708a6f1e3a2bd224bcc15153e3b5458243759272) (ReplayFast.packedGroup 6 0x6845368b2520161d3c7d88b2913270eb43a841a18f8e257431e874f03420eb43a889f7201a29d20d0c5270341257609080070c96137c18481df002a0c8c6a48f050a621012470c683212d1f1e5c687298242001c1f5c683063a425a0d0ca3b163104860908f230242029c0d08637055e193c3d2925907d61a0c3e388e10a5e1ca47bf86611f5e2ac2470c1210f8e029c1f586830c6e193c3d292590c5a272418d85e524b61ca23e3c3eb0c6e193c3d2925903420abc05388e10c5a14ac1ea8f7f0cc24d044e343eb82423b420d0c9df024304841d6875109b218b43258b67033a188c30e86171e6e13d41f5828d13ea194c3d5869d0f4a4964788895d132a1d3c3e38993034228e24cac7c7132925764ae81a114ae1d3c52c49f78e9e2d123a8c5c91fb90fae27a83091e31048632987ab0ea22d9c2f280a70636192c74c83b91492470c1c784d9090a048445a847707d6131c11482272259048609086530f4647ec3d2878716ce1794053831b0c963a641dc8a49046213646358a0f13ed048626c89f509b222d43258b671902179474c86530f4a1eac3a89259071e18dc7698473024237ea5b3c4d916ce320626c8f1096cf194c3d2925919022d9c4e6852f156932067b589f4947729cc87a8b24823b093408e49f78d36317a4f0c54b0bed265631e8a3b1712227c4ca49c993c227247b589f698ff07c475a4c6188da49ca603cb6715692ffe2fb8ffb1d4524f61238a48927724ec0f6893c97f33f3c546849515392f665ec8fcf092a2a7a5eccfcf151d2bd65d58ffb1519270e32987a323f61eac34e87a50f0e2bd44e148df8afe237c3f345918bae16425ddc68324b52cfe0d18b3e88bf4b9422f4a47977607b45234b959a66144c03e48df816202a405988df06f126c66428dee935f1f9c42a41e983d218a21f9c07700e602a480441e983d20fca4aec9b1135e1d3c4ae4b6f85362dba463c8c71d252e461d187f8971748946a34b8586ee39647654b35966a2afa5c1c74f17d92de60268c6096df0a5c5544b6d81f2004a3a7d1f90e9e120a009cde700252d9e2948527138d2d96876907f02723c825b0ca630a5232aa5adcc8f0a5a298a5a9c9d50a522b5a59bca5f0a523292597d1c11f4a46e24c8ca610a5e31c21c8c68d21a63b6a012c39100491e8666387a10ae126164c88984961b0f543944af78bee40bc29c49c39386306257acffb151e42cc5614af18bee1b1623686c4957b2bc42968523157924c64988c0295e3272428f89ca95db14945f44ae7976214945d64adf8a562f6252dd35d270906de0db8adf0376296a56fc983036e2892553c92b0a5226ca204cc511872102462148b188ce02ea404caa7125519f633e88b11d99111675684448d1b3d7c8cc8af70d19128e251880894934b8c13b439195be0e4464446398c7231f42918a4895cb4334195832d16b10e461c8839518dd2b7e1c9839518b9229641b8235114911d68f78474836f06dc0da8c26954f26cc0dc89829547148c2948c5e94f711cc60449d9936a4bfc23784d68fa716c44ec4415966210543e94a5d9ec2443409c909e946b3df478b4a3387ea135a4ebc6610cca007c92289d6946317642054a1d9c3e200250cc5ed239927a64f48b7293b717644ed4a1583260654176928d0da1284621d8879227d254e26289528b3f3a5c017841c8983167c260467d8cfa04ec09c900693b3338c4ec803293f70f6c05d446b87b611aa4fcd1191ee604e485449f188b2123223acc3908ea3122458c8b11dd126164c28475130d264623b8473132127a623a8b78882b105405d43e587ca3c9a4edc98100ad0f968b583e522dd093e8938fdb049e45724ebc4470835000601c8037000126068e38f6107ce46e2454caed11524bf47ae4979876612124acc5e30141232e7b091c707ca4702455c47308ee2e1231cc52d0c7122a694883e11ead224610e82f486930db41b392f5069121b63f38c58909f0ee40888dee8fd323c41d98b368f971d3c32740138026074a3b1c5270a4214bc525401391e20ecc2f1914d1d4a013400992e1012a02bc06a8e8324711ca65088c8114611b6e4e4852f15610a8e151852d0a462cba362c7770f0e21bc8029098840b126c102837f0a351a6e2918728872f3d1c3ac43299c4a090c3f74325a36e018a0fcc8391ad2347a086cc07072e304a081d14f1f2e4d92053c0a702061fa2003c0a702062dbc92987ab0d3a001c7fd8a86800f040c003921901f22d92003c10d0206029c0038b890a5613c45c8410d814e040c00384df1d91041e2af8d568207001c2728102820b2a042928a8282070ca419280a70ca61e9492c81070206041429286c4820b2b949a88b588207029c1928329020e3ae40038105171614040b486530f4a36ac92c81330206149457481f11505040e5408b6715ca2d647a681f905624d9411a831301ba040a082cb8b1d720c7c0498fb91c6e04340ff81fd020a00ca086ceb90ca61eac34e8fbf0fc5041e05386530f4a496400383b3021a041c0f5869b15d227ec679852301f237bc5ca469b8a5214744eb89f9021f3cb4679410791e2074c6e88107021e1f9a086c3b3021a074c6f781eb0d361474362cae926a22d7234dcae726a22d6a194c69b014e001c26f8f871d56158c78e880a8207040c19486c48d370c94053800709be194c3d287870eee)))) (q (q (ReplayFast.packedGroup 6 0x452c79f90ff059907e61a88121013a192c34284b9013a0d440fc914b23fe0cac79c41f982420d44003809d093e2d44467884f0fce126c33086530f4647ec3d5869d0f4a1e1c92c875b07020ab46f780f905863a6c0fc82d28973179418f85d71155127e3258351013a0484342849f063e357c62a449f9386194c3d5852b18661a745ff893083f3127c0fc87f717fa12545e1449f8c7a4dac5da8bc51e6a2a5a1a8c4d909c2048404e864b06a2179474c85e5063e48d427290d10f8e063a1a8c9c30a56147c1a88fff092a2f2a1a8c52b0ca61e8c8fd87ab0d3a1e943c384a115ea0d440fc90b318190cc6025893c8243291c26d8121013a127c32586530f4647ec3d5869d116a3c547a88a3523fe1dfc738865d1a3e267c14f83310a062354425449f8242194c3d5869d0fee22d2201caa312490e7e186849e86a32ae45e88b2917ba302a169cffb14d903a63248f8906a10276003809d08060c7425c85670ea2172416987b10c8e459494b845f20d20e7c316875901d217c225cc09d09b612e229fc623152a12f2102c519040912e604e84e109710ec66df8e2c840b0ec41cf820489730c1c0f68bb8893f188c30e86a08807027426d8ed109c202721c0c3b9074a21b2173c31d1faa063c0849268840b1d643eb414785f6051a0f4c0090689027604e81a1851a3df2090c4d9148d027600382050ace027418e81210bca09dc13f819d1132023426083a513521d64201875a8243027418e864b03d204847f98e988243001c102809d03420484467823883d3027400382050342048432588cf04723a64332866b252e0c7432385670c5a0da416b833f05ba07a211cc3b9074a191c2b3875914823d7c11c8d5b252e117a090c31d0c8e159c316801520d2239c16b833f05ba4a5c090866503d307a461d849f0a7d068604e831d0c960b9c74c866b06da02743258007040a0b9c74c87fd0cca0c742b3862d002a239c0d082d7067e30ec901903f0f4e49a2173c205013a001c2b3862d0b0e0c7432386ff06c60db43318381031e0b9c8d043819d02013c6ae83bd07020df493a42e7a46a3b7c18e8647031e3f5408584b9233a01d493487cf094e0b9c1be8515266617122c3c09d0c5a001c1028647114248d418e801511ce068481f82d721a24a7c0c7804f1a75027600382050ace02742f2831b04ee09fc0ce88991b02013c05784c1074a3e0c3ac8d5d1d5e1a2c00f44c19dbe091a04ec09d0c9622d43298a350f560a5c34e87f7180d12fe08e8dee813b136404e41218d0618b433a8bbb223608e204eced1013a1a0c09084b58ce60db204eced1000e0bec102868302421994339809d1fba0da416b82dd000e30ec34186470ace18b425a93430982171225ac4bf0ab9117e15c8f0e813b045c76f809d0b0e091400189152066411c1148ecc82431a0c10285670b2648d40908b0c840b192c22f831d040a179425a420588be192c00382050b2a0c742eb88cf0b220ee4491858f11be2d446498f3f22960b343198796924719941d283b90b0631622cac31d0d06005483488e705ae0b8416e92970bae22ac2ca85918b22188c6c384bc8b2b199431683b90b0607a222fc64b08be179418d84b58b2a09da22fc45f09be081222fc4b50ca61eac34e88b51e22117c1588fcf0c6624ec8ca8e71139922ae316858f0c3a19d225ac4d904090d2688d801e840b192c00384b5115608142eb8ccb063a04ac7f983489157081400388a18c961ff617d84fe8f8f175c74c804f22f916562eb9177048d12d61028ed0869330d42c742d19ec6228212ec12d06a108163258007040a19cc2eb868306d20db416e8378840b081448b8594840b001c3169235148e0c7400a88e7034240fc16b82e121a24a7c7618d3a83430bec49141478256051a090d1511f1e3e32070c31d0691001e09081a1000e12d432580e10f8e059c070864b02420684003831d096a1f1c2f2825d0a3223fc1d6820505a2194c0a487a51b56364c1188277051a131c45589e88f8f179431684df10ee1ca6184809a896b0384090872904ba001c18e82d10ca61e9492c8dab26ca03e40c48149096a149c5c4929914fd12d65ce929915050b465ab852716b90976571852715d1068607087291701038609081a101c20b443e3895d0bca446c31b864d0f46491c12e87fd0bca001c31f934b11fe0eb418e862d0c9609dc4d483790bae12d432291b691ff067454a88fe92bb31fc166c2cd1edd1f1e07088110242213c5a887e7093619841688007063a068432587c70bca18fc0ce9165075a0e942eb80330c6e191473f82770ffb0a3472f47c798fe1f1c546852715251f1e31b864d016e1e8a168c4d901c10b36293851d156503860d08637024218b43e385e501c2001c88d864f0f46491c12e8d6b18a9097600f832305a2026c9898c9b064d03860d081210f8e1ff431b864f0f4a36ac12e80f9059a05249a3864f0f4647ec3d5869d259a17dc070854b0a562f323fec1210cc217943168877000d1f1e0d086371e361f1c3a7cb350a561d3a3e3c121000e1a0c18e864b06921394184474f8a4a2ad21e5cac50a4a2b520d0c6370242001c31e87c703420fac32787ab0d3a0f2c592874f165239c43fe8b12879718dc09087c7000e068432787ab0d3a0fac31e83cb0ffa3ecc4fb43cb8c9e1eac34e83cb0bed06863e3895d0c7a) (q (ReplayFast.packedGroup 6 0x26862f2801b03fe024468642d38c921d641698032932b17940ff83b91d31264e2f2856b03fa164a4aec66100c9228632488a0925f24bc62048ff876623fa49ec2bb198524ee32687ab0d3a2bda419c8330ad635b2419cda310662682498c49b126124de92987a50f0e36ac066853111d124d61d987f8926319843178f0d1ee124962bf853e9247445c81f45eb8bc617aa48fc3a3076e1d6248ac5d526d923ee15285d9228123d6646810114c1237e6478525195523560fb81f314d5165662a8fcd1ece179c04981f70b2a1e22467c5631b2d064669681911a89208e4118abf0a5a2732460c1f303ee241a458c1f703e629c2222c445090922ae0f981f7125922a6389870d0d464c0412c8ecf26c5228615d917e913f093424e46319f82107225ac66b09690d9e088863109790cfe18e833f06cd226e654852718e1226623b8d2c910b0e54590484b9692149459c410b863a042a41fc46d1db91d8e0f38a4888071d8c2014831926a149449b48238a4a2da2362cfbd0d89127e11a849f25311f5e03b807304f50f066aa89a922f100ae03a807700e6498413e4017802e00ac1e0918a8f2349646d58710811f023c460477f81260c7c90c87d703150eae04783aa8ea3051405347198de2063a362ce751821170e33c87910d8a1eea0a2c1870c9615cc38c81450c5e1d442f385c309da1dfa2e1c719030e1d4432987a50eee486407c8823071e21bc31e81f70b85208e0c381450e321d4495f91b308ae136c40087fd905a4b0c3f147e588723af23bfca311ad51d463a88653071e1e943bb886f010e15ea3a8c145055203e432987510f4a18cc3f281870e320c743bf47e58c7a23bc4118a968faf039c86846a18e3a20ea0a2c1870e321a840498fd5269a05123d8ce7921a23a920a2c1870e321a8404985e724323f54073831d0c9615cc0a287b08f8f4cb4051895f00f9051690c809304920d2c0b481448f63458c08c801b232505160a285d90f2f0fec1fe92be828b04cc0a2910d235e3fb40cb889b006e3d82350c6a10ea30c8c8ff46a18ea2061c3508719063a194c3bfc7a50eee21bc1c787ab0d3a1e1c84c85f70bf21004236828d088219ac1b4410b821641ba3a8c3eb030d1c6602481eb116e1c6238ec03115111c6602481eb10d11c469b28e8926c51bfe669916283931c640e48188830706ac0c146db893604f2350c63d1eca0f2a0c3c187014d0d4626c82a2830f494c34d818706361eac1a885e700c11a6e936863c830f061c92987a323f61e94319852d0a46197434d85631cca0e3c35088f51eda20c453246a1a4a61e943bb8d1b14cd1a6e54b8acd150e02dc562465da4a61e943bb8f650c7a158c7498633123d061e92987a50eee15cc0c38e930c7a3d944e9459181a234f21a8c59106a22b8c31b811d03d6482c2b1863c86a314bc1a8459588da1f922c8c11d03d622da1a8c11d03d6494c3d287770af60e4c45b89df13ba13b478841038f4a1ebc92c8dab0e72040a08ec351000e047478943318662464a1a8d26d19020d422c3c71d21ad15e65a189ad14aa227c5cd45338db614ac29689c6882b00ac20a44a38c56128a22fc56f08bd140e28e869a88c31184388428982120a22054c0a91b3d127e0fd857886bf204450242cd85a209bc6b5411d823a13641a8411d800e136452140498092001c92987a50eee04741af82cd093e149c281449fa4a61e943bb92931a362fb2166d2530f4647ec3d5869d059a0f264f092cc859b494c3d191fb0f561a743d292590c6623ec6338ca317d219e43fb81ed26ca28042908d8f188a328407c8a05192104f68348a071161047608e82cd000e3c4a08ec049000e127c1e4811d24da04f2281d29303ee0e467498bd2823b126c276811d072212fa25cc56310ea399224fc049000e13c41e4d26d1485012624f92530f4a1eac3bb87870d3a0d7c31e886f1d2601245c684ab09722c9406685331ce20f2484c44b9a4a61e943bb886f0f0e158c3d5869d10e90d7e1cf835e893f0d7c0038b270b220e7e18d88e086bf0e7c24f84b924a61e943bb81f706be15ec07c8f5a8973127c7e78a6d09b2149c539449f873e127c7b284b8893f3f3c24f439f800e494c3d29259073e161c32e800709b2140a2c3c39f0a0616542768b2721ea2c6a281d2530f4a49642c3439f873e2b0455b84d90a05197687f8ed68b2b2c9c2c8c5271685161e5e790ff164e14ac59945038a4e2b42260c83f20e112e6936849f94de14ac536439f8a562ada1a8d26d13bd0b369368f10840b11b478240fd940249b45c6409d9ba637e41128cf0810f07dc31e40078c96001c04e8121040a021c2b3887b033a0e941f9875901fa48cc04d40878242159c102819d0bca1ec404e80bd1dbe464c02784c1149209dc04382aa84730c7c6af4205840a0b3409082051326194c3d29259013a001c1a8864b061a0a9411c42cd8ca61e9492c84d9059908e62b384990c8e20445208239055a13644a984bd090a03e4454888486a3137c10242ff8b560baa102c09d17b214ac5fc41f98f9e31a2090c12103f20bfc18f8205075a3f2447f420582420bfc18f85e503f20274003862d0c9608140ce83f30c2e15ac274839f025a091c3f3808d04f90bfe0fc84db013a0d4424f8bb9052e0bfa102c1f906a20484003820518a9127e5dc91bb22790b4e0968cb8859b) (ReplayFast.packedGroup 6 0x1e6c38292590dee1ce412c8f7f058e08bc7e18537056a04ec0cb8cef0a4a0852106c20d1f4e0c6c0f48823262a0bde5218f6884974c541588823209e3da2106c20d017a208a106c249064107a618e8270838f2c142928b08833f0d345368378833b01c45c241638eb20bda045c40b033a022c0fe82468117067408582cf0d6a199c33086210c3a185430f85e50dfe0ea41d191dd011609fc1a28d7d02c5022e4d486dd00ba01dc33084210012022c21d825f003e055437e8327089603441418163041a139c37d870906ee1a1c0cf871e833b187443e86670cc2042c2f2819d04fa388c0f48698833b17940ce858b0882257c0b141b9942a1b620d9c00b0fe106769a18162821718b418f809301b248642d980e70216483c11c85eb2246445c05c89d7048e271a085d219063e16cc073807501b2024c085819d0cc6486418f85b301ce01d4049862d03661d041d18e3723663f046ba8e408367486418f85b301ce03643f181b90fc60c7c2d9819d0cc603643168b95236d06763319219063e16cc07380750c5a186430d861710fa06cc32b819d0caa0ea441285d680fb01f40e38514837333fc93441b38366486418f85b301ce01d40498741074638dc8d98d7524d106ce90c831f0b66039c03a80d90126042e031882d0e8233fc71b926881b3042c0d9858b257e46cc22b81fd20d218b4049831f0bca48642d980e70e8238dc1c2879724d236fc89180ad03564d0c22283f908ca077c3108a870e12036417c410b836641a43168093063e179403188ff243216cc07381b902161f9c2c983a907462d340198d6b00ca07942eb8ebb24d228446ba844283730c7c049877f1326270a0d9d0691b460c7c4d6921901ce16ca08fc11f17e5055e90c80f926ca1c3492c93010e66055c673411f969e047c617832b0a0e0a3412593511b0a4c9c92c823102921ccc1d38ca9036631c40dc882d081d092e283811f185e06e4125840f85322b6a125c11f185e0cac1258ce71b561ccc1d38ca90a0e07ac14687e3081e31c2125c1eb0a0e08c41258adb0372018c23f4507823e30bc195834f0e6a1ccc6d58ce7046207ac0dc847f00c62b6c11a8cb088ff31c444d840f8a5623521d3c11f185e0cac92489b909be1c520d9c521036506e608f8c2f06562d3c530837b1372103c9b290430e1a06e498083a71951103e26f88f487570cac04983ab0e6649646d593651c124d8a1d5c2bf051a16cc3f181491f310e9e9b18149029a06ce8a88c9c82a3179c23f83ab1fa5047e5f98151074e1794316831b023e1b2c530411f8366323408f8ba5066605441d385e50c5a243c2f68d071ad6226c65489e1113106ce0a883a70bca18b418d851f193a2eec0d943a7995a32c42b1811f174a0adc31d83330cf21eec6d587870f3e426424884010a0e327428d814926c62d3a0a8cadb023e2e946588bf30c76054208fc3a70d0632a45f98871023e2d3c2c3840f0646215c56d88a902924c9c0f587e3113522a67a9871490af0ac434fc1f11efe0a5c4544587874e0d7408f82fb0b0d0e9e08f887105f60c741b683a719521a7c27a87158a4a323234fcca9189e175c23b8e451c86471c50e920f09090e9e272811f969e23a4646811f03671494654411f874e2fcc9b287150d3e06cc64e83a71372192429d84e1189e215c033811e836706cc474c3a709b2248c56d8ca917e62d3c9b2870d260247ec38987650a3a3274658823511d214c4709492389b232a41d38bf310e22d3c9b287130eba243c28e889b193a27846568d1b19610e9e4918ca9074e226628e8c9c874f248c44d80f9254a32346f7838f124632a41d983a7195a313c44c8cb092474a9446ac4d9191921c64c88bf3196221c456d8a43169d21c65308b4f19620c6c2f388710bda391c365487197e60bec4dc80fb26ca1c4c3ae8d1b195a18b4365c5290a4632a45dd8c9c8cb717448e641b38a3e323206cc53105ba0b8c341831d05fa239c78280d71a92196c2ec82491f5a08e436c801f250a28541238cfd2026036495984210dde1b2c02181b28dff18b42c986650c51021e043887111a91abe2ad84070d5e248c10346af8dfe080a1b9c37308521a1c357808081ef188c31280f6952f006c9094469814611a42ae4a95880e0802546d32501ae110a544ca89245e07dc53c4369a5ea0da2544d22f15b12a1e330816326764cb46ae8d21003d2a0e3258b91000d29fe0f587f894eb37440f58fba94df0abc196904494db1c3c2f94a5983d6012252bc2951469291e0fb89e894870a5c51a4a3b8bf610942ed415182a20ccc3dc4a3985363c0a51ac1f10d73094c35c90fe90b30a6c14b8aa48e8307fc0fe80328003000403443e180be01c422892e887370f84359874125ce0dc4188839b0b2e2162502cfa9161607c45524a038b8e45924fbc055009e464a434c8b710d127d65c98525173d27a614d87349027204c94149e1812638dc24d849725c2280a35ec6831b6512062408d528ab324fc11a897484e7013435e8df704e615623bdc42d24360c42211c44b08461dea39ec3110e8e1ac46a681f30e79277e02c805f1eb1048609089d3876648da4e4d2a9127d08ce11985c4922745ac22a9170914b229448949c79a6620b24ccc31f1df122564cc90bf1332225480849c38bca464a420c75900662104167893c935b45dc01981ff0cad))) (q (ReplayFast.packedGroup 6 0x7ec18e8598811f2d642928b5c811b02347e6806503e202940478fb6814b019412480a500c20c74469824118f6048a052cfcd00ca07c4030831d049202947db88d318f64a5c6da40a59f9a01940f8808f9f7604a2046cc5500ca178c7b3884d025201f614b81f30e15019607e807d1f6e023403080c300ca0364138884c80fb0184052808d0186019428c808f0c2219a408682fb0ffa024c2f3831d054216cc8b1815900fa104498c410d8126179c18e833f258a36e43ee408f8a320184052808d0cc2030c032809301b20c7404786230c4a185c1929225048e20b47ea807d02b6101c1948ec6811f030c6dc8061011a019406185e70126029433081a10a32061c06c80fd021a104c250864916621edc19287dd011e20b44d487c92399068617d8d251331043628c80a500ca030c0468061021a186431384a903421f8c10687dc8343030c032806123661984046880f03b208343ee882c821b146486087dd0f4e3de441640a581fa0234052814513ea18ec3cc8333021a05243dc9346821b01840618065011a0c742d940a5811a0184061806501b203f483e8f870c6619343d28dab014a04165768bda814b0c74086934680cb03f4052806503423a3c08241a180ca03f4052808d03420bec41889070ca64dac3d587a301fe1a748fd83c9157d0686483808d00c203f405292530f4a36ac92c8065063a1c4419181a106c507f634085d30cbd03f607e80c3011a1a043158061063a258c33086bf1de201941e589070562230482640fd80c2030c046895d01b2165442640c3811a1d3c62a866100c20c7406186811f5a2804183828720322e32061cfe303fa1e9492c8287171a29649a8408d81860a1c04680c303fa03f43d241fd8ca63f8a0c6c18d046239f207ed2591fc62e349a881eb000e03f2061c08d03fa092c29280c310961e64158821303ee413464741fd84960234061821304da084c29281fd24da2c120fec0610fc60a340fe424b811a030c109824b19561e6480c884a84970234061824b1762304c1098b09184a4b54258936a84e349b47e6424b811a030c109824b24da2192125c24b018509b60f588688497018418f925306561e943d78dab0e7216cc136834e84270184085907d04262fa41258b4284db0a340a483171059092e030888b26d5084e2928061021641f490c8bdb01f24dac59941fd898e07a62a8924e83bb4d94386930105620c7c0318231063204360a485b2818702340528065092a44f2052cac70a4a2b5a046c08d227a241c3a78065018607ac4608ef10bc6473c7d180a4818727a4032408d80c207a40468519021a042c2ad871d018600cc18f840681870184046810b0a32043438e81eb018618ac00d81d903ba20b414687b71f0e0cd4764410d8cc218ac2f3831f0219030e030808d0cc218ac2f3831f0186043603187e30b661c3c67f9317151a144c32083248187018428c810b063e1c742ad80c3080e00ca061c0610592030c0f5810d14b6179c08581d9105a0a340fe8b77184a18ec2e141fd99be18f48398b42821b219451c8ae6818718ec292810d05922b942f380c30b863062061c2c901850436030810b063e2ddc5ed83ab1665030e14d852515ca4dc439b869d0bfe152c85b408d821a28042f281fd170202346a58bb90426092c061408d83fa2e040868a01056a1984030851904da09c42f8808d0706128a138c27100c109b60fe8b8100c209b4138c87f0a6209c2136c1fd021a280415a80610a3217c4136808d811a0ef2136c61b0cc218ac39f41fd821a280415a80610a32190c14381fd0c4a0aec046827d04da2e3213ec66100c2370c2f286590b1909b628c82b5006619840308dc303f20df4298826d03d6162c9a8870d23f6347c2dd8bb884db179432c858e811b0c7c04681ff138507f63158643056a0c7c13e815b03fa09b44d742b5932645dc2e68ede83fb07f40ff89ae84fb190c18f862b04fa07f4284838b10a909f631586430bca198413e8fa11a7617348bb84a7237d09f618f801b04db02344e1410d84fa2e3415a8ae703ee4d440e18713021a1a7413642b5948e0a1a13ecb8d03ee09f48308306850f0a1c56f8bcc850f1494433427d83ee1804301828684e342dc48d426d8a4a149c2a58daf1805092e199832d15cd0836598806083d31b144b1806118aa04a4195810b109a0c7c04985e71ece07a4118827d03d641ca0f4c5631106180c25741878f8e1ff2094ca1b17ad029656985251585019654785251525018610681e91b8e061c0528eef0cc23b447b480611f4e01944118813204101861068eb91c5204a441180bd1da2083475c8e290252208c2f381e91b8e3da403087be82531f0439c820d02523ae20f4c24b1da2178c13680a5262a3bbc33088d303d2019417b882284db083475c826d06664c52136c20d1d7218ec33c820d1d721ef49b791f8849708341258fa7041a3ae4138832d1da2178c51c8e6f03d6473c522424b814e0292106c20d014a09b410680a5056a092c6e342b5841a02947688eef0c5a3ee42b38f7d052e208c43e83970f4d09b652281ed1ed1092e9368270841b09b41068dc7049609c2136c20d1b8e3bbc3308ed100ca3e9c7b4907303ee09c2106ceef0cc2083476885e311a63e9c7dc82b5148a09b473742b58bc6190c31586611a96159c48f8fea842b07c414a87930f2a) (q (ReplayFast.packedGroup 6 0x6fc37486a900874aac793403d804245a401b8fdb21e205fc8658193030a003c0b48549001a07cc6ef8de11e4e00f406381bf0dd21aa403483df102e1164244843d0aad008601b8fdb21e205fc8658193030a012c0b4800f03e6008421d80811e4e15240068ddf1bc2031c0df86eb0086449c114915f0d76155a021c7b50876377c6f085a304c609cc8af915d12263c22010c0371fb643c40bf90cb032601b40b4800f0a9200348b780cf037e1ba437686a90e8600848b5805f089a32fc79383e5244e010c148912716f2457a010cf27006e3f6c878817f2196064c0078549001a05a48b780cf037e1bb43a186e90d5206140f98de10042489c893879d1cba010c5bc90e107de34aa021c421086e071c23e402186fa00dc7ed817f030a0f7c8b984bb233a087c2d98020806f003c0219169006e432c07384e5199d02fe05f800d1d16045435591710dd6230a040c3ed1cd900de8788f27006e02fc021916900f6003c0b48549001a0524595818b0dd21b9c33686a925ae1ac4745808107be1084094800f001a155467d91710282420407183028253157426283e48087010c05f8f268087003c094908100860e3c0b48549001a07cc793872f22de43c43aa86e90dce1aa43588e8b0102205c8b9842108b24dfa094c00f02d215240068141099245c479390f1033206fc37486a902b23a2a08cce8b017e1be208ac0cf001a00dc74586a70d561ac437580811cae2cac21081a0821b244c680400f801e0182072c98522dd00860f9912704520452007c4db01ca45bc08684df01ca45bc25d916902b612ac00689871e4e00f495586a50d4e4a2c34b8021073245ac00784c5099a45c429a93072101043625d842b22d1039607284db0909039621084ab097645a479381f321e2031c072810d13e2205a086c0c7007a003403486a50d4e4a2c34b8021073245ac00784cd0ee64202072c03d001a0f7c1f8806922d61a9c34b802081bf136408b400d801a43c204bcfc50d4101fe26683e4801b3c9c65b84cd021a45c409d9037196e0394063813322d604a48658097001a045c25584bb060245a440b803d06e2044c126804b1fb605b41b986b7085a45b4210841722dd00360d6816922e2066407280c7199e205c8b491672196244c8b580591bbe378426184cf00fe3f6c8db800c812f04a40868097027640dc65b80e50266377c6f080df0c92130c87381191fb601cc02588250fce40ec26d84dd0d42245208cd0cb122645ac8b880c702da00dc07281f3199e05648b48d0106e61d1c08c916c82530434489813b206e32dc07280c70266069c7058fdb274645ac0728037025245b4667815922d224342148d7a8253069c07281f3199e05648b48d010e8e04663588753102a45ba04bc10d027640dc65b80e5026607cc6ef8de10c4e186c04b8fdb02520ba415c8ccf22d20564266916b1226046486580751b7e35840d38d65082a2054123883b22de093c0224119a2e20664063816d023104a604b8fdb021a45c40cc813b206e32dc07280c7026626d489484cd219645ac489816d025204660c8807fa2ce00dc035805903e634043a392e70d624ba403f828504920456153915e812f189430d810d22e2066409d9037196e03940638059026607cc6ef8de1009604640d681a7219604bc2668163012e1cc408a8dd10976136c26e881700ad058e489916b00da459c025807302d200340f2803306de058c1e692e725d20a148af825f0489058e1ef83e5102e10ec8ea400da2d601b48ae8f9b0f524e84360800f001a4b9c380823b079a09241f287b5102d04660258073021a32dc072813301be0ba415c8163099a459c08c836f22d6244c25d8817079a4b9c9d0824722b907ce6ae9174838f112c8b641a1a19640548b6419d8a9e43c20c8cccf22d1061e0bb8d190711056e1f38f2682b313340728129999e205a086c4c9196d0416262917081bf43c47938cb7027625ac81b40a59a8234fc33a408f8126179c27d84810efe2482032c56301261e24236819080c3023c03280610842029457382950bf2085443240a5814a019406f832b01fb444431e40df80ca0a5403282350656030c3018f80814b019406f8a430149037e03084ea814b01840e3408f80ca018448d8307050e295c5c6408d846a030a030c0611f9e0192030c08f1096023c5c68061063a023433088d30bc6029404780650c7a037c292807d1685037e03e8b32814b2194047c08d0cc2018418e808f0c5a02943cc86810d7e0a1a052c08f014a237c5218064814b018404686610c5a0c7403286810d7e290c183408f811e0292061c313095e1c9c30088f8814b02940328a43020902968368ca2811f018418e808d0cc2023c46980650f32229c46f408f80ca07ec04787991fbe237a047c06503f6023c1838fdf050d023e33580a50186037c03281fb20ae0a5c385808e81bf01947648f6b01b31c4c34e9020818701940fd82fd11de1e4c06187130eba3a4c2bd80d91916320c2e587e1187d03662928395194e172c62340c380c20c74160860306c902962108065049219ac0fd808d0a02165c70287750efa1d5c38b8203014a030c0fe80fd01b21fec16082c707ea0fec06f82b3228a450c4ef8839008e067207ecf6b00c9036603284d1011d030e03281fb05fa4d4476a808e814b019405282fd1daa3b22052c06100ca) (ReplayFast.packedGroup 6 0x504323815905820ab452092ec82b313745f7815b0ace04540f581410c8e0b041568a4117c214845e685e30766042c5498297107e131a0a0c4dd17de056c5ae86370c9a1e9492c815917d6159c0a0811482b313740ac415b81822fbc57c926d17d105665f78b8316b9054e27b8060828307ac7698af8825333c473983e31ccd04661868890822b3744003410d8c6619343d191fb0f561a741e4410589ba003a05dc14112aa04640a089550176253c08a84210766178c0828e99021a054c0ac894b0a3a04a20acc49b0a2e37bc7868e9c82a705040fa89548283137408a4119823204564a481150a56251a08ac00f084225244aa80bb0c66253c08289450c9a1eac34e81150d11030626e80608177192c31e80bb0ac60304405831b03d63e542f380488177255405d89428183255431980c1125904a626c894c8233046426d89448233194c3d5869d0fee251a08ac10b125a3fec2fb894308ee0c74470894c821b042c7e7892c820b251c2f18d590752254431a893b0c7903de028922281cb0ccc4b040df95320cac55440dd8c5a3ac2058c8ab0161033e544914880cb179c03240c59ada0ecc478853e8097012c073817f02250306775863c817f24c46e840bb892a2502031c31f0126063403140958c6a1f2c2cd4081889a1dea03fc2a5040602ec03f8297010101fe05d809500fe02fc40586011cbd02fe14d88b714d102ee502829b00fe131c50282a5017607a44cd40bb89c213942ec830d232d02c649c81f1129d027e27485d8812b21647be807e810344dc9c188fa80ff2dbc1018a89054a23ec89b830d09f60a941018b6f151244dc18688fb09ea018203bc4db00c1017e815904104523afa02dc7ef201d011e8d38f8b0452456a021c07300ee3f9c0018836807f0a9c25a403d89b600e62708060806f02c40d580f700650086279800f89c60182006d0f1001a0164793400d807a00dc8b7854f019e00e48b68453033201c40079037001a008465f816902d6432c01b916f019e00e48b6803d08a60664038800f206e00346b091f12101008602190810042133401b916b07ca00e48b6837725ce00dc415916e804300dc01f8fdb004245a40278073007a45bc2a780cf033214c401c800f206e00340f986e9037e07140b4816b05260254865915f04be09a4076816103f2407428a4043806e00f48b7854f019e066400681f30086457c02392d70dd24de2023c00f071240da021c00f206e036c01e803722de153c0678199001a0a4c0e286e925ae0c0a010c037007a45bc2a7803922da00340108f26806f010c01b916b102e01fa01bc047007245b401e8453033201c42668037210248ac02d805f065d01fe023803d033200e48b6805f267e0f82023c09f001e40dc0219169008e00e48b6800d0102420479384cd22d6205c03f4081801e40dc1c48f2724561aac96b86e9013e003c81b804322d2011c01e8199001a07cc034881707be1164246854901020712021c03d0332003c81b800d008602ec840838925ae1ba4060809f017d030601e80bb2102003c81b80db007245b4229819900e2003402f8e388177030486581a700ea07cc05d845d22e9030679380c7001e40dc02c8043007245b401e8453033201c4006850d12061b7c11b832f0dca02fe0de808186960a3c699915e8087003c81b816902ee360c7ed403da2e2131401e83e522e2010c0f9845b197900f601e9170807f003c81b8177007d017e0638f26807b13148b5803922da003c01e9036808713148b5803922da003c81b83df007b132448680bf210100e601c805f020900e60218fdb21e2003c81b8177007e00f48b48047001a00e42108f27102e046202fd0f10332010c7ed800f206e05dc01f8457018200340f983f1099a00dc84086cd030e1ac42a48081090d010e02f8433008502fe916838880bf010c878803907e24aca021d16f007a45a4006805f0d4a010a02fc03d22d24b049458ec5017e45aa01ec05f007a3f6a03fc40d00d100fe8b780c5001e40dc01f800d1e4e01fc8b684271cae046435983e525ae02fe262803722e101fe01e916f22d200343978f26806f003c81b800d099a00da02fc437009e0dfc0068e1100be37cc26f92b301c9017e1fd9172807b003c81b800d00be00f426284cd22e242040d1833724561aac7458f2680bf017c8b7842f007243c202fcf2700be45ac03f9081099245c4878800f206e05dc2a780be80ff1da4878405f88da0f9201ec4c522e20f7c0f9803d242e140402f8afd22dd017e0079037001a113c2669081033a2cfa01ec421085e10dc7ed803d00fe420201ec00f206e00340d183370d9a1ac438d90f080733c9c01e916b001e40dc06380390d4a1aac96086eb00be05a40bb8fdb11fa360c2889169102e043202fc45703e6122c00685490aaa06fc0cc91708073031c00790370072115c00681f300d20f7c244403d801e40dc00690cb01ba05ac0c98f270072031c02f86e90dce1aa4965806902a600f440b405fa2d63c9c063800f206e00e4865819302d6115c00681f3037e152424383df07ee01a48b486a525824a2c02f82791a0242040d789128103003c81b842108661c6c7ed405f83e6205201ec501242100de6bb908080434aac3b08422801f003c01084e501bd00860078549001a05a401b8fdb02fe43c48658193004245a401e916f019e))))) (q (q (q (ReplayFast.packedGroup 6 0xaec0b28073006618841c0839d06fa137c0f0c30d036f17640f081b682cb136415c82bb00a61f3c05e849909b6137425d818f02ca07e410692cf093a3f143ac420d85720aec02987cf0c4a192405e84bb031e151420141f9a326179c0de811d03f1014e15d82b90c4a02f424c887b09b202440298055075e013c4fb84dd037a063c346811d02ca07e623a88951e3d024605e84990bce0244178805123250786287873b26660baa0e8ccab18da31244678ca4838717644c041b78b9e28620a5c5d906f104661b18684815b0aec0f080eb24d1020e23a91c680b7012423a84852319009e0198fc90225008e26e8019004e00bc26f84d90ab61264317864902320c34450809b00b61684011811d036e4432011c0bd0d0a3b92001c1f9127a06ac0fe8547025a192415d82f91352074426e82cf0eb618bc01e84a5004e052c01180ad1262000c06e80828007360c4d4838f0cfa000c0c380bb038624e20a5c2bb025a0bcc32482f903f224f4167875b0c5e009c164820d1a4a1f746e480d30b0624c433e814a841b00f40fc893d13520b3c15d875b0c9202b44988046815b006405e820d076602b42c18a48841b00b486985e7144d07f60fc893d0356150c956414b8162052a08cc12d057600b43248118836f06dc40441f991a223ac15d802d004e00bc252801909d2345c316809b01ba0b4a0fac72106d907ce6978d310ce907a60eb891883cb130476a41d38a46269a0e3c05d23b507164fd85c4837f156c72841bd887212120d9d0ab204106be9b28140835b0a5c54d41a7a6a205020d0ce930c79067e2718186833b061c0ce84e3028106760c385490181061e0c389670a4e050426c852b12d1061e0c3896f12ea25cc0868141033a35644f58971080214e20cec975021a06744b487d90faa05e463a80cd23fe3df423d8471034a0a1428f823c833b25d426c819b821a05020c3c97524da02ea0bcc98d02f224cc14b80bb146a25920bcc19d02f21a0418d819f030e0bf472985ed1c923eb20c3c19b12b6067c05d819d0f761ef492c876d0906262c0d781868337256c0cd8964833f02ec0a38d1b03ee1df438b81ac82f325dc0bc81a1028d05e64bb829b0bf21e4c3cd92590e7202ec937819f063e25940bc891c833f067c0ce85c7131625dc14d85f90f261e1c41c840104b60c8c00f86591f59067e4bb829b034e17e43c9877724b202ec68d8147033e06be0f581ada6a225920cfc5e5163a067a0d3c977033a0a6c0d08147030e07ac05d873512c9068683981f7017506760ce8169131e1f7c3ed92531efa1eac3d187af23fe033414682850d3a47ec39c8323034a0f242fb898701a2113c4738cbf24de25da0cec98f0fbe1f6c48e815ba4a63df43d5852923fe0334142852f0d3a056c2fb419b86663f420ccd3650175064e0f580f903a6001a0c8c9d31d2a136c2eb418d863e42ba054c6830151061e2b38a02830b066c8f5417791e2125a015c31f005502b633089b0815302b4054416d98020a645574161a6a221440f5855f0229056692987ab0d3a47fc6b88f7d0bee14a40ac415b81a2113c0d94101828e05840808b7302b62dfc00392530f4a49640c34101828e05dc0b6817713e62dfc2eb92530ace1e9492c810103d604543c1410193e60b1c0808b750766043c45c416190d605840c2883316ea05dc472418596e614ac26f8b7482c305845bf83090c66193c3d29259030a001c0c3c1eb26a22d520c2c95b030a042c0628a7d16ea07c4779418592b627cc07d9053058e045c0f58ee3024105860c2816082ef042c53e817716a906165aa816d021629f40bbca4316f905b64f988c50a5a13bc5ba416196e6056e2718926828f05b40a3800f1899051e319816116f605b461e815b17f62c6c5e0936b047e03e40a3898882db136462284dd021a31320b0c16d188a0b2477e816082db152403082c91dfa1374626415b9782056c24a816189c631320adcc4516362f04158832b0a5228b42938c3702ae2ab40468c4a82b3069422782850b21008631e81591692056c5a1856302c22c946cb802082c305b40b581591692056c5a1895d00ca3cea0acc15b168605ac0b6831b0c9605642f38f9482b705dc0b6815b1ca62d240b0816a82b705ac2f2817702da056c5a482fd0bda392474f417782ee17d45a4417780c205b4340816b02ee2d0c2f2831b030a2c9404580a0830b05ac0bb8b430bca05b418d868124be3cf20bbc0c10ea22d220b6cb0902da345412d416d85362c220b5c16301822d22010c0211631058e7e78a7282c3050492987af0e7205843498b0882c3159c429816113ca14bc2918b25167601844d086611e8e4b845154161a4a61eac34e85670c5a214c0858b250fee2c642e485ad08161e2a0adcb4503da18f20accb4924a61e943bb8061164a2d2426d8b19072629642bd414180c2136c030815b09ba2fbc0a081eb126a001a0a0c14115f213745f7815917d618d432687a524b2058416380f902b6282c009852f179905860ad810b179a13745f78bbf02b22fac31a864d0f561a743fb414195f213745f78bbf028205645f58a93052e18d432687a524b22a4c7bf82ad0f5649dc115822f0416019c4b681610ef22ec20b0c96d0c6a19343d292591efe0ab4773415989ba2fbc32987a524b22be426e8bef0ca61e9438284dd17de056c2b3811503d6) (q (ReplayFast.packedGroup 6 0xf6c91891150046136425e846f266a133435a92d10da21cac04d870905da0b7422980e3147a1b741a282631d660c9c97d868e804712640018f0b00f20efc88a866124620f1c00884df0592136423786f1099a1b4439586cf01361c2406d807105ba068c2298a3d0dba0d14131843b1d660c9c951868e8007137c26d8499004e12f401180970052136403c84dd00a61264317804700060124518875b0b6a11d401b848505c6471a01bc5b1111e47b2001c029008e086404b8023017a014c01384d900f2137424c862f0bce0bc424e8339006604b4025803705ba2c3c049801f0b6a000c3e9404b8bce014c05e862f01360bcc7728357048e3832023c029012e008c03c84dd017a014c01384d90c921264317805b0bce0bc419c8047013622841324047817a179c19c864914620d546828264806f09fc5188d248047025c03c84dd00a6009c26c8499004619942f3875b097a06f42af838f061a414c8e38f6108ea261409b8653213e1e942668777119615d40a3402389ba009c26c83e9017a0ce4014805300f2137432484990c5e00dc13f804f008e198c7128265077e1f8c0114047a1d219d201bc0bd067201e4317804b161e00dc1a28674806f00a412f845f00f22c3c02780d3012e014c01384dd0c92126431786630eb6389413283bf025a10ec0498047010601cc01b84c51b9216fa039c0530cc61d6c2d88072810707f423540478b5e011a025c499012e00a426c80790c9218bc514804b236d01ce32485bf099a048c439404b94521874330878f13520f042de8cc72462385c221403192ae12f2014c07909ba1754013807909ba014c32480bd093218bc01885e7093a102c3ad8ee50ae2079c0f18277008e34941ae8028808f0c349b64031804e01e40298649093218bc205875b0f4212f2013c649093218bc0188665008e499410e8047004e014c01886650eb6179c03c84dd093218bc71285a11e6213642428267028e012c0248475163e07dc8ab404b8062179c029866509b2121426e80470eb616841f98829061a04740414047804e00c42f3807909ba011c26c8485012e16fc6ae837905564ccc024834103a1011e03c84dd0b9e17b41a640278c5e1264324805300f200c4332875b009613742f384d912a6011c01380731c1e024441484028123173c1bc404b870e49942dc8570804f12643248053006219942f3875b09b218bc1c38953008e02f4013856f03ce2a5c1ee8275015e02e417382aa804f009c0848402808f04442014031808e02f403c84dd00a6192424c862f0976012c3ad8031012249942b885a10b7202b41798247042209da056c2dd165e29740bc4091808e192402982f900961d6c43980bd0c5e0d6c33a403180a6012c3ad8047017a18bc018856d0cea0244439864900a604fa048c04b00a61d6c2b680310439012e03c84dd1461011e25d80970816011c0968649017a1264317804b1f1229dc089404b81220cc2023c09709b204b405e833900f2137402984990c5e044426684c9015a05540b28329250e03ac09681652366012c0238b2f21b647148e48147081214349368b16808f17b43428d25008d059604d9329003d055602986490c5e0554049840b0c61055605e80eb9b7e062a056c111025e04b403c80530c921264317866114823aec28a83011d8e382c0f38a28812f01e426e85d880f301e426d84df015a179405e8339012e04b41c080ea812f02f402980790eb6137c04b856b093203743248fad027f0874091c35b05f103ae26e8e98815b014c03c875b0b0a025c24c84dd017a03ac05684bc81d716142f2862f0a7e08443eb40ad812e1374186805300f2126406e85e50c9218bc09f83551cf60be204bc4db0c5e014c24c807901ba1d6c2b5856909ba175c4ca881d05a501e604d807909b2014c056801f05ba0b7c1648155012e1b4436e834500e24cd419382ed03724bec14180e30d1e1a2c22485f2815b01e426d808b0cc2179426e841d0bae35e203cc4d909b61874045866109ba014c32484990b2e026c0568079083a0e14816841b01d6135c057846305c60712056c09b0592007c0aa82df05ba1cb436886dd064e0a0c04b92bb266a264c17682470f0a073c09140978136007c16e86dd02aa1cb4193828305be1b44038866105921b3c06d81b925f61a3c345845309261c22048c01b0ec5014e26e809700a618942f2859309b607ac04884d9055a126425e80f9015a11d405a82c51df61c4a05ad089004102b632987a524b20b140108fb118e9025e26e84db0122014c15d86210c92126431784df097a025c05680b50092078205ac0ad0122059424c8053097a0aec31786210c92025c26f816909b206dc16d830d1a6e0d2c44785d908ea099c89091571f0a02d485840ad8122059405e84df1f920ae415d849900a612f408880330c5e1884324809701f2136426683d90baa02b424284750bda47b2056c049061a297405d936b0339024602982bb05720244056416589be014c26c84bf080502462f3918b0122137c154803302260e148d940ad89be014c15d82b90c4a12642f3918b01220aa40198113071a1bcc20980ac80a70aec15c862100a61f3c0b2807300660e041d0837d073a13640fc84dd0e3a012424285d9036e11d416d82d905ae3e148f491d723ca44848589183018e01c422881391c3907e626e80530572) (ReplayFast.packedGroup 6 0xc6c2f380ad022e038c3308bbb268a0392071c06d130624ac03880bb13560534071934510ee03964db81f71a4d038e1678d22815b179c0368983063624ac3418ee524be0b3c4d5814d05d901c6036898301c6039407c8071017202b40c340b9812645ea056c0bb056201b44c1868301c60c6c038920701ca03e44dd80ad136e07ac0b78e61097901c60f580bb00e21df438b80b881cb061c05d81eb137602b44db856319f101c605689b7137607ac4cb843500e1038e056820281b7229c0ce40ad83d6036c07287130e1a1a8c98081870c5a01b44c1868301d60c6c05685e501c503ae05d82b1137601b44c1893f0ab2094c94c913904ae0a34191817111ce24aa072c1eb017202ea06dc1eb017633dc036898301b60c6c2f280e501161af2072c62d00da260c34180e3a4b6428a06dc187127e1c1c4dd81eb06e902e69a8819c815f13640b740ad821603e40bb816e812f290c0ce40918a3e268a041c0f900c501b6036818680eb24ac553852d00e313644d1406f8a5e24aa036c32b01760ac4466893f00da265c0ab892b13d239bc9b88a4703d6047c39989b724b23a548cf89a280db02ec19582b1119a24fc4f48e6f05364dc452381eb023e1cdc4db852b0e961a744d183ad225e05e2035c52b1345015e001806080a7014c329805700d6015c31e406b8f4a36ac33d889c80b7149c0a0405780a601c403787eb24a5014e029807100de015c294881b00ea016a02bc057012d016e029805b00da01bc3ff8deb1005015e038806f0bbe1e34393805300da01ac6f580570ffd01ae02d809080af01c403785df0f1a1c9c371808300da01ac6f5814109fa20f40cf81b500ad025e04184e31201015e07d817c80a7014c3818757020a01c403780ae80a70414029883500b6095445d4053820a228c05687250eca014c46d810b00ad014e082805309b214ac4764053820a228c082885f017220d4482809701f2486402940b9820a036a048c8870cf6210a02dc09109c6038c410805b0a5a23b202dc0e3104203ac41a891101ca242405c806d00e201ac037885f11464a6439286a30eca016c12b81070bc103ae07289090c5a02e4071882101220c6c5dd852311e503964888d8d0f1a1c9c05688a281732444071882101221a0c332867310be14b429788ed11b63b944ac883501722422071c91110be038c4848d8d0f1a1c9c33d88a281c7038c04886830472042c479852111b5038e41a80db9222217c035806f03e2036c381825681b701b49809299114502e6035806f1b1a375c2fe40af8bbe2442056c67b10bd025e6e6867a81230304041c07100de217c48888a30cf601d6700872480e7008c030405b80d601bc2fe89090a5e0ecc46d40579212363448840538a4e236a027cf65049204340b1404b8c9601fa023c1af0041010661c8521188500de26d84d90909009e29389968047009c05e8023031100c624786011a89008e25d84db09be00c426e80030c5e00dc1a1927b25fe008c1fc85e5008100de25d84d909b6137c26e8003006e008c2f385e5090a010602b83090385008e01880271f3e12ec26c80bd09b612641b3810909ba000c3178041090a008c0258eaf008e0af4692899313b5012e12185671f95008e26d84d90976009c7cf8041090a02f426f849906ce042426e80030bde175c01187e700ae0c244c04023800617bc25d84df09ba000c01180310212137424c80bd004e0d9c26d80030c5e264c2c68033057a420c2eb4047800602f424c862f0c8a3abc15e81db175101060498445257d00de25d84d909b6137c0138499006203e426e80030c5e0c2c0538b7123523d5401b83e707c646b48d5818d19b6116426584c51a2213548d9403782f230046248b7f14de2c7a018c4dd004e137c26d80030932136425d80310616029c5b883528063198430a8f9f0062276400f86f30b3d00c637782ed0cc205a41e384cd098a48c439586d10ee246cc0c28cdb0dc21bf423c820e804f1374013817f0212044403a84db000612643178031006e1914121809b1d5e0af40ed81e7064a28a42f28057111201040e14037806e010401884df000644a426d804b008d010626c8031004e05fc08484db000602f443c8485008249ac772934d0231012e26d80370bae00c44c040478bda39340bc404181ae12142f38444806f12ec013403189be000c1844027893212f4018837d074a127400e802f09b6137c00191290c5e009c3228b6b035649ac444402789b61364018849d09be126425e83a509ba000c89485cf090a19f44c28026806300c426e84df000644a490c8037269a010201bc499097a137426c84df09b6000c05e862f006e0efc66385d91e16086c02d40378612026c24285e506ae063c7808269030e261400380e5235900c600180370006029c26e84df061602f41a18b711c62011c7038030808f137426c86850c7d00c624c84db017a00c40c7403789ba029c26f830b09b244a424e8f0102ba265a014c72304ed009e2ec8309238d008e2f683090cb500469af827e8007136c31784990c92014c03c80030022137401185d50815008e38e8b8a8023004431786490006126491280791e16081a008c0030022137403c84990046198430e86490136009c16e82e304a1009e2ec85c0804718743248499097a026c6bf8cd70b810046008866100060b2424c83c707b2))) (q (ReplayFast.packedGroup 6 0x80c97a862b061236ec0588cd50166364201cc09d0c5e00e2059c6710cd219bc09d813903e625ac6a8409d813a00b4150862d0c56002c2ec8e43061202cc272848d1d0a040467884c50f661f0c6e9802103ee3292080d2df001502ce00580870c1e040204ec62d0c5602742ec8e4301660c22080c3db03024d0c96f40b38c5e028e2728060813b028c016809d0092051431584e906121e5c05740a38c56429c721409d805a051431681eb23fe0274575833315f502760a2862d1f763ad45af402d8202028c059866f0ce233fc3158305010e18b4307860b0c1a18446998b9904d6380c04e86c7101a28cc274802d02610406051862b060a38bc0538b70816733fc31583050c5a080c6dd8a0524520d1c1968e2e8147021c316862b00fe34cc5cc8249014602cc00592b725be035e2db8e908167165c315862f07be0f5c274830d26e64dec6c88e3b1c6a1134022876907a638cc6a88747025a1ac4868874526e9028e315862d00fe0924307809d101a0f5c274830d26f638ec71a804507f638ca04ec62b0c5a002c2ec8e8519e21ecc04e40178c5a18bc33780d7014602cc00b84888147183c30580a30465021e316862b0ba2021a057c62d0ce219a4317866f11c6045c0f940878bda3a42027c2992321002e00580c109c6002a020cfb10041002e020804f0016051c32987a50eee1e1c08081a10c7a18cc43784d9162a02bc29689dd12f6021a080c04102f2002e0058041009e040492987a524b205b400381eb1f760b0430283eb24a61eac34e87a50f0e2f142fb81ef0bb610945fb416d80160104027810b07d606b47be400b8082013c92987ab0d3a15247be91ff019a0a142fb844f01a205b4403800b0ebe11f426c882e82db03c429684d9117d0406422810101e22772080c3eb020229ac58082991ef9040631685e5063e042c42d8bbb03de2c02027c04f028e04040b6885d021622020b6c10100c2008c020804f028e018402b810100062312080c04f028e018402086530f4a4964080817d116a05b400980f903e20b1a0bec06102fe23c41d9817d0a7e14746e886d3028105fe00386d30ed505f647883b30a7e37440f59351021e2ef2080c0410202194c3d2870500c2013c0a3862d10920084535863d10ba220428e83b3162e2bcc29f884f046a37440f587b704ae01ec71b4101809e051c0308041020218dc32787ab0f461a748fd80570792008202bceb50326224a027c04100ae194c3d191fb0f561a7402783c91555015e02b875082f349b40a3416d938a2aaa055c32b0e21010658f8179008202ac5178023125d0106020816d155e07c40208c010e6a2f1a0bccbc7015628bc0208c010656055c8888aae815714b40558c4080830104517817900820c520bcc52d188101065e3804118922c7c0be8c5102f2042c2938c3882fb2abc5218c5080832c7c5e3868318a2290c55781790472055402040db82aa1a0c11c8dc311ce2de406d417985623fd40a341758c760ccc3c888c882e3424400740cf8406033a0acc1590f490596134804882c7266c09f415d81f6074a015c02b0fb904fe0d380208203040457041218242249408a400f801e03ce60d86530f4a496404580f3000e2c140f5816281e705c460a4095834a04fa045c16502e23054085815d0c5a025460b856701161e2c43e88ad01e60e5c75d4171960a003c9368c1a82cb003c60d8fcf153d038e068844f01c504fe09f833c812b003c60d8635001e306c04a85651831025604a8e5f0ca61e9492c8b050446058e9a88bac82bb003c0538c1a82b700846558ad70d7205020acd25926062af487f82a282ab022c9a2414d83fe21f4003413f86d6038a09ec31d1ad6062488b8a9482473c3443641199486284a029c053038d041e029815881e3014c0ad400b80a6002a077c053047903b6029922081d7014c36140e580a64ba2071c0530d8100b626484db01da00bc3c080f107be03bc266812d01ba03b40178019005a436c8e091c5239214343e28421266100b607880ef003200b4110859d001a33546b982251b7500ae7e2802a81b717940458348815f1b541c98884812f025c63b40ad8c9e1e9492c80af058e2db405640af8c9e1e9492c935125ed02b632787a524b24d44504852f1795025e2968a4c811f14b463e4075852e0a6c5504071800e3f1c3f4811480df3944317883a804f01b44d9802700da2a9c03789b7137601944e48559118d01be4dd80bb00ea042c04b893e80db01c44cb806f00d726ec038899700da260c341808f015a08e4035849b015e146c28b84ed080214c40bc8473006102be05d893f137605240ce855925321c943518f0681231a0c7ea818305a1023e048808f01f226dc036898300e2265c4dd80bb0fea02b424d8a0708ce02bc0a4819d093e24fc3ee820911cd02be8a880ad80e2428a048c071134614ac4cb408f80e2265c047802300d5023e0368983063a06240a489bb136e01c44cb80bb127e127c0c3407180e201b44c189bb017602b4047893f0122036c4db409180da260c03880ad063a1a0c3168db30bc6496c30e89ab1ba20242047c31d0d06179c903810b0126023c46c92191ec604f45188eff0f6102b60c3892b00e226ec05d80ad127e156433f80af0e261c34351876526023ed494c811f02ea3a542fe89b6815f02bc0cc40ad815e01c403689830176) (q (ReplayFast.packedGroup 6 0xd600d800b002e13e4529801b0016136c047401b80720a8c01a8639003618cc8cd92f2808b14b463b401b806a0f7c4f18a530c6619443d287670072006c51f8ea726d207ac008860709660e3c1ca87f9149900e626c8016806b138c00bc00d1e6600d42948017006a14a42a68a08806b00840068141183a292c195810306f6194c4d281531929005e0608a52801b041400b86530f4a1e8c3199259006a003401c804514962b247b2852f1922317c03083b31eee05840a0404589b20034082801702b2194a01dcacd1eca325a01cc03506a20082006c039001a055401d89e30a5e2c8a01dc105002e00e40aa811d03d618cc056400d801a00e40828017167a2f8c526809726d613c40ae400d800200e408280170ca61eac34e87a50eee00342f38af110ee18f45288be5059e05cc1654039806a041400b86530f4a49640108a4b0a5e317c02380f900c205dc64881f7103d00d6082810d002d00b623b8c74803703ec07f8a3e802f18e426c8f4080230f54629852f147d003608e836118c5000601a80870b2e004400680010c5a19c4315866f002e080c13d8039003633a46648cd5199a017467885d907be00b401d804507ae3382022cce901a2113418892e702860a0465d8195198100ee67883fb19b900b62cb862b06120b2421f86f5269e33d42d2802c803719bc00086710c5a080c513801b04f61c742ad862b0c5e4b741138df11bf2176401d8133037e34a409d8d8880770f7c6fc85970076379495586a525820c441eb8de8807718b4317821f25624df46f48ded0126053c08d934f007634a201cc035000218b40088087001a18ac7108cd11bfe376c70a92dd1c4e176401c83fb1c3100ee35690fa8073165c000862b07ae386c22683111ade1d34099869506120b2421f4035801a0004316862b0072080c0ec92f1049235cc01a8055007638846688d091c32353421683e71c4e0e6c00583f51c3500ee01c81d91ae6015401a862d040609249788011001a18ac01d82271be2340c6f28df91a9a10b42ec839b07ea37a201dc00d00724bc40ec8d7300aa00d431682030492021c3158ce9196633746a6842d19e233d41cd85a519c100e60088016805b33841e7831119c9005e00b802d198a089c6d8402d845204d200bc00119a236dc1128dda80230004316862b002217447468cf11c4e00b4000862d0ce219bc0eb8058802300ec0228011002e18b410180390b4e00b201cc62d040600e2022c5ab01ad0046008803b99e2169c67a4011802239cc2d38e768023005c006803b0b4e4b7c00583ff002200b201dc249002e165c006862d00763a1c73483110e8e1ac46a682291a3a07a46ea403b802200e61148dd4802f000471385a71c55004602a841e801b003467883fd256d0036000800d002e0ff40084017801a4adc00b400d801a18b431585611ba500b61148dd2802f0004008c2291c4d0036008802d07e200b41ef800d000219c4334866f007200ec7138053014a01146b18017000218b4338866f03ae0b8c8e18059944e080a029c0011c4e18b46bf8016808b000471380c9026e43ec352928b008a0b240924045808a014c2a98df880a700041138e26808b183c30592790b8100ee1fe802c807300b41fe8cf0805b002c95b8129256e0004316845919e2389c38e83dd1d2216dc00bc2271bf1004602a80010c5a19c4317866f04061c746b983c308760042006c62d0c5615847214001810e165c316862b0c5e00e401d809d025604b40068081013e133426485d907be0fec1fe8017018e00041128de91bea37946f884551ade1cf409d8d03207634a200bc0591b12366c6ca8da51b42366414581a508aa032c1e8934f01d5000604f862d005a00e401d860b001a18ac043809d099a17641fe83fb07be13240408059025a04bc0958597051a19c4306862f0c22005c7e28ba70e3a080c03780af22c609242248d6121ba01140008d29027601a2022ce551c96393c0228d0e8003031c02c828b00a6039435292e700020f4c09d8d34802f36c46e78dc51b7a37046e584550516005c1e840af8c5a3f143ee8202813f00ec305809d010e183c04f40818076182c04e80870c1e020404fc4cd0b81020601d800d013a021c2cb862d0c5613342648ced199233046708cd908aa017414585d907be0ff41e98ce9002f4d3c076400d805a0d6466a809d0076021c307860b099a170401c809d025e00ec04384cd0992003400b8ddc801b00b41ac809d099238fc2668e351b22031c01d800d010e165c1ef83fb07fa08947198e3b1b76153c5d380811a15027601d8039005a021c305861305ea0d64950403b810e02742d3803b013e33d46d681391acd027e01c82e3010e02742d38e468077027404380390432082c016828d0c5a18ac01d812b05c604bc0968027017601a40fb81eb01621fb4057804902a2176201dc087013a169c67a809d04160a34316862b0076027c034c1c1004d00ee01d8087013a169c6d6403b810e02742d38d67018e00ec04e8039059218b43158195024e48ac355905b00d1027601c820b059200b41a5828d0c5a18ac3178e4306b20bec1718e5b1b52358c0cb809d004e02ec093865325ae1eac3749277045608b40fb8f290a5a267204ec13919e100e604e80390c5a080c70f862b09ca13a4400800b0bb24b7c6e984c50f86266a04ec62d0072) (ReplayFast.packedGroup 6 0x194c3d2877700ae006c0478bc918b63a4c0f58495023a00ec0074091802a0182047d26d0ca61e943d5869d012618f203aceb71bb101ae00d80030ea1015e93686530f4a18f400d87ab0bce1a74578401b8036051432987a323f61e943c382c90696197434d85630c66033482e8679213214c40d281d508021824248850b0a2a0032029d14f24ba0524298850506020032023c6331efa03342fb867920ba0a7c0d2844f1a2500ae62b926d1de9009626d8010802b1a0c00a9345021608e4270809101b61a2c99993431e09005627084e309ca0c7401280150d060c2401581f51462014c0a5402b804a09bc518806c802b005404d826f00ad009601184e3008e139418e8683011e01241dd818b030601ac2ec802513f246e489482e503920b8c1d888e70942281c015407380e62cdc26c8073013a297a039c09f169601cc6168bf109a6055c56c8073185a2d2c195911080e70294039807517e1029656c8b4b195e290c5f84075808e31bc052831d169605d45d1890b0a760c74037807505f6011c78280ab015a239c05487dd04de1b6c545917a815b11b418e83230f22350a055c4a1140d01d6341831d002a077c19f828d0fba0c8c23487911a0e1e4c03a85fb0a7a081204fd08d013e3292052c5210019028e1a78f810e661cdc30087870d3a28ea04fcc6f0a561364644409d8a5a322204bc5e700ad020e9a8936503d6020a049c7870eee158c43a886e8003000409e4029800200a2047c0010d5d021e0008840810300042f5407580020b32037c001177501b60008d6a80d300048f0406380021e9a02ec0010f6d016e0008b4680af000443b40538002334a025c001244901160008674808300043144039801616344c08b2f0ad2159c69c401f89be03da004c4d90072007c00481eb1e5d00e626f801f00120044325800b0bc60ecc44f80130e6212dc184809b01ba175c6fe8b2e805b000483582010bae076c412401f89be007c053802d0ca61eac34e8f7d0bee47fc14688bd008100b60088057003e002c008800903d6192c67980f909b2121415481670b16254c18488ca803f000400885e3001207ac325800b014e007c27887291ad5007e47883b30a7e042c00f816b14ea050200fc3b30a3a00340878477201600b2004c011000e00e4004811513a623c44924009802200e40308001014e0c7400385e31ad62eec30f86150c3a188437f8b4d0fca002478281b1003d00e6008800700723a5448b89d2807300440038039008a029c296806102aa3f3c4df4045802200e40308007014e05542968fcf1d1e270201cc011000e029c01c8fcf00c2055454040398022029c0038fcf1d1e01840aa8a8e805b29947478a668023029c01c8045005a051492987a524b200441f580608023238c00886d70d9100b626c8145005a2e5c016800d24a61e9428e8dab02821eb49a3402d807200b426c86530f561e8c34e91fb00960f240a0404b828a02dc54289371741011626f80a2805b012c0a280450016014c929802d0f4a49642bc40598a3a0032025c0450096014e26f804500c1012e325802309fd011602280470d060c6c02580f9031e4e1c0b288e706464bfc202853109121572025c04524a61e9492c8047007205149b58b5f14b239aa023c0010d060c6c2f380b9241e024c3798bbb14ee445c1039192808b000401c80450636011c2f38bbb0a460032023c145023a07ac75a8b86808b05144fe8e8f141900e6005803907d600b40104039828a279c01c852d166500e632585d909be002c325830904c202ea008cb330dae2e3a006c105008e012c008800d0216001c0f58039014e194c3d191fb0f561a743d29259059218cc7be92cd0cf217dc0299351008a0a140d288af067a0dac0714053802200e40f78b06809700e4008804b03de307a025c0110c66012c32987ab0d3a1e943c3805300b212e45914059809618f2029c0110c66012c02386530f4a1e1c3bb800d12f618f2025c0390022012c0f78bae809700443198039001a011c18f86530f561a743d287871b5649649a89365015607ac07c8c1f1842018c25c8c04808f00e403a8f7d002101160f780108077194c3d287771d26019452c4039802200e402286530f4a1ddc2b988b11d2600ec0d0404580720034022863d00ca011a022c0110072194c3d287771a364a4c5f240398072012c008800d063a2384008800d008a3eec0f5807100c1011600892530f561a74022902114e1012e01c804500223f3c548404580220034085800703d6011c7dd8044808f004492987a323f61eac34e8633001a2c8c7d98f7d0cf225f40104045802200341f5800d0216016c5e540398022003418e88e117c62cf40088039159607c47dd403980220034929936b1f761e9407c81eb1b56018c20c403589da002a008c01118ca3d2a008cbe7001a004464c810b159e327c5218b408023003401a8be7159e00445a0403580ca327a00bc88b03b90046158904f193d003600684e5002d0036008800d002e0414036400d83de00e400685a8803715cc0254011802e006c00584ed0022011c00d8035002e002c0228a4d13d635642008a4f0a722942022c421008e00d400d800b0a5a011446e8d59020e31e2023c01b0016011c26d82a2808f006c00584db006a3d9402389cb0ca61eac34e87a5147e0f542f38af114a1011e01a80fb2641)))) (q (q (ReplayFast.packedGroup 6 0x3960038118819f001c0674027800e009a05ac0070169010e003804281bf001c06f40e3800e047a06dc0071511035e00388a481a3001c87b40cd800e3c92065c00702bd03260038b52818f001c23a40c1800e18e205ec00716dd02ee00388268173001c0b740b7800e43f2059c0071e8102c60038f16815f001c43040ad800e2eda055c007184d02a60038c5c814f001c55d40a5800e2cb2050c00718e5027e0038c0e813b001c6364095800e2752049c00714c5023e0038b108117001c57f4087800e2bba041c007167102060038c3080f7001c6474071800e32aa035c007158d018e0038ad680bf001c554405d800e2b7202ac007106d014e0038b9e809b001c5fa4049800e2f52023c007153100ee0038b62806b001c5ef402b800e2892014c007142500960038a788027001c4f64011800e27fa004c007004a00340088007004a0034009801500110096003802516b600940488012804b004c011800716c2001c53180130cc2025c2978c728027001c31e8add002601cc5fa81fb01b24d42009c00700262fd431e82b115ba0094191869e804b001c01280130d060c745fa863d05622b74473828d25ea07c47bf87130d461a7412c807b010231cc295912f006a323a012c0071956004c030851d0a4e136c24c800d18e63a846f18661018a1fa4084802d1ba1004e0038b5b0026001c2788b608027001c531801d0a5e31cc26d801307662a5c3b787f8803b001c5ad40118a46298a004c51d1955001e003802b002200742b3811503d6002403c86470ca61e9492c893100b204fa00ec02b004a0034008802b005200ec0f580070ca61e9492c801c80530024015801100f200ac0148011008e00ac4088661001200446c59271024500a601486530f4a496401580070022011c0f58529027d00a600686530f4647ec00380490052194c3d292590a3a04fc0f8802080930024015807900210026004802a807b3594006402b800e0182014c9cd1e92274200ec51d027d001e0298007001a136428f81ef001d001e2728007003a0474008864b09c21fe41db8a83008e00a402982a5014e0c3408b80491e32017c2bf85d704321f34043401d80a600a4053802b002200742c0906b24e20172015c011003a16042c5858900a6029c01480070c963c34026802b042e175c272853b1b3a018c18682ff1f263584177401d80d6007402a803d00a60044325800b09ca353c1868981007210c4760406b80a6029c014801120d649c46c587590fce018a029c68300a5015e0f882c702f60962029d2530f4647ec3d5869d259a31842fb402b9f9e14ca014c39f0022001c0538053095614b428f8029001a00ac0f78f470ace20140a6805c80a707bc26c800e8057014c29681ef0055014e0f7808a805307bc50b4007802200a402984e10016005400381eb24a61eac34e81ef0fee2c0c7dd8baa80a7138401492530f4647ec3d5869d0c66002c7e781ef1efa19e43fb897d153900a67e781690022042c01484d907d607bc0b8400989b60022014c0110cc2494c3d191fb0bc600a4053806d0c6619e47e78f2b138100a627080110c9600a454187f9076e01242bf90d500b9012600885e30b1e4cac31186172302097432b402b944607b451040298052004433092530f561a74250864900960804423846d0bed00a625080110bc6362c0f5866124a61e9492c86491a9e012c3f98201009a111c23680e918760ab4160900b13790096008802509b6002432489310076011a012c4db00f2002200dd22309790046012802b0036004401440258a520094008801b09b23f3c5684025802200940158011003614b4014cfcf139d009600d8fcf15810046015801b00223bdc0018024802300a492987a323f61eac34e86330036138400580110592012444b92cd1efa19e40f7899f053a0a4404a4049805600a4270800b24a61eac34e801b0c9607bc3fb8049146e287c5188096809300a4270800b017a14b4291800d11c219847be828d03de494c3d5869d0bee1e8c8fd87a50f0e006c0248a7b01163eec2f38a0f014207ac1188e0c80530434015801b11ee014c52a831b005200441ef80f08053494c3d191fb1efa006c0f68ca1051a1e943c386470a4614bc0068c6700c219842f38a0f093608c4014402b80ae00ac1f5807100d6066a038c10d004101ae92987a51b5649647dd808314b1015e01583eb24a61e8c8fd87ab0d3a1e9492c83c902c500ae325807f0056012600d81ef161500ae01586530f4a36ac92c8083009100ae01586530f5e1ce414d82bf009100ae31980a70ca61e8c8fd87ab0d3a1e9492c82c9003630ac4598c0916163df40f68fb30bee19e496682910fee30a461181a501c6002c27d836b12fe0cf411f802b26ca305407c835e80a7006c0f78c228093006c0f78bb28057006c00686530f4647ec3d28dab0a4200ac6048053164d011e3258191023900ee03880071d2a2044090401b80d600ec32987a50eee015c0478049012615d4256801b0aee14ac3d191fb0f561a743c382490c6618240e68bd3111a011c5d540938a56015c2b18bd2809300ec29580570092015c32987a50eee023c0f58390811f00ec02b808f0a56024c32987a50c661e8c8fd87871f2219e4187905c8127194c3d787390d263032047c0570ca61e9492c87770036023c0f593510341023e048811c8077) (q (ReplayFast.packedGroup 5 0x39c02285030019006e01e849900060134005801b09b63a62005c4d9000612640268649001607ac100804b009e1474031829701d1002e26c800309b600f40048499097a04243248e990ff2199424280c700d2010c2be85d70082117c46b803300a60f64200800b05b634dc298803080a7042401983d90511010e02183b4809b00f424c83b91b4e0042022c49908c201d2005d1b51eba002c8de403d89ba00f201fc0a7014a012404e809f03760a6465a403d89b6137c013800301b6080c2ec80591e4100be06d82030bb22d92012c02b0049007605380a51486012200cc309019d005614d809e800b007416140018002001427e8010800b136400084e30171000607c8005002a1a0c18e8189009a45ec2ae87b501aa138427192b3000201b421e8099003200f2000c0150cca28c40008e98800b138c272831d0d0603e48bd803f01a60db4184801501f20c740c4868322f600fc069800506da01940368089010a41a417082d701ea01046ae8053005e13842628e110089014e3f385e8807f03e418e818922f6014c2719069063a1a0c032803f09ca0c242a089ee80cb1d240e54053802a1a0c18e8ff8808b17a42be91e71f16002c8f1403d80a600f201fc36d008a034c137803e80bb0eb44bc400b87c6002a02cc0670015015e23b800a80a71404934400d8a360032027c661001900a62558028809b06a41b440138022004c005807700220024026800709b2020c295804e8027002402680070026013e03280a4809b0134052804f0a56020a027c4d90042013429380a4809b042c008402b805600240458083009a023c03e852b000e02942f180298022018428f831d005100ae26c816b00b200ac004404d809e0cac301808c805703440b5808b0056021c29380a509b6002c23b85f70f261e1c82e8fb50bba001c071855f0c8e02fa015c2b70666030a014c06f0019004e23983931a5a0022008c04d0012004405d80c10cc2004c04b80530a5a00ac14d825b065600a2029c0f3053602dc12d4013802614b4035829720421e4c382925900ae020a009c09501ca004a026c4d90023013403080b109b602cc24d8de301f20ecc066801114fe0b1a008c04d016602c403084db093614040058de301f20334029801100f203640644053855e18ec36b87130e1a1a748fd9247133e17dc2fc86790cee0b5423b847b050a0cec077404d800e032c0669019001100460298529002100ee0f28052803b0ac4157803a801300740048023003a024c29484d900e1007600e8073001301740048081009a0cac00480fd010101ce03d863d00120204026832b02ae14ac0504007800e01ca074c00702b5) (ReplayFast.packedGroup 4 0xe26e84db0016000c00280190042007c0038499001a0e3c25e80f90036218a010c05700c5007e02b8020803313c42ec8018801b015c006401b8ac60022005c4dd0022006c005800509b6137c00f802708760c7438c4027800a137426f80270046136c00184d9055221e44b5802e803f1374002802300fd006e01b800b89be137400183090016471a006c0210076018a005c4dd1032001626f84dd00060c2426e800509be009c26d84d9259e031c24290511eba04ec884400589ba137c26d80030016178c1d98005061200e2002c4df000a003439884dd09b6000c24c8309013603742eb400d8016137426f800500a2136c0018499004604240628309013600b2005c4dd09b6136406384850932006c084800b000a014400691c71c7a00b200dc005003e002e26e84df000a136c00184990bca008c3988309013603742eb84bb0071001600584dd09be009c26d80230006136400d8691018e03e405a803f000a1c4c293869d00c647d4055401b8222042401180030fa21f9c25d800d0b2619ac070400d89ba000c494400b89ba0042001c4dd09be00f40018499004e013400584d907660e941d6805d018e1bf4006856700b64a5c5158201015e015406b81f12265003606385d700b23e12005c00b09b2013401e84990036178c25e8113025a))) (q (ReplayFast.packedGroup 2 0x124195801504b5001600780050017002c004800d0026042c1588007209a07ac00b400d801602f4006805f01be096a006c009148600aa005c0ad0116002c0238421042a3fea005c10b000e022c01a80ad001600343c9905e801b1ddc92c83c48017042c00381f701150016295809e8007137400180230021) (q (ReplayFast.packedGroup 1 0x140058a43203201ac003852b0052178c00e400b808e07c40d94001800a0004030400580220024002800b001a02a405b829b01450036002800b0a56) (ReplayFast.packedGroup 0 0x828003000a0004012400580260006008800101220012000c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37729 : (runProg 6 (evenMask 217) (s37729,get4 s37729 0) p37729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h55 h56 h63 h64 h68 h80 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37729 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u93 93),Z7045,(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4966 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6452,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,Z4362,(R Z7217 u28 28),Z269⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨(R u126 Z3303 126),(R Z6672 u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z459,(R Z4659 u117 117),(R (R Z7442 u52 52) u80 80),Z459⟩,⟨Z1439,(R Z5340 u90 90),Z1439,Z1439⟩,⟨Z2295,(R Z6044 u80 80),Z2295,Z2295⟩,⟨Z3524,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z684,(R Z4834 u117 117),Z7624,Z684⟩,⟨(R u65 Z1694 65),Z5454,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z6284,Z2590,Z2590⟩,⟨Z3787,(R Z6871 u68 68),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4115,(R Z7075 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4986,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1924,(R Z5628 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z6514,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4414 u93 93),(R (R Z7256 u28 28) u55 55),(R u7 Z306 7)⟩,⟨Z1222,Z5239,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5838,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3339,(R Z6719 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z514,Z4743,(R (R Z7481 u52 52) u80 80),Z514⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5363 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6104,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3591,(R (R Z6804 u52 52) u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R Z4864 u117 117),Z7713,(R u7 Z722 7)⟩,⟨Z1743,(R Z5495 u117 117),Z1743,Z1743⟩,⟨Z2643,(R Z6330 u80 80),Z2643,Z2643⟩,⟨Z3854,Z6894,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4262 u90 90),(R Z7118 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5014,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1971 u110 110),Z5670,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6560 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4474,Z7307,(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5271,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5970 u68 68) u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3388,(R Z6739 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4785 u90 90) u93 93),(R Z7520 u52 52),(R u108 Z576 108)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5395 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u107 Z2432 107),(R Z6164 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3635,(R Z6823 u68 68),Z3635,Z3635⟩⟩,⟨⟨Z781,(R Z4923 u93 93),(R (R Z7752 u28 28) u52 52),Z781⟩,⟨Z1762,(R Z5526 u93 93),Z1762,Z1762⟩,⟨Z2663,Z6370,Z2663,Z2663⟩,⟨Z3886,Z6921,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4308 u90 90),(R Z7156 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z5049,Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z5726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6604,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4562,Z7378,(R u1 Z396 1)⟩,⟨Z1374,(R Z5315 u90 90),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6002 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3449,(R Z6757 u68 68),Z3449,Z3449⟩⟩,⟨⟨Z647,Z4811,Z7581,Z647⟩,⟨Z1650,(R (R Z5427 u93 93) u117 117),Z1650,Z1650⟩,⟨(R u57 Z2509 57),Z6224,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),(R Z4942 u90 90),(R Z7810 u52 52),(R u65 Z851 65)⟩,⟨Z1819,(R Z5559 u93 93),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6412 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4006,Z6984,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4074,Z7055,(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4971 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z5602,Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6468,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z288,(R Z4372 u93 93),Z7224,Z288⟩,⟨(R u7 Z1143 7),(R Z5222 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z5777,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,(R Z6688 u55 55),Z3319,Z3319⟩⟩,⟨⟨Z473,Z4687,(R (R Z7448 u28 28) u80 80),Z473⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5345 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u46 Z2304 46),Z6058,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3531,(R (R Z6787 u68 68) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4843,(R Z7641 u52 52),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5460 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,(R Z6298 u80 80),Z2599,Z2599⟩,⟨Z3805,(R (R Z6881 u52 52) u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),Z7084,(R u65 Z29 65)⟩,⟨(R u20 Z982 20),Z4992,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R u121 Z2964 121),(R Z6528 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4429,(R Z7270 u52 52),(R u71 Z318 71)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5245,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z6724 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),(R Z4747 u117 117),Z7492,(R Z519 u43 43)⟩,⟨Z1556,(R Z5368 u90 90),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6118,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3609,(R Z6809 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),(R Z4879 u117 117),(R Z7733 u28 28),(R u71 Z745 71)⟩,⟨Z1750,(R Z5509 u93 93),Z1750,Z1750⟩,⟨Z2647,(R (R Z6342 u52 52) u80 80),Z2647,Z2647⟩,⟨Z3861,(R Z6899 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4268 u90 90),(R Z7127 u55 55),(R u1 Z45 1)⟩,⟨Z1076,Z5019,Z1076,Z1076⟩,⟨Z1977,Z5691,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6568 u28 28) u55 55),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4498 u117 117),Z7313,(R u7 Z340 7)⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5978 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3415,(R Z6743 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4789 u90 90),(R (R Z7529 u28 28) u52 52),Z599⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5401 u90 90),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2454,Z6180,Z2454,Z2454⟩,⟨Z3645,(R Z6831 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R (R Z7766 u28 28) u52 52),(R u1 Z814 1)⟩,⟨Z1768,(R Z5532 u93 93),Z1768,Z1768⟩,⟨Z2695,Z6380,Z2695,Z2695⟩,⟨Z3947,Z6927,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z163,Z4322,(R Z7173 u80 80),Z163⟩,⟨Z1114,(R Z5195 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5733,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z6626 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4576 u117 117),(R Z7404 u80 80),(R u65 Z421 65)⟩,⟨Z1379,(R Z5320 u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6010 u68 68),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3471,(R (R Z6762 u52 52) u68 68),Z3471,Z3471⟩⟩,⟨⟨Z652,(R Z4816 u93 93),(R Z7589 u28 28),Z652⟩,⟨(R Z1656 u80 80),Z5435,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2541 121),(R Z6232 u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3752,(R Z6850 u68 68),Z3752,Z3752⟩⟩,⟨⟨Z859,(R Z4947 u90 90),(R Z7835 u52 52),Z859⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5566 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6422,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4022,(R Z6994 u28 28),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,Z7063,(R u1 Z17 1)⟩,⟨(R u20 Z922 20),(R (R Z4975 u93 93) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1899,Z5609,Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R Z6488 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,(R Z4384 u93 93),Z7243,Z292⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5227 u93 93),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨Z3323,(R (R Z6710 u52 52) u55 55),Z3323,Z3323⟩⟩,⟨⟨Z484,(R Z4715 u117 117),(R Z7454 u80 80),Z484⟩,⟨Z1461,(R Z5350 u90 90),Z1461,Z1461⟩,⟨Z2336,Z6068,Z2336,Z2336⟩,⟨Z3566,(R (R (R Z6792 u55 55) u68 68) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z705,Z4852,Z7668,Z705⟩,⟨Z1723,(R Z5469 u117 117),Z1723,Z1723⟩,⟨Z2610,(R (R Z6310 u28 28) u80 80),Z2610,Z2610⟩,⟨Z3826,(R Z6886 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,Z7092,(R u65 Z33 65)⟩,⟨Z1023,Z5002,Z1023,Z1023⟩,⟨Z1953,(R Z5648 u117 117),Z1953,Z1953⟩,⟨Z3018,(R Z6536 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4442,(R Z7285 u52 52),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5258,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2154 46),(R Z5864 u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3373,(R (R Z6729 u52 52) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z540,Z4771,Z7503,Z540⟩,⟨(R u63 Z1563 63),(R Z5375 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2401,(R Z6132 u28 28),Z2401,Z2401⟩,⟨Z3614,(R Z6813 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R Z4885 u117 117),(R (R Z7740 u28 28) u55 55),(R u71 Z751 71)⟩,⟨Z1754,(R Z5514 u93 93),Z1754,Z1754⟩,⟨Z2655,Z6350,Z2655,Z2655⟩,⟨Z3866,Z6904,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4286 u90 90),(R Z7132 u28 28),(R u65 Z69 65)⟩,⟨Z1088,(R Z5032 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5703 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6576,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4525,(R Z7333 u28 28),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5292,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5986 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3427,(R Z6748 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4794 u90 90),(R Z7550 u52 52),Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R Z6194 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3656,(R Z6836 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),Z4932,Z7773,(R u1 Z825 1)⟩,⟨(R Z1789 u43 43),(R Z5537 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6392,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z3988 u90 90),(R Z6939 u80 80),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5200 u90 90),Z1119,Z1119⟩,⟨(R u56 Z2036 56),Z5745,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3206 126),Z6644,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4624,(R (R Z7413 u28 28) u80 80),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5327 u90 90) u93 93),Z1389,Z1389⟩,⟨(R u108 Z2281 108),(R (R Z6022 u52 52) u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3503,(R Z6771 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z657,(R Z4821 u93 93),(R Z7594 u28 28),Z657⟩,⟨(R u1 Z1663 1),Z5441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z6248,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3762,(R Z6860 u68 68),Z3762,Z3762⟩⟩,⟨⟨(R u20 Z875 20),Z4953,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u108 Z1849 108),(R Z5575 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6430,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4035 u117 117),Z7017,(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R Z7071 u80 80),(R u65 Z21 65)⟩,⟨Z958,Z4981,Z958,Z958⟩,⟨(R Z1920 u117 117),(R Z5613 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z6502,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R Z4400 u93 93),(R Z7250 u28 28),Z296⟩,⟨(R u56 Z1197 56),(R Z5233 u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5826,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3328,(R Z6715 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z490 u90 90),(R Z4737 u93 93),(R (R Z7466 u52 52) u80 80),(R Z490 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5356 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),Z6084,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3572,(R (R Z6796 u28 28) u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),Z4860,(R (R Z7696 u28 28) u55 55),(R u7 Z714 7)⟩,⟨Z1734,(R Z5484 u117 117),Z1734,Z1734⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6318 u80 80),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3830,Z6890,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4256 u90 90),Z7100,(R u1 Z37 1)⟩,⟨Z1044,Z5007,Z1044,Z1044⟩,⟨Z1962,Z5661,Z1962,Z1962⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6548 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4462,(R (R Z7297 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5263,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5960 u68 68),Z2171,Z2171⟩,⟨Z3382,(R Z6734 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z551,Z4778,Z7513,Z551⟩,⟨(R u63 Z1571 63),(R Z5380 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2423 u43 43),Z6148,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3619,(R Z6818 u68 68),Z3619,Z3619⟩⟩,⟨⟨Z774,Z4896,(R (R Z7746 u28 28) u52 52),Z774⟩,⟨Z1758,(R Z5521 u93 93),Z1758,Z1758⟩,⟨Z2659,Z6360,Z2659,Z2659⟩,⟨Z3881,(R Z6915 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4298 u90 90) u117 117),Z7147,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5038 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5712,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u108 Z3114 108),Z6592,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z387,Z4530,(R Z7359 u28 28),Z387⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5994 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3441,(R Z6752 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z629,Z4800,(R Z7564 u52 52),Z629⟩,⟨Z1637,(R Z5421 u93 93),Z1637,Z1637⟩,⟨Z2488,Z6206,Z2488,Z2488⟩,⟨Z3665,(R (R Z6841 u28 28) u68 68),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4938 u90 90) u93 93),Z7798,(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R Z5544 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6404,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z3995 u93 93),(R Z6957 u52 52),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4353 u117 117),Z7202,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5206 u90 90),Z1125,Z1125⟩,⟨Z2048,Z5763,Z2048,Z2048⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6652 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4650,(R (R Z7421 u52 52) u80 80),Z440⟩,⟨Z1393,(R (R Z5333 u90 90) u93 93),Z1393,Z1393⟩,⟨(R u108 Z2285 108),Z6030,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3512,(R (R Z6779 u68 68) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u46 Z665 46),Z4827,Z7607,(R u46 Z665 46)⟩,⟨(R u1 Z1674 1),Z5447,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6266,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3778,(R Z6866 u68 68),Z3778,Z3778⟩⟩,⟨⟨Z881,Z4958,Z881,Z881⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R Z6442 u52 52),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64)⟩,⟨(R Z4058 u90 90),(R Z7038 u80 80),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,Z7046,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4967 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,Z5598,Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R Z6456 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,Z4364,Z7219,Z270⟩,⟨(R u7 Z1135 7),Z5215,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,(R Z5770 u117 117),Z2069,Z2069⟩,⟨(R u126 Z3306 126),Z6680,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z462,Z4666,(R (R Z7444 u28 28) u80 80),Z462⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5341 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u46 Z2297 46),Z6050,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3527,(R (R Z6784 u68 68) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z686,Z4836,(R Z7625 u52 52),Z686⟩,⟨(R u65 Z1695 65),Z5456,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2592,(R Z6288 u52 52),Z2592,Z2592⟩,⟨Z3789,(R Z6875 u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R Z7077 u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),(R Z4987 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6516,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4415 u93 93),Z7265,(R u7 Z315 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5240,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5839 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3341,(R Z6720 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u43 43),Z4744,(R (R Z7486 u52 52) u80 80),(R Z515 u43 43)⟩,⟨Z1553,(R Z5365 u90 90),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6108,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3593,(R Z6806 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),Z4866,(R Z7716 u52 52),(R u7 Z723 7)⟩,⟨Z1744,Z5497,Z1744,Z1744⟩,⟨Z2644,(R Z6332 u80 80),Z2644,Z2644⟩,⟨Z3858,Z6895,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u90 90),Z7121,(R u1 Z42 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5015,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z1974 u110 110),Z5685,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3048 121),(R (R Z6562 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4486,Z7308,(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5272,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5972 u68 68) u80 80),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3390,(R Z6740 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z582 108),(R Z4786 u90 90),(R Z7523 u28 28),(R u108 Z582 108)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5397 u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2438 107),(R Z6168 u55 55),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3641,(R Z6826 u68 68),Z3641,Z3641⟩⟩,⟨⟨Z782,Z4924,(R Z7756 u28 28),Z782⟩,⟨Z1763,(R Z5527 u93 93),Z1763,Z1763⟩,⟨Z2664,Z6372,Z2664,Z2664⟩,⟨Z3895,(R Z6922 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u93 93),Z7158,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5052 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5728 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z6610,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4564,(R Z7398 u80 80),(R u1 Z398 1)⟩,⟨Z1375,(R Z5316 u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6004 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3458,(R Z6758 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z649 u93 93),(R Z4813 u93 93),Z7583,(R Z649 u93 93)⟩,⟨(R Z1653 u80 80),(R Z5429 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2512 57),(R Z6226 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,(R (R (R Z6847 u28 28) u55 55) u68 68),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),(R Z4944 u90 90),(R (R Z7817 u52 52) u55 55),(R u65 Z853 65)⟩,⟨Z1822,(R Z5560 u93 93),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6416,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4010,Z6985,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4078,Z7056,(R u1 Z14 1)⟩,⟨Z917,(R Z4972 u93 93),Z917,Z917⟩,⟨Z1885,Z5603,Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z6472,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,(R Z4374 u93 93),Z7231,Z289⟩,⟨(R u7 Z1146 7),(R Z5223 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R Z5779 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3320,(R Z6702 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z477,Z4688,(R (R Z7450 u28 28) u80 80),Z477⟩,⟨(R Z1445 u84 84),(R Z5346 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2306,(R Z6062 u28 28),Z2306,Z2306⟩,⟨Z3534,(R (R Z6788 u68 68) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4844,(R Z7645 u28 28),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z6300 u80 80),Z2602,Z2602⟩,⟨Z3806,(R (R (R Z6883 u52 52) u55 55) u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R Z7085 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4995,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u46 Z1935 46),(R Z5639 u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6530 u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4431,Z7273,(R u71 Z319 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5251,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨Z3355,(R Z6725 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u107 Z529 107),Z4749,Z7494,(R u107 Z529 107)⟩,⟨(R u63 Z1557 63),(R (R Z5369 u90 90) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6120,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3610,(R Z6810 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z746 71),Z4881,(R Z7734 u28 28),(R u71 Z746 71)⟩,⟨Z1751,(R Z5510 u93 93),Z1751,Z1751⟩,⟨Z2649,(R (R Z6344 u52 52) u80 80),Z2649,Z2649⟩,⟨Z3862,(R Z6900 u55 55),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4274 u90 90),(R Z7128 u28 28),(R u65 Z66 65)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5694 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6570,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4506,(R Z7322 u28 28),(R u7 Z341 7)⟩,⟨Z1352,Z5286,Z1352,Z1352⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5980 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3422,(R Z6745 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z4791 u90 90),Z7532,Z606⟩,⟨Z1606,(R Z5406 u90 90),Z1606,Z1606⟩,⟨(R u46 Z2456 46),Z6184,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3647,(R Z6832 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z4929,(R (R Z7767 u28 28) u55 55),(R u1 Z817 1)⟩,⟨Z1771,(R Z5534 u93 93),Z1771,Z1771⟩,⟨Z2700,Z6382,Z2700,Z2700⟩,⟨Z3974,(R Z6934 u80 80),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4324,Z7174,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5196 u90 90),Z1115,Z1115⟩,⟨Z2024,(R Z5734 u117 117),Z2024,Z2024⟩,⟨(R u126 Z3201 126),(R Z6628 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4582,(R Z7406 u80 80),(R u65 Z422 65)⟩,⟨Z1381,(R Z5321 u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6012 u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3472,(R (R Z6764 u68 68) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4818 u93 93),(R Z7590 u28 28),Z653⟩,⟨(R Z1657 u80 80),Z5436,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2542 121),(R Z6236 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,(R Z6851 u68 68),Z3754,Z3754⟩⟩,⟨⟨Z864,(R (R Z4948 u90 90) u117 117),(R Z7846 u52 52),Z864⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5567 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6424,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4026,(R Z6998 u28 28),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,(R Z7066 u52 52),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),(R Z4977 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1902,Z5610,Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R Z6492 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z293,(R Z4392 u93 93),Z7245,Z293⟩,⟨(R u56 Z1191 56),(R Z5228 u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2089 57),(R Z5819 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R (R Z6712 u52 52) u55 55),Z3325,Z3325⟩⟩,⟨⟨(R Z487 u90 90),(R Z4716 u117 117),(R Z7461 u80 80),(R Z487 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5352 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2339,Z6074,Z2339,Z2339⟩,⟨Z3568,(R Z6793 u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),Z4854,(R Z7689 u28 28),(R u7 Z707 7)⟩,⟨Z1724,Z5471,Z1724,Z1724⟩,⟨Z2611,(R (R Z6312 u28 28) u80 80),Z2611,Z2611⟩,⟨Z3827,Z6887,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4230,(R Z7093 u52 52),(R u65 Z34 65)⟩,⟨Z1027,Z5004,Z1027,Z1027⟩,⟨Z1954,Z5653,Z1954,Z1954⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6538 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4445,(R Z7290 u52 52),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z5260,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5954 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3375,(R Z6731 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z546,Z4772,Z7507,Z546⟩,⟨(R u63 Z1566 63),(R Z5376 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),Z6136,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3615,(R Z6815 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R Z754 u80 80),Z4887,(R Z7741 u28 28),(R Z754 u80 80)⟩,⟨Z1755,(R Z5515 u93 93),Z1755,Z1755⟩,⟨Z2656,Z6352,Z2656,Z2656⟩,⟨Z3868,Z6906,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4288 u90 90),(R (R Z7135 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5034,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5709,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6580,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4526,Z7346,(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5293,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2232 107),(R Z5988 u68 68),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3428,(R (R Z6749 u68 68) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z4795 u90 90) u117 117),(R Z7555 u52 52),Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6196 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3658,(R (R Z6837 u52 52) u68 68),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R Z4933 u117 117),Z7777,(R u1 Z827 1)⟩,⟨(R Z1790 u43 43),(R (R Z5538 u93 93) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6394 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3990,(R Z6941 u80 80),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R Z7194 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5201 u90 90),Z1121,Z1121⟩,⟨(R u56 Z2042 56),(R Z5748 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3208 126),(R Z6646 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4643,(R Z7415 u80 80),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5328 u90 90) u93 93),Z1390,Z1390⟩,⟨(R u108 Z2282 108),(R (R Z6024 u52 52) u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3505,(R Z6772 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4822 u93 93) u117 117),(R (R Z7595 u28 28) u52 52),(R u46 Z659 46)⟩,⟨(R u1 Z1666 1),Z5443,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,⟨Z3763,(R (R Z6861 u52 52) u68 68),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z877 20),Z4954,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1850,(R Z5579 u93 93),Z1850,Z1850⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6432,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4042,(R Z7020 u52 52),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u117 117),(R (R Z7072 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4983,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1921 u117 117),Z5615,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),Z6506,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z297,(R (R Z4406 u93 93) u117 117),(R Z7252 u28 28),Z297⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5235,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2115 121),(R Z5828 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,(R (R Z6716 u68 68) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),Z4738,(R Z7469 u80 80),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5357 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u110 110),Z6092,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3575,(R Z6797 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),Z4861,Z7705,(R u7 Z716 7)⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6322 u80 80),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3832,(R Z6891 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4258 u90 90) u93 93),Z7102,(R u1 Z38 1)⟩,⟨Z1046,(R Z5008 u117 117),Z1046,Z1046⟩,⟨Z1963,Z5665,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6550 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4463,(R Z7298 u80 80),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1277 121),Z5266,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5962 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3384,(R Z6735 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z557,Z4779,Z7514,Z557⟩,⟨(R u63 Z1572 63),(R Z5390 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2428 107),Z6152,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3620,(R (R Z6819 u28 28) u68 68),Z3620,Z3620⟩⟩,⟨⟨Z777,(R Z4899 u117 117),(R Z7748 u28 28),Z777⟩,⟨Z1759,(R Z5522 u93 93),Z1759,Z1759⟩,⟨Z2660,(R Z6362 u28 28),Z2660,Z2660⟩,⟨Z3882,Z6918,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4300 u90 90) u117 117),Z7149,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5040,Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5713 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3116 108),(R Z6594 u52 52),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z389 1),Z4547,(R (R Z7360 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5996 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3443,(R Z6753 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z632,Z4801,(R (R Z7566 u52 52) u55 55),Z632⟩,⟨Z1639,(R Z5423 u93 93),Z1639,Z1639⟩,⟨(R u108 Z2497 108),Z6208,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3666,(R (R Z6842 u28 28) u68 68),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z845 65),(R Z4939 u90 90),Z7800,(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R Z5545 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6406,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z4001,(R Z6961 u28 28),Z4001,Z4001⟩⟩⟩,⟨⟨⟨Z247,(R Z4354 u117 117),Z7203,Z247⟩,⟨Z1126,Z5209,Z1126,Z1126⟩,⟨(R u56 Z2049 56),(R Z5764 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6656,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z452,Z4652,(R Z7423 u80 80),Z452⟩,⟨Z1426,(R (R Z5334 u90 90) u93 93),Z1426,Z1426⟩,⟨(R u108 Z2286 108),Z6032,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3519,(R (R Z6780 u68 68) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u46 Z670 46),Z4828,Z7609,(R u46 Z670 46)⟩,⟨(R u1 Z1675 1),Z5448,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6268,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R (R Z6867 u52 52) u68 68),Z3780,Z3780⟩⟩,⟨⟨Z882,Z4959,Z882,Z882⟩,⟨(R u108 Z1858 108),Z5592,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z6444 u52 52),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩,⟨(R Z4060 u90 90),Z7040,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4072,Z7048,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z4968 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,Z5600,Z1874,Z1874⟩,⟨(R u57 Z2946 57),Z6460,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z284,(R Z4370 u93 93),Z7220,Z284⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),Z5772,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6682 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z467,Z4667,(R (R Z7445 u28 28) u80 80),Z467⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2299 46),Z6052,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3528,(R (R Z6785 u68 68) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z695,Z4838,(R Z7630 u52 52),Z695⟩,⟨(R u65 Z1698 65),Z5457,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z6292 u55 55),Z2596,Z2596⟩,⟨Z3801,(R (R Z6876 u52 52) u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4190 u90 90),(R (R Z7080 u52 52) u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z4989,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u46 Z1926 46),(R Z5634 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2962 121),Z6524,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4416 u93 93),Z7267,(R u7 Z316 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5241,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5841,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,(R (R Z6721 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z517 u43 43),Z4745,Z7489,(R Z517 u43 43)⟩,⟨Z1554,(R Z5366 u90 90),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6112 u80 80),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3594,(R Z6807 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),Z4876,(R Z7725 u52 52),(R u7 Z725 7)⟩,⟨Z1746,Z5501,Z1746,Z1746⟩,⟨Z2645,(R Z6338 u80 80),Z2645,Z2645⟩,⟨Z3859,Z6896,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4265 u90 90),Z7123,(R u1 Z43 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5016,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1975 u110 110),Z5687,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6564 u28 28) u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4490,Z7309,(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5273 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5974 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3412,(R Z6741 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u108 Z588 108),(R Z4787 u90 90),(R Z7524 u28 28),(R u108 Z588 108)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5398 u90 90),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2440 107),Z6172,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3642,(R (R Z6829 u28 28) u68 68),Z3642,Z3642⟩⟩,⟨⟨Z783,Z4925,(R (R Z7757 u28 28) u52 52),Z783⟩,⟨Z1764,(R (R Z5528 u93 93) u117 117),Z1764,Z1764⟩,⟨Z2665,Z6374,Z2665,Z2665⟩,⟨Z3931,Z6923,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4317,(R Z7165 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5193 u90 90),Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),Z6612,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4566,(R Z7400 u80 80),(R u65 Z415 65)⟩,⟨Z1377,(R Z5317 u90 90),Z1377,Z1377⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6006 u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3469,(R Z6759 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),(R Z4814 u93 93),(R Z7586 u52 52),(R Z650 u93 93)⟩,⟨Z1654,Z5431,Z1654,Z1654⟩,⟨(R u57 Z2518 57),(R Z6228 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3703,(R Z6848 u68 68),Z3703,Z3703⟩⟩,⟨⟨(R u65 Z854 65),(R Z4945 u90 90),(R Z7825 u52 52),(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5562 u93 93) u117 117),Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z6418,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4012,(R Z6990 u52 52),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R Z7058 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z918 20),(R Z4973 u93 93),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1888,(R Z5604 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6476,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z290,(R Z4377 u93 93),Z7240,Z290⟩,⟨Z1182,(R Z5224 u93 93),Z1182,Z1182⟩,⟨(R Z2081 u120 120),Z5781,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,(R Z6704 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z479,Z4702,(R (R (R Z7451 u28 28) u52 52) u80 80),Z479⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5347 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2310,(R Z6064 u28 28),Z2310,Z2310⟩,⟨Z3563,(R (R Z6790 u68 68) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z703 u110 110),(R Z4845 u117 117),(R Z7646 u28 28),(R Z703 u110 110)⟩,⟨Z1706,Z5466,Z1706,Z1706⟩,⟨Z2607,(R Z6304 u80 80),Z2607,Z2607⟩,⟨Z3809,Z6884,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,Z7088,(R u65 Z31 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4996,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1937,Z5641,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6532 u55 55),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4432,Z7275,(R u71 Z320 71)⟩,⟨Z1235,Z5252,Z1235,Z1235⟩,⟨(R u46 Z2141 46),Z5855,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3359,(R Z6726 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z535 107),(R Z4768 u90 90),Z7496,(R u107 Z535 107)⟩,⟨(R u63 Z1560 63),(R Z5371 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6124,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3611,(R Z6811 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z748 71),Z4883,(R Z7736 u28 28),(R u71 Z748 71)⟩,⟨Z1752,(R Z5511 u93 93),Z1752,Z1752⟩,⟨Z2651,(R (R Z6346 u55 55) u80 80),Z2651,Z2651⟩,⟨Z3863,Z6901,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4276 u90 90),(R Z7130 u28 28),(R u65 Z67 65)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6572,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4514,Z7325,(R u7 Z342 7)⟩,⟨Z1358,(R Z5288 u117 117),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5982 u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3424,(R (R Z6746 u52 52) u68 68),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4792 u90 90),Z7541,Z609⟩,⟨Z1614,(R (R Z5408 u90 90) u117 117),Z1614,Z1614⟩,⟨(R u46 Z2458 46),Z6188,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3649,(R Z6833 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z819 1),Z4930,(R (R (R Z7768 u28 28) u52 52) u55 55),(R u1 Z819 1)⟩,⟨(R Z1787 u43 43),(R Z5535 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2706,Z6384,Z2706,Z2706⟩,⟨Z3976,(R (R Z6936 u28 28) u80 80),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R Z7189 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5197 u90 90),Z1116,Z1116⟩,⟨Z2030,Z5736,Z2030,Z2030⟩,⟨(R u126 Z3203 126),Z6632,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4583,(R (R Z7409 u52 52) u80 80),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5323 u90 90) u117 117),Z1384,Z1384⟩,⟨(R u108 Z2279 108),(R Z6018 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3475,(R Z6766 u68 68),Z3475,Z3475⟩⟩,⟨⟨Z654,(R Z4819 u93 93),(R Z7591 u28 28),Z654⟩,⟨(R Z1658 u80 80),Z5437,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z6857 u68 68),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z866 20),(R Z4950 u90 90),(R (R Z7848 u52 52) u55 55),(R u20 Z866 20)⟩,⟨Z1845,(R (R Z5568 u93 93) u117 117),Z1845,Z1845⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6426,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4028,(R (R Z6999 u28 28) u52 52),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R Z7069 u80 80),(R u65 Z19 65)⟩,⟨Z928,Z4979,Z928,Z928⟩,⟨Z1908,Z5611,Z1908,Z1908⟩,⟨(R u121 Z2954 121),(R Z6494 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z294,(R Z4396 u93 93),(R Z7248 u28 28),Z294⟩,⟨(R u20 Z1193 20),(R Z5229 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2093 57),Z5821,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,(R Z6713 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z488,Z4734,(R Z7463 u80 80),Z488⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5353 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2342 u110 110),Z6076,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3569,(R Z6794 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R Z4855 u117 117),(R Z7690 u28 28),(R u7 Z710 7)⟩,⟨Z1726,Z5481,Z1726,Z1726⟩,⟨Z2612,(R Z6314 u80 80),Z2612,Z2612⟩,⟨Z3828,Z6888,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z35,Z4247,Z7096,Z35⟩,⟨Z1032,Z5005,Z1032,Z1032⟩,⟨Z1956,Z5656,Z1956,Z1956⟩,⟨(R u57 Z3020 57),(R Z6542 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4450,(R Z7294 u80 80),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),Z5261,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2164 108),(R Z5956 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3376,(R Z6732 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z547,Z4774,(R Z7510 u52 52),Z547⟩,⟨(R u63 Z1568 63),(R Z5377 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2411 63),Z6142,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3616,(R (R Z6816 u52 52) u68 68),Z3616,Z3616⟩⟩,⟨⟨Z770,(R Z4890 u117 117),(R Z7743 u28 28),Z770⟩,⟨Z1756,(R (R Z5517 u93 93) u117 117),Z1756,Z1756⟩,⟨Z2657,Z6356,Z2657,Z2657⟩,⟨Z3875,Z6909,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4294 u90 90),(R (R Z7136 u28 28) u55 55),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5036,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5710,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3102,Z6582,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z364 71),Z4527,(R Z7353 u28 28),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5294 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z5990 u28 28) u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,(R Z6750 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z623,(R Z4797 u90 90),Z7558,Z623⟩,⟨Z1633,(R Z5419 u93 93),Z1633,Z1633⟩,⟨(R u108 Z2485 108),Z6200,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3661,(R (R Z6839 u28 28) u68 68),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),Z4935,(R Z7780 u52 52),(R u1 Z828 1)⟩,⟨(R Z1791 u43 43),(R Z5540 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2716 u84 84),(R Z6398 u55 55),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z3993 u93 93),(R Z6949 u28 28),(R Z3993 u93 93),(R Z3993 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R Z7195 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z5203 u90 90),Z1123,Z1123⟩,⟨(R u56 Z2044 56),Z5761,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6648 u52 52),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R Z7416 u80 80),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5330 u90 90) u93 93),Z1391,Z1391⟩,⟨(R u108 Z2283 108),(R (R Z6026 u55 55) u68 68),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3506,(R Z6773 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u46 Z661 46),(R Z4824 u93 93),(R (R Z7596 u28 28) u55 55),(R u46 Z661 46)⟩,⟨(R u1 Z1668 1),Z5444,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6256 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R (R Z6862 u55 55) u68 68),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z878 20),Z4955,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u108 Z1852 108),(R (R Z5582 u93 93) u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6438,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4044,(R Z7029 u52 52),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),(R Z7073 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4984,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),Z5625,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2958 121),Z6508,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z298,(R (R Z4407 u93 93) u117 117),(R Z7254 u28 28),Z298⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5236,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R Z6717 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z492 u90 90),Z4739,(R (R Z7472 u52 52) u80 80),(R Z492 u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5359 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6098 u55 55),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3579,(R Z6798 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),Z4862,Z7707,(R u7 Z719 7)⟩,⟨Z1740,(R Z5490 u117 117),Z1740,Z1740⟩,⟨Z2640,(R Z6324 u80 80),Z2640,Z2640⟩,⟨Z3833,Z6892,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4259 u90 90) u93 93),Z7104,(R u1 Z39 1)⟩,⟨Z1047,Z5010,Z1047,Z1047⟩,⟨Z1966,Z5666,Z1966,Z1966⟩,⟨(R u57 Z3033 57),(R Z6552 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4470,(R Z7300 u80 80),Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z5269,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2187 u110 110),(R Z5964 u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3385,(R Z6737 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4780 u117 117),Z7515,(R (R Z570 u28 28) u44 44)⟩,⟨Z1574,(R Z5391 u90 90),Z1574,Z1574⟩,⟨Z2429,Z6160,Z2429,Z2429⟩,⟨Z3632,(R Z6821 u68 68),Z3632,Z3632⟩⟩,⟨⟨Z779,(R Z4921 u90 90),(R Z7749 u28 28),Z779⟩,⟨Z1760,(R Z5524 u93 93),Z1760,Z1760⟩,⟨Z2661,Z6366,Z2661,Z2661⟩,⟨Z3883,Z6919,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4306 u90 90),Z7153,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R Z5043 u117 117),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z5715,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3117 108),(R Z6596 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z392 1),Z4557,Z7367,(R u1 Z392 1)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5998 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3445,(R (R Z6754 u28 28) u68 68),Z3445,Z3445⟩⟩,⟨⟨Z638,Z4806,(R Z7568 u28 28),Z638⟩,⟨Z1641,(R Z5424 u93 93),Z1641,Z1641⟩,⟨(R (R Z2504 u80 80) u110 110),Z6212,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3670,(R (R Z6843 u28 28) u68 68),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R Z4940 u90 90),(R Z7801 u52 52),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5547 u93 93) u117 117),Z1814,Z1814⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6408,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z4002,Z6964,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z267,(R Z4355 u117 117),Z7210,Z267⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨Z2052,Z5766,Z2052,Z2052⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6664,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z453,Z4654,(R Z7436 u80 80),Z453⟩,⟨Z1427,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1427,Z1427⟩,⟨(R u108 Z2287 108),Z6036,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3521,(R (R Z6781 u68 68) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z673 u30 30),Z4831,Z7613,(R Z673 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5450 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2587,Z6272,Z2587,Z2587⟩,⟨Z3783,(R (R Z6868 u55 55) u68 68),Z3783,Z3783⟩⟩,⟨⟨Z897,Z4960,Z897,Z897⟩,⟨(R u108 Z1861 108),Z5593,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R Z6448 u55 55),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64)⟩,⟨Z4064,Z7042,Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4073,(R Z7051 u52 52),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4969 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1876,Z5601,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z6464,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R Z4371 u93 93),Z7222,Z287⟩,⟨(R u7 Z1141 7),(R Z5218 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,(R Z5775 u117 117),Z2078,Z2078⟩,⟨Z3318,(R Z6686 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z470,Z4668,(R (R Z7446 u28 28) u80 80),Z470⟩,⟨(R Z1443 u90 90),(R Z5344 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2300 46),Z6056,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3530,(R (R Z6786 u68 68) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4842,(R (R Z7632 u52 52) u55 55),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),Z5458,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,(R Z6296 u80 80),Z2598,Z2598⟩,⟨Z3803,(R (R Z6877 u55 55) u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4196,Z7082,(R u65 Z28 65)⟩,⟨(R u20 Z976 20),Z4991,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1928,Z5636,Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z6526 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4422,Z7269,(R u7 Z317 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5243 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5843 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z6723 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u43 43),Z4746,(R Z7491 u28 28),(R Z518 u43 43)⟩,⟨Z1555,(R Z5367 u90 90),Z1555,Z1555⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6114,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3596,(R (R Z6808 u28 28) u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),Z4877,(R (R Z7732 u52 52) u55 55),(R u71 Z742 71)⟩,⟨Z1749,(R Z5504 u117 117),Z1749,Z1749⟩,⟨Z2646,(R Z6340 u80 80),Z2646,Z2646⟩,⟨Z3860,Z6898,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4266 u90 90),(R Z7126 u52 52),(R u1 Z44 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5017 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z1976 u110 110),(R Z5689 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3059 121),(R (R Z6566 u28 28) u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4494,(R Z7310 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5275,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5976 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3413,(R Z6742 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4788 u90 90),(R Z7526 u28 28),(R (R Z593 u68 68) u80 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5399 u90 90) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6176 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3644,(R Z6830 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z811,Z4926,(R (R Z7761 u28 28) u52 52),Z811⟩,⟨Z1765,(R Z5530 u93 93),Z1765,Z1765⟩,⟨Z2694,Z6376,Z2694,Z2694⟩,⟨Z3935,Z6925,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4319,(R Z7170 u52 52),(R u20 Z161 20)⟩,⟨Z1113,(R (R Z5194 u90 90) u93 93),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z5732,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),(R Z6622 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R (R Z7401 u28 28) u80 80),(R u65 Z418 65)⟩,⟨Z1378,(R Z5319 u90 90),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6008 u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3470,(R Z6761 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),(R Z4815 u93 93),(R Z7588 u28 28),(R Z651 u93 93)⟩,⟨(R Z1655 u80 80),Z5433,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2535 121),(R Z6230 u55 55),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z6849 u68 68),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),(R Z4946 u90 90),(R (R Z7832 u52 52) u55 55),(R u65 Z856 65)⟩,⟨Z1831,(R Z5564 u93 93),Z1831,Z1831⟩,⟨(R u126 Z2818 126),Z6420,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4018,(R Z6992 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,Z7059,(R u1 Z16 1)⟩,⟨(R u20 Z919 20),(R Z4974 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1893,Z5606,Z1893,Z1893⟩,⟨(R u121 Z2951 121),Z6484,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z291,(R Z4382 u93 93),Z7241,Z291⟩,⟨(R u20 Z1187 20),(R Z5225 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2082 u120 120),(R Z5784 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3322,(R Z6708 u55 55),Z3322,Z3322⟩⟩,⟨⟨Z481,Z4704,(R (R (R Z7452 u28 28) u55 55) u80 80),Z481⟩,⟨Z1458,(R (R Z5348 u90 90) u117 117),Z1458,Z1458⟩,⟨Z2334,Z6066,Z2334,Z2334⟩,⟨Z3564,(R (R (R Z6791 u52 52) u68 68) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4847,(R Z7659 u55 55),(R (R Z704 u80 80) u110 110)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨Z2608,(R Z6308 u80 80),Z2608,Z2608⟩,⟨Z3823,Z6885,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,Z7090,(R u65 Z32 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5000,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4437,(R Z7276 u52 52),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z5256,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z5858 u117 117),Z2145,Z2145⟩,⟨Z3372,(R Z6728 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z538 107),(R Z4770 u93 93),(R Z7499 u52 52),(R u107 Z538 107)⟩,⟨(R u63 Z1562 63),(R Z5374 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3613,(R Z6812 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),Z4884,(R (R Z7739 u28 28) u52 52),(R u71 Z749 71)⟩,⟨Z1753,(R Z5513 u93 93),Z1753,Z1753⟩,⟨Z2652,(R (R Z6348 u55 55) u80 80),Z2652,Z2652⟩,⟨Z3864,(R Z6902 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u90 90),(R Z7131 u28 28),(R u65 Z68 65)⟩,⟨Z1082,Z5031,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5700,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6574,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4524,Z7332,(R u7 Z343 7)⟩,⟨Z1361,Z5290,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5984 u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3425,(R (R Z6747 u55 55) u68 68),Z3425,Z3425⟩⟩,⟨⟨Z618,(R Z4793 u90 90),Z7547,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5410 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6192,Z2463,Z2463⟩,⟨Z3651,(R Z6834 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z4931,Z7769,(R u1 Z823 1)⟩,⟨Z1788,(R Z5536 u93 93),Z1788,Z1788⟩,⟨(R Z2713 u120 120),Z6390,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z3986 u90 90),(R Z6937 u80 80),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R Z7191 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5198 u90 90),Z1118,Z1118⟩,⟨Z2035,Z5741,Z2035,Z2035⟩,⟨(R u126 Z3204 126),Z6636,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4584,(R Z7412 u80 80),(R u65 Z427 65)⟩,⟨Z1388,(R Z5325 u90 90),Z1388,Z1388⟩,⟨(R u108 Z2280 108),(R Z6020 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3501,(R (R Z6769 u28 28) u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u46 Z656 46),(R Z4820 u93 93),(R Z7592 u28 28),(R u46 Z656 46)⟩,⟨Z1659,(R Z5439 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3757,(R Z6858 u68 68),Z3757,Z3757⟩⟩,⟨⟨Z873,(R Z4952 u93 93),Z873,Z873⟩,⟨Z1847,(R Z5570 u93 93),Z1847,Z1847⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6428,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4030,Z7011,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R Z7070 u80 80),(R u65 Z20 65)⟩,⟨Z943,Z4980,Z943,Z943⟩,⟨Z1919,Z5612,Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6500,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,(R Z4397 u93 93),(R Z7249 u28 28),Z295⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5231 u93 93) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2105 u43 43),(R Z5824 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3327,(R Z6714 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R Z489 u90 90),(R Z4735 u90 90),(R Z7465 u80 80),(R Z489 u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5355 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),Z6080,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3570,(R Z6795 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),Z4857,(R (R Z7695 u28 28) u52 52),(R u7 Z713 7)⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨Z2613,(R Z6316 u80 80),Z2613,Z2613⟩,⟨Z3829,Z6889,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R Z7097 u28 28),(R u1 Z36 1)⟩,⟨Z1038,Z5006,Z1038,Z1038⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6544 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4455 u117 117),(R Z7295 u80 80),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5262,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),(R Z5958 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3380,(R (R Z6733 u68 68) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z548,Z4777,(R Z7512 u28 28),Z548⟩,⟨(R u63 Z1569 63),(R (R Z5378 u90 90) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2415 63),Z6144,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3617,(R (R Z6817 u55 55) u68 68),Z3617,Z3617⟩⟩,⟨⟨Z771,Z4892,(R Z7745 u28 28),Z771⟩,⟨Z1757,(R Z5519 u93 93),Z1757,Z1757⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3880,Z6910,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R Z4296 u90 90),Z7145,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),Z5037,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5711,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3107 108),Z6584,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R Z7355 u28 28),(R u71 Z370 71)⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u107 Z2241 107),(R (R Z5992 u28 28) u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3437,(R Z6751 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z625,(R Z4799 u93 93),(R Z7559 u52 52),Z625⟩,⟨Z1634,(R Z5420 u93 93),Z1634,Z1634⟩,⟨(R u108 Z2486 108),Z6202,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3663,(R (R Z6840 u28 28) u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R Z4937 u90 90),(R Z7789 u52 52),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),(R Z5543 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6400 u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z3994 u93 93),Z6952,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4352,(R (R Z7200 u52 52) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z5204 u90 90) u117 117),Z1124,Z1124⟩,⟨(R u56 Z2047 56),Z5762,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6650 u55 55),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4649,(R Z7418 u80 80),Z436⟩,⟨Z1392,(R (R Z5332 u90 90) u93 93),Z1392,Z1392⟩,⟨(R u108 Z2284 108),(R (R Z6028 u55 55) u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3510,(R Z6774 u68 68),Z3510,Z3510⟩⟩,⟨⟨Z663,Z4826,Z7605,Z663⟩,⟨(R u1 Z1672 1),Z5446,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6260,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3776,(R Z6864 u68 68),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z879 20),Z4956,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u108 Z1855 108),Z5587,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),Z6440,(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64)⟩,⟨Z4056,Z7037,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R Z7074 u80 80),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z4985,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),Z5626,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4408 u93 93) u117 117),(R (R Z7255 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R u56 Z1202 56),Z5237,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2119 121),(R Z5833 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z6718 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z493,Z4741,(R (R Z7477 u52 52) u80 80),Z493⟩,⟨(R u126 Z1546 126),(R Z5361 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6100 u55 55),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3589,(R Z6800 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),Z4863,Z7709,(R u7 Z720 7)⟩,⟨Z1741,Z5492,Z1741,Z1741⟩,⟨Z2642,(R Z6328 u80 80),Z2642,Z2642⟩,⟨Z3835,Z6893,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4260 u90 90) u93 93),(R Z7105 u52 52),(R u1 Z40 1)⟩,⟨Z1049,Z5013,Z1049,Z1049⟩,⟨Z1969,(R Z5668 u117 117),Z1969,Z1969⟩,⟨(R u121 Z3046 121),(R Z6558 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4473,(R Z7302 u80 80),(R u7 Z335 7)⟩,⟨Z1296,Z5270,Z1296,Z1296⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5968 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3386,(R (R Z6738 u28 28) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z575,Z4782,Z7517,Z575⟩,⟨Z1585,(R (R Z5393 u90 90) u117 117),Z1585,Z1585⟩,⟨Z2431,(R Z6162 u52 52),Z2431,Z2431⟩,⟨Z3633,(R Z6822 u68 68),Z3633,Z3633⟩⟩,⟨⟨Z780,Z4922,(R Z7751 u28 28),Z780⟩,⟨Z1761,(R Z5525 u93 93),Z1761,Z1761⟩,⟨Z2662,Z6368,Z2662,Z2662⟩,⟨Z3884,Z6920,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4307 u90 90),Z7155,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,(R Z6600 u55 55),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z395 1),Z4560,Z7370,(R u1 Z395 1)⟩,⟨Z1373,(R Z5314 u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6000 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3446,(R Z6756 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u93 93),(R Z4809 u117 117),(R Z7578 u28 28),(R Z646 u93 93)⟩,⟨Z1643,(R Z5425 u93 93),Z1643,Z1643⟩,⟨Z2507,Z6216,Z2507,Z2507⟩,⟨Z3689,(R (R Z6845 u28 28) u68 68),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),(R Z4941 u90 90),Z7809,(R u65 Z849 65)⟩,⟨Z1818,(R Z5549 u93 93),Z1818,Z1818⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6410 u28 28),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z4003,(R Z6980 u52 52),Z4003,Z4003⟩⟩⟩,⟨⟨⟨Z268,(R Z4356 u117 117),(R Z7213 u52 52),Z268⟩,⟨Z1128,Z5211,Z1128,Z1128⟩,⟨Z2057,Z5768,Z2057,Z2057⟩,⟨(R u126 Z3302 126),(R Z6668 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z456,(R Z4658 u117 117),(R Z7437 u80 80),Z456⟩,⟨Z1430,(R (R Z5338 u90 90) u93 93),Z1430,Z1430⟩,⟨(R u108 Z2294 108),Z6040,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3522,(R (R Z6782 u68 68) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z683,Z4832,(R Z7616 u52 52),Z683⟩,⟨(R u65 Z1692 65),Z5452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,Z6276,Z2589,Z2589⟩,⟨Z3784,(R Z6869 u68 68),Z3784,Z3784⟩⟩,⟨⟨Z909,Z4964,Z909,Z909⟩,⟨(R Z1867 u68 68),(R Z5594 u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6450,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4067 u93 93),(R Z7043 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37729 ok37729)
