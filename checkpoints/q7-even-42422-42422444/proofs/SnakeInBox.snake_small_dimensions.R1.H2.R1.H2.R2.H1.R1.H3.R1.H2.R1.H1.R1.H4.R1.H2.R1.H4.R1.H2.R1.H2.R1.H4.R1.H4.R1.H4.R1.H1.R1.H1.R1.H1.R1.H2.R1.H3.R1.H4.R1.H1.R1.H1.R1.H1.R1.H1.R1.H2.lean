import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119855828156506) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 138001460928574) (lf 26940786663433) (lf 26940786663433)) (node (lf 129756131049612) (lf 6051198663690790535176) (lf 129756131049612) (lf 129756131049612)) (node (lf 206716307161204) (lf 12348751952) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7379382255801213173892) (lf 102266124582956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11215841098488869093392) (lf 1103478675661520916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 1071931485487497224) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 792721505079361672) (lf 13422805064) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 69823216672799) (lf 134703329050692) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181492323) (lf 6493992585651732906004) (lf 7181492323) (lf 7181492323)) (lf 3277145)) (node (node (lf 1302559) (lf 900822188511789114) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1130512369932877872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941733) (lf 90170691616804) (lf 1941733) (lf 1941733)) (lf 83571944275992))) (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1130493675550572552) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 891787497707847688) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 5167751181) (lf 7527109346167288709164) (lf 5167751181) (lf 5167751181)) (node (lf 12550824083) (lf 137999715434518) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 666609716570521612) (lf 50033349713947) (lf 50033349713947)) (lf 3162411)) (node (node (lf 117108257235091) (lf 123159932829786) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685090993) (lf 138001058660388) (lf 12685090993) (lf 12685090993)) (node (lf 15906676901) (lf 855765298966937620) (lf 15906676901) (lf 15906676901)) (lf 3424613)) (node (node (lf 15100813471) (lf 918844283602698312) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 16443179096) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958125) (lf 747687704002871332) (lf 1958125) (lf 1958125)) (lf 12483387450))) (node (node (node (lf 4630585349) (lf 900814488306286632) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 134699301928968) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 738665111585325064) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 385055) (lf 8412724198492798189612) (lf 385055) (lf 385055)) (node (lf 1107989974287311014) (lf 16442392598) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510321749) (lf 891800696545394700) (lf 6510321749) (lf 6510321749)) (lf 3211583)) (node (node (lf 48929945346069) (lf 136354877866086) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 1130500274633703462) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 101166210138134) (lf 16577781959) (lf 16577781959)) (lf 3359091)) (node (node (lf 12013854883) (lf 9150539935839179931724) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 134703328460868) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 882806693175001126) (lf 2056439) (lf 2056439)) (lf 1032203))) (node (node (node (lf 7231862348606289805445) (lf 837769590141796392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 1130507969470382092) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 909828288926007304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162383)) (node (node (lf 1695903) (lf 12214845494) (lf 1695903) (lf 1695903)) (node (lf 103916399648923) (lf 1130514567479771162) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070927) (lf 891789697939456012) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 6107127827) (lf 8412670160794827784246) (lf 6107127827) (lf 6107127827)) (node (lf 117111478853827) (lf 1130534359494672422) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084331) (lf 882793498230161434) (lf 61030211084331) (lf 61030211084331)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 1117009264277127252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 16845045840) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 101166478983210) (lf 2007253) (lf 2007253)) (lf 1035930178205564986)))) (node (node (node (node (lf 548869) (lf 123154631475296) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 16845283408) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 7010429355525432049672) (lf 5436465227) (lf 5436465227)) (node (lf 2056315) (lf 891820483728162884) (lf 2056315) (lf 2056315))) (node (node (lf 1138699) (lf 119858310889516) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 1130511268542185492) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 5682263784414951669772) (lf 66526426865689) (lf 66526426865689)) (lf 3375389)) (node (node (lf 1812127763) (lf 125358016593996) (lf 1812127763) (lf 1812127763)) (node (lf 12819325111) (lf 16442982480) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 738671708655091732) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 4228112407) (lf 918836587021303866) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 138000521101360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 101166479573034) (lf 15906676909) (lf 15906676909)) (lf 100064618266664))) (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1103478674856214536) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 7305604282303086018568) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 69826975227999)) (node (node (lf 112711552835717) (lf 7527172396562072010796) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680279) (lf 138000118136854) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 765688905285681164) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 116558434312338) (lf 136354072559706) (lf 116558434312338) (lf 116558434312338)) (node (lf 104466222612656) (lf 1130512369127571492) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892455) (lf 909808493958610964) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 1008894837821472912) (lf 8412697192288196706376) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933166964745) (lf 1130511271360757822) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 828759099465662500) (lf 1007735) (lf 1007735)) (lf 14630871130))) (node (node (node (lf 4630683653) (lf 12214255656) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1103463281961631756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 747672310303211528) (lf 14295916739) (lf 14295916739)) (lf 3547567)) (node (node (lf 1187979) (lf 1026915281496997932) (lf 1187979) (lf 1187979)) (node (lf 136901614297241) (lf 137999447965722) (lf 136901614297241) (lf 136901614297241)) (node (lf 761941) (lf 6272640659568023879692) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 88520954912905) (lf 16644030584) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624729795) (lf 1130507971215212582) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 96762929217558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 981896877409255500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 134703462613062) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 101166210547750) (lf 2056419) (lf 2056419)) (lf 918834388870463542))) (node (node (node (lf 581639) (lf 900822184887795752) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 137998105182220) (lf 11879702699) (lf 11879702699)) (node (lf 134154714497172) (lf 7305766411889671651336) (lf 134154714497172) (lf 134154714497172)) (lf 3293455)) (node (node (lf 1140957193) (lf 125356808634426) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029098) (lf 1130534358689366042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018385) (lf 101165002047508) (lf 53332690018385) (lf 53332690018385)) (lf 3490125)) (node (node (lf 102815008776339) (lf 9150566945342316298294) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377182403) (lf 1130511270018580522) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 6272631660065350516762) (lf 61030076604459) (lf 61030076604459)) (lf 3539325)) (node (node (lf 88858040197222780681601030) (lf 1026943868799320160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 134706147213400) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 882802289357127728) (lf 8121147447) (lf 8121147447)) (lf 109960223342664)))) (node (node (node (node (lf 548875) (lf 10200875032) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 1103463281693196296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 666607517010395144) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 108857557385286) (lf 1007675) (lf 1007675))) (node (node (lf 614411) (lf 11543593004) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 137998642053140) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 6272559594774731063308) (lf 66526426767385) (lf 66526426767385)) (lf 3195173)) (node (node (lf 12013707411) (lf 13691240524) (lf 12013707411) (lf 12013707411)) (node (lf 12819292319) (lf 134705073881182) (lf 12819292319) (lf 12819292319)) (node (lf 13134604257418382426180) (lf 7305658332095684329492) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342687)) (node (node (lf 12819112095) (lf 9150566947541339553850) (lf 12819112095) (lf 12819112095)) (node (lf 13490512067) (lf 1130534360165761072) (lf 13490512067) (lf 13490512067)) (node (lf 61030076833871) (lf 96767761317936) (lf 61030076833871) (lf 61030076833871)) (lf 126450682626059))) (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 1103486371437723656) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 101165808287752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 14093884496544902529118)) (node (node (lf 918828891648401546) (lf 8043699245025388494892) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544503578662) (lf 134702925594646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331868874) (lf 6493947545257412608012) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244337)) (node (node (lf 30238650343447) (lf 15033253984) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366442483872) (lf 134701180977188) (lf 103366442483872) (lf 103366442483872)) (node (lf 65427854647335) (lf 999883785980035094) (lf 65427854647335) (lf 65427854647335)) (lf 3391851)) (node (node (lf 2886000675) (lf 1008916274808094792) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 134702925807678) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007699) (lf 7305766427282834440228) (lf 1007699) (lf 1007699)) (lf 15301959780))) (node (node (node (lf 11074084997) (lf 14227767336) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1130488178260787212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 7305676339897124077576) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 1695889) (lf 112162400469046) (lf 1695889) (lf 1695889)) (node (lf 34638576115739) (lf 765696606900404250) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451359) (lf 7010528436916257636364) (lf 69825364451359) (lf 69825364451359)) (lf 3162439)) (node (node (lf 828750302635262088) (lf 837769593363054646) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235375299) (lf 1130512369261789222) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 107758045659158) (lf 1892553) (lf 1892553)) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 1035940072937799756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 1130525565549002822) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 882796791798988838) (lf 1859763) (lf 1859763)) (lf 1035927978913873974))) (node (node (node (lf 1122313) (lf 1117002666804314152) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 134700106694676) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 882780299661443080) (lf 16577716423) (lf 16577716423)) (lf 3162391)) (node (node (lf 5435957257) (lf 112163608428616) (lf 5435957257) (lf 5435957257)) (node (lf 9224227823600260169882) (lf 137999850668070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401323098192) (lf 765699907515662356) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342673)) (node (node (lf 981871590588432522) (lf 1026920777712959542) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 134701583630378) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288167125515646877738) (lf 6494019610548032061466) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441023)) (node (node (lf 127005875364007) (lf 1117015861346893920) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 720652915320127496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712130791) (lf 96762929479728) (lf 16712130791) (lf 16712130791)) (lf 112159515197516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571339755544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 1130488177992351752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 747672307484508168) (lf 7449731143) (lf 7449731143)) (lf 893021)) (node (node (lf 1663115) (lf 8264961094718503436332) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 137999044263958) (lf 12550856883) (lf 12550856883)) (node (lf 52233044189211) (lf 7231790286609372577804) (lf 52233044189211) (lf 52233044189211)) (lf 3260711)) (node (node (lf 945853788618653843) (lf 126458065109076) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819341473) (lf 1130494776941264932) (lf 12819341473) (lf 12819341473)) (node (lf 13134604257418382180388) (lf 828755799856988180) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490145)) (node (node (lf 14966841503) (lf 1116994970625966138) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 138001998348358) (lf 15503843527) (lf 15503843527)) (node (lf 13503584176538181550126) (lf 891817190561988670) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 918828891312324652))) (node (node (node (lf 1089541) (lf 900803496814116888) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1130512367248523272) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632368042000) (lf 6493992579054663139336) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3187075)) (node (node (lf 253969) (lf 8265096202707324796972) (lf 253969) (lf 253969)) (node (lf 855785096552530086) (lf 134703730999318) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510321755) (lf 765699906978791436) (lf 6510321755) (lf 6510321755)) (lf 3522871)) (node (node (lf 10256632915856673923078) (lf 15301689444) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033746499) (lf 1130534359360454692) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 765702099425329174) (lf 15504007335) (lf 15504007335)) (lf 3244399)) (node (node (lf 11476967587) (lf 109959619362888) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 1130512371275055172) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 828755801064947750) (lf 2056437) (lf 2056437)) (lf 1138794))) (node (node (node (lf 13221601413) (lf 15435874344) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1130493675819008012) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 792708306576998408) (lf 48933972369429) (lf 48933972369429)) (lf 3178765)) (node (node (lf 1302663) (lf 125356540198966) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909018) (lf 1103486372645683226) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321435) (lf 891813890684928012) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 101165808427144) (lf 8043699250522946633782) (lf 101165808427144) (lf 101165808427144)) (node (lf 55531042054213) (lf 137999850012710) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983305) (lf 738678310154043418) (lf 16711983305) (lf 16711983305)) (lf 3187075)) (node (node (lf 94569074278532) (lf 1026937271729553492) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 138002265997386) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958565) (lf 91265371340838) (lf 958565) (lf 958565)) (lf 954865384644313146))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1103472078591655956) (lf 16040452263) (lf 16040452263)) (node (lf 16510501062) (lf 891787498916200456) (lf 16510501062) (lf 16510501062)) (lf 3293463)) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 138000521756720) (lf 1564735) (lf 1564735)) (node (lf 1843360) (lf 87970862989332) (lf 1843360) (lf 1843360)) (lf 3490133)) (node (node (lf 1812111373) (lf 8043681238323460374586) (lf 1812111373) (lf 1812111373)) (node (lf 8412670172896167502018) (lf 138001058758704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742765) (lf 8191210137324945391642) (lf 7315742765) (lf 7315742765)) (lf 10201686040)) (node (node (lf 1035927981531652230) (lf 137999045009434) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 828739306377019400) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 107764488208452) (lf 16577781943) (lf 16577781943)) (lf 116557561544788))))) (node (node (node (node (node (lf 90117) (lf 119856096591962) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 138001863581764) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062962225558880396) (lf 6124985639985762959368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 882809986475393086) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 900799099506311300) (lf 109962706092076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 134702523645972) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332377) (lf 999873890375893000) (lf 53332287332377) (lf 53332287332377)) (lf 3244315)) (node (node (lf 1204243) (lf 116561923440716) (lf 1204243) (lf 1204243)) (node (lf 11732412989545260630046) (lf 134703463268422) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 828752501322055700) (lf 15504023779) (lf 15504023779)) (lf 3342681)) (node (node (lf 2080595991) (lf 8043699252721969889338) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 1103492971191943216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941709) (lf 792724804620124198) (lf 1941709) (lf 1941709)) (lf 1116976279532273688))) (node (node (node (lf 1597573) (lf 112160387203096) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1103473177297993736) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 74772159578120) (lf 14966972615) (lf 14966972615)) (lf 2007229)) (node (node (lf 81000834017446539126980612) (lf 8043618180232095678508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 134701314785302) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961290) (lf 8191020978444014092300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195179)) (node (node (lf 117108257235077) (lf 125358956118106) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685090977) (lf 1130507971080994852) (lf 12685090977) (lf 12685090977)) (node (lf 15369543845) (lf 882786896731209748) (lf 15369543845) (lf 15369543845)) (lf 3457381)) (node (node (lf 10805780625) (lf 8043735289215570313288) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 16845832280) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958065) (lf 7010528450110397169700) (lf 1958065) (lf 1958065)) (lf 13422878792))) (node (node (node (lf 1409392645) (lf 981879282806915112) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 137997836812296) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 828753600028393480) (lf 6107586579) (lf 6107586579)) (lf 3318163)) (node (node (lf 647199) (lf 1008900881645305900) (lf 647199) (lf 647199)) (node (lf 1107989974220161190) (lf 138003608223766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 87970326118412) (lf 6510321741) (lf 6510321741)) (lf 3244351)) (node (node (lf 48929945346057) (lf 15436071014) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 134702523793446) (lf 13624713411) (lf 13624713411)) (node (lf 16577781927) (lf 91265370996758) (lf 16577781927) (lf 16577781927)) (lf 3391859)) (node (node (lf 15235080355) (lf 954875279644983372) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1130525565414785092) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 891813892429758502) (lf 2023651) (lf 2023651)) (lf 837769590141796359))) (node (node (node (lf 73735) (lf 918834384642424872) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1130511268005314572) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 101164197216264) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211535)) (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (node (lf 103916399583387) (lf 137999044706330) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070879) (lf 87970862514196) (lf 14967070879) (lf 14967070879)) (lf 3293515)) (node (node (lf 6107389979) (lf 8486457137089800208438) (lf 6107389979) (lf 6107389979)) (node (lf 125907571876035) (lf 1130500274902138922) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 891800697484918810) (lf 59930564976683) (lf 59930564976683)) (lf 3441021)) (node (node (lf 125355869642884) (lf 1035947768177016922) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 138003608223824) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 909828291610361904) (lf 2023543) (lf 2023543)) (lf 102261695397895)))) (node (node (node (node (lf 286727) (lf 125353654567012) (lf 286727) (lf 286727)) (node (lf 90067113590792198824411146) (lf 138003608412254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 7231790284410349322248) (lf 5436465223) (lf 5436465223)) (node (lf 1040507) (lf 891820484265033796) (lf 1040507) (lf 1040507))) (node (node (lf 106507) (lf 123156845821996) (lf 106507) (lf 106507)) (node (lf 1450159) (lf 1130512368053829652) (lf 1450159) (lf 1450159)) (node (lf 66526963769417) (lf 720657313635139596) (lf 66526963769417) (lf 66526963769417)) (lf 3391773)) (node (node (lf 3422773267) (lf 126457528238156) (lf 3422773267) (lf 3422773267)) (node (lf 12819325103) (lf 16845635664) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 6494001592850987663380) (lf 15504007331) (lf 15504007331)) (lf 3244383)) (node (node (lf 6375596055) (lf 8412697184591615311930) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 134701986283568) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906480301) (lf 891806195445710890) (lf 15906480301) (lf 15906480301)) (lf 100059182333963))) (node (node (node (lf 1204363) (lf 125354526933016) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 1130500272620437512) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 738678308946083848) (lf 44535523156041) (lf 44535523156041)) (lf 69826975227967)) (node (node (lf 774698310208405636) (lf 900814490588217388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 134701985955862) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 792710503452557324) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 954846693886673028) (lf 14630764634) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466222612640) (lf 1130514568150859812) (lf 104466222612640) (lf 104466222612640)) (node (lf 61029808365607) (lf 81369766690836) (lf 61029808365607) (lf 61029808365607)) (lf 3408231)) (node (node (lf 1335331) (lf 981894677043822664) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1130512370872401982) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 792723700276658212) (lf 974947) (lf 974947)) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 12482723880) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1130484879725854732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 747672310840082440) (lf 14295916691) (lf 14295916691)) (lf 3383707)) (node (node (lf 1187975) (lf 1035922480751755308) (lf 1187975) (lf 1187975)) (node (lf 16711622809) (lf 1103472078994309146) (lf 16711622809) (lf 16711622809)) (node (lf 761933) (lf 828753600296828940) (lf 761933) (lf 761933)) (lf 3547567)) (node (node (lf 101715631349909) (lf 7527109351664846848054) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161600707) (lf 1103489671985922086) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 12348751894) (lf 1892581) (lf 1892581)) (lf 3375481)) (node (node (lf 1351717) (lf 8412724216084984234060) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 138001997496390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 999900283486847014) (lf 2056403) (lf 2056403)) (lf 954863185889493046))) (node (node (node (lf 1122439) (lf 981886979388424232) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 134699570364428) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 855758701897170952) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 3288473613) (lf 12483117114) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150620029082) (lf 134701181567012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 855765297221779476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178833)) (node (node (lf 120409073901723) (lf 981884782781349942) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747322053) (lf 1130512369530224682) (lf 117111747322053) (lf 117111747322053)) (node (lf 58830516477995) (lf 6493992588950267789338) (lf 58830516477995) (lf 58830516477995)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 9150621011627589025888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 138004682096728) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 882802289893998640) (lf 8523800679) (lf 8523800679)) (lf 109960491778120)))) (node (node (node (node (lf 286739) (lf 819738698689347608) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 1130484879457419272) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 666607517547266056) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 1071965570347958342) (lf 2056411) (lf 2056411))) (node (node (lf 1155211) (lf 136350985551916) (lf 1155211) (lf 1155211)) (node (lf 1450129) (lf 134700107235348) (lf 1450129) (lf 1450129)) (node (lf 12691792317210304249880) (lf 6493920523659648335884) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227941)) (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (node (lf 860289795624386718) (lf 138003608764510) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604257418382426148) (lf 747678907372978196) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375457)) (node (node (lf 14966595743) (lf 981886981804605498) (lf 14966595743) (lf 14966595743)) (node (lf 13893181639) (lf 138001461477438) (lf 13893181639) (lf 13893181639)) (node (lf 69826438324303) (lf 96767761383472) (lf 69826438324303) (lf 69826438324303)) (lf 136348502523944))) (node (node (node (lf 1597587) (lf 10201579544) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1130507969201946632) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 891800696276959240) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14093884496544902529086)) (node (node (lf 918828891447050372) (lf 8412634126500250615852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 138001460477974) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868826) (lf 828747003226963980) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 136354475212896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 1103503965503078436) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 12349341718) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 3422904355) (lf 1008916276150272072) (lf 3422904355) (lf 3422904355)) (node (lf 12101460473106039078920) (lf 138001460691006) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 811091) (lf 891802891542118436) (lf 811091) (lf 811091)) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 14630469672) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 134700912967692) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 828759097586614280) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 1302667) (lf 116560447045686) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 1130496975293464602) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 765688908372852748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 87971199090824) (lf 837769594705231926) (lf 87971199090824) (lf 87971199090824)) (node (lf 1613893) (lf 1103492970520854566) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 108857020432406) (lf 16711999689) (lf 16711999689)) (lf 3473785)) (node (node (lf 10773348923200854310916) (lf 981901275455766612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 1130534361642156102) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 882796792335859750) (lf 1728691) (lf 1728691)) (lf 100064887128118))) (node (node (node (lf 40134926016521) (lf 954875276826345512) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226795) (lf 1130488178797658132) (lf 12819226795) (lf 12819226795)) (node (lf 135254830104774) (lf 8191237149027105013768) (lf 135254830104774) (lf 135254830104774)) (lf 3211543)) (node (node (lf 5436219409) (lf 116561655005256) (lf 5436219409) (lf 5436219409)) (node (lf 1548475) (lf 134701584220202) (lf 1548475) (lf 1548475)) (node (lf 1843422) (lf 855771900063236116) (lf 1843422) (lf 1843422)) (lf 3375445)) (node (node (lf 981886983952621706) (lf 1035927976967716918) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111747289221) (lf 138000118513706) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 828755800259641370) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 819750800901554310) (lf 1035953267077333092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 6051162634893771505672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2040055) (lf 104465953390654) (lf 2040055) (lf 2040055)) (lf 981901276059746388)))) (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (node (lf 837765199746654346) (lf 134700912934920) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 792708304429301768) (lf 7449862223) (lf 7449862223)) (lf 1711434936395595868)) (node (node (lf 1155085) (lf 8412535047308448284716) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 16442982422) (lf 12282388643) (lf 12282388643)) (node (lf 51133398212635) (lf 7305577262904345001996) (lf 51133398212635) (lf 51133398212635)) (lf 3309863)) (node (node (lf 1220629) (lf 14227947604) (lf 1220629) (lf 1220629)) (node (lf 12819308721) (lf 1130496975964553252) (lf 12819308721) (lf 12819308721)) (node (lf 15369789637) (lf 765693306419363860) (lf 15369789637) (lf 15369789637)) (lf 3514795)) (node (node (lf 999903581619609754) (lf 7822338331533634011208) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8486430125394151096454) (lf 138002266783818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 108862389289030) (lf 16040911055) (lf 16040911055)) (lf 94567328989228))) (node (node (node (lf 872488965) (lf 8043735262827291246616) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 1130514566271811592) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 828752500516749320) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 647185) (lf 954857686116761644) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 138002265882646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 792721504743063564) (lf 6241869909) (lf 6241869909)) (lf 3359035)) (node (node (lf 10256632915856606773254) (lf 136354743648356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570617411) (lf 1103475378334548006) (lf 5570617411) (lf 5570617411)) (node (lf 16577847527) (lf 792723697592205334) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 12013838499) (lf 1117002667207360584) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1130514570298343492) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 828759099599880230) (lf 2007267) (lf 2007267)) (lf 16644104312))) (node (node (node (lf 11074183301) (lf 868392) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1130494775330652172) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 792708307113869320) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (node (lf 11585104749883086422042) (lf 1130507970409906202) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195679) (lf 909828289194442764) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 1269787) (lf 8486421108292781178934) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 134701315194918) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040009) (lf 747685509408800794) (lf 2040009) (lf 2040009)) (lf 3219847)) (node (node (lf 125355869642914) (lf 1035944470984310868) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 1130525565817438282) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958549) (lf 828759099868315690) (lf 958549) (lf 958549)) (lf 981886982408585274))) (node (node (node (lf 79791760605864921497911300) (lf 119855223881768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 1130493676355878932) (lf 16040583343) (lf 16040583343)) (node (lf 16510599366) (lf 8781541966586139164680) (lf 16510599366) (lf 16510599366)) (lf 3326231)) (node (node (lf 10805715081) (lf 126457259802696) (lf 10805715081) (lf 10805715081)) (node (lf 34638576148527) (lf 16845832352) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 87970863054868) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 156136825372692) (lf 8265042167208377647162) (lf 156136825372692) (lf 156136825372692)) (node (lf 7822338331541218279556) (lf 1103486374122078256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693645) (lf 747687708834709540) (lf 7315693645) (lf 7315693645)) (lf 918817895927611416)) (node (node (lf 8486322024707295297670) (lf 137999716098084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756131049668) (lf 7305541231908302716936) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023607) (lf 108863999836230) (lf 2023607) (lf 2023607)) (lf 1117009264881107028))))) (node (node (node (node (node (lf 155653) (lf 123154631311456) (lf 155653) (lf 155653)) (node (lf 1333088032240467976) (lf 138001997799494) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129756131000460) (lf 6493920521460625080328) (lf 129756131000460) (lf 129756131000460)) (node (lf 206716307144792) (lf 891817185730150462) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 900803497552822404) (lf 112161729380396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369121227842879504) (lf 1130507970007253012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426865737) (lf 1071931485487562760) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 1543675923) (lf 119860458373196) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719070564040734) (lf 138001998151750) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 7231862348601457147924) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 4228112411) (lf 8486421110491804434490) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1130514568956166192) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 101166211137574) (lf 1941677) (lf 1941677)) (lf 94560953106443))) (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1130494775062216712) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 74772696449032) (lf 16040714439) (lf 16040714439)) (lf 1941693)) (node (node (lf 112709673787525) (lf 8264979109117012951084) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 137999849668630) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 8781316788803793485836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244331)) (node (node (lf 83572884127876) (lf 126458467762266) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685025441) (lf 1103489671851704356) (lf 12685025441) (lf 12685025441)) (node (lf 130307497435301) (lf 891794095449096212) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 15100813465) (lf 954873079279550536) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852103) (lf 138003608961118) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941681) (lf 7305676355290286866468) (lf 1941681) (lf 1941681)) (lf 13691347020))) (node (node (node (lf 2483134469) (lf 94565113888808) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1130525561388253192) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 7231871349203642138632) (lf 1745107) (lf 1745107)) (lf 3350935)) (node (node (lf 647215) (lf 1008900882987483180) (lf 647215) (lf 647215)) (node (lf 12416639129) (lf 138004682096662) (lf 12416639129) (lf 12416639129)) (node (lf 794717) (lf 87970326183948) (lf 794717) (lf 794717)) (lf 3277119)) (node (node (lf 48929945329673) (lf 16643981418) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 138001058676774) (lf 14161584323) (lf 14161584323)) (node (lf 15503777959) (lf 792726996127137814) (lf 15503777959) (lf 15503777959)) (lf 3424627)) (node (node (lf 12013887651) (lf 981896876067078220) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1130534361507938372) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 909828290939273254) (lf 2023635) (lf 2023635)) (lf 837769595577647158))) (node (node (node (lf 188423) (lf 981884780365135912) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1130512367516958732) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 101164197281800) (lf 117112149942421) (lf 117112149942421)) (lf 3244303)) (node (node (lf 7600842271574581133446) (lf 119859250413626) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276715) (lf 137999044771866) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 747678904554274836) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 50031738740763) (lf 8486484158687564480566) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 138001058709546) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076801099) (lf 87971265642522) (lf 61030076801099) (lf 61030076801099)) (lf 3473789)) (node (node (lf 1368103) (lf 9150621008329054142554) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 138004682096720) (lf 51132727140427) (lf 51132727140427)) (node (lf 8523817079) (lf 1071957878195994672) (lf 8523817079) (lf 8523817079)) (lf 102263910383674)))) (node (node (node (node (lf 155659) (lf 126452293746699) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1103458883646619656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 1007723) (lf 107758045757508) (lf 1007723) (lf 1007723))) (node (node (lf 221195) (lf 125355869110316) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 1130514567077117972) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 6051198665889813790732) (lf 53332287234073) (lf 53332287234073)) (lf 3490077)) (node (node (lf 5570256915) (lf 13691076684) (lf 5570256915) (lf 5570256915)) (node (lf 12819325087) (lf 16442982488) (lf 12819325087) (lf 12819325087)) (node (lf 1035953273856082082) (lf 828753600833699860) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151)) (node (node (lf 6375858207) (lf 8486484160886587736122) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 138000521166896) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 882802294725836848) (lf 1957999) (lf 1957999)) (lf 102263909990440))) (node (node (node (lf 1335435) (lf 126454038577176) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 134702523547656) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 747685508200841224) (lf 53331750395977) (lf 53331750395977)) (lf 69826975096895)) (node (node (lf 918813498284261508) (lf 900814491930394668) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65425170161703) (lf 138000520839190) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245001371) (lf 6051225687487578062860) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 116558232961156) (lf 125359358771296) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466222547104) (lf 134701180911652) (lf 104466222547104) (lf 104466222547104)) (node (lf 65428391780391) (lf 101165404733462) (lf 65428391780391) (lf 65428391780391)) (lf 3457383)) (node (node (lf 2617548835) (lf 9150566955237920948296) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130514569895690302) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 855785095276511268) (lf 974931) (lf 974931)) (lf 15301927012))) (node (node (node (lf 9463472261) (lf 13422362664) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 134699569823756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794259) (lf 6494019600652427411464) (lf 1794259) (lf 1794259)) (lf 3178761)) (node (node (lf 1302673) (lf 94566456573996) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 1130493676758532122) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 747674509863337996) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 101715094446217) (lf 8043618185729653817398) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235342531) (lf 1130511269750145062) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 104459510726678) (lf 15504023753) (lf 15504023753)) (lf 3408249)) (node (node (lf 55528357437477) (lf 9150611993433217990732) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385855918090) (lf 134703462678598) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 1071957877524906022) (lf 2056371) (lf 2056371)) (lf 981884783653765174))) (node (node (node (lf 1368199) (lf 102261695397928) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 1130525561656688652) (lf 12819243183) (lf 12819243183)) (node (lf 134154714382484) (lf 7305793433487435923464) (lf 134154714382484) (lf 134154714382484)) (lf 3178773)) (node (node (lf 5435957261) (lf 136351925076026) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150619963546) (lf 137999716450340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348696) (lf 738678309751390228) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211601)) (node (node (lf 120409073868947) (lf 8412724203990356328502) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840344261) (lf 1130514568553513002) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261609034) (lf 7305649328194964455450) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 1035951068054077536) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1130534363252768862) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 891809488611885104) (lf 8523800631) (lf 8523800631)) (lf 954875280517398604)))) (node (node (node (node (lf 548883) (lf 837753097467265048) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 134699301388296) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 87970057207816) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 999907975236354118) (lf 2056379) (lf 2056379))) (node (node (lf 1269899) (lf 11543756844) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1130534358286712852) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987383320) (lf 828743704692031500) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3162407)) (node (node (lf 12013756563) (lf 123159530176596) (lf 12013756563) (lf 12013756563)) (node (lf 12819341497) (lf 138004682506350) (lf 12819341497) (lf 12819341497)) (node (lf 13134568224772871192612) (lf 747678907909849108) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408225)) (node (node (lf 12819095707) (lf 1035930175990972474) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 134703329247300) (lf 15503794375) (lf 15503794375)) (node (lf 69826438291535) (lf 108864000491590) (lf 69826438291535) (lf 69826438291535)) (lf 11543863340))) (node (node (node (lf 1597603) (lf 837753100688637976) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 1103489669972656136) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502292496) (lf 87970057748488) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 14093884496544902398014)) (node (node (lf 139275) (lf 9150503889449974857772) (lf 139275) (lf 139275)) (node (lf 105015777091751) (lf 134703328296982) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331803290) (lf 738678309214519308) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326257)) (node (node (lf 10256524826167014998022) (lf 15033417824) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4765294659) (lf 1130525563267301412) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 108862389141526) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 6644129827) (lf 1035937873914544200) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 1130525565012131902) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 891802892078989348) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15435874315))) (node (node (node (lf 10000375941) (lf 15033172008) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 137999447851020) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7231916385199915925512) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 1433739) (lf 119858981978166) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 1130500273828397082) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 792710506137124876) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227975)) (node (node (lf 101165808427156) (lf 7527172402059630149686) (lf 101165808427156) (lf 101165808427156)) (node (lf 46734412161093) (lf 1130514568285077542) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040037) (lf 108857557303318) (lf 2040037) (lf 2040037)) (lf 3506553)) (node (node (lf 125905692565667) (lf 1008922871877861460) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 138002265931850) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 891803991053746214) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064887291958))) (node (node (node (lf 40134926082057) (lf 1117004865827602472) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 134700913033236) (lf 16040452267) (lf 16040452267)) (node (lf 14899888326) (lf 7453376393276635529224) (lf 14899888326) (lf 14899888326)) (lf 3227927)) (node (node (lf 9731940489) (lf 119860189937736) (lf 9731940489) (lf 9731940489)) (node (lf 12685107373) (lf 138000119103530) (lf 12685107373) (lf 12685107373)) (node (lf 15101313184) (lf 882793497827508244) (lf 15101313184) (lf 15101313184)) (lf 3391829)) (node (node (lf 981886983751221386) (lf 1035927978309894198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311429) (lf 1130525563669954602) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742821) (lf 765696604954247194) (lf 7315742821) (lf 7315742821)) (lf 9060024331)) (node (node (lf 1035923583015338118) (lf 125352782151780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 891820490707484740) (lf 16712130743) (lf 16712130743)) (lf 981901276328181844)))) (node (node (node (node (lf 1138821) (lf 100065759117336) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 137999447818248) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 101164196741128) (lf 13893198023) (lf 13893198023)) (lf 2056429)) (node (node (lf 24740152582149) (lf 819749697295401004) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282388627) (lf 16845635606) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 7453151215494289850380) (lf 52232909905947) (lf 52232909905947)) (lf 3326247)) (node (node (lf 5704458261) (lf 136353669906516) (lf 5704458261) (lf 5704458261)) (node (lf 12819308705) (lf 1103478676735262756) (lf 12819308705) (lf 12819308705)) (node (lf 125909316706469) (lf 792714904183635988) (lf 125909316706469) (lf 125909316706469)) (lf 3375461)) (node (node (lf 10805829785) (lf 8043699260418551283784) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 16443179088) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 6272640672762163413028) (lf 16040911023) (lf 16040911023)) (lf 94567329153068))) (node (node (node (lf 1409359877) (lf 954846692342661144) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 134699301863432) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7305649318299359805448) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 385035) (lf 8265123224305089069100) (lf 385035) (lf 385035)) (node (lf 1107989974287311026) (lf 16442327062) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241869901) (lf 855771899526365196) (lf 6241869901) (lf 6241869901)) (lf 3391803)) (node (node (lf 1253401) (lf 15301853284) (lf 1253401) (lf 1253401)) (node (lf 5570650179) (lf 1130496976098770982) (lf 5570650179) (lf 5570650179)) (node (lf 16040911047) (lf 101166075904022) (lf 16040911047) (lf 16040911047)) (lf 3309935)) (node (node (lf 15235063971) (lf 8043735291414593568844) (lf 15235063971) (lf 15235063971)) (node (lf 110514207752328) (lf 134703328395332) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007251) (lf 792724799788285990) (lf 2007251) (lf 2007251)) (lf 16643981323))) (node (node (node (lf 13221666949) (lf 16643981352) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1130496974353940492) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 882806691161735176) (lf 51133264076821) (lf 51133264076821)) (lf 3244301)) (node (node (lf 1695879) (lf 12214681654) (lf 1695879) (lf 1695879)) (node (lf 105016045559979) (lf 1130511268944838682) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321423) (lf 101164465651724) (lf 15101321423) (lf 15101321423)) (lf 3490121)) (node (node (lf 3959676955) (lf 918834386655871030) (lf 3959676955) (lf 3959676955)) (node (lf 97926090784102505085681668) (lf 137999850078246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136354878750920) (lf 765699907918315546) (lf 136354878750920) (lf 136354878750920)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 1117009263874359380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 1130534361910591562) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 792726998811541546) (lf 2040053) (lf 2040053)) (lf 981886982677020730))) (node (node (node (lf 79791760605869320014209030) (lf 1117015860944044072) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 1103473178103300116) (lf 1450033) (lf 1450033)) (node (lf 135254830104774) (lf 74772696924168) (lf 135254830104774) (lf 135254830104774)) (lf 3490073)) (node (node (lf 11879456905) (lf 13422641224) (lf 11879456905) (lf 11879456905)) (node (lf 34638576148511) (lf 134702926397502) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 6125057704176870785044) (lf 6913040483) (lf 6913040483)) (lf 3178841)) (node (node (lf 156136825372684) (lf 8486403096093294919738) (lf 156136825372684) (lf 156136825372684)) (node (lf 8412634141899923931268) (lf 1130507971886301232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 765702107344224292) (lf 7315693613) (lf 7315693613)) (lf 954846692946640920)) (node (node (lf 26940786663461) (lf 138000118751274) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713499443340) (lf 666607513118081032) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039929) (lf 108863999901766) (lf 2039929) (lf 2039929)) (lf 116557561708628))))) (node (node (node (node (node (lf 286725) (lf 1117015861950873696) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 138002266234954) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 828743704423596040) (lf 1695823) (lf 1695823)) (node (lf 136905708437688) (lf 104459510874174) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 900803498022609030) (lf 116559775957036) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1369121227842846736) (lf 1103489670777962516) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48933972287513) (lf 666609712141336588) (lf 48933972287513) (lf 48933972287513)) (lf 3326235)) (node (node (lf 1812111379) (lf 123158993305676) (lf 1812111379) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 138002266587210) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 738671708118220820) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 6375596059) (lf 918836585679126586) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 134701986218032) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676941) (lf 891803996422455334) (lf 15906676941) (lf 15906676941)) (lf 1138728))) (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 1130496974085505032) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 720660611901636616) (lf 16040845519) (lf 16040845519)) (lf 137455329968316)) (node (node (lf 112711552868493) (lf 837764095804915756) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 134701583253526) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584816600607743361050) (lf 738667307118805004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260715)) (node (node (lf 954846693886673028) (lf 14630600794) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416589985) (lf 1103490771363348516) (lf 12416589985) (lf 12416589985)) (node (lf 9003074083391570215076) (lf 891794095985967124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539301)) (node (node (lf 15100813457) (lf 954873080621727816) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 138004682702958) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973843120) (lf 765702102512386084) (lf 15973843120) (lf 15973843120)) (lf 14228217940))) (node (node (node (lf 4630618117) (lf 1116987273641295912) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 1130534357481406472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 7305658325498614562824) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 9150611975841031946284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622839) (lf 134700913082394) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 738667310608580620) (lf 6241820749) (lf 6241820749)) (lf 3309887)) (node (node (lf 1261056275853246472) (lf 1032298) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15235326147) (lf 1103486373450989606) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 101166478606358) (lf 131407143297191) (lf 131407143297191)) (lf 3473779)) (node (node (lf 15235113123) (lf 9150566957436944203852) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130514570432561222) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 101166210482214) (lf 2023603) (lf 2023603)) (lf 900819990360948790))) (node (node (node (lf 319495) (lf 100064014286888) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1130514566540247052) (lf 7449600047) (lf 7449600047)) (node (lf 134154714497220) (lf 1071957875511640072) (lf 134154714497220) (lf 134154714497220)) (lf 3260687)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 1130525562596212762) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 792714901499068436) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 85232590957989897410068490) (lf 981884781439172662) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 1130507971483648042) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801067) (lf 87971265708058) (lf 61030076801067) (lf 61030076801067)) (lf 3506557)) (node (node (lf 56628540153895) (lf 119855224012890) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162635) (lf 138003608223832) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147495) (lf 855780692129726512) (lf 8121147495) (lf 8121147495)) (lf 102263910547514)))) (node (node (node (node (lf 286731) (lf 9329164394) (lf 286731) (lf 286731)) (node (lf 90068884532267570048622602) (lf 1130480481410842632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 7453151213295266594824) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 999906875724660804) (lf 1007707) (lf 1007707))) (node (node (lf 352267) (lf 126455380754476) (lf 352267) (lf 352267)) (node (lf 1450157) (lf 134700107169812) (lf 1450157) (lf 1450157)) (node (lf 66526963769369) (lf 6124985642184786214924) (lf 66526963769369) (lf 66526963769369)) (lf 3522845)) (node (node (lf 10403094675) (lf 136353133035596) (lf 10403094675) (lf 10403094675)) (node (lf 12819292335) (lf 16845635672) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7231871355800711905300) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 10805829787) (lf 981886980462428218) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 1130525564072607792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324327) (lf 891809493980594224) (lf 69826438324327) (lf 69826438324327)) (lf 123154362794024))) (node (node (node (lf 1597579) (lf 10201415704) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 138001058430984) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 792721504474628104) (lf 53331750363153) (lf 53331750363153)) (lf 69826438225983)) (node (node (lf 7527046280383705464964) (lf 7822338316140471222316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161687) (lf 16845832214) (lf 65425170161687) (lf 65425170161687)) (node (lf 120410684874907) (lf 6272586616372495335436) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 116558434312324) (lf 126458870415456) (lf 116558434312324) (lf 116558434312324)) (node (lf 104465954111648) (lf 137999715794980) (lf 104465954111648) (lf 104465954111648)) (node (lf 61029808136231) (lf 855768595756695574) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 2885984291) (lf 981894678385999944) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 138001460625470) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 101166076330020) (lf 1007715) (lf 1007715)) (lf 15301640203))) (node (node (node (lf 10000343173) (lf 13690830888) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 137998104707084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 828755799051681800) (lf 1728707) (lf 1728707)) (lf 3211529)) (node (node (lf 1433745) (lf 109963377180726) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 1130494776270176282) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 828755799320117260) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 101715631349897) (lf 8486340043499488362550) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161633475) (lf 1103490771497566246) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 999903577189629974) (lf 2040039) (lf 2040039)) (lf 3424633)) (node (node (lf 10773096719422698307588) (lf 1026932873683042380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 138001997561926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 855775194571587622) (lf 1859795) (lf 1859795)) (lf 1008906381418037302))) (node (node (node (lf 1630343) (lf 102263037575208) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1130534357749841932) (lf 16040468655) (lf 16040468655)) (node (lf 14967005383) (lf 882780299124572168) (lf 14967005383) (lf 14967005383)) (lf 3195157)) (node (node (lf 3288473609) (lf 12483280954) (lf 3288473609) (lf 3288473609)) (node (lf 9224218816401005428890) (lf 134701315784742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348688) (lf 747685509006147604) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244369)) (node (node (lf 837756402512576650) (lf 9150593966940080570422) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 138000118448170) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609002) (lf 828753601236353050) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 1117015860944126048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 5460866824533992112136) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798647) (lf 891809489148756016) (lf 7986798647) (lf 7986798647)) (lf 112159515033676)))) (node (node (node (node (lf 548899) (lf 1116976278524985368) (lf 548899) (lf 548899)) (node (lf 6862972516324592599178) (lf 137997836271624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 738665108095549448) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 130849266401360) (lf 1007725) (lf 1007725))) (node (node (lf 1400971) (lf 8043600165833586163756) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 134700509380630) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (node (lf 12819341489) (lf 1103473179177041956) (lf 12819341489) (lf 12819341489)) (node (lf 107598678076771388835266596) (lf 6494019607249497178132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440993)) (node (node (lf 14966579355) (lf 102263037968442) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 134703463465030) (lf 15503777987) (lf 15503777987)) (node (lf 13503516619794991923246) (lf 12349341784) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 837764098019508268))) (node (node (node (lf 7158066364012550996100) (lf 7822320290746845429784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1103490769484300296) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 6272631650169745866760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162371)) (node (node (lf 139271) (lf 918828890439909420) (lf 139271) (lf 139271)) (node (lf 135802102669479) (lf 138001997414422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020317460381850) (lf 747685508469276684) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359031)) (node (node (lf 10256632912558071889926) (lf 126459138850916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5033730115) (lf 1103512761596231716) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 10738139158) (lf 15504007367) (lf 15504007367)) (lf 3211631)) (node (node (lf 11208532131) (lf 1117002666804592712) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 1130534361105285182) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 90165859713060) (lf 2023669) (lf 2023669)) (lf 1106026))) (node (node (node (lf 11074117765) (lf 15301640232) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1103472078054785036) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 1695883) (lf 123157516910646) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909034) (lf 138001058578458) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357382577569822) (lf 882806691430170636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260743)) (node (node (lf 101165338624136) (lf 7822338321638029361206) (lf 101165338624136) (lf 101165338624136)) (node (lf 55530505183301) (lf 134701315129382) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876169) (lf 5906235414) (lf 1876169) (lf 1876169)) (lf 3539321)) (node (node (lf 125905692565637) (lf 1008922873220038740) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 134703731114058) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991349) (lf 891803991590617126) (lf 991349) (lf 991349)) (lf 918836587893719098))) (node (node (node (lf 79790579942186610048679940) (lf 119853881704488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 137999447916564) (lf 12819226791) (lf 12819226791)) (node (lf 16510599378) (lf 891787498379329544) (lf 16510599378) (lf 16510599378)) (lf 3277079)) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (node (lf 1548461) (lf 134701986873392) (lf 1548461) (lf 1548461)) (node (lf 15101313184) (lf 891800697082265620) (lf 15101313184) (lf 15101313184)) (lf 3473749)) (node (node (lf 8043618172539877081226) (lf 1116992771602710582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182341) (lf 1130534359763107882) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742797) (lf 101165405241370) (lf 7315742797) (lf 7315742797)) (lf 83571943735320)) (node (node (lf 1035927981061849222) (lf 137998105485324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 6493884492663606050824) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 909834889216999492) (lf 2023655) (lf 2023655)) (lf 1008922873824018516)))) (node (node (node (node (lf 1204357) (lf 102264782405656) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 1103472077786349576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 855758700152012808) (lf 14966972619) (lf 14966972619)) (lf 2056381)) (node (node (lf 3020038157) (lf 7379535393577343860780) (lf 3020038157) (lf 3020038157)) (node (lf 12550824099) (lf 134701180551190) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 666609716033650700) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 10182981044251920580612) (lf 14228111444) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819243169) (lf 134702523777060) (lf 12819243169) (lf 12819243169)) (node (lf 15906676933) (lf 101165002588180) (lf 15906676933) (lf 15906676933)) (lf 3391845)) (node (node (lf 123705863954585) (lf 918844282260521032) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 16845832272) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 828753601907441700) (lf 131407076245678) (lf 131407076245678)) (lf 12214951990))) (node (node (node (lf 2483101701) (lf 11543085096) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 137997836746760) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 738665111048454152) (lf 5704933395) (lf 5704933395)) (lf 3252619)) (node (node (lf 385031) (lf 981879283881033772) (lf 385031) (lf 385031)) (node (lf 1107986675685277862) (lf 16844980246) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761947) (lf 882793497290637324) (lf 761947) (lf 761947)) (lf 3522875)) (node (node (lf 13745439023113) (lf 15435907174) (lf 13745439023113) (lf 13745439023113)) (node (lf 6644392003) (lf 1103478676869480486) (lf 6644392003) (lf 6644392003)) (node (lf 16040911015) (lf 891802890870751254) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 11476983971) (lf 954875278302806092) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 138001863278660) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219)) (lf 16644137080))) (node (node (node (lf 13221798021) (lf 1032232) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 1130500272888872972) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 891813890416492552) (lf 48933972254741) (lf 48933972254741)) (lf 3326221)) (node (node (lf 1433759) (lf 136351656640566) (lf 1433759) (lf 1433759)) (node (lf 105016045559963) (lf 1130512368456482842) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321375) (lf 891789697402585100) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 6107160603) (lf 918834387998048310) (lf 6107160603) (lf 6107160603)) (node (lf 97926681079912863791333380) (lf 1130525563401519142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030211084363) (lf 855771900465889306) (lf 61030211084363) (lf 61030211084363)) (lf 3391869)) (node (node (lf 125355399856260) (lf 116556689129556) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 16442392656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 909828291207708714) (lf 2007269) (lf 2007269)) (lf 1026922978950807610))) (node (node (node (lf 684626317392527492) (lf 100067101294636) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189365801) (lf 1130496974890811412) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287332425) (lf 999873890375827464) (lf 53332287332425) (lf 53332287332425)) (lf 3522841)) (node (node (lf 11879587985) (lf 136352864600136) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705591) (lf 138001461280830) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 6272631656766815633428) (lf 7181475939) (lf 7181475939)) (lf 3227993)) (node (node (lf 1279072873453092876) (lf 900822187169611834) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670170696942895236) (lf 1103489672657010736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 792723705108496420) (lf 7315497005) (lf 7315497005)) (lf 1026904286984699928)) (node (node (lf 22542605918217) (lf 138000521404464) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 720657313366704136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 111063023091786) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119856096428122))))))
set_option maxRecDepth 524288 in
private def p29258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ec18e85c10c2a172c578806d056a0c4c0fc81990a8e11f274dc0f51dcd1e1606680d31d35021679c808505961e1272dc6151e511e162c682f91126175c3048e1f112902163c28f3904f60c747ab806b00fe021406885510b3d1e167b78f39063a3ac479e8785003e3aec7788e5a9e530b141894edb8b3e14f423e47859d621e1475d8ef11e720c7479e8f6f1cb72bd442282011439211613d825700ce3b6c203859f0a52396c78b4785806600ac0188f3904f60c7479e8f6f04ae07940338eb10c2607647ac8843108a1e147508407078a167c1ef85291e522db27b7c31d0c2618540c081731e773cec54e4efd9dfa16527b6c13302120414539459580ce199c34c80c70b2a07ba79cc27d1e0d1a863ac86a096372c6c79c8a5c9ed703d403f4f698c262db472e8b6a9ecf019c12d8639818e198431c8f658d5a0a1a7b1c09704e6185410d82211db53d860d8852f03dd3c067808ea29ebf1d2434b4f5d955229fc5138f5b827e04ca7acc1fd0402288258dc22d044a2c6a7abc01f009a013c75d8f5594aa29dc0bc8ac89ea71d243284f518c2628ec72e8a389e6f019c1008f369e9f019409a4f4d8ad22d527a5c613082a10647a4cb551cba2d4277dc0651df53d1e07980c68d771db435d4f45868610127a1c0e106253d063098f3f9cba2f2a79ec0ef14393cee0c18ac89e73088c52c4e4f809e393a79bc03d00ed3cd630a85cd0b82064418e82bf06253cce5aa852f178d196e3ad865a9e630a947514e258c262b3c570852f1cba2b7a325c5b50c3638943a046358c9618d2797c5d70c9639ca759c5130b6a3acc38e4f2d8eb61a8a780cf010d2d3cae0338f169e532d5451d8f1701de396a793c6610eb21962792c059015d3b9e0498ee69e4700ec321807b03d6193400b86390da20e22790c41508322f1a779c6db0c8b031c322866a8c871a5434d86390c86193436c8ef29e3f1994063463f818e198433286390c7e193436a8ef39de601ea78ec7490da93c6e033806916a13c660d5821e9e2f06c40f54f158c3e0cc2789c339071d3c46018821e9e1f2e1472e8b808017023c11280eb00153c3672e8bd09e1719d40994f0980ee00140994f078c3a169a77fceff018d3c163a486749e0719d4780c7490cc93bfe3338efd9c9604ca77dc0c70cca18fc33a813a9df3031c33482850d67190c3594ef79dea2b9c0c58a989deb060c0c38ac29de700241c4400b84b6184c1408ea10d5a002c03280690c722aa455b86a11cba08342b48aba9de302340478ad29ddf03cc0778a3e9ddb163c4474eeb81263a6a774c7590ce13b9e02680aa9d7f019475f4ee580ee3b8e0638e9d9d3a1932770c27700da0ad40f94edf877211e276ec2a51da93b6e12b80671d413b660c181329daf09dc15f4ed5850239640f44ed38eb21a52768c06b00fd3b3630f861d0c2a0934128809704e63b32767c2511d9b06e410f4ecb8eb21b42764c40b00d2061c763c0c70cca3b1631f8ec38daa0e1a760cec1174d3a2e30f8e8a9d2b17342e0806d057e3a52760c31d16293afe0848ebd818e199431f867502693aee0ca8e829d73015c0554eb78cee1cec34c4eb5826601dc33887590c9919be3ad866e9d671db43a04eb18c2a078e04b81e29c8702647214eaf8c861a6a756ce5d08f93aae3b78ea98ec21cc2753c69b018e190c33441e384e6086a0edc1db0042078a752c6150c2605ce04a81729d4706c40f44ea185023a7e06386ad1d3b1d643304e9b80aa02aa74cc613082e104c74bcbd31cba2f7274ac61501b2036c1894e9386260664748c5cb0b8211da747c0cd019e0c4a746c06b01093a2e07e83309d13008c01a81d89d0f17ac319864b8ed6192c3aec75d0c353a1607d807e9d0718543098e81812a05da70fc5e51c3d39fe2e585c10736108c23b4e7d8bf60b1414d82bc8d7317841b584668c93192435c41c38382070c2ea4e7b8ed6192c3a585fe9cf313142764e778bce17fa73ac16302f539ce2f28704858f17d42ee82c70c0d1d162f686348d6f1db435b47058c1618d2344c7450b6919f6382876d0d11191e323867c9ce31db43824e6f8e0a1db43a54709894a16d438487510e8939b630a82eb05da0a7c10c4e6b85260a2c0724e6984e6085a733c2710431110e21e844306ba006436687590c6d399627587178e9e1d4438b4e63803e00cc1bd4e6185d6395c04b81b904e6086272fc06b01fa01fa716c3491c59397604c841d06920f7a72dc2831cb31a543ac86ac85df185417a82ee9caf18541774e5585ee189a729c0d101c206a2728c06f0bee0e6a727c06b01f60524040400180120014000840b074a0e1c09a8e4d8dae392e39d86769c9301bc20e839b0a8314dc2a085d49c8f064c27241bd8c361c843a88762837706ec0de85d488eb17dc23a806f083a0e6a722c099148a390e20f83de9c83109c0724e3f8b86173c23b4e3d881210d271dc0fb00d6053c03f4e39829604ba71bc615132d38d603580fd010538ce03583bb010538c62188e2f8da21d643754e2d813210741eb447b88f6171423a4e2b9476127c52246038bd2123c3014e29897a183c1e185771c4f128c30d87051c4b1db43ae4e238bae18042898e218e9a1c7e3b0871e9c3f1804319874b1c3b1db43b54e1b822e05c270cc5d70bd2180a225c449089600da0fdc1bf04e207ea2ffc5d70bfd) (q (ReplayFast.packedGroup 6 0x3ef47df81b105a6254c18186c30d8a1d2439d86970b2a07bc74c8b149f9b08040c98f831e132e941938b8e90c72d947d18b2080172c647848aff001608045c9832716f9002e2c88f0915b62bfc58c85cd0b820b0c06f8fd71f9a218c0058b929fb715a45b3400b8b222b6c0468f710302033406f80d300c618541938ba301de095c7ed8bb708363a84110821b16ce002c75cc22314c23ae45914fdb84ae038406f859f0a5207ac7ecce59050d3c2606f8fd71f9a2c6479a8fd91e12095c12e8af915ea0a3c7584f098b222b24046818101c2037c06980630c2a2bec18d8af901de3f6c58a859f0a520a1c35887490d2e07ac78b8f089fb72be420d8f669fb3080457d831b15f13f5e0c9819915fd3f561cd839d00f53f4e3b08fd18e8616d2431cf710212060403188631f9e07a2431c0e101be034c309861d0c2a095c12e8b7d16ce087c7d5803514c20f7c5d78401175a0fa44314f199e323f3e34d870f0cf204ea7e6cbb51e6a2c4a7e5c1b105a63d26110820a9df32b9c0c98ac896332bc40c98b5f1e92037c79a8b490b222b3c046818101a6018c30a8b19167a086c110828f168203bc12c8ef89633037c5788f351692097c0c98b5f1e922c645a0832716892c662c88acf011a060406680d300c603bc77c8221044a088c52d8eb916313f2612b82869f8b018c0ff803f00ed3f0e16983029f173d4c3584f7b9dc601f27b8c0df01a618540d581b11ef53ab61d88bb29d3314a42cf467196ee3e8c59c45918b22065c7d28fc31d5a19c420d8f3d1d313ab630985c10b96023c0488ead16d919c67d2818f15ea063c3388fc51ee23e2c0ca818101c2037c06c80d300c6184c30a8175006200cc08183df026619dc39d86670dae031c12f826103ea2eb45db85290a8e3c4c5d54fc784be09545be4fc5831e3ef27e1c18f032e2c4a7ddc0e101be104420a8bd117da3e462a3859e9ee33e442c8c5911ee13d263098f489f73099c5bb4f91854a065c06f80d90b82172c7c881f89f6f14a40fa4faf8c5e16627c5c591154a3e94554815b14e6038406986130c2a3cf4562856915760f7c01981749e7b038406f8e858a7e167a2c8cfb7031e01c42c88e851e7a2be2742c591031e3a141008af89d0b3ebc0c7818101a6184c30a8fb904c63ad47c58e849e33037c06986151d4607a4784cf1915e93ad60318f090e1e1a6c0f48013000e3ad22c8c18f032e16445894f0980c6195433c8f0890cf106c74c45918b223ee47d781950b9a17040f282c310ce063c7dd4fc1960e39745824591831e07fc7de8fb90b223efe57a8fa315d93ef60788b0a8b23098c7d7815b14e6063c0cb818101c2037c03185910e761b141828b131f7718bc2d18b149f73063c0ca8afe9f5f3ebc7dbc18f15393ebe0c7819505562bfa5d1cb7d05562ab22c8c25d0362023c3338699018e07bc29485910b3e3a645f64b0f961e2abc0a18ba29f5b1c3c3544b0f8bfa3ebc7d68071161d3ece7d98ae89f4706e47d14fad84020c9c7d64fb385a62dda7d6cfad063a2df27d6c13d05f23eb27d7c5fd168a3ecc7d74fb5837209327d9c31d15e13ec636486da9f5f04f47d6c5cd0b820b0c1664fab8126185411b821a9f533c9c0634f719ee22bc27d3cb6305a62df27d2c0971e293e8e30a8097046608727c5c13f15393b860db8ee0961f3e2c5874fa182f229827cfcf530cb93e6e169820a9f13023c1054f6f8bae3e22539c5b91ee216e40388a731ede054a7c0c61f0c3a1854128824f1edb09a410f4f158c2a3e6a742cf1514ed38e63b786bd8ec21af2539c5b9105e19c654e813f1ede29da2dccac90ce23db453985b9143201ac0278e848b733e7c56a8f6d14e6216c2dc85cb0406080456b8acd159e016c0db81df0a46119c71c46719eda29cc338814b15ad19c642d8f811eda29cc7cf813d15aa0a9454c8f3b00ca04e433887590c9a3e8c50c820304022b34567805b036e2b940ef8fa10a46010456e4fa3829a2b5a7cfcf771f0217342e082bd064e2b227cec6f11f331b2432f4f6d9f020a9442d811b1f3a04f456b8ac9029e2a6450c8ae500ca00f47cc8adb03123db433887590c9a3e7c03c80f115c53e8607780791f3f0ec45714f99856a0c7c7cc423d812603e411e8eb88c8b19143784f9d905e2a640a08ae49f3706fc138821e9f332b3c1008ad49f2f09ac0f94f958c023e4e30d874d0ec21d7a7c8c54508f93e3e2e08f8d8b9611ca74ec0c71d3a01e27c5ca9d028628727c0c8dd1f163e0417f89468e2f1c5c2764f8b8c2a23aa7c0c61511d63e0446e4f898bca18027c3c4f909c93e162a281f88e0f1d843834f81928e18247c187451f021dba7c1c5c10b963dfa7c0c7610d7a3aea7bfc4cd08ed1d3e3a8874e9efb19a406346f58ec21bd27bdc21f16cd3de603386151d4607a478c8ad29eef0c6c56b4f75975a10545db4f73832a0c4a7b8c18f1d493dbe04a86130c2a3c5279cc0950c26185401e8a851e2b043c0ba4ebb852e0bfc16c476b8eda1dac7394e9595a615a45704085810a3ce2745c0fb1d15021604285cd0b82185413d8f1506263a5415f4e2b9c56286274ac27b010a3a54758853f0b3e07d4203842700623aec7788ef7155e01945b28b9f04aa03cc77c4f15810a09f40c88f149eaf095412b8b3c9e53109c272408584fa02147948f069e93105c2098f489e53) (ReplayFast.packedGroup 6 0x3c5410f8785035606e47de5003805203927f7cf5516522e047f4c22301093f7e30a809704ea087c01a861308420f7a7dec063178e2f545aa8b2b084a03c4206826303fe167c29483049d4f105c24f808d0016184c30e8785013210841ed83df006a0ccc1a184051d4e03dc76480e504ea2dba3c2c0630c2a2db45ea80971e2a09d407887849f77127c00586130c3a1854583809908420f6c1ef803506660d0c2028ea71d922dbc13a821e9d93023407883a71d913a9e30a825304b2039410f80f916c51e1610f83a716aa06e41318b2b0cd7031c0ff803f0b2319947a9807a8017002c0c98e9085533e445e5400b9f7a002c2c880e101be184c3c282a915be39747c8900285531e142c8800b1f4a3bc40c080e101be018c154866b0322064c7e08fbb018e198c333875b0e761a0435186e10e1a3f7c7c886131fbe39743048ea71e7a38dc084816705a60b545008bb5175a15a41e783cd13ce005c19e833f099618a47f7820c9e7b2b1479e8bb69d4f2d9c7b48b751d4e2dda7efcab716d62eac79ec10915db0b4c0b3466b9e7a19ac0cc82a90f0a184c30a8aed1fbe402c72e8f7505a6264c4c785931fd1402e5e98f211fd7103c7a04fdf95da3cf406f80e100161e1433581991f820aa42c88fa51de206040318613018e198c3ad86810d461b8458a8b051cba38dc084816705a62bfa71bcab315763fb41e74a6386362d92335cfdf0b22298c0cd42af8cd6031a154c7850b22002c7d28ef10302038406f80d901a6018c30982af0322064c7aa8fc11e923eec06386630cce1d6c39d86810d461b843628f3d1fd639747fc900905a6182425f8ff117b6281c24e862f1c6e0aa41834ff1897e0b4c30486150ad2127c2508fed132e083c10883cb141618ac7f850099586127c55d4ff997da127c74b4feb9f4a3d24169861317a62f4424f862f178e0c1c1ef82a51fd53fde562841515753f967d28b6b1f223f927e0cfc104be09845d58f91176d3f067d28b6716d63e447dc42af9f823cf41578b149fd33a5c2048be49fcf1d2431e4fe59ed210545bb4fc19f8206640058fa51e7a3f94544cfb915113f967e08f3d02c61e142c8800b1f4a3bc40c080cd01a6018c30980c70cc61d6c34086a30dc22bb45828e5d162a3f5c5838fed0ad20f2c10783e1014208840588a549f832c4c3c28613093e3f027ddc0e101be184c7f3886717a23eec7f24fe79f222f442068bca9d2f184c74b4f558c262eac5da8e5d093e2eb27a4cf69093e2dd2544cb6704c22eda3c2c3850b82172c7f387851fbe298e18d8afa8f0b1e1457f44d78c5e135a3c2c00b1e7a16447d28ef11fee06040318fb9018e298c7f4878494c73fdc79e800b0b22038406f80d901a6184c80183df1ff20d0c56e47858b22002c7d28ef11fee06040318f3d1f72031c331875b0d461a0406680df01b2034c3c28a631eaa2bd4169900b02ce004c083820b1512088402c80aa94c71e142c8800b1f4a3bc47fb818100c63cf47dc80c70cc61d6c35186811fbe03340698aed05a6403c0b39011002a004c531820b044202ac80483a714d12bb60058a779f4a2bd2154c5610ace0aa23c2c00b1f4a16447788f3d1f723fdc0c08063018e198c3ad86a302c63f7c3328749201e40440b086750f0a2a7453b813f02691e162c8800b1f4a3bc452a8af515da1e140d78f48a0232bd457681af0452082a531c00b1f4a3cf47dc8ff70b223bc40c080df01b2017402a900b14c5403e005859101be03640db823d03ea3d5402d900d8a96077a804c59100163e947788ff70302018c79e8fb9018e199c39d86c50cca1d2436a80df01b24022805c063018e199c39d86c50cca1d2436a83a3066a40261c490078a5240160fc82a50605400e0058fa50b2240065398fff9d2a2ba21e7c569079d3ee612f8fb89ffb13347fdc3851f1d3fe633287490daa0ccc01a806307463edc1c44ff79e7a3fd620c840b17c92e9618d8ba49fe73d4c3774ff1836a06cc7f7c57f0c953fb612f82d3002a005c0b383c704213fae01a81f29fd30e142e085cb1fcf064c23e463f80c618fa784cef307190abe20a86131e12106c7f342a9855e0aa43254fe78832064c7864fe59cba2f6a785c7491e153c867908bd308222f727f1c22316cd3f8633080c69fbf3c1c79ecf3d00153f767e3825916cd3f567788ad303620c127e6c53d17013e0e7c1826504ce2d227c1cb6104c62eda786cf0d17b53de611082829e3319347ea4ea78c5e127c26b4b198c26182430a862f05a6264c1838997093e127424c85670ac22d545038861855a0a9c32546c38ad2263a005c00b1d210c1675381ea8017002c0c98a9c801717342e08b1900160be416186c3060916560c08fce860b0c147c18860860b060415582630b2a0c14084806303263c62784c613082a10647e0486185f21644784819a8d872c6400582ab0b9a170417c82c30b2a0c14131806304fa03bc3618f831ef221845f64f7985f2187c0c9832c90c3023413186151ef22dd416988609ef3060407080df01a6184c30a821f043600d411083df1d4210545ed46c381c2037c2cf852903db3f640f6430584c616440c080df01a63be47bc86950d2e1d643a486ad0d860c143178ae90b462b5407782868b2b1644100859515922b5c1938ad48b2b07fc10082ab04c6060407080df00c618540468fcd15f2))) (q (q (ReplayFast.packedGroup 6 0x2c0318615012e3c541398eb116be087c189822104ca06ac0dc82a5166a07fc0f486950eb21ab41408f34845f25ec24c8bed082a0234031818504ce031c331875b0d021a8c370822f1f4a3fc45ba422f92f612645f68415011a06140318267018e198c3ad86a316be08bc5ba856905a606c4108422f89322d7c4bd8bed082a02340c2806304ce031c24d84a11f1a2e3c100822e8a5714bc1c7422f812e099c06386650e921a5c50586090c2a3a84110821d035606e418281e9166a14b429582a7045e192a7c6c0970cc61d6c31d86610eb2196424c808d00c618541348fab0436087c5368221035600ec1e0c49d078205827c2c31b173d3d5606386610eb21bac33287490daa026430983a708660f841c3833307b93c6601f807a9deb2eac18d8b9897872f0c5a44ec9854a0c4a753c3431d4703e42024e2fa0060f7a5e1c31b16892ede7608bb68933170430984991cba3e3258cc06316c22f4c5c88bc5040201041d1807a90c30f741f084328acf03bc07480f116de2e247d58a68893b00ec051449992f6127c5ee8867030e02340318bd501e2126412980c70cce1cec362849d16da159c5d6827704da2d545c282011ecd159e30e856704d6169a2b3c49f16322f7224ec61d04d2169a24cc49f17aa03c44bd8bdd093212744338187011a002c0318bc31c5e2db413080c70cc61994333875b0e921cec35186970d8a159c0368861175a3eec783486197ba187430a82d30c5e1f9c0728b0701fe169a2b3c261001618545aa8567175a0c4c1528ea28acf2d540d88261140e061c046860905a618bc1058211060e15e42b388609c5f018c30a80971e2a087c5aa8027006a06ac0dc82651656031c0ff803f0cc20c143ac85291e323cca5e1c49f17aa03c44bd8bdd10ce061c046800b00c6185406e8429070a2f0c5b68261018e199433387490e761a5c3628e2f1eaa0c4c1528ea316aa0ad45cd4ea380c63a8c1008fbc9c5f127c5ee8261030e0b4c3178307054a3e1458cc18704c22c625e1c0d712f6127c5ee8867030e023400580630c2a3c5410f8b55035606e41328b2b018e07fc33287490d2e07a4152831320120aac5d6497b8c2625ec75380991cba10841ed83df17a20f841998343178601041d18be3011a018c078840b1c5e094c137827904f62e3c5af8bb5040206142c84e2f881603c42cf8529086638bc7f74ea792f62f6c24d84a11416058c04680630c122f8c07884091d4e094c137827904f609d45c78b5f176a2dd410081b1030a031c33186650eb61d2435186971d42084475182270ad62182753c97b17b62f8c2048ea71d922dd477a90109fb308047ec50118b3e14a44bd8bdb202a2ed480890131e4b102403183391e4940562cf8529081203c4046806304be031c33186650eb61d2434086a30daa3fb47f790138a7a2f427f7c0631e4b0e9c1c44ec992f62f8c078808d0016018c30a80971e2a086c10f8b5f0442009c0dc80e5166a0a440ff8b8f04ae057c7504ea792f62f6c5f180d701a210945e88339074e3b245da8f2516ea3bd47534fd99fb23a8a753c3a712f62f6c0788163011a018c7f784091d4d40465ed840901e2023403186d50e9219940638fef84aa3cd65d28b8e9e4b18545f180f1011a018c78a821f16be06ac0dc8b3503fe00fc03d864d0eb218dc0b0c16100313b264bd842517a20e9c06880d7081203c40b1808d00c606143358b7504be3a9e06386610cc61d643ad86eb0d4610cc1f083c307c60fa41078bc314da0884792466b80c6185478a821f16be06e4131866b166925ee4bd827b04a6038c06a849f0c263a9c7aa8bad175e0f7c1998ec89d4f25ec13c826f04a6038c06a8499093a127c0c38163011a018c3098ea71e6a39741ed83df07c20ccc1a18fef16b22e245e58bbf040203bc20b8041074616462c880c69fdf061c046806301e2103476480c7177219841d68fb78eb21bac2194f3580c618245038bd5170a2d54078840d0362080406383050cc2198c33287590eb61d2435686a30d2e0a0c10881e90af214044304ea792f609d406d849f030e3a9a4bdcfb702c6002c309861d2022404c2cf8f35013239741ed83df006a00a4011834301ca101407b80a701f213dc2a5855103ba3fbc4bd8981874e0e8c5df497b8c2a2604267897a9e6b404c2cf8fb7093e2eb429f8f35160d404e2e085cb084a11f2808c49f030e023400586132026167c80880991fbe0f7c5b78f6900520ccc7358ec916c614fc7ab50118c2a2eb45ea8b6d01e2103404b9010a027023430a80d7080e10845d68bd516da03c4808cf15043e2d540dc8b2b03fe3d8c7decb851f770c7c5834fb78016184c30e8fbb04be3edc04c8e5d08420f6c1ef802906660d0c072840501ee404c5824fb79f76097c24f818702c60234031900917aa03c420680c70cc2198c33287590eb61d2437586a30daa1a5c7db859f0a5240445e38f9116aa0aac0d881ee9f6f2f5420680f101ae03747db4fbb893e061c04686131f7a3eec04c842100520f7a809cec916154046206900b80c60e9c1c64fb781a210945e383a71f6e402c105500f802a0e1a7dbc0630356005c0d883891f6e2d52805c61d0442402c05580b100b20fea805cbd5081a187430a840114ce02844c484cf08613eee24f8187011a3ef47ef8ea79ed23a9c7dd4fbd8c2a2f545b6840d012e) (ReplayFast.packedGroup 6 0x9ac75180e4836b018c4c08386826b05841698185011a018c0da84071f5614c45e38abb17b204240a181350cee1cec35387e5106a2f742078bd4906b09e47c847e59576097c17c85cd0b8218545aa82c303620aac10889531d6a164c1008bdd0b462e12298c22f02c206d47d5840705a6105420483c50fca2f9413c85308fcb1854309800b080e139417c85cd0b821f942d18ac516c20aac16189508fcb0be430f8615065a069441a8abf02862f82298c59f0a7a2f2a0dac16104be06140468063018e198c332875b0e921a0435186e10cea06d40d98abb021204d40a18bd8836b06d40b0825f011a061403180c70cca1d2433a822f067615848088aa10a620f0455d456180c62b14084813502862faa298c613045e002c19d84e509ce058412f808d030a018c06386650e9219d4331875b0d4619843ac86eb05a62a840d8821107860f0471e8abe8933018c294830504023f321e0c185011a126219dc423084e2f4a0dac16104be02340c28063018e19943a486d50cc61d6c37086a30d020b4c11784cd0c120f040d98a07041e06d41c3420f87522f620dac6a3011a005c19d8211097e158471341b385a6097c0c2808d0c121854250849b1fda15a41e582110fca083c4cb83e10afe06bc0da81b3044218ac050864b13ee27ec02b80b2878308bc1e0853117ba1cc621390108a63058412f808d030a018c06386650e921b54331875b0d461a047f68ff504f23c621e0cfeb02c2097c046818500c6031c33287490d2e198c3ad86a305a608bc26686090c2a0f045aa8b8503620804108820b1e2e15e4280856d0a621cc43b0876f0c6221ba1e0c16104be02340c28063018e19943a486d50cc61d6c35186811fda0f041c383a917c13fd60b0825f011a061403180c70cca1d2436a86630eb61a8c340822f1fda0f045d14feb9fd6168c5ee4feb82c2097c046818500c6031c33287490daa198c3ad86a30d0208bc7f683c1174609bc78cd015070d2e8e031852b070e0e3c1d485290b3e2faa295c42717c90f0603183c082c30614117808d02c20efc2958b4d1fbe3fd47f58e96969b0efc7b48b1988162dba295c613083e02641ef8343066600d472e82f900c618542958f151fbe087c7c18269018e198433287590e92193436a8b19169a40645a84b4d80c60e1c1c783a30a5e2d32295c6130016107c27284e701320f7c1a1833307b60f841df8f6916d214ac1d186d10eb21bac2188b6e82c3405c0b0840f082a2f520b0d01704ce06140468063018e19943a4867502c23e945c6caa9021204d40a18b72954b3e9419c852b80c60e1c1d48b7287830e9c1c34161a02e099c0c2897b02c20f04117818504ce023403180c70cca1d2433a852b1543018c5528109026a050c5ae452b812e099c03180c70cca1d2433a86610eb21ab417c86150a56036c80c8b8d04022a847bc821c954319943a486970cc21d643268063006a06ac0dc81eb03d214a41558e7f15420e7478c4b8d80c62e8c5c68aad028604e280cc0970cca1d2434b86610eb21ab413380630c2a2e041009019044208740d581e905562ada80cc267050514ae04b800b0c3e184c30e86150436087c110802703720944295842309ca039407b84f88a5719843ac86ad04ce2e0410082828783099c046818500c6031c33287490d2e1b541c283c116aa3ccc5c2820103d6005c1c743c1811a018c06386650e921b5419c83c1070e0ea45ae43c18672018c06386650e921b542954161812e023403180c7045e002c30a82691f46282c10d821f0442009c0d5816114b20f045e34a598c26108c27280e501fe13e21e0c6630eb618ec33087590cb202340318b2914ca00fc1e04161811a018c06386630eb618ec52c803f20322d5419c8160a033018c29781ff06092966331875b0c7602340318b2b14b20ce401d816092f7099c046818512f5405e117852d05f217342e0861516ee2f7404b8f1516c2405c1e282c3158a0aac0b18950a02f2ddc04b8f1516c20be47c18185011a1264562501587522faa809c6650e921a5c5bb80971e2a2d8417c8f8300c619c40ff81ad03d20aac562452d884e14b4808c2791d0914b621381850b463e342968ff110c22cf45b98b631552050c100900385563ad27f8cfab178e3ef62048bca9f5710442058bd49f1b09641318b408a5b168c2138185011a018c06386650e921b5434b852d1e6a2dac34a82751d313cd62138185011a21844bdcb3d09322aa2430c2750a7a167a34ac0630c2a2d445b58b81012e09d410f8201035607aa296c42700c61e1419c838f070e14a41d4859f04ea2dca24cc10905563bea117c97b093208bc29686950acf3cd4046818505a63c1c3098e5d1f1a2fb45e8841904c2018c06386610eb219943a486d50ace01b4333873b0d8a198c3ad86a30dd609ac5f188611fde14a40fa81f903560a94108858f060d218604c8613066621822b3cbed17a210640318b5f0a5e0e32296c97b09322fb4309822f1cba2f4420c8099011a2dd478a8b5f04ca14bc2b3852d176a06147d5456789322dd4077856704d22e3a7d5c0991e2a2d7c7c686131cba2f447d5863f04022e3a7c6c6131cba3e345e84fab8c2639745e8809904d219ac7c6c3a717c508be24c822f1e6b03c45f14ba58a922cd62978994941709a47d5422f92f612645ed822f0d2b2ed45d28f068a5b)) (q (ReplayFast.packedGroup 6 0x8840514b5d84c6034406b808d07c20f8c1f48bb914ca282c02c8b6b1f9602ba503c185011a018c0048fed00f62dac0ff8fa3165108be046806308160e9c11785a31f062d745da8187140d2d7611785a31f060e9c205808d00c60614503c0c70cca1d2436a86da8f0b2cf45058a5a8db70e141c3838d06660ce45ec8f3317b908be1d3840b011a018c1178bb51692061c2d18bb71f0614bc78446a594c2282c5b3422f88160e140468063030a08bc7c18429018e19943a486d50cc61d6c34086610eb21bac326818501a2035c1d3840b026a023400580630c260e1c1c68333001200541ee807902ce0f8409e82d30862404c273852f03522bc2117c421030a038c06b83a708160234031861502ca031c12f82630f0a2cf419c8a0b04360e1c52d82210db60fa47cc849c82cb018c33186650eb61d2434086d5070e057e0c28135011a005419c816705a61e1209ac13502be03bc0788baf1f0a2e220afc6a502be05945ae82771d0a3c1a0b2c1650c2608bc00586a509ca04d4503415f82ca057c5d28bb3011a184c5ac8b8917962afc1008e5d03062f5420a8f6697672efc117800b0d4a2eca5dfcba50b1a057c09a861317562efc72e8f74974b05940af86a5026a2edc2d18b5d16b22e2412b81ec96bb04d45d781658d4a05948088f070d4a08bc309800b09ca05941358ba5026a1a940af816520222edc2078fc116b90596117800b0d4a04d430e8165176e103c5df8bb30b4d2efe7c18b5c9767184c2728ba5863e13e25aec135011a018c434cab3176604240c181431d7905960af86a50b460594129859f0a7a3f3412b8b5082cb04d435285a302be184c0f68bab02ca39742048bac83db002c031861504f60c4c2cf82a50a5214f47e68b51040207b20b2c135011a018c5a48b7d04022acc5d9818302860ec47bd415f8d4a057c0b290111e0d1ad606386610cca1d643a4864d0daa01e41c5c009070d05960af8f0716ba057c30986a517c20594208838b0746083c04c83df06862efa1c5c6a502be2d7409a8ba517c2018c2cf852916b22e2443482010d6a0e2a5f0cb5904ae2e220b2cb5d02be1a9409a806302ca0ea45d9827b0b3e14a44348b5917120e3c10086b58db60a1c36486b490d30ccc19c8bd917a905965ae815f0d4a02340318165018e198433287590e92193436a83870666002419c8bd900f62e141008b5482cb04d40b28b8910d22e9613d8bae90d318542cf855110d208045ac4b5d82be184c117800b0d4a139427381351e0e298e1d3840b00c6298c13d8987070e0ccc19c8bd91759057e309822f00161a94272813502be281e4c484f893ef056c79d415f82be002c3528531026a281c03186a5045e184c00584e509ce0e9c20589f694c7102c2cf852914c5262618f8bae82bf04d435285a3176e10640468989174a018c5ae86d50e9219940af80c696bb10641c2806316ba0ccc19c8bd91e66083c1c64bd98c262f0e04c83de974b09945ac4b5d8832018c1c3838f075214bc5ae4989826a168c5db898900c61a9411786130016139427381350b462edc1d3841914c7261c1c649f786720e1c4c3c6d10eb2261637584368d4b08bc30e84270b4e04d411784231dea08bc213861d0b4e04d43528f85175d1a9611784270c3a1a942d3497f874e018c4fb46a5826a08bc20f8a0702c6261c09a822f084e2edc4c28261074e101c07180dd011a018c19c856912fe07d40d582111d8a1a924bfc615074e15444bf49f786720e1a4c3c135045e261420f898713ee281e7dd8bac93ef08bc21385c1084617242a48135176e18542b48995131314bc5e14987826a08bc2138bb7130a098420f840701c6023400580630c2a059406386650e921b5434b8bc3036214bc79281ef1d922eb24c2c22f084e18742d38135130a3e944c44985826a08bc2138bb7083e108c07180d70b9217042a48163130a05844c38a0b1313298c5b34987826a298418f8a5482c3187404d83e9080205824c2c61512fb2db4147821a82c318544c389890b1e261209ac22f001604d407380ef01d203c45c4886d05a629a40498161036a21bc7a0897c932f0aac4c0c56912a125f617c85cd0b8218545ea8abf16b20b0c15585a312a215a45f241b588462f2a0b0c13501d203c4534809301de2e2443682d301ce002c03886130b92170430a8385036a21bc2d1816117ca15241ed8b5907ea14bc4c083bd12f921be036826b01c906d6117841f036905862d18bd517ca15a40b0486d94d2282c5b7443996ee282c53741b5826a03c407480ef017608bc031852b17aa2e24534833914162dbc169856903661d6c36983870c2a01cc43641b38d021a8c37081b282c30e142e485c10c2a2e945ac4135845e04d41df841f036a058421c8f410c6f103c8088e9688730264309822f083e0f7c1a18e5d1772002c27284e707b60f845a886370b462e047a082010082018c1d6807b0ca21d2437784388c6f184c72e83bf1d2e103c5e54161836a08bc09a841f02c210642058be520220264309841f07be0d0c19985a3011a018c5ac8b89177e06c41008041074601ec32687590c6e00640848abe836b184c117800b026a107c27284e701320f7c1a1833307b60f8472e816104be06140468063018e198433287590e921bac36a81b517723d043f2c3ad086114c604c861307be0d0c01483db0c3a) (ReplayFast.packedGroup 6 0x18c30986291f82031c33287490cea0b548088561176e2ed45d58e5d14b21b6c5d6456184d63e9403681350016184c30a83e70ac214c436182d3131e1f742b48a59178d1b0e0318b8c87cf184c30a8bd116ea2fb472e82d30d862f6a16ac08d00c60cf4106826b0c523f0406386630eb61b847d281350c26182430a85a307ce28045b38bb71756397416a8bac8c530cf41068fa5026a02340058063074e168c54480c70cc61d6c370856716ce2edc1e685311759159e33287490daa198c3ad8681041a04d4046800b00c614c41c38a07002a2bb226bc135011a2fb45ba8567079a2f6a1f3c33d041a09ac7d2806d026a056c00586130c2a0f9c07f80e50fba200c3178fb287cf08347d281350c26185458a862f13260b4c57a433d90c60cf21f2c42517310f3619c83ce867f172c2e08385084e11f219ecaa5067a06144bd842317550cf6552820d1f4a259c5448135011a018c30986090c2a031c331875b0dc2135c5008b6717562edc72e8423175a2ed416ac56917c2263c4f383cd067a0cfc16a862907ca0f9c32544d7841a3e944b38a89011a018c06386670e761c3455281350c2618545dc84d716ba0b4c4c789930ad2163c4c6854517a2107c5e34b5d96ea108c5b54aa5954a2cae0c28afb83062aca552c20d1f4a259c5448135011a018c0638ffd0cc61d6c3708aa5176a2edc20f8bad06722f82552c20d1f4a259c544808d00c6031c333873b0d8a19943a486d50cc61d6c3408ffd04d601b409a8aa105a6059c00a90071fdd2a867d28b75083e281e33287490daa3e945528b6c92ff199c39d870d026a135c809422f845e0f224bdc185030e2ed24b3c425084e3e3a0afc6650e921b54331875b0d023c947f7815f1759083600585cd0b821854106886984da0c4c18d82be90c70c6c18f8afa8db7184c04b8fdb0ffd08361068baf041a04d430985cd0b821b6c2d18863179639741618ff717ca3d2c155896b0b26259a431c41917c91b6e0c2808d00c6168c7c180c70cca1d2433a8aa1041a168c7c183c1157d08be265810d0216192a106c22f041a023403185a31f0621a232cc75b0dc10836106822f8816103c20485a31d2d08360c2820d026a023400580630c2608bc27285a31f06031c33186650eb61d2434086a30dc219d432c8561154201bc72e83c11c6e13e44bd80ff012e09a407246598c26002c2d1808d030a018c06386650e921b5432c86630eb61b8435186810cc21d64375864d09ca139c5a88bd3179e0ec421883e10db62f1c400c09907b51b6e09a808d140e0fa41e78a6514162daa32cc063074e1b6a117c185041a02340318423084e107c7c180c70cca1d2436a822f16a225fc5aa422f811a061403180c70cc61d6c37086a30cc21d6432c841f0846038c06b81350c2a08bc1d3833b178e2d741e683c90ad200245d2422f811a061403180c70cc61d6c37086a30d0219843ac864d084e108c20f8135045e2f1c5ae8a07079108be046818500c6031c33287490daa198c3ad8681026a08bc169863fa01e059a117c08d030a018c06386650e921b54809897b0a5e3e8c31f8f2503fe2caa106c135011a018c309822f09aa08345da8b491756061c72e8bad0b463e0c5db80c70cc2198c3ac875b0c9a1b845f08ead17511356309840d08123c32106c20d045e04d400586130c2a168c7c1880100de13545af8b610c5e264c40182d3167a2bc413480ff01c913563098e5d011a061403180c70cc61d6c37081350c2a13541d88863174e0b4c4c98bbf17d52e9e333873b0e1a198c3ad86e1030a04d40468bb32025218e046818500c6031c333873b0e1a198c3ad8681026a00540b382d3178a404a26ac6131cba198c3ad86e1026a023430a886309aa0b4c4c98ba7177f0f3c5df4ba7962a2ca61938ba689ab184c72e806f0cce1cec38686630eb61b840c28135011a002c8098b290c5e13542748a6116e52006309861517a22f4c317899310020b4c5b58a6184d2185404b821b0cd70a44072420d845e04d404680630c26182406b80e3080e19ac5da8a011756061c72e8425175a3e0c5db80c70cc2198c3ac875b0cb21a0435186e117c2002400a8017067a0cfc0b38a6116ce0b542b489e7041a0f34314857f17cf0f943254a618c2a282c10d8a6104420fa40514be1879e0f245b383e9141629825d4c6131cba2eb4031861d0666002419b807b175207fc59183b50a46017c11e840106f92efe3178bda9767184c30e8b290c5e135421683c913923da4505840096532f6c5ba83c914160fa4536466b845e018c09a8bb3080e02340c28f83018e2ee459486670e761c345df866b076206142038bc589ae2f9a5dcc6630eb61a8c3408185011a3a5c8098fed17712efe0c2840716be135c5b0466b90c619aa5dcc6630eb61b8420380d101ae04d40468e9707920f841f183e9178a29bc02c80ac8cd7184c72e86670e761c34331875b0dc204d430a866b20260b4c1c989788cd7061420380e301ae04d404684d70cd62f6c1e78b7490c7198c3ad86810cc21d643268185026a02340318009002a01ec0b381ff05a6218c1938fbe965304d4309861517a22d445e9862f13260b4c5b58fa3165207fc43d4bb3830a101c07180d7011a18542108425178e2d4413180c70cc2198c3ac875b0cb21a0435186e116ba0f240048fed174b2dac505821b14ca)))) (q (q (q (ReplayFast.packedGroup 6 0x145748acf0a5e0e142e085c90a92099c078840700c60574573862f101a031c33287490daa402a1c5c26316790cfe41a8ea515bd0cf6002800b01e23a9457142d59d9619320afc0050016184c30a8adb16ce02540af42a9800a002c309861515be057c5b5420f800a002c309861515c22db40afcf1102ed05760c4818d158504d60638fb70cc1031603180911de63c92002c00501de03c45c488630189042e5a48bb70c2617242e08549175614bc4f140c5801604d400280ef01d203c406286130b92170430a8b89175e2f9443682d3079a263c4c98be30ad2163c5ea898d1cba107c1078548818b001407880e901de039c09a800b0c2618545c48baf14d221b413782d301261f6c4b380e4800b057c0ae8005018a0aa40858407018604d404686130c2a2e248088b5904022114435820910ed042e0858b888553057c15480c5080e001409a86130b9a170430a8baf20220b4c5ac8abf05560b0c4a642a982be03140f68b6716323da41df84130a5a2dd20f6c4071fbe21847f840c582ba0314783410d80c60804154410b96de09cc08640c582160314002800b0c2a09ec18981ed04aa0a940468abf0212060c77d42278c2a083613d8313054a018c7ec41ed821609ec0628005021b002c30a8313054a018c5b780971e2a3ac410f8b59044206ac10082571da9042e0af8005021a023403180c502ba042c7d28fdd018e198c3ad86a30d0207b45d78005026a0234309861505a61f740b38013020e082c110822504462a445348b2f2022016c06880aa83db3e945b741b59e9a2d82085c10b02bf0574783410d830a2eba085c10b018a001409a86130c2a2d640af8bae82170314002861516b22dbc5d78263012e09d410d81850442042a062c00502ba2e22002c15d026a184c2e685c10c2a001420380c50816103c20484d51d2e18dc0f6810d036a39745d68b55041a14b20dac40f0816102474b81350c2618545a88bab178e08047ef81b5169908361618abb02cb0b4c155894c82bf08040da410d8c263c3a002c15d0c3a00142d3410b811a018c1008ea0800b057c0058615000a09ec189810b20220ad41f2410b82ba042c08681ed1eae095c4308b50821b002c30a827b06260a940468063084e10945a88bd10402095c0c38f63018e3c045b5410b97021094430883503da08345b1400582be057409a808d00c6184c304861502ca00147d290111fba109c210842512f628145e38bd117562dac06382d30cc6263c4c9875b0ac615ac31686810d461b847f68167079204340858be6800b2cac0af816505aa05740468063000a2eac5a488610402095c5b381b10932167c06a80cf1d4208841128eb8800b057c0b2858d02ba04d404680630c26182430a8259018e198433187590eb6193434086a3067a0b4c4c78993000a059c1d68013021a042c105822704460cfc4c685010bd614cc394872b0eda1d8438e87430a2a16d44c589fb0a46280a19fc53d09322d4219ec15d011a018c0af816504b2031c33287490d2e0b5419e827510c2167c294869485ab02340318427084a25ec5a88bab04c6080431c41658b1a057409a808d00c6184c304861516fa2e044ff81851cba10944308b85106a2d8c7d38b411f1a06c44c789930932031c2b5898d0cc617ac3ad85330d021cac0b38761021a042c7e8415f82ba18742d382d5074e04d430986090b1a057c17c827b0b3e15442a5854f135e26a44d685d91c3d057e16a90110016184c0af818512f613942738a6282bf0e9c0ae808d00c6057c7e380c70cc2198c33287590eb61d2432686810daa059400282d3169208041c5807a800b04d404680630c2618544bc8167000a01ec03c855b161e26420b2c08d00c605747e380c70cca1d2436a86630eb61a0410381351f4e18fa0afc15d02ca057c7c682571691057e0b282d5011a018c063833d1fbe09d474c815e867b023403180c70cc21d643568b3d04020a1a0b2c15d16fa2d8c7ef816485ab057430e833f0b4d0aa607180d70c2a087c10d81ab04423b52106c25d168106d6169886a82cb0e9c0ae808d00c63e340b280c682bb002c106806d1f4a09ac0ae8407036a0b547f282a9067a2edc20a820e867b219c09a800b0c2618541f382d317961f7452c42d5836a101c208820f8a622f520dac4070816103c2048e97106a14c45e3415d82ba06d40c2898913ed06d60ae8f85041e0574106826b1f4a04d40468063036a0aa47e080c70cca1d2433a8baf0ac22dbc1e68be4836b06d416a8b6f067a2ebc1f383cd8c261854169862f13250cf65f282d5884a2f2a107c15d1f0a083a117c0c70cb2198a107c15d041a09ac7d28135011a002c031822f0b462a2406386630cca1d6c3a486e10daa2ebc16a856709ae14c4503820f06720f345d142d5811a018c1068fa502ba168c54482d5018d08be0ae820d1f4a0234031822f067a2a240638baf0cc61d6c370815d067a08347d28135011a2a8426b841f0a560f345ea433d884e2f8a117c15d041a3e9409a8063045e2a245d7808d00c6031c0ae82d5826a184c30a897f05a6264c3178be4845f023430986090c2a10845ea8baf14122dbc19c825f05a6031c4c789930cc6158c2b5862d0eb61a04370822f02cd0576106826b00da04d400586130c2a0cf416a89f701fe03940ae87dc85ab218c19e820d04d601b409a808d0016) (ReplayFast.packedGroup 6 0x184c19984e5067e0d7e5a2832715e10cfe1558aaf064e13e2060c3850846030419ec33307ce0f345944333893e40241558b5e813b0b4c30986150f861f144a68951078a05742b483c702122d840d883c1027619dc39d86410d4e00641058039013a08840558a6e855b18541558ab7158a057459a42a9800a18545128a17132e291a113c5a3021a17342e082c300162d9c5b68b3d15522ddc1558415036a0f040028a2701fa01ac30e8b6f01da2974026822707f60edc0414227809a024c07e80ac841f184c5ba8f49041b18bc4b541b596ee27f430985c90b82182430a8b6b0a9212644a7896512ea25cc16884a1093618ac2b2855f0c9505962e685c1058600143098615144a285c5198e2b02c902e605c8bec821b3ffc2dc410b8216058c4ca40c1960e2c4c24f8aff01730f3458a4071800a2872005c00b04be09745a4400b87162d9a002c071041e001418f82a91e75001600582ad0009002e15480051f4a083c77b873103690016154820d01320ccc10780b9018201c4002800b0c2618545678ad5044e2b4c1398313043e0a9401a810d07bd089e199800515aa2b3c1008613041a397456f83bf041e030c05c80c100e2018c1138ec11c4a3c5c32183a715c5089e10780b9018201c40058226841b0aa4199820f0172030403880050016018c30a8acf15aa080410680971d6209cc10f8221062606ac76e420d800a083c05c80c100e2002c30a81b5041a2b4a107c00b1d4a002c038833d06be0aa419f83330c263974038800500c617242e08acf15be2b541008257041e3b042a484190a5e3f543c88f62867f002c7528071067e002c1afc61504ee0c4c15a800515ad0cfe19e800b067e3a940388005159e095c7bb8ad4867f0aa4199800515aa2b84567833f08122b8a19fc201000a2b8404880710016018c30a80c71ec619940da8ad30e9209ec34b8f3106250cce038800b0b9a170430a886880e3001403882a915b50ab678382a788424042038c61300e239740bb420f8c263974002800b00c610847ef8bd900660d0c7418add15aa2b7c5678ef100820e8c077820100f619343ac8661018e102c571415d89aa2b12038c0711e0e0014005896702ba0cfc038800b1d4a3e340028ad5159e03bc1008a9915ca062415581431d6905760058ea502b905de2e085cb08f105764b3800515c2404419c841100e2001456a80ef02ba2b94309800b09ca139c002806307520e1c4c38ae282bb001456782010822024412c80ef00c6057431c415f9f8e3f745b14071800a29cc00580630c2618542d1807115b62acc5db809502ee3ce4019810f150a04fc0af808f04c215a45d68e5d07be2eac203841f067a2ebc5da83a703163a720afc07102be09a45b340718b46002c309861d00e2083c7d28ea5036a02641ed83df1d4e21ba107c071000a002c3098615041e0a9c04c8e5d07be2b7c0198176854f083c2d1807100163a94002800b15be06d40378a60841f168c7c18071000a002c03186130c2a083c1df809907b60f7c1f0803500660ccc1a18e8315ba2ba45678e2500820e8c20c838f0da21b4c36c87590eb61c3c366863b0d360d7c1ae8f6d000a29cc2ba84ff13f2018c3048ef115a606c478b8f61003207fc15682a7087e3aca107c00b0b463e0c752820e8553002c752420f870a3c84002806315d22b3c57081b50a5e0ce47d1838f159a1b640d681ff0e1e1a6c0f541b5800a4002038c5a3036a083c0ae80711f4a3ee406e8fa50552184c30a80d7001605dc0188103080e3e5c152833d157e2dbc19dc08f1df50aa60028ae280e300140da820f02ba038c06b85a30016184c30a8f831ff62b8c0bb80310206043c10f8f3f067a01c2107c0e301ae0014539800b0c261854295841f15c62f540bb85690062087c5b741b5880e038c06e80d70b46002c03186130c2a03c40da82a902ba083c7d28fb907ca05dc0188103021e07d419d83bf1cba3da455b8a8b011e04fc0638f970cca0a94785433b8a8a10a2107c1b5055205742d18f83041d0aa607180dd01ae0014539800b0676296420f82a90ad22f1a107c0f1080e038c06b800b00c6184c30a83e502ee00c4081810f043e01c41df8e5d1ed22d4455b8a8b011e0aac09f8efe80e3101c0028a7300c601c404780c70cca1d2433a820f0ad22d5455d84d71519083e0318ac5152a135c5b04071880e038c06b806300e2083c59e8aa901220aac0638f031eb90f96078840701c6035c0028a7300c6184c30a8adf15d2397474a8ae11f46282c10d8091159a294411080c7007e0fa479380a2836b038c06e80d70b460014539800b0c2618541f281770062043c10f8fb9036a07d42948ffb083e14541d380f1080e038c06b8063018a083c55d8a8d011e00f409f8e9c836b185407180d70c26002c0bb8031043e043c081800514e617342e082c31ff6107c0da851583122b1455d84d58ad22aa20dacfb901e2101c0028a7300c6135424c808f018e19943a48675036a018c2978ac5152a135e1558f5a89ab0e142e085c90a9203c420380e301ae018c0628bdd16aa083c55d8a8d0362023c155813f1dfa25d224ccb770a5e2cf21f2c0f1080e0014539806315d2099c1f28fa51de23a5420f815d1ea90f960028ae904ce0e9c078840714e62b3c29784991d2a107c1f24499800a018c7d18a0b159a29440ff8f2287cb)) (q (ReplayFast.packedGroup 6 0x1854767821a8183002c0608f0682bb0b4c04686a30366082c1128a6e8183059430e861f0016030404b82750c2a086c10f81b904a2042c07b81ab004e3e34070859f0a5205741568005144a3d6450b806703d60424155859482cb187430f800b0182025c13a86150436087c0dc8251021603dc01380211f1a061404681ed01ca109478d8165036a185413a8097043e06e410d8221000a28947778f591d41059600281b51455042e005810a82bb009c0108005055228aa085c61f065903060c2810b01be03842cf852902ba2d545b680c11575057608580e101be167c06680d902ba064c0cd820d055a0592106c0cd01b200141568a268337002c106819b02c9083630f861d049a17342e082c3000a184c5138b63167a2dd4554849f0556083444b820f1635057608580e101be167c06680d902ba0ab4038415d8b9a1704161815c855b0134154c5510105042e0058f8d030a0234002810b14762d545b6806703620b4c58382a9009a38ec5cd42a996da2e140028a3b0c3e187430a824d14ce0894075820b0d461d6c33180c717aa100420588a1178e10ac1f6889f076e2eea113c249015d058630f861d049a2bd41698af902c2127c58941618c261854451822514a9042e005816102162cf416982270552013471d8b4485532d0459e8b590c3e187430a824d0802296c1f482251141089e578810b801605847c68185011a019c0858227055a013415482d303620e2c110833d041638ec354870f0cd22e7c1e2c4091e8d0e2e07d8ee6867b38ec5bc42a99f1a06140468b6316de2dcc07982a8855b184c0338f8d0c3e187430a824d08020ab4169833d171229a411288a711460cfe1e188a0867b102419e8a5f01e60f04527433d88120b4c30a80ed07d20f04450822515590ab67c68185011a2d8c52e8b6f16e603ac154c409018e3cd43328b6b0e920ce41d28ec2844f066c026806b036b08340a78f6a8337187c309861d0c2a0934200819b05a6089c0da8b8917c6089424f88a2844f187c30e824d0c26185452f8a6d093e228c58d820d041f014471d420d8c3e0ca20dac6130c2a0fa44508983044a127c5c7419b8c3e187412686130b9a170430a8b6314ba2dd45b7849f07d222c44c189c916360bfc0288e3b05762562085c00b02c23e3408580f500ce06140468af505a606c40bb86630eb61a8c10582211dcd05de5858409018e03cc57c410b8016184c30e84010216187c30e824d0c26185457a82d31626127c4c188a3014229520b0cf8d030a02340028a25147e289c515806701e6102416981b1018e198c3ad86a3041608841128223141e2884049805700e203dc055410b884e3e1a005c5c10b96002c0858f7f1df1042e005810b1fae066c1938b928217042c00580df01a600142e685c10c2a168c0b08a3b16aa0b0c55d82ab036a05dc5b641b597ba185416989530c5e2f6c0c98b0682c3042c00580df01a618540da819302c2087c1af807082c3002c0da85cd0b820b0c2d1810b02c2064c06680d902ba013419941b58b9a170416185a302160e1400580df01a618540cd81b5043e0d7c0028613144a285c5238e2b148a0aac10641b5841e0b4c19e81b4841f2ddc59e8aa90556083a0dac6130c2a25444a685691ff105de1af821e8173127c1e680b881830aac084826300ce06c4060415d8c3a100457a82d302ba2a741558af082bb184c30a8951129a0f0c4a5410b811a002c78d85a31e4205745d68b49176e2eac7b883390a5e2acc084810b0ad22d9c3528fa3164601140bb410b8b822d242d18bb7175614bc2e485490c2a042a0aec5c10016168c2e4854901be034c2e6861502ba2d545ee8f3305862aec155894f05a625f20aec00b0b4617042e485490b9a0b0c7c7819302ba282c58a81b515e20aac15682d3155106d630a81b505a626020b0c005144e0b4c154415d8b8217242a48b1515e218742008161067e089a005c0050c2a002c04b8269043e057450c835f001605742d18ae9159e2b8456d8a0b0b9a17242e0861d0a922b7c29782c315320aac200822682bb1854005809704d2087c002815d14660d7c005820702ba1a947d18b23008a2d2403385a31eea2edc5d6808d0c2a025c134821f03562eac19c852f156604240bbc0190c761d6c3698f1282bb02342d186150016025c134821b0442282c7d1818502ee05721afc0fd004e0084199c3b901050576002815d147505de00580970c2a09a410f802702ee008407e80e50726020a0aec005148e1054512806702b905de2d18f830016282c2e685c11e420b0c0bb8b5515762f5453380ed078105de30e8a0b0802025c13486150436088410f85c10b92152478d81ab040e05dc199835f02c3187420082ab157e293c55b83e902c214bc17f89d08667282c1038227067e1e141998b58844f184c1138964867f14bc5e58a6506670fa44ae858f12bd089e4b983c312b505de0468ac517ca10e43388bd302120ce402283e901da028c00c8fe70cb905760028a25147e28845078263008a0fa4076809d9f52028a005c00b0b462cac086400b9de2168c086822702ee002c5c9832715fd002e2e685c10586002c30a82d3013a2d5455d8bdd00ce06c408482ab12a625442c780c19f9e07ba04ec2d30b9a1704161800b0c26185415480fd013a0304199898f02ba15a41558b6086670b4c15480fd013a) (ReplayFast.packedGroup 6 0x1272345c6111d751a2630587448d0b184c722407b80c601ea03bc06300ed01e6031807880fb018c03e45718c1a15c22b7c60d0add15b6306856c8947183c25145178bb2145a0f4c06703d1028e04580a282cf02340b3438980d20e221e5c09107950e1e0348386871f01a41c7438d80d20e320f7c06703dd07ae03381ea8277019409d413780ca04da09cc065027104ce0328132879302441e444638bb6118a108c08f042118062eb86008c63182c31842d78c220b5a253c60f094d129630784a485b7184416d42d98c220b62302c5d70c0911862ed84608c67182c31945198bb21462288c5d90a21144e2ec85128d031d44344467f8ea21c82298c7610a6119de3b0868a80331d2400c46758e921bfa338c7490d2519a63ac8fe08ccf1d6436f46658d961afa331c6cb0d551986365868e8ca31b2c33f46418e361c6231fc71b0df118f638d86e88c771c6c36e46398e361a3231bc73f0e6918b639f872c8c571cfc37346298e7e1c8a28ac76d0a29186e3b6872e8c131db439446078d921c422dac6c90e05165636486f08ad71c3c39e45678e761c022b2c75b0d9d158e3ad86908ac31da430d455f8ece186a298c75f0c3514b63b2861a8a571d8c30d45278e8e16d228ac7410b69006631e801889af04240328ed889ab03d40268ed0896f025c73344b5812e39a21ebc09907ad02ce04980b2815f024c05741f380da07ca1ecc09907b10f7604c83dc83ef01b40fb41f580da07d20fcc06d03f1087e04b821e842f025c10b4219812e086210ec09704390bae30a82ea88d3178423444b38c2612ca258c6130969128630984b68937184c258439b80de0e6a040c06b0101021e0358086815b024c05640ab812602aa058c093016112662ef852688db178423644678bc2119a235c5e108d5020e0358082887f177430342f18c2a0bc2176c61505d90ba630a82e88873025470d4171812a05c20b7c09502dd05d604a8174821b0efc086442b800a3d42214c0511c6907ee03681fa87cf001452343e5800a29121efc00514850f6e0028a3e879f001451d43cd800a28e21e3c00514550f160028a2687170014512435f800a288219fc00514250cf60028a0e8667001450c42ad800a28ca154c6510e921ac414341b581de3cda0d9c2f7049105de2c5824882c307f4141415f8e1e1b1a086c00b04da185474985cd0b82043415f415d8d921b92086c31b0015031e005831f00e101fe2e085cb00fd002e00580c7032e3a42063cea5001502e60028a2e80ff3a940cb84768017002c7d280b915c204340608adf00d210440638ac915aa2b6c56b8005143203ec7d28ad304be3bc4036814f041e01fc5668039009a014c1118a5115ba2a6407583eb03120272063c0b900163e942d1810c8173031c5c980c7001602e40028a3301f601b40a7807f009e01347d08a848217064c27940c7817205dc07d810b00163e940b0815f030a3bc4036861f0652053c107808700fe0084027804d036a0aa41528fc30d8e1b14360870f0e761d6c34286e30d4e031c546817914cd031e0c28fed018e05741e78f3c82bb06cc5c88b39035e0572154c06d059a154c0fb41b582ee002c03680b901f6058430f8329029e01fc0108279036905de08582d302c202e40bb8f06844f06dc11341778016089c0108fa502ee03dc049861f0c3a089c0db82490155089e13c820d80da06d629f81f482ef00145158a3b0c3e184c30e8615049a283c11288a71146100419f410b8172002c7d2806d16ca001451380fb029e042c03f4161801602e40b0806d0b9a17040bb832700420af47cb4177864e03fc135806d0b9a170415e82a903f105860028327145d042e027804d14fe05e452e40b995fe02e458340c7881210545f240b981723c1c00580c104f202e430f8071030a3e940af8ef100da187480880d701a2109c0b08af5021601340bb86630cca1d6c3a486810d461b547f680c7010607d41dd81b707f6089a063c0c1021601b429480c7073a020a063c1b507122c1205ccaff160e168c0058071017229dc16980bb1f4a2a24135806d0c26170430a85cb162a15a44c781b30eb61cdc2cb852903ea0d7c23c40b980163e9477880b90b4601c407e8185151201b410682d3055a031c211833307721514011839a818f185479080c700d21f8c2b48bd2855b199c39d86c505a603f40c2826b00da3f0c80282a5055200847cb421b872a11e2106cfa5151209ac0368b7716de10541068b6b06be15140fa420d81fa01a419c80c70cca1d2436a83871f4a01b41ce839f0106014c5b441b588223ef205cc0b915fd066e06386670e761c3426940b9960e002c2d18fa5162602e457a410b80d22c12060c4251069002e00580c115c2042c5678adb1f1a2b5457180f30812001450c80fb00ce024456d861f0652083c56681fd0336062454c419b800a286475081b504423b9c52840c1801618740608bad041a169c5a48b7d000a28cc0cd8baf04362c8c1078b928437109c0468afb03fa06b4079840904ae019c1e283050cc214a43ac859f0d5a09d47f1828283372d245da849f17262df40028a33041e2c8c0fe819b16fa2c8c30f86130c3a2d9c1248223108508360608afe841709d42cf41ed80d60144041419b81f601ac04b8615029e083c0cd807e836b08b40758ea0833700840268f810439059604b861f0c3a))) (q (q (ReplayFast.packedGroup 6 0x1d7404c80950ff2082427f82db0a2a058c21d84a10fe902262f484c509ce175c30880990126022404b80951016157c29886410e9a180c2ff848b0f620a5c2628209038e35cc6a38ccf1bbe0bf417d809f1d7e102420984ee8f63024c04a88050fd628fc22287ff0d721ec4659480b8132024c2b9857f0af2294440587f906e2100a3eac7d50f2928762988a198e9a18123eac481098a175c3088a19142614c43a685ff0bca1f5250cc5d70c2238643a68a1d0a611e1e3c38a189487160c52f4a3b8bd228ce2eb8f948f3715dc3cd4a198f421e5250bc093003a025c01681df049d1e8617b8093012e0a3c51d47878f0e1e8210dc5f704351ec605087ee8f4b175c17f86908f0f29643c387b08f3f0694166478786460c7406a802d03e61e7c50b8221003a00b40ec8093012e291c3c385df0c4e161c3d280a1199232a41558cd08f63088452c801d005a07643d88a1714b616043c38a5c942f08243dc47b18126025c04a832114321ec45228093012a08a41118cb08f630c540b187b1142e28ca50cc3150642088400e802d03b2290c0b18a5d0f62285e1698a188f63285c3d4ca3f0f511e1e3c381cd0f61297e04c8093080128ce04b8a3314be05e46784a5f8126025c65c4a5d812e35f252dc099012a189c2de84a10f5202540b18ac694b3035406980990626002a52ac093012e02540b180a1148632c41118cae94a315e43f74a4f878615b2523cda31a720aac6ce4a3f8132025451f47a78e221f323bcc779023a1e9a522ccaf045a35c2521c093012e02546568d69044a35aa51fc44709411b8e01d807685b7184404b809505b62b4437147318e62093a51dc585049928e629686290a2128ce04b80951ab928be3e982ff101d28ae40182ff0f99289e28185d4944b007401681de8ec31d842b747ff82c61ffa510c6110a6128763ca85790f71071e30881c69433024c04a8d5f19e605e465e4a07834a13e23abc2f9140d19263248756942f00ac00e812c942715e43e94a0f899e1292505c44d0941282601d80791f3e1272402c7f909022012503c097012a35dc6f082d31be5281617b828f0661280e43384609403175c2ff874d0e3e14c42d7851293ff17cc21f49fd82f233124fdc57b1f2927e613881bf03e927de13589d093cf182c2bc858f1d0d071e2bc82090eba1aec16b41c5838a071c2ea49e3811e09547be49d1836e07d2381c3410e0526be297838c935b0244209866893530654173816e932f17ac3194995832203924c9c0ff1323064c072498d8372085a4c5c0fb0da11dae3b5874a93133884300498789fe145a397c72f070d260e6508143190d2606037847a92ff03dc64f497d893e0f224bdc3b1075a35424bcc05b025525ce320855e92d7025c13980e4821304140848c8887f30d0402c83f9015e16241c0496780ca3af24b2c22503623e224afc05f12bb148c0ef495b80be00da4acc5090bf21752146c28d05ee162c053824c92a712642c385890165254607180d103ea0084041486f883a21ba25ac2e70969253e2b782f9040e0ba24a6c30905320ba2379c6f31297387431848a189fa144a097c10f02dd04a6097801f0251227e2238466912f0b2c21f486f86920e6a436c67f0e650e0e2c0862686f30de4011838290d301641fa834306f5219e31f855e90c7133c25c84ec90c3111c234475b8aea1d6a422c6f50e3e14442d98460906b0dc4235480d8bf611f23f2c52d0c6e15c23f1c44508d11f761b884988fb717ec15e47c385f20baa3c8c6390abd1e162fd84768edb17942ff47698e9a17fa3b3c5070a0a00da3b2c44d096519ae144866a8ec70bd4313474789761d1a3b0c6370a591d7e0dc82188eb7024404787488eb33e4c2ff4751898a0234045817c8e9313fc2b84747887a129a3a2c27305ce3dca3a1c0670db23c747578f1f001e07aa3a0c09301ee039239fc01f03b11cf631283fa8a4f14d431685268e770164056473790023d145e1473580b6077a1c4c73503060e2239ac7351a5e062c6bc4735831206140c68d308713061c0c28d4e85ab0e2416a807a8e63177c0ef472f85aa01e2396c04d01591ca601281708e471384226849a8e4312ac21c471b81fa1c660298e328267062415581328e23113426c849a8a1b03b402383ed01450d3628685d486970d341a585d48e1f0c94313470d888a119a381c3b507351c0607c8eea8dff0c8431346f9876201e432b8595086d0c3618680e48dcb066437246f1888a1ae2374c335070d1b9e1a2837e8dcb09ec72042458c9a3ba41254243848a090c31346e38d761d720f0c1e10dc300d41be46dd8cd20abc3268fb10db91b7e1d8807c8dbb01ec00483868db73d4c03d46d586820e6a368c0511da11b3e19a83888d970884055424b830604247a742478496189412346c986820ed41bf46c780ae03dc12180aa8d8b06f428b46c3820e060c7a746c18a460dfa1a3c34106fd0d161a383450ba91afe0c386688d5b03ec355c1490d53013c76846998d32392c09d46a78bf60b0a160cf0502750ae615c85c705811a96084813a8c6b106c7d7409d81160272182c0670609110e30586348883110422140c588220312321c0690c8511d623a84768d470d24724469b811e3e6a34bc0f10fc90f0613183c08d2b182c797469380de39fa348c60b1c3d1a3e30a8e608d1b102c7f7449d8116) (ReplayFast.packedGroup 6 0x6c05680ab0b161f8c3f981630ec61f6228fc06b00de147c0bc8c288ff701bc430847b09b2203c3fbc7f709161fea16fc0d9004a0b7a54cc06b00de308406c80250312060c6348c2905bf0b7c0b74a958b9e11aa548c25704ba3132545c5f708f9181e11680a2886b134c303867a855f0abc2ca8434951306b40f4480b8b8e11f218ac315099a26023c4c06f15121dde3bb83a9074e38023bbcdfd076237ea18aca8b0eee0ea41d3880b062a1e247004a6183620c123bbc80b062a2a2c037802714b22a441d783b11c1237ec6a98a61028613e46d9814b0eed2a4603787891bf92a3612e8f2a95170c54405878915111dae3b58f6e8f1313e40a58788951301bc0358c5f18ca0e9463146af8ac61aba542c0cb003602aa3d5cfe90789043608683ce8f1f1e3c6db4315862a1eaa52cc06f00da375c52c8dd494ff36d41d88db29017202c037806b181a34941d88d268f1f07fc3c7480b90160ea453bc3a71a55202e035880b00d6304a405c3a51821202636b8f1d1c963c7c0068f4e862b139c407880b101201ac18a8c7c94c713fc2ba8512948b173c2e1847890130c5440483a9100a2912530c5230e69291640787ba9013203c404880b89161eea404c31500de3842402c605100a1d523bdc3a31bf11b06014801b0d810c56037806b062a1dec62f83b11bf91b2e36582828feb148c3fa47d19ac605e4660477b8fa20ec43bd813d101229821c1c5df07051dfe0378d35027e33da3bdc7d1075a0ec418a842f073a01bc014801b10161dec522877f06fe382a522c0dd00d6298c0a988611c8d1dfe3bf83ad076201bc705477f8762148c037806d00d635546eb8d2702a636d40828fc50c9a3ba4099831d1c091dee1d683b1085a203c3c1877b0c0a1d343aa871f0c821dfc2764835888a20d23c0c5e50c611dde0ff87768eff1864260877d088a11ac1b8877f0a2213fc3c0480b8fa20ec418a880f10161e0c30287550c8239e2405c06f0296366a3e8c315101e01bc03587d1091611fc24687fb0f0630cc0a587e28fa30c54035806f18f10c561cf83a7074a01ac18a8c708f13009400d81248e53060c75f451f81b21ca218ac02900360e7453f837f0a46152c2ef851f074e0e9453b806d00d6298c6128c4b18ca310440585fb0c4e0c5463582ab0fa21e2452281fd0b46316a53fc3a7074a01ac5318c6500d6037406c8025003613944308125029630d253bc0dd01b201ac30984e507c929ce5ff8bf102f2309a28fc0290036160c28f837c94df29b462f42d5802e001c16a42fb8afa0bea536c3a7075a37d2534c64d1d960e1a533c0290036147c1bf4a658b12189a531c06f00d6320c1d38e1494c301bc1d38d9a94bb15541bf4a5b8ab61e8a52cc06f00da01ac1d283b1188d29460378478948f07f40ff8c5a948b01bc0358c850a5e31e2517cf8b0505202e06e80d900de202c2724a2b840205146804a139836050460249738be601bc4a6c44508f1252e2b2835c901f260406e80d900de13942f9880b889a11e234cc69903dd202606c80cb03511c4e4a58712900b190426284ea8fff0bcc19647fd840207fc6d447f984021dda3fac01b0fdf009c0ef47318c461cc23f6c6530dae0e9c1c3800900f1190e32181ea8393173c2e981c88fd70bd417547e1866a0e841c347df84ca07aa3ebc4310db71b6c37747d5809a03d404047d3884a0e6a3e7c54513a11f361fa834307ad12ae2558e8082cf127c0b346a583061a923e5c0f701551f262568e2c8f8f062409d472387a61c8a3e2c0f501051ec60d384f68f5314b431b856c8f4f0bcc4a647979056047448b479580d606940a9478d80da07d401680e48e1312fc307829702c61c2233ec67d02f91e1e30a82f30c4d1d5e22286958bf61752277c57b09dd18fe0278e8c8c070d642d9c4ff0a21149e226849b10de11f2277c3570a21116e2d9845b0a2d0fc627e857b0a220fc431e8724894712e426784a28167016405943ff9b7237142b48dcc838f175c24584c50eb102263c380890f2e1f1406a801d005a07cc3c681c703ce1f842a587df03ba073469e87c501aa034c15583131b59071e3cb80990126007404b802d1b72332c6e28225045236ec6cf85a503ba148c1ff8dc71b820f8c3eb40898112071c3df42fb839a1462115c1e70a4d071e3c389fe813f25cc27640898f0e02643ca8089013e1f3c0e387a70f96132450985d70c22058c2b0866114860bea0e3ca3f0f9a058c04b809509de35ca04fc7870f2a027c0e387a882ab06940aa41c78bae03540498097005a025425f8163052e18446b98cb31a5a08ac2b0866505b20aac0f98d6e824f0694198409f8f2a02243c385d7013e049c0e382db8996290c3f641c7852e071c17f87fc824f08242bc8297012600ac00e809709920b6c3018ccf02f2362468c81a5024d180e14b84c90bae071c17f8808813f1fe43ca87870132024c04a84c914861fbc2bf80a119661ffc258880f145e027a28ac63f08c10bf62bf8a5081131e542eb8611012e025426287d50112284c3e58561147e19843e68163088a0bf46ba84ef84121f4a17ec4c509161f1c35c82fb8f9202840be40898faa1e543c38088813f133434a40898bae131430880890afa158433282970bd2139c04f8a3f05f61ffc16c875709161ec217dc57d052e08240e382db02c628aa04fc6110afa)) (q (ReplayFast.packedGroup 6 0x9d45524ad58bf20b0a552c21f006a2f0a3b8caa50ee12b4e240848513612b462408758959f182c53a463385f218ca407c5e5101e1cca566c5f308e5009e0138ac8894710f42514ac99cba11ea563c03705422b1622885d49587173c08c422b8bb6215c491893d126e236421e85010bd6163c115413581e604d255fc4cf0ed52aee7378e76956f008c0ef4ab38b6e189a557c4210b4d2ab62ee8626804f009c3b24aa986ea075c24c4aa58e9e3dba54dc5d70bb6247254cc18f01c92a1614785a694eb14c43a68f6e84771794711423580361e8a013ca85046a08ec0134a53837e09c410f423b8042007c10f80df02dd08d606780cd043e00c40b7402787a6184c01385df0c4e08d411d49a9821e04b211dc5a704ea152c2cf402787a608ec2028a85095e0f5430983e106fe009c11a809d8b4e010e2a8820a804f02643138221004e09a454c40279352087c0138031037e03940968181031e29d4529804316122c4457e8a9b15de03b4206806504c60272542c23b095e0f4c1ea861301320bd40b682150c4e2a145508037080a017c1488250950b16dc542423b87a608ea550c21302d6039254ec2ff0d1638e43194a998b6e169c13a8eda935309cc4d48195004a03923f2c60d0aea13fc3f24a918c1617943ac4a8580de11f211dc4af0c2608ea53fc21f04ea169a533c5e50bd2238211dc2370476169a52ec6110c1a23aa11dc23b04ea189c2db8eda94b311fc24088fe93fb182c30689468907120424188308faf03c43eb411f8092047a3fac5810fe91cc631087308fdb03c43f649af889a1e121f8c35707e1261e0798286818b03c406247938aea1e4a303c0450c0d059e0c381668c0715d430147578bc21d5a3fbc419135d1a6e12f869a8d23175c348468583821fda1e4c409079107460cb81d0893b03a424e4005800a1a123dac08d0c2602445708e5d15be023c5698fa5159e3f7c57485c90b821ed2255c197095516ee29c85ba8f3715fc3cd47c5809a1f124b2c2cb13fd1c860cb87208ae314042b842d58a5e0b52434c4b30ba6395a41dc42704ea03923dac52f0a921ed2407c74f0c01201e0db81f2900b136427947fb839a15f4450469f84d607e2102c1cd0afa0814450871f0d3d047e22f811e8e5f00c400f81de8d6b1ad400180110e5d1fe63f1837e8fef0acc0fb47f58b061f8c1bc47f3836e07da321c0ef05ab0b5432147df884e1f660cc84e48f2b016c096479386b6261a3c7c9fd1acd1e2625f883a8d1f395c119868e8f0717ec15f44ab822e12aa396c0f50e591dfe22384b2825f065c097477d81da103c04e4777897e39d2365c5d5068a1b0628580368423179410843c9866e0f8c1e446738a7a1f4a25bc1bf096d07160e2821e8cbb008c09245bb8b8616ec2e485cf0386158e13581f48a3f0164055450d87560fb402380ed08160cd43f086d31e3a1594377835d090610c225ac3350816143432e8f1d070d0c5602983bb01010c1e2bd8510860713f4300874d0e3e3f4c30b851081b714bc3ef401b81b6006c18183a9074e355a181c06b184a0e946114241897610f423042119cf618c20ecc11b0fc50746256817081bb16f42db847c81b3076424c40299f123eb44f1401b862a046c01487950052036c00d83a707520c543c484f901b20c9c6f840d980da376409f87f88053036c014801b07520c5409f83a70f12046c035880f0f06054c0368dd9064e37c4100879280530c5400d80db074e0e8c1d4811b073a01bc706847b099a00a440281d0805301bc23d80dd01b200a20e8c06d1bb21b043c7401b862a046c0e8801b042100a643084e48037036c0e883a1074a01ac637831502360e7412087bb0052006c3f18a5c8483074418a8141023612143f187950ef908463f1880f0fee11fc242880683a301ac06d81d118e20e7c63e41d1873a0c5408d878900d630d452083df0646189c3f18a6682bf04147a7413383163d3a06dc0db00de1ddc0af80db00de0c9c0998def076237b2099c241062a036c0778303027e04cc52c820104ae06d432a86b3042104ce181813f01de00f41ce806f14b208040da864d0c9e3ba432d85630fea29fc0998cdf07623382099c1ad0052006c099822d07c20744287837c826701bc01380a302f2181c1108225026635b425a8da4860701bc6aa83b11aa504ce0378d3f1b620414099424181b601bc12083b1075e3822120ce0b075a38420afc0db062a01bc6ca83071b1e057c542824100de2c0c03583cd0dfd057e0378d35020a01b46c3811b0efe036401287d102de0b3c18d8d990312098c15581330cf2057c1814307862a01bc69a810500da361c08d80db0efe036401281b504ae19343508ee9026636641838cc10fa226a40b78d8b059e2592183c31501b601bc08d877f00da361c0da86550d66095c10080ef0423032c00d86ca81b70c54037806b18f201ac0378c21073a050428f845708be31b4533806b00de28dc1e6862700d601bc610810500da311c06e80db01b2009454c8f4f0ce619e4796815f1d5e1f64614816f05be0b3c1718c6918a2098c1558307036208440f7858f0a52167c63d47d980d601bc610801b00da311c065808d02f22fec43480ab18ea31dc11d823f0812315c54880f31d7d147e035806f0236036401287fb0a3e05c4614451f80d601bc08d87fb0a3e2fec51b83cd0196) (ReplayFast.packedGroup 6 0x192c2a8868111ea2b7c72b464b8bb61834295874f11b50a562ed875d1ce224ac470843d0e8e17a4325815b052a395a568c09d045613240138a270c1a176c1df852b0eba1d3c738861b0e66152c2ab8ad10eda2ce459e4ad1928624042428e76944f2d040e3422b85e618342648e5d077e20041ee80e301c2108401a803306a22a1410c8171166a03643d38e5703e60a542e38549165608aa340c5db052a1a0421e855111e9242e2a889008e67248c49e84a309e624b204ec09d0b0a160c39985810ae60efc4fe89031236247c48b84cb0f2624742c089170bb2246c1df8b588f2713fc2ec8903099617f45a4852b0cfe2d42399c09d077e1ccc2c185810b0a13244fe8b1a8e671ccc485860d013a0efc51387930b0616041df84c9160d289e2c18581121202842c185811212131c2b983bf161618ac1f983550aa223e2399c7331217289c04e47338c1a02742c18581077e242c1df809d15a218342c185810ae614042b687330c6e19fc58587fb0f26213a585c5db1212131c2964ad18b0616043068ad10b1e242e4858793126d2b463068911127a1e4e2638792944f160c2c08585077e2234442889509fe0d6c513835b0a9e15444498883090a2c2a513c5850b02223427f8583110a15cc571856d165e1cca4c0c6090e95071e2ba85791119027627989810aaa260404e80dd0aae221c4fe891b123e245448e88f30af217940e3498189e62602501c1cd10a1260604e83bf123e260448d8917122a17642628b5893030efc06e809d123e221c48d8917122a247454d857d098a1ea42c789191522122c479844d16c521a62aa89448f471554449409d9682027237dc44d101905f62ed817c8ca317ec51346338bb6280a0bec4c115a102760be80dd013913ee37d8651028d027626485db07a6185404c89fd0f46224449c857d0a5619fc4d7809d128a1774556855b11fa0d6422685f30eca0b842ea84fb0a2102764a388dd0bda13242ed89fd0a621dbc3db886911fa0bcc3c385bd0b7e12cc0b58e6b0b4e02742c6863305d121a62ed8b688f4727f44c08b6b0aea13242ed8615077e1e8c3d4852b0cfe21a42a882f3155a2d9a434cb650bba1e1a3d1c4c90aea176c1e98099077e1f943d4852b040e16343a7867f11b6154430187a305e621a40b58e6b0b4d236e46d848116bd236e73b8e1911b52dae1df84c90bb6185449e888d0af20bcc556893b0a5a18dc59c89370bb6154447c8b69890a2a425b3c60311fd2d964a4858f12812d8e2fb839508e526064fe89809647176c3f282070f4d26061df8b23130215d426485db16c31ea4295867f16c215442ed8aff0c062d8c0e6884c96c7224c2ad888296c32b8c5b0858f1282156c30188fa96c3250c3fd885e95c73bb444a49818aea13242ed87a90a5619fc57185f9130213cc30188f7072a113423949818bb613242ba852b0cfe26042a8860312012b8e2ba8ae316bf13cc49a858f125d2b8e2ed84c90a561d3c2408ae3130313242ed8980964713242ed83bf127a22342bc852d0c6e2ce449b8b230bfa13cc26485db127a24ec446892d0bca15e45684b298bde17647ca417d82fa22ce2648b2882fb05f448d817d01ba0efc459854b0aaa247c5a4c60d166a246454d8b48916705f406e88b296bb16342d348b3877e22cc48f8917123a17645acc7a90b1e153c48c4b558c1a28ca53ac5d714e922ce2eb88b30c1a240c48f891709fe1ea4295858f0cfe24645a8c4ef0aa223ca3c9c35b0aee176c2af852b0fca18f433f83f304521e4a0bec0dd02fa176c1df89fd121a22442bf80a11636157c31e83f306aa2d362ab88fc969314b431b8b38916715d4459417d82fa2d062ef8786967b121447d40d9806a008c06c4b398a02163c2b64b358af215dc44249e785f22c442ed89e7160e0d6c59a49e7927a24ec44689e70a9e24da59ac4ff0c1a2cd20bec0dd02f92cae59c8b0796221834583417d962218340be8b2b16730d6c27f860d0bb62cd62958b2f8cfe0c1a595c60d162205f41df8b078bb62444583852b0cfe154430188f093031204548417d8bb6242444680a10ac219844c0817c9653132c4814b238a9e24ea459c5790aee22ca58dc5db112224e4486857f06b602842af863d07e503661a8834301b12c6624c855706f52c5602b80ac9627132c4df4b118aee15d44844b0f8aae233a585c3071c421db2583c90912162c162c787a89607179c30043ef8eb217fc3a687550cee19040be83ef09e127ee55783d89303056c3b2486788aa05b4259480b8c1617944fd43f1885a0fc23f7c86708c5037601382ef01ba1d8a177c349083a0f62054c80b1cad009e01380a905ea18541478249049a2abc1218bc30b7e00cc17782e9032a05c2054c0270fde026417a83d507a621a40b6816b130219ac05481d504912bfe30684ff0aea2bf60de85128fdf009c3f74afb8aea2a42054c66b006e02a412647ef87a60bd430a80991caa0a3c14685bd0b7e092412684b305d202a40b5830b0fde03923d4c60d09fe15d43d44af98a0617dc2ea47638c2a1d8a57ac34308e92bc6399867f0b652bb62eb85d912752ba62458a9095cf0dc423347e980361fa2550c16d042a2a8401b80a706e61012572c033004604aa571ce7712852b8622780368e9315d43a44adf82b61d1a56ec35117852b6e33585a695af17dc2a44aa58842))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf74282834309312c66010803516312d465a88cfa96b30a3c1284b519a6e2d2609f8c34967b0a3c124832d161709cc10f47ab9616224a0f1c1e30f552cd65ec800a965f0d3c1eb4b2b884a11ea594c7830fb609dc0fa4b2384f6167a58dc42307352c464df84a09407280c69049b38bf227c42ea47fd936630ec3fe8d9e961723b41048944958b17ec56249f1853627c24f5c0cf01a2167a4d9c9b313d527c614e803693c309e40fa49bb898610b427849b3840607f46214997937626cc4cb49bb9376278423f89f09367121424089b29407353409f8c6a93d736ec3fe8c528d6b01a435a49898222044c2ea487d90fa079c4f549758c023dbc4ba47718ee21e02186c30b06191cce399898887a3100439b83d11c8515b627f856c8cc7280c44342318cc608c2583c6590dd92c161ab82fa8d8314042b745098a121b020f0c05f03c102a63a6874b0e0e387405484a4845713fc2ba822a95ff160c2024afb81e610ca578caf1087d00a612a802895d33aa41df874895bf02647174713827e3522276c71309d91c9e2c18aac887f13fc2b742c9859210fa06ec60d01b9198e33187268e4b0734408463b83ce14d21d9c7250c760eca568c0fb010d1d1e23f8746959b176457f4ac988ee11e421184e49543175c5484a59889e1752507c3bf06a60fea4ebc2b505d11dbe298876f0c6126fe20f83d88a9306e42a448bb9cca17fa457c8af0afe15dc45d48af937e15e445747a3966a1e8c448437b804200d41bd46518bbe19424e9c43d141d258e2f485e712c5265e4eb848b134d25d62f3894292e725cc47f893308fe24724b9c97314b2122c479497391ee121448a494f853e0ba2433c5e50bd2179c4ba47e98c1e183449347a38afe243235cc2eb05da025c14f45f1812a025c176429f853e0a8401b454984d208621f9c34307b10fc6280858f129e265a1f7c58709310d4630a8037053e1b2a0bfc34307b9009e27985f107de2004210896d02fe24c41f78927097217c41ee83bf013a009c4a2854f07e1009e0bf83ef0be20f7404e80351002038c49883510842397401385fd124e12e41f985490f4517c63ac802687df13cc01383ef088e219c1f78027088e1ae42a78ac887df17c401384470966056c0bf8945126227241f7890d127215ec2eb89fd13a50fbe0bf8027121a111c259815b13fa251c1f7848b08ce0dbc47e43ef8bca175c1f7463d8b0a1d8a0bdc4c502f517c60bf8027088e12cc35c87e907a60f5404c863d126217c41fa89731122251c49c894515da23f42be84c515d125ce2c1816b05ea19ac550824c8be3227c01343f38c2a0fca0bfc17f004e17c472e875907ba0d3c56645f1804e111c0bf85f110cf0bbc56645f1804e05fc22384b30bc218542c1862705c21ae4433889f06e6111c2f0809912e62b442f886ca95a3111c564c86f1599142e2fc850b0ba9051e03a81469577395c1758273043105fe0bf8ac8943b175c50e4a27898a12fc49047598bc2160c3c344eb885a13aa330c5d70eb10fce14c875682ff183401385e1077e111c259815b0f0e15cc2c285810b0605fc576890f1126132c1f9417f9576009c22384b30bc21e1c2c185810b0a15cc0ad860d077e05fc33080270bc21e1c2c285810b060efc30684470966056c2b98abb02fe1794233835311b519862c288950bae2bfc0e6885e82ff175c513817f121118ae71085fe82ff14b42b0862b0cc205fa55dc0270bc21e1c2c184f313912a1602e837c8c7b0dc444f43f38abe028431c863d02ff0fcc0bf8353023611aa513c909014222324f3c4c51265274e2af863913a605ea4e5c4c51395274e08d88609397132c4e549c9898a132c48347c38996242206cc44700b7017c02d846a815339cc0ad87c2813b160406c40278152246c0138555004e153c054809d122612fc48b89190bb20efc582891e9313274c25e89c2804f009c3f2c5df0b021e1a3c9c58110020f742108a8501b10a562bc8530804f1e4c2c180a9013a0efc4898a9b123a247c48b8575004e0a5448a84b9099e1f9448c855111e6122c57d40278b06009a3c9c0a9013a0efc400842112da183448e891f122e2c443c9496d8b0a2a12407c80f16712386732876c91b715d44c485b28a9317dc2a447e596723aac33f47b18afa14c23d1c927127222444a2893f11ba183c2be8b288e8f0d642d985158a2a1c9206ec1bd0b6502a604e8e5d01ba18942c2858310020f74071803504320d3c01980e102e202a21f8c55b07e115260f9854887e324e4498890d127e0fc447e47338976131c4e4468180be0dfa33fc58f0bd618c2251c35b108908ae0e68e2281bb02741df822b01ba19fc2a58555052a155c4a38927128a24c449f8a591576128a33fc22b013a037426485db077e249c4fe8947127222442be875d1ce2128c2798930852b0bcc04c82950f0e13dc07180e1155e16fc18f8e6d05d205c401882188c9712044b642959786008c39b87b1015508ae264809d04560a54013867f0c9618342ed83bf16c1192e04e822b052a1324013867f0c1a176c1df875d1ce2186c39985550c9519fe2bc87a3038d192e2a589491672250214ac4c901320efc40083dd01c60384210803302e20bcc5428e6d01b2279a115c4c9013a0efc179822b004e289c56884ff0c1a176c3f287a9164614ac3ae82070cfe39c430182950bca) (ReplayFast.packedGroup 6 0x221a5b3cb671a520fac64f4b6787da0f8c64e46db81e21b6c5514b47884a167a586c0a916192a0e5418ba095b3008c1cd4a0981d22822558c33707c62a8c2b486ed0cb20f2a096c05d02592a9e02a812c95470f8c5004a97875a2f7a37cc0f10df12a0e0548a82952b052c0548a1094af01641a3480992ce202452ac015070d067e0cf84f494a303f4526c053010528c607e8086942b026404b809505e2174c2504a0d8b0e28323c7c78f19f50b6e26482da941b0dc420149c186de1c32439c229044a34023d4c5d90f51200e65a8d5902f233b23f8cf1d17251f9e0bc8cb68fa31f4467b47318e621f9c5f9822317ed1f9e112822918711e763f388030fe229543ce477985e60bb2398cbf5186e08b462642a3806a00cc15146c38b0a2ab2350c371152a181a34dc60d0aee132c298466d8066114c22cc4a11776126a0dac03702da1ae20d5c4c50a61054e7cf849c811316fc311802d012e00740498b670e620222054ca510152046c2db85bd08b2054c76f815682a7054c19381530152053c22c813d0b6e18842de8c2908f211dc1c983b50356169c50a8a35020a117c08f81b50cda28c47748c4685530e4c23c41b5947a13342ee85e10c420be413d8741141a10141f689c10ed6270a0d5c4590b7a16dc23c83950c42169c1da815318521de4054813d007a262c03c864d0d423ba452b81b5054a06ac15a827b0e82198c31084050bc22af45518ab5149a080422f83ed10e506ae0a980a9027a16dc2df8623058609e44fc81f513a21d041748031035605bc1548c47154e2a7c5268a9704521a6a154cab10d862b620dac153015204f45d9831d055206d252bc153015204f45558c47063a2dea4c5c0f101de2e1a154c64d0caa3ba43598c47157a2a8c55580f104023f220dacb7b168e03bc10081b504ae0aa23bcc39d08b3177422c8c328cc7041409b445982a6069405441538152046c22c8152894b24ec42e81cd1125117642a892d039a222a22cc5b70b7a3b7c27c8c348607177c02881df0372076c31186210f8a10a412642d18b6e16f423c40a981520b44244848f060613e422c430381520b442448a51091e1de42ef86230bc2188422e84d5131603ec18184590f2e30a461380e3094a19ac12844a58bc2198a22cc5e112290c0e07d80870606116222ec0a9028a050450a44599da2262c0298b24860713544c58a5707722cb42868b2685a3047461140a98152177441840a98bbe16fc31185dd0bc22094241882b1052117c22c845d090a208441984f30bca133426c88270aa220b47b7876b06061d340548707103e0b442524c27984e03925dec3af07622ef2366cecb0d9931467188b92988f06240af4c3f81e22df261dc027093503762ba80dc986b1774619c5e112e50d1e2ef85e1068d30a62db85bd032611da613c4dd09e5308e2ee85e112391de62f0877894a316dc2de8a50930f03cc4c3463b8bde18ea610c10f03a1306e0e68a62869f0d3c2548bc2908b1284097849a8ed321143b44c0d987e0ea46d946e180421b825b2c3ad1bd517162e2803693ab109c4ea464985fe17a415886491edd1abe0cb8b648563079c15842818c3e187412481e2839f03bc12a81af007e088c10182810d5e073a5fdc44517e317ec23c4bed8bc22fae30986268f03133c3c040af809a02ba315c4450f09180e30184850c550b5e3f1805d08cd0a5e17f829705ad0b5620c82d497cf03a403d4be584ea087a5f1c5db099214c25f0cd6102f232fa5eec8d9039a21fa5edc03f00f12f560fc81f5056e070a5e9c03102492f46017837c8e6b06ec39a4bcf80ba04925e5c1bf04192f1e29c85d4866701fc1994bc5807601e25dfc3bf09350b6614b82d89777065c0b7498784b63a7c4c34305837e09c40f940178022005c1824bb9888a11da5dbc5bb13ee12625dac343137d06ce2c281b2976709e40fc4baf81de28bc03d4a01881210ca318c5d9140216ac2d48afc89f7179c2c7863088c713ec23143d7883e0f5a5d6c19d06220cba5d5c58d12d92ea62288478974f12fc2984ba58bae132c5674b8589fe18a431b8b850a252e8e17b828f06592d7e02f8b5e8c87095c321459180c616425cfc5450e052e6e0c5815e9733102c3f04b9388220ce41c343198632189a09dc18b02752e46077807a971f194c03c42b1852e0ac25c6c48b0e2e39da5c4c12d02a52e1621f81cb040e0922554ca9509311fb620587ec930f096c4c3456d8aea15b221fc575087d1f762c58aa88b6715d42d946078b0e1f722fac0eb0c0d0b262fa82c88c6b099c31a43038bb20c0a5c0c0651dfd20260328808945707fc5154b7d875a010403c4729811a1ca23d8c5d90f611fbe2ed87ee95a712f429549d584de264a4d2c4d915a6269424589d496f3347c632813f1a952dde0298e8c8807024c04c8402958b11e458d84768b8b27c456241198b8a171c08c40af81ea02ba5bac31f00152dce2ce821e900320040054b198a0e2c6252cc5fb14b12dbe4f585a696db093c1288289043d2dae26c876496d321342458854810b0f1c042833c96cf025404b8e569633160458c4b5f81322d7a5b2c19905d52d863098b6096c72d8c6ee8cd5045236aa5b1cb63044608b46694b63998e08946d341e3878e002c0f1835e96c327c434ac44d0d2902167588085044a0f1239fc0310e7d2d7e1a1803687bb)) (q (ReplayFast.packedGroup 6 0xe7464386e9026e328c0ae8bef1306000c061818319120ed464c8b7d0cae165421983e10f922d9a0c0c0410dd21b6c2198c9d07c21f22001c03302ba2fbc4c186e9190e040c7a780031c96103c3298ca516fa30c464c415d806602ec0ae41378dd2321c0c5840d09ae000e01980bb07360e7464380190206260c7a789671c96000c5c740bb990e00640818407084610746518c9d193e062c04886e912ce01cc2cb4007990e00640818007080e108c20e8ca3193a327c0c580910dd23bea003cc9f006602ec1cd852900321ba4650807317de097409b89830762324c33c8e4b03023abc3298c8f00f2001c0f7425d9942006409b86791c96260c75783b10ca608341338c8e8177098c725865300e62fbc05d8c8f0302324c64f8983041b15ac5be8b9f19310606018825d04d6083205dc07317de098c72586530cf23abc1ce801904ce060464980bb04b906061da89830302327a133c2010832001c0f442639916083c5f78137990e040c4c1813684bb321c0328019020609741368269192e32440c4808f058202fc78f425d804a00ac0088cb901c908364ee8ca50a8e07d20b3c019020600c477d82a503ed05761dc839a817f1ba464f40bd9492292c2fb8bc680330064129803103e6006405e8ca504ce0ad205ec01904a600c4106401984a6009401580310022323c12b825d1926324400c866b04310066647825d1922094c018821f04ca32942108c9d084a326c19c84271946009464f825d1922095c6498263192e02fc05e81030066007c01582cf053e0b9c16e8c89093e059c341868702ba0f2464c868f191a06b400c803f0e362fba322c39d09d210342ca8c7c89a313a45fa438d80c613a420686e90cd21bac34b838d07c238b424b819a84c3292c5248c291946328465281bf19220984047840f0dd200d401084d107362e7c1dc8c9917de018c643898303163b8c5be44d1994a3244130808f0dd2034420e8393193a15a4268808317dd1346274840f00c60ec44d88711137226ac21b84d10c8927762078c9e883308045c8438d8dd232745b384090861036e64781ad1936036c34e8fb1083214bc619838c83032df464c4011993e00442068ca30326322a008cc8b193e1ba40088c8f0302083c0c7819117de321c6448109192e023413182ab13062e02374c0f109ad18d61cf86e88ad703bc26bcc8b041e2fba178c40d193d00460398010856b0ad464b41c18a8a07d2008cc8717de260c6458191192e064c651818f1912037c00881f503e6277429482a5194a135c33c856b0c6900466458191192e063c6448011038206fc64882f105a6067440a401180e62fbc4c180108b2f260c5f7459388323292039c20f191500460c080df17de00444e881f513f207e42cb8c91054a32940478261190e327c6458cb701e2063c0848b808023321c29f8ca50a8a326c20c8bef0022037c0f981b7191a2fbc64a820319260c9c6454011993632942948181054a04e433d8fb1071a0e3c0398011002a2e0413382610b26325a4eec0df0419165e64682030b2d26de0088c91071e14a44fc49a5860a023c64847e1854a07ca352ccb91925164e6388c90841f164c64d87e1194a083c2cb46998816327a107c20f190d164e1dc85928b2f168c649459381f632aa017c27b0ce6109401780e4826b329420780f30a52094c64380650312106c64782711922278c2b585970b3215a43178c9d194604d472e441b8312019415582af1e3e3bec7af801303dd0abe006800f0d310586079825304ee09cc6478c9118be31946468a8d1cb2058209ac3970836321c4df8529095a32241578c931942023c12983e1026a327a157c25304d609b46478c9703620aac2c94135830601940798135055e1234394459383de3adc352441b994a106420d84151936328c64e8ca1072a39743f184d90a9e265c2c989a5136e27bc23f89dc9083080c420428384aa088c1414cb981fe322a65bca4b1492102c2068c9b1852328a4adc3b90a8a25441cd425f811e097c78f4345868a256a65ac5a319492f2e129825504ae096c6488c8f17963292659c25701e6109c2108ca3193a02442058069196331345c98f1d1e3e320e0c58c869733324c10180f304b627e4141822319211c6607d897f17de3134101803f1959083e6418c8f04ae03ec38c8ca1193232541078c8d035a07f464f8b990db23abc0f482ab194f0c7464b4c838fc2329413c853f03ea008464147e1995e324c65380fb1da203ec18a8c990832008c0438ca1073a1f8464f8f1d01e61bbc219843707c22d9c27489bf194532be1938c94995b03c403d4cab810e329e0a78c94990738ec64a4c7d81e610da626c3a51941058611181608e73317c64780f30e723c742b5841900d231d429489f913a2324413b8c4d13c531d61d3841907190d3e20f834e98e30c1415ac2b5192931a61db8a4c94c3023c5304c6583fa323464f8c5f85aa2fbc64a820f19150b56079826504020e9c16a4c57895a3972629cc871306400a61bcc37189b325c61cc189190d30de20f8b22986b080c6464c3399420e9464f4c31876a19ca1d1c3a318e20e9c70643a3873e0e8c63e48b78afa15ec45b4c2988de11c40e14c279b2e30c40a18d329847050c0a28ce297ef113423b4bf5881a1be2114cbf50452088c6554bf5994e089469d4bbb93e21f6a5bdc81b023a) (ReplayFast.packedGroup 6 0x323405ec719173e326a036c1b70689004600c8c8703ca325c0738003002217ec1e082c319120a640b7401980da326c05f80190846320c6514019993e01b464d806f00e62fbc0c08019191e08042b58011018a325c4b58c91017a14a45468ed30c9a32844c186de817b327c0368c9b00e62fbc0c08019191e08042b58ca113060ec403e87030179031661c80bf993e03140368c9b00de060400c8c8f04ae01cc5f782010ad600440848c91017e326402083ad01b616443268091001e3b4c64e81e9083a25ac0e140bf8212324404b8c9f018a01b464d806f03020064647825700e62fbc2b5806300220d0405f8f1f0122327420e896b01ca325c13a813500da326c0488c9d083a1c0a05fc1091922025c64f806d193601bc0c08011017e04541cd896b01ca325c13a8134822b01cc5f78063030215ac00c8c8f04ae01b464d841d193a08042118ca3135a3d92084cc9f018a01b464d81810032323c12b807317de08042b58063011e298478f85291ea6036c64c8341017e1f4c4c38ca4817f01cc5f781810032323c1ce80be81b701041d68cac818b327c1788ca30302006464782570ad601cc5f78201004a325c0368c9b00de103c2048ca5193a0264372406d993e0e140c08019191e095c0398bef040215ac00882d501b60e9c2058ca500da324404b827501ca321c0848775018904260c48115192d01b600c8c8f00e62fbc0c0820105aa32941c280db00da325c0848c87022b09ec0088a4b1492060c644809501ca168416f862682130064647808f081601cc5f783a70302095c100856b018b018c36e406d8032323c047840b00e62fbc1d3818104ae08042b5806318721b7200cc07317de06042b580c504a609e465282711922327c0368c9b074e0584646840f011e006464a406d80da327c0628271192209e465280e3030215ac0398bef173e151464c886f02ba3272036c0c504f232940c08c9f04e232440478277192e094c06a856b00e62fbc1ce8161191a04541ce840f0ad601cc5f78109036e01b40398bef000600e4020803719320d8c0ef41158302031412982711922327c047813b193604540ee413b80e62fbc2a2813b0186328a0eec073070a0ef20b0c03f040601ec32a86b3050504560398bef040632340db895e821330e42c840c5993e06040398bef0022292c52481091936102c08a85290a7e150c29c8ca504b607bc0b08203191a325439c8ee1100e166464b82b3190e18bc2ea81891946031464e841f09522b7a0b0c56b00e62fbc0b080390012010401f868d1932323436c8523036e1acc7bc81dc83df01cc5f7864d1d9631d208ac1091936060413e807317de00444e88c8d007e080c0b086550d662e640fa81150f1904262a281090a8a0044212878c8387325c1558c868303001c649416780820eb436d4161874e32b20aec415075a2ac209dc3b5193232841ce807317de320c1c64137838607d2098c08312a22b6208cc40b073e1b3a06dcc9b191e04646468cb301b6329208cc25700d21ba42038c5f194a10842138c9d194602446584115994a108464e84271946313419c809100d21ba420381bf192209546418ec6821309840e040c38022108c061826b19721e32061c423149629246498c29190e260c106864d1dd207dc0fa82a504ee04e40c48c96817f08042b58f53130601f205ecc9900820ec410086db193a195c2ca864d1dd20ec41008003083a21bc3818c990c8a328c6438983017a3d3c0e88108817b030c0c1818119110096643818918a5006665083a91dc2325c64389830312202200bc3411861001e6578c8a8007000c64d8699193e322c09b80bd022a329408c8017194602fc0038c8f0006326c643806500320094015820f13aa31345f78c930dba04ec36c8fb11d5e195c133813100f904ee0018c9b000e323c626802b004a04546528017194627546498137041e2fbc3218529190e006403280bd017e046436e8b93186e327209bc115194a001c6478017194600940158c8b041e27545f782011925045664581151926321c0038c8f017e00640018c9b0a5e106c09b41158006326c0038c8f1916083c5f782d5193d02f60038c8f0006326c6438019017e02f4652852f0836325c1368c9302c2327a05ec007191e321c00c810304f609d464b8c9103120aac19d40078276001c6448117022a02f209dc13b04d6324c2b58c8704ee325c0c482711922023c0b3413b800e322408b8033003e00940158031149629240f981f50a7226ca00bc031002e323c09d82770fc2005c647813b190e062c0038c890032040c05f8efb011e32441738a528277325c0018c9b0206321c0ae813b0cf63ec47828017191e062c0328019017e3bec12f89b682bb005c64782a5000613340038c89022e00c454581f6802f321c0ae82ab002e325a0aec00319360574652852f190e062c00c8103017e0abc77d4017802e324c18d8c9482bb005c6498c8703160064081826f017e046477d82ab191604de18f8c968233001c64480330062023c0488c91026e327200bc4d70ad6321c0c580031936001c6448019006600c410080170a5e329408c808f0122324464e8275026f108410f816d1785046664380190316040c4c18966802f1d0c00b838e800f056c08c8ba90007001c6438003191e0aac64b80bb992a0c7464540038a8a327c01980bb0736))) (q (q (ReplayFast.packedGroup 6 0x7942ab826284db122c15e42638bf6152c293421184c224c44a38205127216042ef82630422152c49f85eb0aaa155c4a288fd091617fc3a686f5056e10b42d3890d051609b40fa8bb70b760a6c1a983711236090434a8926856f251c1028939042215544a282611262155c47e848b05aa079447084cf135e249a136c947040a24e4108854b127e17ac2aa894504c224c42ab88fd091617fc3a686f505aa175c54885df0f6e1ee414787a304da0d4c28d837506e20d9c48d824116c2249a136c2611262251c16a8205127215544a285d70aae23f42458a91051e1e8c10882630b02177c1c186ff080a0c5c11e80130931084610289390a96081449c893f10d2216c46e89470c9223ac10287e512710816102821111fa156c4a282611262120448d86f1121a15ec2ec82d513fa14c43a68f6f128d08161308931040a25142ec826305aa27f44a381e50bca17fc3a6874f0f6209b444882f7057a133c493844d0c4e16dc23b420592ca216c2a7893f09fa0bc416a8261126220bc2ad88fd00ea0adc4868759040a246a178c54f127e297416a855b11fa0bc413d890c85e3297442d85d904c60b5439382f7112215f40de87fa856f10b415b42bd928e0b5413082bd12610b062c2828f03d22d6215bc4ef06ae0eca108c2611262122c24682b71289079626689470bca0792102c359023a118a0f2c947058224fc0f289450ab6155449c885b0422259441782c711fa01d44a388dd05fe079c47582050c2a0bcc36188908423251c16081e5128a156c38287730c82084216fc72108f1084647e826112622594417848d1cf107960f288fd0aae24e442d85d7127e098449889470422120448d86f1121a27244054211842239dc2c6874d0e3e1fec4b6889085bb0ba44fc86a683cb24fc130893103ca246c2608b8c83cb0984498848b127e39dc3aa864103ca24341ce85fd004a157216ac261098a24c2160c261126215442a788fd128a131424582bd8e2e1db215bc965105d0ad626384a285670e54157c5f7088a11ca151c5d7159d0a7e2c58762852f177c532427b8bb213f42bd81bd09dd09c602c87ca84df0bbc23d426184c213ca136c5730b062434265852a84d3178431342638c2a184c03f85b911d6058c493426189ba137c13082630b4e1edc3dc8e6a84c716341318945099a1dc44a342678f461982131c4dd0be6153c131891b088a1c34381847884c7155449c854f127e216c2ad88fd128e136449385f309be137413084cd0f6e1ee421e84bb06b2098c2c68965105e121c23086f70c520bec56d889084c70d642f586f308c2121c44b882e84c313e44a38581127217642c288910b0624342b984d9124e12f40d281a7016202841308acf1289098641785851122160449c855b10b6076c04388fd039a01d45f9425f896e0b0a036c06d1c2101ce17b807284bb17dc23c42298a02163c29a41c3838608a46544231888e136457a8710841f0a8c1a54137857a0afc13b8136841b11143f1846700ba0df41a0847883e70c2414c87da83df163c36041e983b6077c2c28fb483cb130c27541dd8a7e2eca0e1c09b045234e41168d448383246408e882c837f03dc058418d882625f20c0c52b0b5e1442089c11315c105861058b2305d1057617b858517d904ee3c88776826b043c0c78170823303dc02ac0550159045626784ec8213042408a8c2f03fe360a08ac20303fa30b2084cd7f185608046bd410180a23a32065c2310a2503162c18626818716bc71140bf880a10041a18bc2817b12dc56a40bb80661972048c099083e2642047cb79011e33a40a28c1c811f050c0a08c0680e70a3c194406d87460eb463c4025888a2b9a00cc209052d004e2e885c305750046206818d0cd1003e13d8994801b0fd40bf4007821e05c2001cc8b0006006407f8bcb1925000e00c80e700e62fbc0018007002225fc0068c8f004a329c64a4007801e324c0398bef0402001c647401180e6003c0808018800f003c649800300e62fbc0038c34801f000c4ee8cb4801b1a6464d807317de10342078ca3194a151c0614007836e006406781f50f9e14fc2c98c9a800702ec00c86a5000e01cc5f78003040608040368c8d036e323a001c01901ce01cc5f78063190e325c0c480031e3e3d7c782800d191e0aac05f80130f8d00360038c87192e06240398bef00c6006407380030cd219340088c99019e322c40380bd1919000e0038c97190e006406780cb0006023c048800f192232740068c8d03722d7c64c806d0022193476980bf100e323a05fc2ab03d101b600c80cf00e62fbc10081f3191d004600c807317de036c062400d800e321c64b807317de080c0068c8f05561e2a006c9a5000f325c0088c8f00da02fc64c8003011e32440df8091193a00640658b5f191a00341528c8700e6001c6498101017a193477487c6817b006406880bc817f0064352806d011a32240488c9d011e324400c80bf018b25fc64540bf818a3b2c0df8019019e27e40e080be818b01cc5f783ad003203445258a490dd627e464a85390bf20acc2ea8afb095e0f84597406d990e062400c80e7019e01cc5f780630cd23c7c3268f1d193e001c0368c931932036c1018c8d0f9e274405fcc9b0a520462036cc87031201cc5f780630032039c334864d01a2032c0648003149629240038c930202325415982b700da) (ReplayFast.packedGroup 6 0x1c72130c48104c10656079865c818716a4061406b832a01aa0cfc4df033d1c663068760830317640c0461780c63b9225cc6150e3108362f9820c819715f40654115897204521e0c2f70781030e30b80c2836b28540da438f8aea0e3a38bc5f10e2d22d625f890491571614134483d890a124441e4899898a2262454c8550902214244ec4bf1379226e2648b1286570c34195489784ae2eba258c481122d05ae0b588970962174c357489782d6128235cc2f70b0a1f4a0b4c2f50066007c38b86b9042605a407247e799de1f9c6ad489193b612044f6426f889a09bc24d48738992132c4e144db8342136a436c86d113615d444e486d8af215f44b848698af227d242dc4c90996255a422c0f7049920ee41d88a90aee22aa41dc5790afe267a417c58b04d1202e25187e28fa71f4c12447e593f21f92404c4c9098a2452403c4510fc1112e1b4844a8ff7162472a47ad8e220bbc3d6451d967213345df446b8a3a11aa3f2c1f504d60922225c50306ee112a26dc4db09ed0c4618882b88fc317ec56247d3962a09323e7c7130ead1f2628284ee8f8f09ac5ea47bb8ba22ca216ec29905b91ee6223884485830bdc16040bd85320c2405e87a6810b0434042444b8bc2112c3a047b78802126c05284528c6b092431a824c838f071c0f247b38bca12e426788ba880f101c1be870c8f5b136437d47918c1618344fa478d862203921cac39517f51e2e26484cb13351dde1a9870c8d7715d45c24689840e06ca16cc2ff1c3a1aec34484cd05b2056c3bf4775899212fc4d147738bb228e238ec2930b4d19f62628a32894f19f4253443f8e3a186c21f4769897e132c4ce4767898a23da3a4c2090e911d963b2876707d20f8c66b47679bee0fb466d476599ba37fc1f58df88ec703e405845f7889a30ea00dc01b0bed077e00d81de88a7006c229446b803611aa22ac01b08a9151e00d854681ab006c06a44a38036128a048c01b0121044e00d81128a13006c284402f803600ba1a2c01b06891d1e00d8b5e801f006c007474380362eea3a0c01b136506d600d81b48e73006c3b3471980362b1a38bc01b129d1c5600d89d4861b006c1864713803627c235cc01b0d710d4600d83508d97006c36547058036264a37bc01b12d519ae00d866a8de7006c3a046e580361b92374c01b1cd5039600d80e4806f006c01b444b8036112a183c11d10410986263835b04c216ac2d68515060d0ad624482b48dc7160c27984f907a203dc3e585930046390a06ec35b098e037215ac2b514311b7e2c384048dbb0d94233406b85ce05ca00dc06b0036296a19ac33506b91b6e2c182688db315dc52746cf83fa288a360cd0b180a07fc68046bf8e26347211acc1903fa305a037c1450286339a035c7bb00de179c035406f8d7e1eca035c23500de01ac1de83530d821eb4361c8db03c91b062ab82348d7f154411a46a58c1e2b4a34cc58b04a11a56122843284c315ec130468f897e2882346c20318951a1e5b9855c8d0721b42b6404f809e020a336ccc302f233e22e2c5691bc5077e04a8a9880a301440ef8083019e27440db900c85d30bd417440a388120fa42188f9d014511ae52c85c488ab128c23541df80a206dc2ab81de88a7115422980368cbb103c21b464580a2077a085c10b09f1190e3ca812d093118d602b81de8c5f182c30889988bf310841ec41318772256c2a280350262033c0fa45f7812e20ea046c08d0d7d17b61d386428b8f0bcc17444ef89de38fa2ddc85f0b73073444a45a18c1609ea2ccc8730005165e726824a895712ac09784688b27100428f83fa88fb11f44e6857f118d11f62be857b116905d657385cf0c0d045e0ba8173022e00cc070839b08f916462ec80dc817f189405f413b8c2204ea0a3c48d028d15ce222846717f618ac2b5c3411635151e22287e317f6128c1a0846683db03ec0f645438bae037200ec01d17a114e6280863a8a6f30240a18cea8a6b095c0798c3f040228ba293c5d1158513be58d8a4489d7137427544b58e1a11142f984b5076a0d0423b854f1635035606a84070fc61c345fd814b068227c4277451380be148c364450b9cc604b2277c5fb1dae2eea276c0e90dc513ae29b870289af20c408e891c89832f8c38a842d08fe13c223ac44d08ea126a25ec57503c912de22688450fc512d62f98478895f1dc442f4475889a11d2254c57703c907162e385bf0b9a174c0e244a38242048c01b42b58af60ad2114c5eb045111ce1ea866c850318541404463881618d2042cecd010910d62c183fa886703a45e241b3851e06ca20dc03b17cd10660a08b9a88270b145d643638b0a0d8a203c44505ad0f062c28b3c87670e7c25a43a38b0a2db21c7c4c10e8d0e360a08b4883c718540f1436385ee2d6219dc57515e10c5e25d89d285e30a6c28542d58b062aba0afc43502bd0af607b873a856f0c5c31342b1895a390a13bc2750ebd01b603683a307520e941d08c6e80db01b413b83af075631da13bce09076231b2036c06d1c1509b65378dfa84c709dc0fc426189860d6c240876884231f147468053080908162f782b083cb081449c8869040a24e42ab88fd04c2249c0f2894704c623742f682110b1a081449c85810bbe1e1c3b288eb02b62a72131c205127215544a28263124e2d34130c2611262251c267826c84c7081449c8555128a)) (q (ReplayFast.packedGroup 6 0xdec0b981510b020a2c5bb81f507be177c15b82b9013905460b9837b0a16018404e8293051629340fa8151063e0ae20b9c061013a0b145bb83df06420e0a030c54b013a15cc0304155888a17ec564413787ba002a08bc7e3088a02ec3f040eb86122c2a058c2f306120ca2030c061013a045c058858905ee09240aa813701d5055616280eb96320f042a4821e8163027408b80eb026e2c6410e8581016104de58c85811652174414e84990c8620f40ab40eb8b0202741628b19043a02c605881290a1e2d8c5bd80031a12346c68e8045035e095407582850d6219c40e941178bf6045c3d382150b120bcc18482990fca0b0a08bc5fb0f4e0c2414c825e80c316040aa809d0932174428381cf00c20bdc53f824880c3177c04e8155093217442e185c90b9e04dc0ee8155013a12642e881cf058a04a403085c30a4e05cc26f811680c307740aa809d093217440e781290932141428380b116de021c030803705b60bf4550879c83bb1eb404e41cf85e60c240e78328824f0b1409341cf85e622bc0ee41558b022dbc39d83630a36177c2c0850b06f602c41208787043a05545bb81ce848302742c080b10bbe1eb43c9850b0bf60dec1a982c516ee078c1208299043a073a120c7e90baa10ec12088731286179c2ff874d0dea118448f42418bca1db43a686f50cc1073e5b18b7b1a3a304c68481cf1a35077614c83090d4d027604e854b03ba16042ef89191206090417b8beb122607942bb83c3101e247a120c1dd013a240c459854b12c6221c2bf8330813b02741208485161d090604e88d103ca15dc0ee885b0c49027604e854b03ba2c640fb87a303ca12bc14783630aee1cb4346884e813b077404e824111661892120c5fd0aae25ca04ec5e90b02177c25785ff0e9a1bd42ab8571109e21341aa82410c261c4472a809d08e915c60ee88b3163212bc2a581f70b0215c414783630e5a1a322b8c0b11542244444a89430142079c66644af83ca152c2428557109a23ec0f389011ede260411441dd8aae0772216c0fd04a1077621684af03ba15c446b88cf09161eca2b8c1dd095e17a4300874d1d5223c443b854b03660574435820710ca07942bb83c30ae123c621684af0f670d8c0d9828f0f8a0c14346442d83ba12bc5b48855109a213c216815d10a61ecc42f44af83ba12bc0ee89c90f4618964fe8a1c895f1e8c2a5886b0bce2724198c9fd146507762ab81dd095e03f40438a4d0662020a257c1dd140e16042ef85fd059a02e438784f88663048c23641dd940e17f416683310b02169c279858d03ba13343fe84ae86632ddc043863f01f6189419848b18b122d0243dca67146521de483848b11e121ae47d848b125d2196490848b11e913b621384f282a7054c276477d84ca1df2120c24110a5210e432887710f6210c00c886a915f27e44eb483d8e362dbc52640b1816227ac4ab46618cc225444578241116215dc45f4839907a269c2448838918720ec24288ae82bf062c0af48c1918615d4460487588021bcc27c484790ea0284423443f887e298a1a6c1bb0699256e26584bf138d25660e6893e92af1d8c2d3416f81c205ba4a8c8af0afe15e412089c4819713f406546c58bb21b1244dcbe119e91a6e08c84f88227044c23b46618bae19842ff889b09921a6c3a6494f8b3233fa4a3c0ab116f03e45b74731916e1cc23f7c0990192164a3cdc5ab127d1cc64e7857f1191192e0e1813f0e6118ce51d864a88b714b43f786330c52116a3ccc799074a0ec463d479999020ea4709476f8c161dba23ac4d908e90bf617e879b0f310eb61d68c6a927f176457e48158b0212621a5c34b08f115a62b483fe8b8b20542e245db8bb624fc1d783b11bd124fe62c83ab18a9176e2ed8c5a8e8312143a0893e8fcf1f9c53943ad9c0e0eb4701428196160a024a2cc0103fa300a49fc2a310792436019837e916b064c794489d9aae25ec61248038b02141c24c47e7900607fc3f3481989961ec240bcdc90286350240ac81518920ebc6e8481587620eac6224813902e205440987a510311f3e145831b0432171a346c68d148e31041008daa8d1b36f43468da08f1331046db83a71b691dee02e837e8d7f1dec10086be8ef7345409f8d42850f095c14345db96ca37c22e2cc4b1ba60eb46ec45698b8a08042b445c59bb617146f2428781de080403bc2871f1601da2a4c0cf01be06a2119c2330a9104ee2ed813a8d071a0c531426d84da1e243bd8c628b0f161c134478994da0e7c62e477581c63d0a3a0c78909221dd239cc7390f9d1a6e34d889c8e7b132c45a456d8e3e3aa42d98a0f0ad90dae1b5873c87a30f44279450992b214243a0477789b21c44226890c8c0f155c3e24121941a1a84303812102461ce22c8c7770b21192e3258960830318043a6874f0e3e060249cc7c504a124c604b8093049d249e378823184621c32371c8050dc518ee280858f0c75246e2c28a1684df136413740cd819a02b2486c2ef151518963128aa88ad331846338569189d23f6078807891d71f1438d82508e3b183438e477f888e2c443bf48e186a6164246ec5571055231e4128481105122ee3bb88da912f1a7c5d985a68523080444b41c58b0a033c14881c504911f263a6871f0eee16ca3b0c4c514391cf6233873d069e13ca38ec579035505a601581688a07140c3e4465d8b06) (ReplayFast.packedGroup 6 0x3630a800f14a601fc3da861f0c2617342e485c10b960f842c482210c960db41b388eb06660d7c1c58067001a094419e810d008a2a9400283db07ce061c3be400d8c2a294c1c58067012e184c1f0800d014e08dc00583cf07b60f1c20480f304ae2d741f386730dca0f341f28339031a061c117400f8b921f7430f86130b12003c127895302ee003438d80c6801f16242918405054e029c11e85890a46100c11083fb087a014430386131cba3c6c1df8333078a0f1c1ed842b1dde0e2c1f3840b0362108400782ad05a60614014443d8b1210f2153c60700e10146153805107cd10f611e8b5c871f10f41c742139002189a0b4c16901ca05c410987788c97177c24c861d0ba9190e25683d68c67192c25bc4b7129d18c60108bd28b7716ec49e46258f221dac50e8869119117b62a589ea8ba3072c06645b18b6201ca102c2ff0409173e3c48c0d07620e9461e45c394ee349a2dcc06d11fd16c616681a31745145e1668871108e145a2d7c1d703aa00da26fcba305ee137a2d6c3bb16ed16a66f38dcf040231aa238c9e512d2079c43c41bd8b0606f42d3446f88e211bc0dd45998b222c1c1e443ef8a060fba2c8c40907c61a5a20bcee91d96105c52a81328ae305145158537828633921c6cb51184614dc1c68c148a6f308c5ff45279b2232ec6c6850d1b1d10b62c2842c860b280c29b81450282307a123c3050d3e091a28dc01f121910b626a842d010d145e66c8bf9074e337228ac6a100c1142e3368d648743226c3c783a10fa1141e17b831f09bf21143e944db8f8a0ff2254c5fb095102762c085df0e1e184c04e44cb834e13061b886df1dd620d223ac58f0af21dba0e7c5010e3105ce44f81cf02e50486090806086eb0d9c1ba8712836f06dc23a42f1888a0bc42a3445b8bb20d6422d44b7800616641168d16895f1c9440d44a9853a0afa253c60b127d116e22d85af0b62145428b42d58b06039416a8592891f132441243358d9a0cd223ac9e113ee169a230c72f0f290ad650281a30569037e06f80e10b3d115656681e4889717045594449918e12242478914882700d455b43dd83b603321e0c57d12b10c5e0b183168357183c49541278356049c0f241ab8356247c0f28a67099215d45aa41bd8b1a15b20d5cf6f03ca06ac17b81bd0b1609043a9432b85ee162c12042d980e61e7c5d141ab837a0cac16c84130a1e0f740d583c1054615d443688c1117e0bfc55f42d9865606f416c84138eb2104c7b7874d0c161764404853085b33dbc3a6874b0c1617641ee81ab08262f8c298889905b2131445c44138a1e071a0d5cf6f0e9a1af430585d90afa06ac0f2801911ad0f767b7874d0c1617641ee88a7114a15d40d543dd9ede1d3430585d90afa06ac473432b837a160c52183dd0b1a19742d383c30b260cac7b7874d0d7a1764287841308921a3c0b1868b10d911260f2888900322352195c28b004e1e1c1958e430b7e00d43e744139ede1d3435e85e50c16104c25f87b1054615d445344139146263c11588428657009c1798091083e0caa1eec1bd0b063dbc3a6856d03c90f0e26d8a430b0619742d3859307a61ba21e0c4bf098a22f21bdc5491ca6167c4b64357806605c20dec1bd11a217a406681cb0c020ace3a6871f14c607920dec4cb037a15ec15185d703020d4c1ab890106f628cc2d685e71286227c159892b099a38a40f2437b8c1e227c49541bd8af622cc15181bd0303175c0c085ab0b5228e21adcaa10b7618c216ec30905b90d562548908867700cc4034269840209a2198c4490db90bf63098e5d16ea002c21182fb89f21f62177c4c709810b6e06487b6856f12fc25342b5851e1ae2134c40b0bd909863198a1c84bf29045c582031661081e162830900e507765d58690837b0d6c48f40cd83ba018449e8911037a0bdc0668935040e20cc24786050ea6097c0f2420784c2247c265857b040e23bc4fe81510af6132c43d42078bae1844510876114661d342458a6712ea0e5448040cd83ba24442658061127a06f40f280cd10660ad42c8891e824f299c45d40cd80c224f40d281e512220bdc14781b306c62e8c093820704e609a41e0831300420332134c58505ee1854134891f12da0d6c2c6833a83bb06f415b81dc85732d743c042b783ca3dbc3a982f704bf1614120c28f043b2d7435d41f38b1a1e920eec061121212a45d240c381861e6c51941bd80c208740ee885f0b72030c48888950e62175c26581bd11422c14485894283bb08740ee81f31ede1d3438f860b0482213c17d87b106a6227c39e42419ede1d34305881883e722142bd81f283bb077410ec061127a018444685e50c1608743e18a32843f0d6c1ab89a683bb077445982a2843b15fc48441f38546132c44241dd8afa15ec44241d3854624f20e7c5df0c2628fc223889f05e2112a051c0ed014502c6222845480c3155c058828f00c105ce22283690fc105561bb83690e7102763c98b7480c3018404e854b0ae502c60b9809d0162152c08b40b1813a05cc2098a0701622fec0aa82ef096d02c616280b082e701842c482f7049222c458c8be512d901862fe806112e6027403088c3140e1eb441c82a30e821e2a030c54b00c1054616281f280c302742b9806102a202742c08b190f761262030c151013a20542e18061063617242ef85cf0f8e1744161415180c2)))) (q (q (q (ReplayFast.packedGroup 6 0x91461f4001801237046e4801100020e741d7804e800336140038d6f1b92000427380650022092c33d8e4b0b6a194c2498457002a1aac621401580ca0212003c0091b82001c6e58015026a227c09481491886371c2068046802b001c27a8000800f00240cb81d10e42001c6e28467092e04a46c280091b82000427381491b8e166462140099b8e00246e18dc900ca00441d280150dde3d4c0318dc50076332c219806b188500ee1fa8054802b00246e1803b00d237241d2840b00ba00042738065025e310c07880150862332c1f084330702194c2b38523019a1252035c06b0d5101a66e483a508160d0c5728dc500c61bbc0348c4300d705246c240698002139c0788015027e10c2031cdc9074a1fc201dcdc31b920e94205800109ce004401d83430662371439d8ccb01da023201dc4571b8637241d2840b0002139c03284930dfa19d476586ef1726371423d84d9083e0f5c3e683e1199603b4218400980ba372400084e700ca0044031800918860edc0408e4f025a115c6a08dc709ea036c24986fd033e13647748007014500266e38009199600ec6e4800109ce019403483e107d2371471686f9081a13646e5406980ca37241d884330cae1654327865b01d200042738431081e10246e68dc50132025c6dd806b1b0900266e4806500223bac02a83f507c2371c6e2840900d2310c07883b1002a1bbc3768f530cb22f6c03c807d1b3e002411e82390796005c2b4406980ba00441db808280c701940088103021e35046b7818300c6332c1da8f4f0cf6165400a8a4d188500566e3801100aa372400084e701e20ec400a40639a82043c6b7806500c60e741db86951885018e6a0810f1ade060c0818dc900ca3d3c72586531b0a393c62184330762371a023c00109ce0194086401587c20fd403484308003018c6e08dc701ea3504000840b076a370a000c0631b82017402380151b8600040c180c6827f0fa4665401580c637041da80f4800337246e380f5073a019400080150c9a04bc47e8c42825f1ab46c240159d963ba41c380151e9d018e0318d84821b30fc32b8595021a1a5a031cdc700c6372c2068dc909d201940088d41025e062c6b78135031e125c0d484d302921c2c6218f53187d04be6e38d4101ea0194125812f1c96370c3298c3f0772310a031cd850d5a36146a08dc700ca310c61f864d1dd2199c03180a2825f165c231410d80220f841f68055199503d602389ff12e63722027c04f1885031e4d48d6e810b10cc5538cca808f371c6e4804701b623dc0428dc3018e0d042328dc701ea310c0788dc9008e350406d806500222d0c5a284e91b0a372c2118193163639440868d6f0496392c329843317b6332c6cf809308de202c0d4410d80ba02540878351025d031e07a8c431b8e35040328dc1113e30fc3268ee9018d03d602380f481b700441d583b11b82310c02e8082810b02146e380471a82036c62180f59c9e361206dc0650fda392c063cd85049604d46b740859b92371c1d2840b070a011c0328011147e350423d84e309c203941298d851c9e310c07886b50e5206246b78dbf061604ba023c0c71b861bc41ce8dc91b8e115c032801100aa332c0238dc106c20eec62187ed010a392c2b38dc5092613a46e586431ade092c6a0404788c6011c1f68334818f1bc41ce8dc708ae019400883b9076a310c6e0889f008230fc71680550c9e37143b28565018d032661f83e3066e252c32740c7866e0d72051c24b1add02161d48339082229a421940659b8e021409e84d500c9021603280851b8204f40088314811b0fa4628408580ca332c09e8011010e0ee46e4850d1b8501ae207840d1b9a1c546e54063826a125c25683c91b8900460c2810d1886205c03180c901a200440678d850e0a36ec0868c4302a62824110822d044a367c3af8db880d310246e24065902e310a031c0111b8e0f841f483ed1b8a2ed46e040119b8e372c00884e91b9100466e38dcb081a054c0318dc3018e332c6c280fb01fe310c6dd803b00ca37141f48011014609fc3eb406581f6310c01d80ff1b7601946e3840d02a6039c03484310fae1bb43fe865b093a0884112808480d3371c06883e107da0fcc6e040659b9a01ac04580691b8e10340a980e704b60654375866903163502031cdc71b96103403280631b8a0d2409f8ccb01ea03e46218dbb04b609540468dcd1b721bbc2fc8f53014e0fd413b8dc10ffa036a09fcdcb1b8e103409f865f0b2a023209fcdcb00ca04fc0318dc51b8e1034035834902a6096c0468dcd0dde17e47a983e1083609fc24e40639b8e10340c386ed0cb2018c035cdbb01fe3612031cdc704b2096c12a8dbf1b9a36e403183c9092e127c0358d6e830f054c6e380e708620fa466580f918fa36ea032c065030b332c063c0f71b0902360a98dc701ce10da032cdc71b9610340a980e701163504032818b018d018e00b8dc08023310c01d80631b76022c6e3840d02a6039c06783e9014610c43eb8221044a1bac3fe8db9011a00444c68d6f05ce36fa063c66903361bac24b843107c20fa406341539b8e37241d8813f9886043607d8d84818f38b46e24097941217d411082251b3e021613b8db880ff184c39340678c32147427d4051860e23ca022c4a10392114a014c13f02a5003e00580851dc202e2006c589001e003429182390809) (ReplayFast.packedGroup 6 0x20c42f280091035013e2bc82a2802707942c78948801f13e42c085df0026148c0078aff0d8e189c006804e801f16042ab809d002607b40d38b15001e011c74489fb07060c8c291854b00d201ac1cd87110eca09b441d876905462682035c581013a13b42d3400f8c261e4c00740698026155c74485550a9607b429184f3163616e2009c555034a004a032c5050931004e009832700ca004c07f8315064a16042ef80b90c4d019600983250bbe160424c85c90c4d004e2c085df0aae06840d38069010e01940308a430f0e169c2c6807d00e601ac16a84cb093209e409487fd0026023c409407d81720c62035c06900ca018452181a703420ca403982d504e2038c40280be80d316042ef831d06462fac1c185c9001612640bf83f5155e1cda032c5810b4e155c0d3808700d209e403240698a9613b42cf40658ffa2172021c5eb08e9006e021801b0b062d040ed40638bbe2be2027c5830a46152c57f8057128d010e2c18b41008501165ee88488087160c0218045004e0f54158804f0f0d011600d80450b061fba02ac4af105501162c184010036010c2c980f90b4e015429f80450936072416d40458b0610041fd80590086006c2c980f90b4e015429f804502da14ec2a88529002e03dc0738e9b0c261c84031862700ca2c2457b806916762d3c5118223074e2102034c1fd035a095c0f58f5f0d620a0c5794065965a287c58e8b2704d22c5a031c62305c21b2a02ac583080222dc2c9404f8c4616fc72b404385e6184c36d85830086006c0278627004e0f4c393834f07aa0efc5b585bf1576008435782eb0dee160c22584cd00aa169c07c8aff0d9211e202ac5bf157600842c6820b0aa20dfc57f87cb101216fc17582f900aa1a444cb862506b61ea42be88cc80ab1294575404f895a009a021c5830c26010c31382e31415010e2c18043080101360548b308087006c2c1859307f6033c06880f9014a160c2d385e1043200d4021837e8037160c17a85f7009a05ac147804f04a20924053801b0b4d013e026858305ea184c31383830bee013c11c8400809f0a3c2df82f51236160c12682e9014e1b942d3404d8bee0bd42c18613095a0f4c027862705ea16fc14786af0fd6395c37b80a70099013e2fb83d507a612b404c82f50b0600c400f82a1036a1abc72b86f70cd6029c128861307061cba026c2f50b0609341288aff042a1d1a024c11d11a5011e2ef87fa807b20cc2ba803d0b1e20b42a788311ede1794151874d11b6180c1a98825097e209c0de8aff10c208fc380403d808e131401e8828808f15d427f860d0f521dcc1df8353086900f6247836b097e08c4413401583ca0054309882b1066163c1ce85830ada1cac3a6863b1ede207441885fb0bba1c9c17b881b095e10fc3418209077e207c20083fb0532016425a86e6802b20ac0f285011066163c1ce85eb0b0600542b6872b0a660e142d38a310f3232141d38e16802b0e7429489eb010e209c0f2882b0a0220cc2c785eb0b0615b4395874d0a663dbc1c288310bba20ac00a82f70c7a1c9c40f8163066500560ed84af0b9d00462c185a6801307941158810800f155441540019b0a00041f080111b82371c00480471b89000603280491886001c1ce80011a1a00f46e380f100f2195c2ca800914023712008cdc9000e0e740008d0d0092310c01e80091b8a019422f80c91b8d001e0248c43000e370400883af1b9100460328001000e11b46868dc11b92117c41b804902ad001e6e380091b8a005400b8dcd082a01246218dc9076200446e584e9000d0046024804d1b0a0004008819302ae06a2026c4e70092310c6e380091b8a005400b8dcd082a0004686803d00ca1be46e44049802a013c00a83b9000234346e080091b8a371c1f18dc908be0eac02484db13350126000846c800f36140048dc500023434032803d01e2001c03c8dc10cae165421883e1008f0fa415e8cca8077109c59140159b8600246e28d410076011c5c980151b8d011e0008d0d020a00246e283390822019400886d30dae196472583cb0cc604cc1258c47054a372c6b78dbf012a1b943a283fe8077371c1f080091b8a36141f483e319960af46e04015874a3722004c00919960054026803b1b9637240008d0d00ca004405683f51b8e37041d584e908be124c0008d0d0dfa3ba40244015807600546e5403b8012332c5a18b45008e0fdc72a80011a1a0024665804707ea37046e3803b1ade041c00880ab000234346e48065009a310c61f864f0cde047a023c047004626fa023c00919960044056403b808e00246658dc7002a3724274840d0002343439683e107ea37041d5803b08621bbc78280498832350201dcdc71b92002466583bf002a1cb41fa8dc107560004686804907c23a6c274840d02b6019405b80b501e636ec11b823d1a8236e46cf81af02be110415b40099b0a00ec20e80011a1a371c0bc8d6f1a82002462b8dca801303b42068008809f0044634403b9b92370c6e383a51b8637240008d0d00ca371c07681791ade350402780551b9613a401d4055895a107c723404f80ca139c01d80479b9612b40e880331c8500ee2058417130900566e480011a1a310c01e806509a2371a004c08b000234340328011020a062c4b3825303be3612003cc3f1fe61642000cd411b8e04bc6218001021e35bc0048dc100ca)) (q (ReplayFast.packedGroup 6 0x148c02f82c103b5014603a811b00ae014429184130ff101464ff807505960404042811b058e012623681c100a201240f385c480eb026c14780748093012440e407593fe0b2c03a84d5010a046c051409b93fe0b2c03a84d5010a046c04d80a38146001a04dc9ff0596135404d811b04fa0c9c07c87630a3e1f8c0e0811b0fc62dec1c683ef00aa032c3cb4075823627fc1658075064e28c4071407586c6021408d89ff059602ac00380a3010e3a3456880cf0042085c30a89ff059617cc08d80a500a202ac04285dd0ffe0b9c172807501922ddc04380d107360e82064c11b0fcd02ae08d85f313fe0b2c0528b7b16c6070c0a08006814b111423684790ad611da042c11b13fe0b2c16381fb03ee1fcc0fc869f0042033c74680a5010a1f8c5bd8633000d01be4ff82cb058e01bc0fd868503ee098c3f981f90d3e008431885c7019e3a340528085096e001c182887f11020bfc44a40a5815602b417b817680df17cc4ff82cb019201bc07980d7014a039c4ff82cb0be603cc19f85dd000e03841c640a593fe0b2c2f980f301ae02944ff8321067e169455640e78a4216140ed40e3871a001a070c3230c4d035e5188b770faa021c08080fb000e02640fe8cec80df17cc4ff82cb017603b403740bb817604a458d8bb880df0cfc06b80c913fe0b1c2ee80e1071a0c741938305014a01bc1008c1317fa0aac071805704861f2a071c86f181e302c00183eb07fa30441d5895481c327fc165800681af17cc4ff82cb0e06035c06880e10846038c19f847717ee111421c8513014a0c8419387e707f22ab2071c63100ba044a064c5f313fe0b2c2ee80e316ee0e2c073834101d203245e740e993fe0b2c5bb80e881cf27fc1658b770be6039a074cc031a2a14dc00340e38be627fc16580e901c6039e00380e701e7253409440e394621f5431f81011a16000c071822d19f903a607480ed810e3a340688ad881d3001c0748b1b01ce2ee409440e98176039e60185371a29028e051868c81c7344c0018d110766343a06ec4d50da2094206dc67312d903262778988818f031c1d783ab18fd031e70783b118e502fe3978978816f341468483ab1a0d02d61ec8458814f176442b406f80de284c62d406f80de1afa051c0a50ae2028c0a08234814b1b044a28203040233f2051c571142502662938d92812f3604615814519d902562d6863f08d9023e2ba8a74811b0bdc00685868117047442840858fe6091a040c349083a2f64351407d8bb2037203ac44f069501ae25d813a80d3160c1e84047801e23e201ec87d12dd0056034813d00d624cc0338075125e179c023892d002a00f43ac81e5089217fc1958752808f155c0338bab00d201ac4998075125e179c47b84910bfe1d34754804700ce184c006807c808f011c033407d9242241c0f285010db101d62a5806b126624d47b7875300ce0a3c2c282f7125a08740f24069905201ac499807500fa049c034407d80d624cc03382c5126a01cc17c81dc80eb01ac499806700fa155c03a892c80fb20a4040885500d624cc497808b024e24b403380cd11ae079c03e807f11ee148c042892f05f201ac499893503ca163c348408b80d624cc0338015058a033415a892d00e60754075408180d624cc03380810c2a003401e892c8103019c17b8081052e24b2042cba3029e1712040c06b1266019c03ac2f7024e0b7401e406b80d6156c03382f7027a01d4080842c80ff1fcc0fd81b280eb019c2a7855b11ee215403a82c7125e235c0f3807d00fe2e8c09e837a80ff0c741318c2c80fb01cc131800080d7259441440698a9624b2033c067126601a42a7892e80d301a40338555126501a60f2892d08ba01ac566806911cd01ae44582090a1e117421f858f1269019e49a860b11160794033857900d229d2033c88b03ca239c104893500ce17944048a2700d624b443086010f722ba43a6406b9116019c4048a27088e2b9c4e440699392006c513406783ca15e41518934807b24bc49a89750e9a1d2c70e84bd1d52239c2eb868f14422484404844700ce079200ac90703ca13fc2bd8933126a174411d400980b20e8a003c069001220ac007803d000e00260408821001220c4287854f105a0054408406980d220cc411807f0aaa01f4035882c80ff01a44198081104201fc0f24069810a208c0408068810b12d441880091056003c01e406987c201a4414800f10560024106883080d320cc41083e100d220ac0428555106102162fe883110420214004882b001e20a43b687550c8226ec01e882280ff20c4004882b001e2094414860b007a208c2bb82ee807b20a40f2803d105620cc04588310bca17fc3a9874b0c5a38742f2854b105a2044280858f045219fc0f385330f02133440e83850df6209a01ec833010220840458009007a20c403f844508ce1c9c5bb83de80ff00244188821007a20a4412838f00fe209a045c0811042021441888110a9e20b42aa80150102208404288310a9e20b42aa8823041a01aa042c009091620ac00788288103156c418800911b901a641184c30a1e182c034807d905600242a7883080d720ac00488310ab6208441284c70b4100262fe800880d309ec4164009906620c4004882d0bca1b0c1a9855110420d643868824801320cc4188b030e9a3aa40f284ff0aea179c71181cb0012163c344856e8013) (ReplayFast.packedGroup 6 0x162414785ed0b4d00362c485df05ee003200ec589051e169c00f808705ee177c068801d001b0034313401d8fa62f9401080ad0039007e4b685550a96007c05a82f704ea021416680330a460e0c06f8e5b014900ce2ab8589051e007c13a82f70bbe00cc3e281650c4d00ce019801f0a9609d45a3806c810b162400f82750bbe01cc50281910f0e0c4a03fc7c506c500ce2c6801f0a9627e42aa8557109a233c019807300020be40f389410d2226d2019c555003e09d42c680b5001e00cc17c85570aaa23fc348890080670b343d08ba30b6222d40ce8084805f09d4557859e803f0a3c17b8589036609342a5801f116e2c5200fc1b30aae148c2aa854b00fe162417b828f049a1f140eb800f002a02d43d085df04420034046828d1012169c2c680df1e5200cc0b885af016e1094017859f1746007c129820f0bc60e240d4813d015617142ed80c3075a227415580a7027217fc33c87550d661904142842f09e1030e2458997018e133c23840ab909a233c4b980ab0b5102de05a8589051e169c2a580df001e3ca423d40338b120a3c2ab85a7001e02d42a580df1e5200cc06d847a816b16242ef82f717d5021659580e480cf0794447857900ce07943068a751285019e00784c500cd01961b4806480fb00ac3a685d70a620a8c0d5406989162452015c0b512ea00ac2c184f3100a01a427c810b09ba1bcc2ce81f10b4e0214144827107f500ae05b802b1ede25d405a86050eee030c39980c9134226e403e89a6819312144e189df043e150a061c00f000a1c340f080cc805702d400786051ede23e424289d9000a1f8c3868bfb0dc600aa05bc55112e902d630280b5000a02dc05dc48b00cd02de05b86010bce3dbc05d80b71ede153448040bb8aae26d205bc0b5000a181430085e71ede02dc24580bb0aa2232c03a89f2817723e403a88ac816f27a403a88c4816b181430085e71ede17f44cb8551112102c606c87388157240417f88e28103020430b40a792de25dc08a8968814b162400681368147007432240a19d121cfc05a409b8be205a204cca931422050c5384095801e076a049c90f0142224a045c57903dd021672e8add15ad020604280811ede1f02042c0850e9a3aa43d7875b03c901be18487a705e608cc3af8329058a01ba043c00f0612160414c82f3051e2e8c1038e530b4e152c0b04085801e1d3400a86770ea1020601187bc80eb15f404081cd00ea06041a981cb00ea033438688a9143a183c30888530036212a040c57d018601d6262801480df0c2c2a487fe80c73a3c197405b861e1e32015c3411509007e38b835705d9002600482f7115500767da82508017161414784de8013001430a86f10c261c340bf800b0eea1704222821b0e062532002c44508ce1114002805b001200ac3f14009800a015c0048bfb0c56108c00e8573072e007c30e8613166a1f645ec8199080e21d406a84f8803f2fec1cb85fb088a17840dd8a250e5e0d14058401d8c562fec211800500ae00242fd84450bc21bc410d8391069a184c17e8b3500c611a2002cbfb0e1a0ed4002803700ae1b8400e8546800b00dc5fd80090bf61114378858b0e1a11a41b98005029a04c415f400585ee24c402b80090bf6111423c8785068213342118b1b06fa007c30982fd166a001412482730fb2066443a401f888a178400f850880bb017401540578aae002402b85030ead015e4e0800d0c2611143f1846706d205fc005805717e20e643c282fd00c71f6434d8ecc80bf02e4745808280af11143498bf0806f1f8c22282d70e1a00ae00f812480131c34004829b053a00ac04980370b9a0554209836505320bdc0e280ac80570bdc004829b053225741d1400985360a6417b805f0011007e043806f067617ec015801f0062044c5d48423068e018c02b812901d61cbc39f852506e205cc28382fa80c7114414e80330bf62cd4031873480df015c019801f005600c42fd8e8d00de1dec5d48113084601d430a861d0c3e0bf459a8bd9161618d40f140758bf60a742f08ba908a2150408b406f8bbe015c00f8e8d006600ac01885fb02522ea408981170a0601d202bc033003e00ac01885fb094602040438e630a36015c042814d00de044a042c451053a00c4590808480af007c015803100ae003439f40878bf60ed45d44081806200ac01984a3003e17ec0e58081029a2ea408983b500df17ec5d4842308a20a74019801f005600c428d833b068e140c0378650810b018c59440818952007c018802b0bf62ea40898423173d015e2ef837508d501460f285791105012627e83c0804701242ad89ff0be60b2c01180f30a9e02ea011c9ff109a008c165800700a21f8c428808b090e304c2e180170fea169c1938cfa80a327fc42682cb000e11b4428808b090e348c1ac855510ad008e4ff82cb000e13542d68051109a28c4043863f1d1a040404a8ad101a2008c045854f06c6000c05b839b107e08b404c405193fe0b2c2f985ad09aa0b1c42480070aa615641dc8859014e215c02880f30bde13f4236808b0006015c18e832308f611e4266843b0ba6113417588530e12212a024c54f009101d63188399088a04940158111131201be25c808105fa0a0459a405986f20dfc02c869880af1f443c7889b0a1a142a028c2df08f501262ad89ff05960b1c037811b010a01d408080510092))) (q (q (ReplayFast.packedGroup 6 0xa4444802f002a179400789230456214a018c017053d00a60148023125200ac3a6800d051e248c01881bd03c900c6011892900521cf4482857b00f900be2738023125224ac2f2860b144e079433e808f0af2248c00688888053008c49481271246003444488d50052244c00780151256182c2f4808502f900a60078a27002a0034444892b00522414016c02d0916155c023402d8afe2a82014c92b0eb2152c47289250c92214a00bc02f007200a401686230c4200c449c801680630c0c014401780521f1401480170062053401e803b007e013401e85df0bba129201fc02d14f22a041168002807717744494031807a005c014802d0bbe188c2ee85e10c4204043ea825109ae00ec018403d802e00a401e814f01f600b42ef86230c42037426a8315080a0f7201ecb0d002e00a42f08039008e00f40a68a9309f201a201ec0290c42040410880cc807700a42f0814d0251005e00b803980520ee41684017973a00e45cb8017174100e65ce804700720e7c5ca40398052177c2f0862100a60de41bf83430f8a100200bc029002e0ee45ca83ab008d00a601482d0805f00b431085a6805300a402884cd005a177c31185dd0c4200bc2a885a70b1a00e411389f900ea287a01cc02d0c4600e41968029005a18842d385510076014201cc02d0c4200a42d3855100a200ec2db85bf058600bc520802d0c4617741948a95059900be014839d005a18842d3898b0aa20ed401c8bc117162f7c020803d1662015402281670caa2f5c3598283005e2dc201ec02d171600a42a8839d0bbe18840ed81b704420a445ad403980520ed42ef85e1015200e4020803d08c22a1a01cc0a9005200b41da8551131618842ef85e1007e1934774803903b61cbc0db822101021e54016809915022a3c29a8a7c807300e4014802d0c42169c2c6855100a213342ef86230bba012c0178075849212943b885ba809700e4054805114f22a7c0a1824b18422b2a01fc029073a00b42ef85e100f204f40a18099155602fc022803e807300a41da8077015200b4014898b073a177c2f080750dde3d4c01c807900f604f404c80bf009500e601c803c80ef00b431080c10b4d01d6016802913160e742ef807503b6088401c808100ee00a41ce802d170e2a8c5c1408180520e740168080807318841fd80a9005a177c3118039008207a45438119160102065bf8291169501de1488b5315462d5a03ac03d009601dc03a808115722d4c0a1828680ef00b401e804b16fe2d2c03b8ab4810300a41ce802d1316012c03d86570b2a01d45518b57157a01de12b814300ed00a60438029008e02041d483b11791021e0148047010200b431085a7002e2ef2040c029008e00b431085a7147a0e941d58a37002e28d2014ca4100a200b42ef85e1010e108c0448b8b17820de452b83410daa0f84535877b0d022b04549808100522cc2044ca97008d021e5e68047074e2f7a040c545009501de0778076805308b40144075805a2e1c51481671705016e29e855c80ab00b412f40518b6e16f423b404b8096014450f8201162d014610186ce809700b45148b1d03fe2cfa022c203172100fe0168b1d01de01e40a18a9e807b00f451a804b143d00f6020803f164900b6022803d005a16dc2df82bf06362b52022c02d0b7a151412e403d8bbe0a3c0ed803d064e13e457585bb0bbe1774252860b0bbe17840e38086807b00b42a880470bbe0a3c0ed85dd0bc22c7c2528127122e12145d0402d805a177c2db85dd0b7a3b7c2ae4031894a29e2016c5dd0bbe0a3c0ed802d094a00c2016c28f0bbe076c0168031963e0c9c575402d851e00b4018803d0bbe16ec02282a5005a16dc2df805100b60aec0008311063e015202dc02d0b6e16fc18d82c280ab0a3c2ef83dd03fe01543b884cd09ee01d441f405583fe00fc1328a890d3a3b4c7d8864d0bbe1774310855d14be0e7437487f7195a0e4c5e44045808a014651683271435011614785df006201542f08917091200b45d08327008a07fc57740458bbe215a01ec5dd0bbe076c1668a2d163e000425281ff024e215a018c5df0bba15742ef828f03b600c4044828b005a177450385a3008a25042528b17165a2cdc598803d0a5e13a45938aeb16660e4c38240458b46281c2ef828f03b60a4c145813d0bc2049c1ee8051008a016c57584b108b9016e31085930122009a022c5df03b62f7c5d08b3116b629045f480f1081e0c6c02281ff0b7600fc132808106022ec2028c8670c021d2c35b85df126e236442b893d040a23a2018c02d0b7e0b143c1402d806209ac2db85bd0ac603f4010802d0106397c0fc8e7d0552016a018c9f704d60a3c2ef85e103f207d4010803100a20c9c046812b071a0154575408d8bc201441938b8880a316fc2f08a830256056418f87da808f008c47f8051011a27f40f28047011e2402046c8ff13fa186404688f9024e00ac3a681e501422f8c47940a18f9200aa046c00f00a31d9c47f808d0bae27f4050802b0e9a014429840a191fe27f446785e900a228ca046c08d001a23e2046c8ff0bae27f4093802b0e9e1d9c25e852a810f049c404826080d31214034406783ca019c29c887e810b15e40f240598c1e2e9a019c68100b1007e2238e890e7e02840b7877e803b21740f388de801b16242ef87a105ee02d400f801d001a00cc02d82128067) (ReplayFast.packedGroup 6 0x7c00b801500aa155c0238dae803f002c03d854b00fa013c3058017007a202454d801d0a5a18dc00f81e500f2022a00fc00b0009005e007805100b6340c503812880271334014400d80aa00744b98038801301bc002c04f0c16000402a801d153600d42968629001200342a8854b002201ec002400d802601f2004c01d006a000454d804f0c161d7430d86091c3a0bcc0f28009006201f41f882990a72015a004c035003d00160178518800312d40008011006a008438640018fc60004291870c800312d4004800102ea1c342c08031088a01942a58ac50b82048c002800d029605340208897021100362c08045001a393c5288063010500362a5858102b2027444b87fc800305d42c080650a96003c00484b5000a11140038001158a18fc166800d184e02cc04e8e53112e1ff47288080800312d400282cd1006152c0fb80008013155c2a884b500fa002401a807b002213f4378806d094e013a002c70d006e0014503862b17f6108c0a884ab058a00941b7837706d226fc00b80d3007d00163f180050e1a0b2402e401780be005a002c035004e1f8c01680370e1a18ac5fd812306a613341a0802b0fc600140ed814d00f60d7c0338016805701bc5768067009e00ac039402d804e01bc008870d072a01f427e8353000a1bc403680350065009e222802d004e1c3431584eb17f5009e5768027072a18ac03e84cd000a00d401e804f00860792013c61515da111400e8067002a005c003803b006a00540278053099a133c013806080e7004400e852d0c52110c2d5851080e30054241805480b7281c0ec802300d1000e042800280a3002c03d402d8bf600b2014c15b0051011e23f8046805312cc014404b889a00a201fca0b09c900760f285790aea007401e4017802e15ca01ac077006a201403a4035806a01dc49384bf005100d62648054806701ec362402191c2079200fc54b002201ec22a401d801a0042000c07d003a000200dc013039d002e01f801b051e00342c2801f001600fc17b828f001a161401980350c6a169c025868680370bdc0068585003601fa00fc5a700b60142005c00505ee002c455803f05b20a3c76687c501720c74038400b82ba00fc147800d0b0a002c2d3855d0a7a1f7c157400b80e62e8c17b82cd0296002c41785cb08d1002e0398ba3007e0b340d1801f001a002c2ae808906c602b40108086811306e4043cb7312d9007e0398ba302ba00fc3d0800d059a157400f859b12d900fe01f828f0b0a169c212842708f500fe14785850b4e1544105800d0aa20bdc14785850b4e2c8c0d98413166a00fa008c01112750076008801c810b004404940138022004a040c0110a2d01f6008894080f70044252407980221eaa03bc01113cd01d6008895a80df0044317406d802211f2034c01109ad019e00887be80b3004447640578022237a02ac0111239013e0088948807b0044449403180222172016c615053200f2015c2f90e85006e3e2842901450046016801b0062015c00d804f005a00ac3aa864700aa00c400880590aae145409080470236001c0a3801480b3006c51f8613005a00c439f8e890161013e018800d005200b4015874d0bae016400d8031004a1e8a00dc01b005b019c018401b80620034015874b1c3a1d3438380551012175c4fe81e5005a006c0278531110e0b3c0f280150f46155c18b802908e61134391854b111e0e6c33f84cd101900b60f289fd052a225200dc1e5002a0034015874d0bae1c74440888700de00b4066801b00510156007803180d2015401881c70545015602a84c5097e00a4036826f139501b60368927002901b60368077099201d203bc055122d01d602a81d280db00c402a8085111900c6018806980aa24f2018c58500620a3c2d3858d0ee213342794031802a0a3c17b85851ede1d2c70e82b90052184c01f402d89021db43aa864110c5004603a802d0de20044015874d00da01a42eb8030805b01a4262806d109e217c006802d107d01d602a885710be01a442884810bae1db43a68031801a00c40f2406d80aa215a034c01500aa003c42b40678aae004202ac12700ce0154066406783960acc0154055824e00ac3a980550b16079412082f700ab0794093802b0e9a1c7c2878a630b76049c015874d0e3e298c0e585b306a63aa4066858300ce306c21a804500a9019e093802b0e9a15d43a58e1d1d52019c179829907e202f444740678bca019c014812700561d342ba85d70d1e2202033c12700561d3438f8a63039603342ba860d0cfa00540de85a30785018624d802880ab0efc3a4884a80a7182c04f405180da0ef40234017802e0bc2026c0170189012e00b863c808b005c3c34041802e1bfa01fc0170c4d00f600b85d4803f0bdc0d1819d061a026a008c0110a960044006801f008e003c03485d710ce17fc3a687530c5a00540f280310e3a2b8c03340318e3a20fa00fc011006200fc26080110062003c02380bb002200c40308581003e152c433803c807f00442a5858105262dba00fc0170f0e007a01ec7e90e7a099a018c00d0023005c09388d9127a3dbc3a686bd00220f7444685830f0e23a400cc01903c9004600b8127127a3dbc3a788d905ee0a3c2c28beb005200f4018801103e623a201ec5d712120d54352403b891a011a01cc45b008d00be1ac80468053079401189291256)) (q (ReplayFast.packedGroup 3 0x400580031012003454d801d000e01a401e804f058a182c02b85610cca00640028058800f002c0018809001a2a6c00e800500120164027803d00aa00542af856100d618e432086650096006402b82c500e205ec0098e78800700340018129029613e2001c00b001e01ec0ed805b00060694676400380b6003c006800b00f6076c0088007000602bc0df80968023016c503812914f6013419184f8801b00d40058005002e002c04a80170036007c0e5800d0a96004200dca9b0016007400d807c803f002c00b855703b5006e0f280790035005e00b8809009e182c0058021006200f4008804900fa007c2a8800c8043) (ReplayFast.packedGroup 0 0x46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29258 : (runProg 6 (evenMask 217) (s29258,get4 s29258 0) p29258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h84 h90 h96 h104 h107 h108 h110 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s29258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4646 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,Z5918,Z976,Z976⟩,⟨(R (R Z1974 u104 104) u110 110),Z6734,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7759 u28 28) u104 104) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z189,(R (R Z5194 u26 26) u90 90),Z189,Z189⟩,⟨(R Z1203 u32 32),Z6126,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2254,(R Z6877 u104 104),Z2254,Z2254⟩,Z3443⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5362 u26 26) u90 90) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1572,(R Z6318 u16 16),Z1572,Z1572⟩,⟨(R u57 Z2518 57),Z7084,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3729⟩,⟨⟨Z705,(R Z5531 u127 127),Z705,Z705⟩,⟨Z1763,Z6508,Z1763,Z1763⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7407 u16 16) u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4787 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5976,Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z6757 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u14 Z267 14),Z5224,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u121 Z1280 121),(R Z6180 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R Z6897 u108 108),Z2313,Z2313⟩,Z3517⟩,⟨⟨Z470,(R (R Z5390 u26 26) u90 90),Z470,Z470⟩,⟨(R u96 Z1643 96),(R Z6364 u28 28),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2599 116),(R Z7141 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3778⟩,⟨⟨(R u96 Z794 96),(R Z5662 u127 127),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1820,(R (R Z6554 u28 28) u108 108),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7497 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5061 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R Z6014 u108 108),Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R Z6802 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨(R u7 Z314 7),Z5292,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1392 u75 75),(R (R Z6218 u75 75) u108 108),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 Z2360 62),(R Z6939 u16 16),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3608⟩,⟨⟨Z550,(R (R Z5410 u26 26) u90 90),Z550,Z550⟩,⟨(R u65 Z1689 65),Z6408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),(R (R Z7217 u28 28) u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3833⟩,⟨⟨(R u65 Z851 65),Z5715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z6614 u108 108),Z1876,Z1876⟩,⟨(R u121 Z2954 121),(R Z7589 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5088 u84 84),Z87,Z87⟩,⟨(R u7 Z1145 7),Z6068,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,(R Z6842 u28 28),Z2157,Z2157⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1479,Z6272,Z1479,Z1479⟩,⟨(R u107 Z2438 107),(R Z7018 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩,⟨⟨(R u14 Z606 14),Z5467,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1740,Z6448,Z1740,Z1740⟩,⟨Z2723,(R Z7299 u16 16),Z2723,Z2723⟩,Z3875⟩,⟨⟨(R Z915 u90 90),(R Z5788 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R (R Z6676 u104 104) u108 108),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7648 u28 28) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4672 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5934 u104 104),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z6739,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3124,(R Z7798 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z194,(R (R Z5200 u26 26) u90 90),Z194,Z194⟩,⟨(R u120 Z1212 120),Z6140,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2258,Z6885,Z2258,Z2258⟩,Z3451⟩,⟨⟨(R u1 Z398 1),(R (R Z5367 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1580 96),(R (R Z6330 u16 16) u104 104),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2547 121),(R Z7091 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u7 Z722 7),(R Z5541 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z6516 u104 104),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R (R Z7424 u16 16) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4792 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5986,Z1082,Z1082⟩,⟨(R Z2024 u104 104),Z6772,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3228⟩,⟨⟨Z292,Z5247,Z292,Z292⟩,⟨Z1353,(R Z6188 u75 75),Z1353,Z1353⟩,⟨Z2332,(R Z6905 u75 75),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5395 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6376,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2613,(R Z7158 u104 104),Z2613,Z2613⟩,Z3784⟩,⟨⟨(R Z806 u78 78),Z5681,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1827,Z6572,Z1827,Z1827⟩,⟨(R u57 Z2938 57),(R Z7512 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z6030,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z6813 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),(R Z5302 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1430,(R Z6236 u16 16),Z1430,Z1430⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6959,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3613⟩,⟨⟨Z583,(R (R (R Z5417 u26 26) u90 90) u127 127),Z583,Z583⟩,⟨(R u65 Z1698 65),Z6416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z7244 u75 75) u108 108),Z2665,Z2665⟩,Z3854⟩,⟨⟨Z859,(R Z5731 u127 127),Z859,Z859⟩,⟨Z1893,(R Z6634 u104 104),Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5103 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6084 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6849,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R Z5334 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1495,Z6292,Z1495,Z1495⟩,⟨Z2459,(R (R Z7043 u28 28) u75 75),Z2459,Z2459⟩,Z3677⟩,⟨⟨Z637,Z5486,Z637,Z637⟩,⟨Z1746,Z6464,Z1746,Z1746⟩,⟨Z2735,Z7308,Z2735,Z2735⟩,Z3879⟩,⟨⟨Z938,(R Z5842 u127 127),Z938,Z938⟩,⟨Z1928,(R Z6698 u108 108),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z7707 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,Z5958,Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z6743 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7823 u104 104) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R Z6152 u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2262,Z6889,Z2262,Z2262⟩,Z3489⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1585 96),(R Z6338 u16 16),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2581 u52 52),Z7100,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3757⟩,⟨⟨(R u71 Z739 71),Z5564,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1793 107),Z6532,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2837,(R (R Z7439 u16 16) u104 104),Z2837,Z2837⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4797 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z5994,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,(R (R Z6783 u16 16) u28 28),Z2052,Z2052⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z297 u78 78),Z5260,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1363 u28 28),(R Z6198 u75 75),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u110 110),Z6921,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3547⟩,⟨⟨Z499,(R (R (R Z5399 u26 26) u90 90) u117 117),Z499,Z499⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6386 u108 108),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2633,(R Z7185 u75 75),Z2633,Z2633⟩,Z3803⟩,⟨⟨(R u1 Z823 1),(R Z5689 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z6586 u108 108),Z1836,Z1836⟩,⟨(R u57 Z2943 57),Z7532,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z6040,Z1128,Z1128⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6822,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3353⟩,⟨⟨(R u71 Z322 71),(R (R Z5316 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1459,Z6245,Z1459,Z1459⟩,⟨Z2417,Z6973,Z2417,Z2417⟩,Z3642⟩,⟨⟨(R Z593 u75 75),(R Z5427 u117 117),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u65 Z1704 65),Z6424,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7268 u75 75) u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3861⟩,⟨⟨Z887,(R Z5746 u127 127),Z887,Z887⟩,⟨Z1898,Z6644,Z1898,Z1898⟩,⟨(R u121 Z2962 121),(R Z7607 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4350⟩⟩,⟨⟨⟨Z141,(R Z5136 u84 84),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z6102 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z6859 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3422⟩,⟨⟨(R u7 Z341 7),(R (R Z5352 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1499,(R Z6300 u16 16),Z1499,Z1499⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7070 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3696⟩,⟨⟨(R Z647 u78 78),(R Z5495 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1755,(R Z6478 u108 108),Z1755,Z1755⟩,⟨Z2744,Z7332,Z2744,Z2744⟩,Z3883⟩,⟨⟨Z961,(R Z5852 u127 127),Z961,Z961⟩,⟨Z1945,(R Z6716 u16 16),Z1945,Z1945⟩,⟨(R u121 Z3046 121),(R (R Z7723 u104 104) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4767 u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),Z5968,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z6751 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5215,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),(R Z6172 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2299,Z6893,Z2299,Z2299⟩,Z3503⟩,⟨⟨(R Z436 u75 75),(R (R Z5377 u26 26) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u96 Z1635 96),Z6352,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2586 u52 52),(R Z7108 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R Z5586 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),(R Z6544 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2850 u56 56),(R Z7454 u16 16),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4212⟩⟩,⟨⟨⟨Z35,(R Z4848 u127 127),Z35,Z35⟩,⟨Z1108,Z6004,Z1108,Z1108⟩,⟨(R Z2056 u56 56),Z6795,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3318⟩,⟨⟨(R u7 Z304 7),Z5270,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1388 u75 75),(R Z6210 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u62 Z2351 62),(R Z6934 u16 16),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3579⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1672 1),Z6400,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),(R Z7203 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3821⟩,⟨⟨(R u65 Z843 65),(R (R Z5704 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1854 116),Z6604,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2950 121),(R Z7568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),Z6048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,(R Z6834 u104 104),Z2140,Z2140⟩,Z3372⟩,⟨⟨(R u71 Z327 71),(R (R Z5321 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1470 u30 30),Z6258,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6994 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3649⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z5456,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1726,(R Z6432 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2706 116),(R Z7293 u16 16),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3866⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5778 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z6660 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7623 u104 104) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4382⟩⟩,⟨⟨⟨Z163,(R Z5170 u84 84),Z163,Z163⟩,⟨(R u71 Z1174 71),Z6114,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6865 u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3428⟩,⟨⟨(R u71 Z363 71),(R (R Z5357 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z6308 u16 16),Z1553,Z1553⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R Z7077 u16 16) u104 104),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,Z3713⟩,⟨⟨(R u14 Z657 14),Z5524,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1759,(R Z6496 u28 28),Z1759,Z1759⟩,⟨(R u62 Z2781 62),Z7367,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3988 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),Z5890,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,(R Z6721 u28 28),Z1969,Z1969⟩,⟨(R u121 Z3059 121),(R (R Z7743 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4576 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4648 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,Z5922,Z982,Z982⟩,⟨(R Z1975 u110 110),Z6735,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7772 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z5196 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1205 u56 56),(R Z6130 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2255,(R Z6878 u108 108),Z2255,Z2255⟩,Z3445⟩,⟨⟨Z387,(R (R Z5363 u26 26) u90 90),Z387,Z387⟩,⟨(R Z1574 u32 32),(R Z6322 u16 16),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2535 121),(R Z7085 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3732⟩,⟨⟨(R u7 Z716 7),Z5534,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,Z6510,Z1764,Z1764⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7412 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4788 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5978,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R (R Z6759 u75 75) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z270,Z5227,Z270,Z270⟩,⟨(R Z1282 u90 90),(R Z6182 u75 75),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2316,Z6898,Z2316,Z2316⟩,Z3519⟩,⟨⟨Z481,(R (R Z5391 u26 26) u90 90),Z481,Z481⟩,⟨(R u96 Z1644 96),Z6368,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2602 116),(R Z7148 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩,⟨⟨(R u96 Z801 96),Z5664,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1822,(R (R Z6556 u28 28) u108 108),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7503,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5065 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,(R Z6016 u108 108),Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R Z6808 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3326⟩,⟨⟨(R u7 Z315 7),(R Z5294 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1393 u75 75),(R Z6224 u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 Z2362 62),(R (R Z6941 u16 16) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3609⟩,⟨⟨Z555,(R (R (R Z5411 u26 26) u90 90) u127 127),Z555,Z555⟩,⟨(R u65 Z1692 65),(R Z6410 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2648 116),(R (R Z7223 u75 75) u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R Z5716 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z6620,Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z7590 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4313⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5091 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z6072,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,(R (R Z6843 u28 28) u104 104),Z2162,Z2162⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R (R Z5328 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1481,(R Z6276 u104 104),Z1481,Z1481⟩,⟨(R u107 Z2440 107),(R (R Z7038 u16 16) u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3668⟩,⟨⟨(R u14 Z609 14),Z5468,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1741,Z6452,Z1741,Z1741⟩,⟨Z2729,(R Z7300 u16 16),Z2729,Z2729⟩,Z3876⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5828 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R Z6680 u104 104),Z1925,Z1925⟩,⟨Z3018,(R Z7691 u28 28),Z3018,Z3018⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4680 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1044,Z5942,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6740,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7799 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5201 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6144,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2259,(R Z6886 u16 16),Z2259,Z2259⟩,Z3452⟩,⟨⟨(R u1 Z404 1),(R (R Z5368 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1581 96),(R (R Z6332 u16 16) u104 104),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2548 121),Z7096,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩,⟨⟨(R u7 Z723 7),Z5560,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),(R Z6518 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2818 126),(R Z7427 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4793 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,Z5988,Z1086,Z1086⟩,⟨Z2031,(R Z6779 u16 16),Z2031,Z2031⟩,Z3229⟩,⟨⟨(R Z294 u78 78),(R Z5254 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1358,(R Z6190 u75 75),Z1358,Z1358⟩,⟨Z2334,(R Z6906 u75 75),Z2334,Z2334⟩,Z3534⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5396 u26 26) u90 90) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6380,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2626,(R (R Z7163 u104 104) u108 108),Z2626,Z2626⟩,Z3786⟩,⟨⟨Z811,(R Z5683 u117 117),Z811,Z811⟩,⟨Z1829,Z6576,Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R Z7518 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z6032,Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R Z6814 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341⟩,⟨⟨(R u71 Z319 71),(R Z5306 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1439 96),Z6238,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6961 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3620⟩,⟨⟨Z584,Z5420,Z584,Z584⟩,⟨(R u65 Z1700 65),Z6418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3858⟩,⟨⟨Z864,Z5732,Z864,Z864⟩,⟨Z1894,(R Z6636 u104 104),Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z7594 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5107 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z6086 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),(R Z6852 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1496,(R Z6294 u16 16),Z1496,Z1496⟩,⟨(R Z2475 u64 64),(R Z7044 u75 75),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3689⟩,⟨⟨Z641,(R Z5487 u127 127),Z641,Z641⟩,⟨Z1749,Z6468,Z1749,Z1749⟩,⟨Z2738,Z7309,Z2738,Z2738⟩,Z3880⟩,⟨⟨Z940,Z5845,Z940,Z940⟩,⟨Z1931,(R Z6700 u108 108),Z1931,Z1931⟩,⟨(R u57 Z3029 57),(R Z7708 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4753 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z5960,Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z6744 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7826 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5206 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z6154 u108 108),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2264 u43 43),Z6890,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3491⟩,⟨⟨(R u65 Z422 65),(R (R Z5374 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u127 127),(R Z6340 u16 16),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2582 u52 52),(R Z7102 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3758⟩,⟨⟨(R u71 Z740 71),(R Z5565 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1796 107),(R Z6536 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2839,(R (R Z7440 u16 16) u108 108),Z2839,Z2839⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5996,Z1103,Z1103⟩,⟨(R Z2053 u56 56),(R Z6786 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z298 u78 78),Z5262,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1369,(R Z6200 u75 75),Z1369,Z1369⟩,⟨(R Z2344 u110 110),(R Z6922 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3550⟩,⟨⟨Z514,(R (R Z5401 u26 26) u90 90),Z514,Z514⟩,⟨Z1659,Z6390,Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R (R (R Z7192 u16 16) u28 28) u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨(R u1 Z828 1),(R Z5692 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1844 u52 52),(R Z6588 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2945 57),(R Z7547 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z6042 u16 16),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6829 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R u71 Z324 71),(R (R Z5317 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,Z6248,Z1461,Z1461⟩,⟨(R Z2423 u43 43),(R Z6978 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3644⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5430 u127 127),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨(R u116 Z2700 116),(R (R Z7273 u75 75) u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3862⟩,⟨⟨(R Z889 u26 26),(R Z5767 u127 127),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1899,Z6652,Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z7608 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z160,(R Z5138 u84 84),Z160,Z160⟩,⟨(R u71 Z1169 71),Z6108,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6860,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3424⟩,⟨⟨(R u7 Z344 7),(R (R Z5353 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6302 u16 16),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z7073 u16 16),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,Z3707⟩,⟨⟨(R Z649 u78 78),(R Z5499 u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1756,(R Z6480 u108 108),Z1756,Z1756⟩,⟨Z2772,(R Z7333 u28 28),Z2772,Z2772⟩,Z3885⟩,⟨⟨(R Z964 u84 84),(R Z5856 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1949,Z6717,Z1949,Z1949⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7737 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4768 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1073 u117 117),(R Z5970 u16 16),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6753 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z247,Z5216,Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R Z6174 u16 16) u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2304,Z6894,Z2304,Z2304⟩,Z3505⟩,⟨⟨Z440,(R (R (R Z5378 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨(R u96 Z1637 96),Z6356,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u116 Z2589 116),(R Z7114 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3763⟩,⟨⟨(R Z754 u75 75),Z5653,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1814,(R Z6548 u28 28),Z1814,Z1814⟩,⟨(R u120 Z2857 120),(R (R Z7470 u16 16) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z6008,Z1110,Z1110⟩,⟨Z2083,(R Z6796 u28 28),Z2083,Z2083⟩,Z3319⟩,⟨⟨(R u7 Z306 7),(R Z5273 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z6212 u75 75),Z1389,Z1389⟩,⟨(R u62 Z2354 62),(R Z6935 u16 16),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3589⟩,⟨⟨(R Z519 u43 43),(R (R Z5406 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1674 1),Z6402,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2644 116),(R Z7204 u75 75),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R Z5707 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1860 116),Z6608,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2951 121),(R Z7578 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),Z6052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z6835 u108 108),Z2145,Z2145⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R (R Z5322 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1472 u30 30),Z6260,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2431,(R Z6995 u28 28),Z2431,Z2431⟩,Z3651⟩,⟨⟨Z599,Z5459,Z599,Z599⟩,⟨Z1729,(R Z6434 u108 108),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7294 u16 16),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3868⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5782 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z6664,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4390⟩⟩,⟨⟨⟨Z164,(R (R Z5171 u84 84) u127 127),Z164,Z164⟩,⟨(R u71 Z1175 71),Z6116,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6868,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3430⟩,⟨⟨(R u71 Z365 71),(R (R Z5358 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1564,(R (R Z6312 u16 16) u28 28),Z1564,Z1564⟩,⟨Z2507,(R (R Z7078 u16 16) u108 108),Z2507,Z2507⟩,Z3715⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5525,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1760,Z6498,Z1760,Z1760⟩,⟨(R u62 Z2789 62),(R Z7398 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4006⟩,⟨⟨Z969,Z5898,Z969,Z969⟩,⟨(R (R Z1971 u104 104) u110 110),Z6724,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7749 u28 28) u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4660 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5926,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6737,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7778 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z5197 u26 26) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6136,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2256,(R Z6880 u108 108),Z2256,Z2256⟩,Z3447⟩,⟨⟨(R u1 Z389 1),(R (R Z5365 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1578 u32 32),(R Z6324 u16 16),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2541 121),Z7087,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R u7 Z719 7),Z5537,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7413 u16 16) u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4789 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5980,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R Z6760 u75 75) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z286,Z5228,Z286,Z286⟩,⟨Z1341,(R Z6184 u75 75),Z1341,Z1341⟩,⟨Z2318,Z6900,Z2318,Z2318⟩,Z3521⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5392 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1646 96),Z6370,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2605,(R Z7153 u104 104),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R u96 Z803 96),(R Z5668 u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1823,(R Z6560 u28 28),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7505,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5069 u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,Z6020,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6810,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3328⟩,⟨⟨(R u7 Z316 7),(R Z5297 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1426 96),(R Z6232 u75 75),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6942 u16 16) u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3610⟩,⟨⟨Z561,(R (R (R Z5413 u26 26) u90 90) u117 117),Z561,Z561⟩,⟨(R u65 Z1694 65),(R Z6412 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2649 116),(R Z7227 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3837⟩,⟨⟨(R u65 Z854 65),(R Z5728 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z6628,Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z7591 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5094 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z6076,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R (R Z6844 u28 28) u108 108),Z2171,Z2171⟩,Z3385⟩,⟨⟨(R u71 Z333 71),(R (R Z5332 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1484,(R Z6280 u108 108),Z1484,Z1484⟩,⟨(R Z2451 u127 127),(R Z7040 u75 75),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3670⟩,⟨⟨Z615,Z5483,Z615,Z615⟩,⟨Z1743,(R Z6456 u28 28),Z1743,Z1743⟩,⟨Z2731,(R (R Z7302 u16 16) u104 104),Z2731,Z2731⟩,Z3877⟩,⟨⟨Z917,Z5830,Z917,Z917⟩,⟨Z1926,(R Z6688 u104 104),Z1926,Z1926⟩,⟨(R u57 Z3019 57),(R Z7696 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4707 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z5954,Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7808 u104 104) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5202 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1222 96),Z6148,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2260,Z6887,Z2260,Z2260⟩,Z3456⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1582 96),(R (R Z6334 u16 16) u108 108),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2556 u117 117),(R Z7097 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩,⟨⟨(R u7 Z725 7),Z5561,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),(R Z6520 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,(R Z7436 u16 16),Z2825,Z2825⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4794 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5990 u28 28),Z1088,Z1088⟩,⟨Z2041,(R Z6780 u16 16),Z2041,Z2041⟩,Z3230⟩,⟨⟨(R Z295 u78 78),(R Z5257 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1359,(R Z6192 u75 75),Z1359,Z1359⟩,⟨Z2336,Z6918,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5397 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6382 u104 104),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2631,(R (R Z7178 u28 28) u75 75),Z2631,Z2631⟩,Z3789⟩,⟨⟨(R u1 Z814 1),Z5685,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R Z7522 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,(R Z6034 u75 75),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3351⟩,⟨⟨(R u71 Z320 71),(R (R Z5309 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6240,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2401,(R Z6967 u108 108),Z2401,Z2401⟩,Z3632⟩,⟨⟨Z586,Z5423,Z586,Z586⟩,⟨(R u65 Z1701 65),Z6420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R (R Z7261 u75 75) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3859⟩,⟨⟨Z877,Z5741,Z877,Z877⟩,⟨Z1895,(R Z6638 u108 108),Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z7596 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5111 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z6092,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6856,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3412⟩,⟨⟨(R u7 Z338 7),(R (R Z5338 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1497,(R Z6296 u16 16),Z1497,Z1497⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7068 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3690⟩,⟨⟨Z644,Z5488,Z644,Z644⟩,⟨Z1750,Z6472,Z1750,Z1750⟩,⟨Z2740,Z7313,Z2740,Z2740⟩,Z3881⟩,⟨⟨Z942,(R Z5846 u127 127),Z942,Z942⟩,⟨Z1937,Z6708,Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z7713 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4754 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,(R Z5962 u75 75),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R Z6749 u16 16) u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7827 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z6168,Z1235,Z1235⟩,⟨(R Z2267 u43 43),(R Z6891 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3498⟩,⟨⟨(R u65 Z430 65),(R (R Z5375 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1633 96),(R Z6348 u16 16),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2583 u52 52),(R Z7103 u108 108),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3759⟩,⟨⟨(R u71 Z745 71),(R Z5577 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),(R Z6538 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2842,(R (R Z7446 u16 16) u28 28),Z2842,Z2842⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4822 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,Z5998,Z1104,Z1104⟩,⟨(R Z2054 u56 56),(R (R Z6789 u16 16) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z302 7),Z5266,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1372,(R Z6202 u75 75),Z1372,Z1372⟩,⟨(R Z2345 u110 110),(R Z6932 u16 16),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3551⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5402 u26 26) u90 90) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1663 1),Z6392,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R (R Z7195 u16 16) u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨(R u1 Z830 1),(R Z5701 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1847 116),Z6592,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2948 57),(R Z7548 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z6044 u16 16),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨(R u71 Z325 71),(R (R Z5319 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,Z6252,Z1464,Z1464⟩,⟨Z2425,(R Z6988 u108 108),Z2425,Z2425⟩,Z3645⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5443,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1723,Z6428,Z1723,Z1723⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7274 u75 75) u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3863⟩,⟨⟨Z897,(R Z5770 u117 117),Z897,Z897⟩,⟨Z1902,(R Z6656 u104 104),Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z7613 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨Z161,(R Z5146 u84 84),Z161,Z161⟩,⟨(R u71 Z1171 71),(R Z6110 u16 16),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6863,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3425⟩,⟨⟨(R u71 Z361 71),(R (R Z5355 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1535 126),(R Z6304 u16 16),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z7074 u16 16),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3708⟩,⟨⟨(R Z650 u78 78),(R Z5502 u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1757,Z6484,Z1757,Z1757⟩,⟨(R u62 Z2777 62),(R Z7339 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5859 u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R Z7741 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4784 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u117 117),(R Z5972 u16 16),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z6754 u28 28) u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3197 126)⟩,⟨⟨Z259,(R Z5218 u117 117),Z259,Z259⟩,⟨(R u121 Z1277 121),(R (R Z6176 u16 16) u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,Z6895,Z2308,Z2308⟩,Z3506⟩,⟨⟨(R u14 Z453 14),(R (R Z5380 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 Z1638 96),Z6358,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2596,(R Z7124 u108 108),Z2596,Z2596⟩,Z3775⟩,⟨⟨(R u96 Z790 96),Z5655,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1818,(R (R Z6550 u28 28) u104 104),Z1818,Z1818⟩,⟨(R u120 Z2858 120),Z7489,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4867 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z6010 u104 104),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6799,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨(R u7 Z309 7),Z5285,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1390 u75 75),(R (R Z6214 u75 75) u104 104),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u62 Z2356 62),(R Z6937 u16 16),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3591⟩,⟨⟨Z546,(R (R (R Z5407 u26 26) u90 90) u127 127),Z546,Z546⟩,⟨(R u1 Z1677 1),Z6404,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2645 116),(R (R Z7205 u28 28) u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3824⟩,⟨⟨(R u65 Z847 65),Z5709,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6610 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2952 121),(R Z7584 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z6056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2149,(R Z6840 u28 28),Z2149,Z2149⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1475,Z6264,Z1475,Z1475⟩,⟨(R u107 Z2432 107),(R (R Z6996 u28 28) u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3658⟩,⟨⟨(R u14 Z602 14),(R Z5460 u117 117),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1734,(R Z6436 u108 108),Z1734,Z1734⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7295 u16 16),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3873⟩,⟨⟨(R Z913 u84 84),(R Z5784 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),Z6672,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7639 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4392⟩⟩,⟨⟨⟨Z166,(R Z5176 u84 84),Z166,Z166⟩,⟨Z1182,Z6118,Z1182,Z1182⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6874 u104 104) u108 108),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3437⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1565,(R Z6314 u16 16),Z1565,Z1565⟩,⟨(R u57 Z2509 57),Z7082,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3725⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5527,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1761,Z6500,Z1761,Z1761⟩,⟨(R u62 Z2790 62),(R Z7399 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4010⟩,⟨⟨Z971,Z5906,Z971,Z971⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6731 u75 75),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3071,(R (R Z7750 u28 28) u108 108),Z3071,Z3071⟩,(R Z4588 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5930,Z1023,Z1023⟩,⟨Z1977,(R Z6738 u28 28),Z1977,Z1977⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7787 u104 104) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z5198 u26 26) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6138,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2257,(R Z6884 u75 75),Z2257,Z2257⟩,Z3449⟩,⟨⟨(R u1 Z392 1),(R (R Z5366 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1579,(R Z6328 u16 16),Z1579,Z1579⟩,⟨(R u121 Z2542 121),(R Z7090 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R u7 Z720 7),(R Z5538 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),(R Z6514 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2815 126),(R Z7416 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4791 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1080,Z5984,Z1080,Z1080⟩,⟨(R u71 Z2023 71),(R Z6764 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,⟨⟨Z289,(R Z5231 u117 117),Z289,Z289⟩,⟨Z1352,(R Z6186 u75 75),Z1352,Z1352⟩,⟨Z2320,(R Z6903 u75 75),Z2320,Z2320⟩,Z3522⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1649 96),Z6374,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2611,(R Z7154 u108 108),Z2611,Z2611⟩,Z3783⟩,⟨⟨(R u96 Z804 96),(R Z5671 u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1825,(R Z6568 u28 28),Z1825,Z1825⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7508 u108 108),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5071 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1123,Z6028,Z1123,Z1123⟩,⟨(R u121 Z2115 121),Z6811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337⟩,⟨⟨(R u7 Z317 7),Z5301,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1427 96),(R Z6234 u16 16),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2365 62),(R Z6955 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3611⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1695 65),Z6414,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R (R Z7228 u28 28) u75 75),Z2658,Z2658⟩,Z3839⟩,⟨⟨(R u65 Z856 65),Z5730,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6632,Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5101 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6080,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6847 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3386⟩,⟨⟨Z334,(R (R Z5333 u26 26) u90 90),Z334,Z334⟩,⟨Z1487,Z6284,Z1487,Z1487⟩,⟨Z2454,(R Z7042 u75 75),Z2454,Z2454⟩,Z3675⟩,⟨⟨Z625,(R Z5484 u117 117),Z625,Z625⟩,⟨Z1744,Z6460,Z1744,Z1744⟩,⟨Z2732,(R (R Z7303 u16 16) u108 108),Z2732,Z2732⟩,Z3878⟩,⟨⟨Z926,(R (R Z5834 u117 117) u127 127),Z926,Z926⟩,⟨Z1927,(R Z6692 u108 108),Z1927,Z1927⟩,⟨(R u57 Z3020 57),(R Z7701 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4720 u117 117) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1047,Z5956,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6742,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7809 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5203 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z6150 u104 104),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2261,Z6888,Z2261,Z2261⟩,Z3458⟩,⟨⟨(R u65 Z418 65),(R (R Z5371 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1584 96),(R (R Z6336 u16 16) u108 108),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2560,Z7099,Z2560,Z2560⟩,Z3756⟩,⟨⟨(R u71 Z733 71),(R Z5562 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1791 u43 43),Z6524,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2836,(R Z7437 u16 16),Z2836,Z2836⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1089,(R Z5992 u28 28),Z1089,Z1089⟩,⟨Z2048,(R Z6782 u16 16),Z2048,Z2048⟩,Z3231⟩,⟨⟨Z296,Z5258,Z296,Z296⟩,⟨Z1360,(R (R Z6196 u28 28) u75 75),Z1360,Z1360⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,Z3546⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5398 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6384 u104 104),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2632,(R Z7179 u75 75),Z2632,Z2632⟩,Z3801⟩,⟨⟨(R u1 Z817 1),(R Z5686 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6584 u104 104),Z1833,Z1833⟩,⟨(R u57 Z2942 57),(R (R Z7527 u28 28) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z6036 u75 75),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R (R Z5315 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z6244,Z1447,Z1447⟩,⟨Z2404,(R Z6972 u28 28),Z2404,Z2404⟩,Z3633⟩,⟨⟨Z589,Z5426,Z589,Z589⟩,⟨(R u65 Z1703 65),Z6422,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7262 u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3860⟩,⟨⟨(R Z885 u26 26),(R Z5742 u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1897,(R Z6640 u108 108),Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7601 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5114 u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),Z6100,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2226 107),(R Z6858 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3413⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1498,(R Z6298 u16 16),Z1498,Z1498⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7069 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3691⟩,⟨⟨(R Z646 u78 78),Z5492,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1752,(R Z6476 u104 104),Z1752,Z1752⟩,⟨Z2741,(R Z7322 u28 28),Z2741,Z2741⟩,Z3882⟩,⟨⟨Z943,(R Z5848 u117 117),Z943,Z943⟩,⟨Z1940,Z6713,Z1940,Z1940⟩,⟨(R u57 Z3033 57),(R Z7714 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4766 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1070,(R Z5964 u75 75),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z6750 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),(R (R Z7845 u104 104) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5214,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z6170 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z5376 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1634 96),Z6350,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2585,Z7107,Z2585,Z2585⟩,Z3760⟩,⟨⟨(R u71 Z746 71),(R (R Z5583 u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),(R Z6542 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2848 u56 56),(R (R (R Z7449 u16 16) u28 28) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z6002,Z1105,Z1105⟩,⟨(R Z2055 u56 56),Z6794,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3317⟩,⟨⟨(R u7 Z303 7),(R Z5267 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1376,(R Z6208 u75 75),Z1376,Z1376⟩,⟨(R Z2346 u110 110),(R Z6933 u16 16),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3572⟩,⟨⟨(R Z517 u43 43),(R (R Z5403 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1666 1),Z6398,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3820⟩,⟨⟨(R u65 Z840 65),(R Z5703 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6600,Z1848,Z1848⟩,⟨(R u121 Z2949 121),(R (R Z7557 u104 104) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z6046,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,Z3359⟩,⟨⟨(R u71 Z326 71),(R (R Z5320 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1469 u30 30),(R Z6256 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2427 u43 43),(R Z6993 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3647⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5454,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1724,(R Z6430 u104 104),Z1724,Z1724⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R (R Z7283 u75 75) u104 104) u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3864⟩,⟨⟨Z909,(R Z5773 u127 127),Z909,Z909⟩,⟨Z1919,(R Z6658 u108 108),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7614 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4380⟩⟩,⟨⟨⟨Z162,(R (R Z5168 u84 84) u117 117),Z162,Z162⟩,⟨(R u71 Z1172 71),(R Z6112 u16 16),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6864 u104 104),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3427⟩,⟨⟨(R u71 Z362 71),(R (R Z5356 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6306 u16 16),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7075 u16 16),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3712⟩,⟨⟨Z651,(R Z5508 u127 127),Z651,Z651⟩,⟨Z1758,Z6492,Z1758,Z1758⟩,⟨(R u62 Z2780 62),(R (R Z7358 u28 28) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3978 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5878,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,Z6720,Z1960,Z1960⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4785 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u117 117),Z5974,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6755 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u14 Z261 14),Z5223,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u121 Z1279 121),(R Z6178 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z6896 u104 104),Z2310,Z2310⟩,Z3509⟩,⟨⟨(R Z464 u26 26),(R (R (R Z5381 u26 26) u90 90) u127 127),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1640 96),(R Z6362 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u116 Z2598 116),(R (R Z7133 u28 28) u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3776⟩,⟨⟨Z791,(R Z5659 u117 117),Z791,Z791⟩,⟨Z1819,(R (R Z6552 u28 28) u104 104),Z1819,Z1819⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7491 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,(R Z6012 u104 104),Z1116,Z1116⟩,⟨(R u57 Z2093 57),(R Z6801 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3322⟩,⟨⟨(R u7 Z312 7),(R Z5288 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1391 u75 75),(R (R Z6216 u75 75) u104 104),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6938 u16 16),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3596⟩,⟨⟨Z548,(R (R (R Z5408 u26 26) u90 90) u117 117),Z548,Z548⟩,⟨(R u1 Z1678 1),Z6406,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2646 116),(R Z7208 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5713 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6612 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z6060,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z6841 u28 28),Z2151,Z2151⟩,Z3380⟩,⟨⟨(R u71 Z330 71),(R (R Z5325 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1476,Z6268,Z1476,Z1476⟩,⟨(R u107 Z2434 107),(R Z7017 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3661⟩,⟨⟨(R u14 Z603 14),(R Z5463 u127 127),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1735,Z6440,Z1735,Z1735⟩,⟨Z2722,(R Z7298 u16 16),Z2722,Z2722⟩,Z3874⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5785 u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R (R Z6674 u104 104) u108 108),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4400⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5193 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1183,Z6124,Z1183,Z1183⟩,⟨Z2253,(R Z6875 u104 104),Z2253,Z2253⟩,Z3439⟩,⟨⟨(R u71 Z368 71),(R (R Z5361 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1566,(R Z6316 u16 16),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z7083,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3727⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5528 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1762,Z6502,Z1762,Z1762⟩,⟨(R u62 Z2792 62),(R Z7400 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4026⟩,⟨⟨Z973,Z5910,Z973,Z973⟩,⟨(R Z1973 u104 104),(R Z6733 u16 16),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7754 u28 28) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4636 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29258 ok29258)
