import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s20329 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (node (lf 3557187619) (lf 1130494776270176282) (lf 3557187619) (lf 3557187619)) (lf 1876069) (lf 3187075)) (node (node (lf 3288473613) (lf 954868679756480564) (lf 3288473613) (lf 3288473613)) (node (lf 14161633475) (lf 1130512369932877872) (lf 14161633475) (lf 14161633475)) (lf 132507124990128) (lf 85765799510040)) (node (node (lf 1269787) (lf 136347495645242) (lf 1269787) (lf 1269787)) (node (lf 1062962225558880396) (lf 828753600028393480) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3162371) (lf 116558702215196)) (node (node (lf 94569074278532) (lf 1130507969201946632) (lf 94569074278532) (lf 94569074278532)) (node (lf 48934106603545) (lf 909820590197129258) (lf 48934106603545) (lf 48934106603545)) (lf 3547567) (lf 11543593004))) (node (node (node (lf 1089541) (lf 954857684640104492) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925142) (lf 138001460477984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108203214782563847118798886) (lf 425995)) (node (node (lf 10403111059) (lf 117653784674356) (lf 10403111059) (lf 10403111059)) (node (lf 15369543813) (lf 1130514569895690302) (lf 15369543813) (lf 15369543813)) (lf 2023635) (lf 16107044888)) (node (node (lf 1946378253) (lf 8855355995265201438784) (lf 1946378253) (lf 1946378253)) (node (lf 12396644407632502292496) (lf 828753600833699860) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260681) (lf 918820090991247388)) (node (node (lf 58827831861283) (lf 1130494775330652172) (lf 58827831861283) (lf 58827831861283)) (node (lf 16711950553) (lf 122052770775120) (lf 16711950553) (lf 16711950553)) (lf 3211601) (lf 12214288438))) (node (node (node (lf 13221601413) (lf 8855301941074556616748) (lf 13221601413) (lf 13221601413)) (node (lf 532533) (lf 1130514568150859812) (lf 532533) (lf 532533)) (lf 61030076604459) (lf 126450682724363)) (node (node (lf 954848892909928580) (lf 100061598400566) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14564237449) (lf 134703731048522) (lf 14564237449) (lf 14564237449)) (lf 974935) (lf 105559156588568)) (node (node (lf 6375596055) (lf 1080980466318524500) (lf 6375596055) (lf 6375596055)) (node (lf 48933972254741) (lf 909809595080851478) (lf 48933972254741) (lf 48933972254741)) (lf 3277079) (lf 85767947239452)) (node (node (lf 130303739125925) (lf 1103478675661520916) (lf 130303739125925) (lf 130303739125925)) (lf 6510338139) (lf 3490139) (lf 15435874362))) (node (node (node (lf 42334217805837) (lf 100061598367796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581121) (lf 1130522264866586662) (lf 1581121) (lf 1581121)) (lf 7449960551) (lf 1008923970718318603)) (node (node (lf 12215050386) (lf 1080969471201902650) (lf 12215050386) (lf 12215050386)) (node (lf 1671371) (lf 1103512765085892696) (lf 1671371) (lf 1671371)) (lf 136905775325369) (lf 1080981565829988376)) (node (node (lf 11208532131) (lf 131948912394330) (lf 11208532131) (lf 11208532131)) (node (lf 52232641372183) (lf 828753601907441700) (lf 52232641372183) (lf 52232641372183)) (lf 3162411) (lf 1080949679992815644)) (node (node (lf 1958059) (lf 1130488178931875862) (lf 1958059) (lf 1958059)) (lf 1585320401457315872) (lf 3506539) (lf 14227816532)))) (node (node (node (node (lf 548875) (lf 126459138850916) (lf 548875) (lf 548875)) (node (lf 3557072917) (lf 1130511268944838682) (lf 3557072917) (lf 3557072917)) (lf 1603338648727339044) (lf 3383707)) (node (node (lf 5435957257) (lf 1116998268757737524) (lf 5435957257) (lf 5435957257)) (node (lf 55531042021443) (lf 1103500667773452336) (lf 55531042021443) (lf 55531042021443)) (lf 974931) (lf 1080949679992307736)) (node (node (lf 85232590831888008332066826) (lf 1080987063388209210) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436465227) (lf 7969669056758351577100) (lf 5436465227) (lf 5436465227)) (lf 3252619) (lf 125354795368476)) (node (node (lf 1026915284114751620) (lf 137997836746760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526963769429) (lf 999906881764573252) (lf 66526963769429) (lf 66526963769429)) (lf 3162439) (lf 475188))) (node (node (node (lf 4630585349) (lf 1026915279751774252) (lf 4630585349) (lf 4630585349)) (node (lf 12886417590) (lf 16844980256) (lf 12886417590) (lf 12886417590)) (lf 131407143297191) (lf 15435874315)) (node (node (lf 14161240211) (lf 123151745499188) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 1103512763341062206) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 954857684640038936)) (node (node (lf 120956816408724) (lf 8855401031261475225664) (lf 120956816408724) (lf 120956816408724)) (node (lf 5839167571) (lf 101165136347158) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 1008892084880834588)) (node (node (lf 10994736881380117200906) (lf 134699570298892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1558297154224275482) (lf 3391829) (lf 123157516910646))) (node (node (node (lf 7231862348606289805445) (lf 1035922479141044268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 434205) (lf 134701181108260) (lf 434205) (lf 434205)) (lf 1630361895557480490) (lf 1008906378532012043)) (node (node (lf 116558702747780) (lf 1080963973643714614) (lf 116558702747780) (lf 116558702747780)) (node (lf 14497136776) (lf 134703731245130) (lf 14497136776) (lf 14497136776)) (lf 7986667575) (lf 1035940071326973976)) (node (node (lf 53330676293661) (lf 1008923971389489238) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531272257522401300) (lf 972859989864153110) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195163) (lf 1116978477548388380)) (node (node (lf 130304007577741) (lf 1103489670777962516) (lf 130304007577741) (lf 130304007577741)) (lf 6376087639) (lf 3440993) (lf 112163071557696))) (node (node (node (lf 112710479093893) (lf 1080963973643681844) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047604256) (lf 1103478677137915946) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16108085478) (lf 7114276875)) (node (node (lf 18143619768341) (lf 1026932871938015290) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535388921925) (lf 1130534363252768862) (lf 44535388921925) (lf 44535388921925)) (lf 136905573990584) (lf 1026943867054456856)) (node (node (lf 12013854883) (lf 1117024657037197418) (lf 12013854883) (lf 12013854883)) (node (lf 122610110881943) (lf 828759099599880230) (lf 122610110881943) (lf 122610110881943)) (lf 3211569) (lf 1035913683316555804)) (node (node (lf 1071961176731369638) (lf 1130496975025029142) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 15101313244) (lf 3482023) (lf 14227947604)))) (node (node (node (node (lf 9518817198302440800260) (lf 15435907174) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11437512784544503578646) (lf 1130522264061280282) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1099004218327990436) (lf 3506559)) (node (node (lf 1204243) (lf 1080976068271767604) (lf 1204243) (lf 1204243)) (node (lf 11953940565911115702276) (lf 1130534360165761072) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1666396739890462770) (lf 475160)) (node (node (lf 10470252690) (lf 126450951569466) (lf 10470252690) (lf 10470252690)) (node (lf 5302214727) (lf 7969876222341210996748) (lf 5302214727) (lf 5302214727)) (lf 3449251) (lf 774704901304713244)) (node (node (lf 161635054706722) (lf 137997836943368) (lf 161635054706722) (lf 161635054706722)) (node (lf 123709622509781) (lf 111063023288394) (lf 123709622509781) (lf 123709622509781)) (lf 3293511) (lf 14362001460))) (node (node (node (lf 4630683653) (lf 864785690750566444) (lf 4630683653) (lf 4630683653)) (node (lf 16644571321) (lf 16442523680) (lf 16644571321) (lf 16644571321)) (lf 1071983720075411622) (lf 94565113888779)) (node (node (lf 46731190542357) (lf 1080989262411497524) (lf 46731190542357) (lf 46731190542357)) (node (lf 1468229559387799623) (lf 134703328591940) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 9224480056518695862450) (lf 6040223768)) (node (node (lf 2214846491) (lf 8855401042256591503444) (lf 2214846491) (lf 2214846491)) (node (lf 14295916739) (lf 7969741119849947774998) (lf 14295916739) (lf 14295916739)) (lf 3211535) (lf 1116978477548339228)) (node (node (lf 3288703019) (lf 1130485979774369812) (lf 3288703019) (lf 3288703019)) (lf 15101305045) (lf 3539285) (lf 131953610063926))) (node (node (node (lf 145136608681988) (lf 8855473077860397006892) (lf 145136608681988) (lf 145136608681988)) (node (lf 4362592315) (lf 1130500274633703462) (lf 4362592315) (lf 4362592315)) (lf 15906676941) (lf 126450682773515)) (node (node (lf 47830836387863) (lf 8855401025763917086774) (lf 47830836387863) (lf 47830836387863)) (node (lf 58829979639883) (lf 134705073340496) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975) (lf 1008922871206674456)) (node (node (lf 87046200935750735069642768) (lf 9150666042126304673878) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9003002018649834406084) (lf 101166210138144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089) (lf 918820093004709916)) (node (node (lf 1062944631225090188) (lf 134700107169812) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1835231) (lf 3391845) (lf 131954281152576))) (node (node (node (lf 112160656171140) (lf 117653516009524) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953567408) (lf 1130514568553513002) (lf 12953567408) (lf 12953567408)) (lf 62129856716849) (lf 123152416636939)) (node (node (lf 48930482233367) (lf 116554273030202) (lf 48930482233367) (lf 48930482233367)) (node (lf 1495239061920104516) (lf 666607513789169672) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007261) (lf 1117015860944044056)) (node (node (lf 8338730055520019054755) (lf 1130488177992351752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8191327264458147414166) (lf 909828290939273254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522869) (lf 11543199788)) (node (node (lf 1369155862660481040) (lf 1130514567211335702) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 7181475939) (lf 3252619) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 136355548954736) (lf 1335443) (lf 1335443)) (node (lf 105015777091735) (lf 137999715434528) (lf 105015777091735) (lf 105015777091735)) (lf 61029942616135) (lf 7113736203)) (node (node (lf 10134659219) (lf 1026937269984591924) (lf 10134659219) (lf 10134659219)) (node (lf 14295867589) (lf 138003206307928) (lf 14295867589) (lf 14295867589)) (lf 2007251) (lf 15033171992)) (node (node (lf 1286173) (lf 7896125303430559924288) (lf 1286173) (lf 1286173)) (node (lf 7449731143) (lf 7969669061156398088212) (lf 7449731143) (lf 7449731143)) (lf 3383707) (lf 774704904928591900)) (node (node (lf 15503646887) (lf 1130488178260787212) (lf 15503646887) (lf 15503646887)) (node (lf 136904298930391) (lf 130854232637544) (lf 136904298930391) (lf 136904298930391)) (lf 3375437) (lf 15435874356))) (node (node (node (lf 11074084997) (lf 1008900880973905964) (lf 11074084997) (lf 11074084997)) (node (lf 532539) (lf 134702523777060) (lf 532539) (lf 532539)) (lf 62129454243941) (lf 105557411659787)) (node (node (lf 83418980732527781374738436) (lf 1117024657037197364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 126458200121538) (lf 138001997496390) (lf 126458200121538) (lf 126458200121538)) (lf 991351) (lf 136347495333912)) (node (node (lf 2080595991) (lf 9150593983432754987092) (lf 2080595991) (lf 2080595991)) (node (lf 963886882651390098) (lf 999900282413105174) (lf 963886882651390098) (lf 963886882651390098)) (lf 3326223) (lf 864776894657544220)) (node (node (lf 97318390292645) (lf 1103472078591655956) (lf 97318390292645) (lf 97318390292645)) (lf 14832803997) (lf 3359067) (lf 14362001466))) (node (node (node (lf 221195) (lf 864791188308672564) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 1130512369261789222) (lf 4228309023) (lf 4228309023)) (lf 62129856929895) (lf 963886874261880843)) (node (node (lf 10256777044238889312274) (lf 963875879145439290) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 99740291233317385855918090) (lf 134706147213392) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1693419988264484952) (lf 1117009263874179096)) (node (node (lf 2617548835) (lf 1117015860944044122) (lf 2617548835) (lf 2617548835)) (node (lf 9003002018649834291348) (lf 999917870841004064) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227943) (lf 9150539909450900865052)) (node (node (lf 1564849) (lf 134700107366420) (lf 1564849) (lf 1564849)) (lf 53332690018337) (lf 3457383) (lf 13691076684))) (node (node (node (lf 647199) (lf 7114014772) (lf 647199) (lf 647199)) (node (lf 5033730115) (lf 134701583761450) (lf 5033730115) (lf 5033730115)) (lf 1657386792661942320) (lf 131948912394251)) (node (node (lf 48929945329673) (lf 123151745499194) (lf 48929945329673) (lf 48929945329673)) (node (lf 121509793849485) (lf 828744803935240200) (lf 121509793849485) (lf 121509793849485)) (lf 210014640652382) (lf 10469408796)) (node (node (lf 55528894275589) (lf 1130496974085505032) (lf 55528894275589) (lf 55528894275589)) (node (lf 9076798001593970114710) (lf 101166210678822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277119) (lf 11543461932)) (node (node (lf 16174817457) (lf 134700241584150) (lf 16174817457) (lf 16174817457)) (lf 15369789603) (lf 3449251) (lf 15301640282))))) (node (node (node (node (node (lf 286725) (lf 126458870415456) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 1130496975293464602) (lf 3959873587) (lf 3959873587)) (lf 57731139264549) (lf 3219847)) (node (node (lf 5435957261) (lf 963875879145439284) (lf 5435957261) (lf 5435957261)) (node (lf 15235375299) (lf 1130514568956166192) (lf 15235375299) (lf 15235375299)) (lf 16175186096) (lf 1008892084880637976)) (node (node (lf 50031738724379) (lf 1026943867054456890) (lf 50031738724379) (lf 50031738724379)) (node (lf 1062970472097464460) (lf 972878683709308936) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3187075) (lf 117658213859356)) (node (node (lf 125355869642914) (lf 1130512367248523272) (lf 125355869642914) (lf 125355869642914)) (node (lf 66526963769431) (lf 7969876242132420296752) (lf 66526963769431) (lf 66526963769431)) (lf 3195205) (lf 131952938975276))) (node (node (node (lf 872488965) (lf 963864884029063212) (lf 872488965) (lf 872488965)) (node (lf 9076626847213796245654) (lf 138001997414432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407143526599) (lf 13690830859)) (node (node (lf 12013723795) (lf 1008923970718318644) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289221) (lf 138001460625470) (lf 117111747289221) (lf 117111747289221)) (lf 2023603) (lf 16643981336)) (node (node (lf 18143888187405) (lf 954868681233039424) (lf 18143888187405) (lf 18143888187405)) (node (lf 12396716465226540220432) (lf 972878684514615316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449) (lf 954848888547082268)) (node (node (lf 10994520700901422022666) (lf 1130496974353940492) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1117015867454570708) (lf 130849266532432) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244369) (lf 112162400469046))) (node (node (node (lf 11074183301) (lf 8486421102795223040044) (lf 11074183301) (lf 11074183301)) (node (lf 532525) (lf 134701180911652) (lf 532525) (lf 532525)) (lf 1630363545429098570) (lf 136347495333899)) (node (node (lf 116558702747794) (lf 1008906378532044854) (lf 116558702747794) (lf 116558702747794)) (node (lf 14497136836) (lf 138002265931850) (lf 14497136836) (lf 14497136836)) (lf 974903) (lf 963882476215304216)) (node (node (lf 6375858207) (lf 9150666041026793046100) (lf 6375858207) (lf 6375858207)) (node (lf 1531272257522516036) (lf 972859988790345750) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293463) (lf 1008892084880883740)) (node (node (lf 130303739125901) (lf 1130500273425743892) (lf 130303739125901) (lf 130303739125901)) (lf 6510338135) (lf 3318163) (lf 868410))) (node (node (node (lf 80999653353768227677749252) (lf 1008906378532012084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362592305) (lf 1130525563401519142) (lf 4362592305) (lf 4362592305)) (lf 7449960527) (lf 1035945568885194763)) (node (node (lf 14362534034) (lf 1116998268757737530) (lf 14362534034) (lf 14362534034)) (node (lf 13691871426) (lf 1130534362850115672) (lf 13691871426) (lf 13691871426)) (lf 136905708437720) (lf 1117010363385823256)) (node (node (lf 11476967587) (lf 9150666047623862812768) (lf 11476967587) (lf 11476967587)) (node (lf 103367511432038939215151126) (lf 7453250307880231714852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195179) (lf 8412724189696705167388)) (node (node (lf 1564839) (lf 137998775877654) (lf 1564839) (lf 1564839)) (lf 1585320401054597152) (lf 3285391) (lf 123159530176596)))) (node (node (node (node (lf 286739) (lf 15301689444) (lf 286739) (lf 286739)) (node (lf 1387137825643986964) (lf 1130512368456482842) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603338648727093284) (lf 3408255)) (node (node (lf 3288604689) (lf 954875276826345524) (lf 3288604689) (lf 3288604689)) (node (lf 55531042086981) (lf 1130522265537675312) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 1116978477548142616)) (node (node (lf 85232590957989897477251082) (lf 125351439925306) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5436465223) (lf 7453223273088327909388) (lf 5436465223) (lf 5436465223)) (lf 3260675) (lf 126454307012636)) (node (node (lf 125355869642884) (lf 1130522262853320712) (lf 125355869642884) (lf 125355869642884)) (node (lf 53332287332377) (lf 108864000032838) (lf 53332287332377) (lf 53332287332377)) (lf 3211591) (lf 12885426228))) (node (node (node (lf 1409392645) (lf 1035922479140732972) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 134704670638112) (lf 136352328261814) (lf 136352328261814)) (lf 135805189808295) (lf 94564040146955)) (node (node (lf 7748434236364146507923) (lf 131948912263220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687883331) (lf 1130534361105285182) (lf 56630687883331) (lf 56630687883331)) (lf 1859795) (lf 3892740120)) (node (node (lf 120956816408716) (lf 1008911876090445888) (lf 120956816408716) (lf 120956816408716)) (node (lf 6107603027) (lf 972859988789952534) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 1026906483658752028)) (node (node (lf 11544125602) (lf 1130525561656688652) (lf 11544125602) (lf 11544125602)) (lf 1558297154224209946) (lf 3424597) (lf 125356540198966))) (node (node (node (lf 1122313) (lf 1080958476085837868) (lf 1122313) (lf 1122313)) (node (lf 368669) (lf 1130534359360454692) (lf 368669) (lf 368669)) (lf 16175177957) (lf 105557411708939)) (node (node (lf 1237015) (lf 1116992771199549494) (lf 1237015) (lf 1237015)) (node (lf 14497120392) (lf 138002266128458) (lf 14497120392) (lf 14497120392)) (lf 16712130791) (lf 1117004865827602456)) (node (node (lf 53328528744465) (lf 8855446079352376918102) (lf 53328528744465) (lf 53328528744465)) (node (lf 119311307530389) (lf 828753601236353050) (lf 119311307530389) (lf 119311307530389)) (lf 3244315) (lf 864776896402423836)) (node (node (lf 130303739076749) (lf 1103490770289606676) (lf 130303739076749) (lf 130303739076749)) (lf 6376087583) (lf 3490145) (lf 123158187999296))) (node (node (node (lf 112711552835717) (lf 105557411708980) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691389105) (lf 1130500274902138922) (lf 106115691389105) (lf 106115691389105)) (lf 1974385) (lf 131948912263179)) (node (node (lf 13745439023113) (lf 1035940071326974010) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535388921869) (lf 134706147213416) (lf 44535388921869) (lf 44535388921869)) (lf 2056429) (lf 1035951066443415576)) (node (node (lf 15235080355) (lf 1130480481410842632) (lf 15235080355) (lf 15235080355)) (node (lf 119311441649815) (lf 855785095410728998) (lf 119311441649815) (lf 119311441649815)) (lf 3244337) (lf 8855473069064303984668)) (node (node (lf 1450033) (lf 1130500273559961622) (lf 1450033) (lf 1450033)) (lf 15101296856) (lf 3359091) (lf 131955623329876)))) (node (node (node (node (lf 1204357) (lf 131956831289446) (lf 1204357) (lf 1204357)) (node (lf 11437512780695877238806) (lf 1130525562596212762) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9003074083391570215076) (lf 196619)) (node (node (lf 1543675923) (lf 1117004865827602484) (lf 1543675923) (lf 1543675923)) (node (lf 14295802051) (lf 138001461477438) (lf 14295802051) (lf 14295802051)) (lf 2023669) (lf 14227767320)) (node (node (lf 1278107) (lf 1080990361923141690) (lf 1278107) (lf 1278107)) (node (lf 6375989323) (lf 909804097522712588) (lf 6375989323) (lf 6375989323)) (lf 3482023) (lf 7822194192156302082076)) (node (node (lf 161635054829607) (lf 1130534357481406472) (lf 161635054829607) (lf 161635054829607)) (node (lf 14564384981) (lf 118759604551760) (lf 14564384981) (lf 14564384981)) (lf 3342663) (lf 737332))) (node (node (node (lf 4630814725) (lf 918828887084318764) (lf 4630814725) (lf 4630814725)) (node (lf 4228341803) (lf 138004682096672) (lf 4228341803) (lf 4228341803)) (lf 1108012517094375590) (lf 1080958476085461003)) (node (node (lf 46732801155093) (lf 1117018059967332404) (lf 46732801155093) (lf 46732801155093)) (node (lf 12027736550504854511682) (lf 1130534361507938372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2040053) (lf 123151745187864)) (node (node (lf 2214846487) (lf 9150548947436481200212) (lf 2214846487) (lf 2214846487)) (node (lf 14295916691) (lf 7969759134248457289750) (lf 14295916691) (lf 14295916691)) (lf 3244303) (lf 7527091322972686172188)) (node (node (lf 26941055131661) (lf 1130488178797658132) (lf 26941055131661) (lf 26941055131661)) (lf 15101305037) (lf 3359063) (lf 12885426234))) (node (node (node (lf 145137145610249) (lf 1080958476085968940) (lf 145137145610249) (lf 145137145610249)) (node (lf 4362592311) (lf 134702523793446) (lf 4362592311) (lf 4362592311)) (lf 15906676909) (lf 7114014731)) (node (node (lf 47832447000599) (lf 100062672404534) (lf 47832447000599) (lf 47832447000599)) (node (lf 58829979607107) (lf 138003608223824) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943) (lf 1026937269984591896)) (node (node (lf 87046201075363972919820304) (lf 1035951066443415642) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9003002018649834406036) (lf 118759604551712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195173) (lf 8412670146501176623132)) (node (node (lf 1062946280693858444) (lf 137998642053140) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1827030) (lf 3424613) (lf 117661435084876))) (node (node (node (lf 112161729912964) (lf 6040272948) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953518256) (lf 138000118448170) (lf 12953518256) (lf 12953518256)) (lf 62129454063665) (lf 1080987063388209163)) (node (node (lf 48929945346057) (lf 1008922871206674490) (lf 48929945346057) (lf 48929945346057)) (node (lf 1495239061920104460) (lf 828743704423596040) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1941725) (lf 1080989262411497496)) (node (node (lf 1351717) (lf 137997836353544) (lf 1351717) (lf 1351717)) (node (lf 9076798002144061571222) (lf 101166210482214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359031) (lf 105564659515436)) (node (node (lf 1369155863667154960) (lf 137998776270870) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 7181492323) (lf 3375481) (lf 125358687682646)))) (node (node (node (node (lf 1597587) (lf 819749693805723692) (lf 1597587) (lf 1597587)) (node (lf 101717107859607) (lf 137999849668640) (lf 101717107859607) (lf 101717107859607)) (lf 61029942616103) (lf 774704900767711243)) (node (node (lf 10403094675) (lf 116555346772020) (lf 10403094675) (lf 10403094675)) (node (lf 15369609413) (lf 16443179112) (lf 15369609413) (lf 15369609413)) (lf 2007219) (lf 15301640216)) (node (node (lf 18143888236565) (lf 8265060184905422045248) (lf 18143888236565) (lf 18143888236565)) (node (lf 7449862223) (lf 675621314945531924) (lf 7449862223) (lf 7449862223)) (lf 3178761) (lf 8855211860285916020764)) (node (node (lf 126456052375714) (lf 137998104789004) (lf 126456052375714) (lf 126456052375714)) (node (lf 16711885015) (lf 107759119499332) (lf 16711885015) (lf 16711885015)) (lf 3457357) (lf 868404))) (node (node (node (lf 13221568645) (lf 1026915279751823404) (lf 13221568645) (lf 13221568645)) (node (lf 483381) (lf 1130507971080994852) (lf 483381) (lf 483381)) (lf 66527500755045) (lf 116553870114827)) (node (node (lf 117108525670547) (lf 864791188308705334) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564253893) (lf 1130525565549002822) (lf 14564253893) (lf 14564253893)) (lf 8121147495) (lf 116553870163992)) (node (node (lf 4228112411) (lf 8855464092651374805076) (lf 4228112411) (lf 4228112411)) (node (lf 1744981) (lf 7969876227838769135638) (lf 1744981) (lf 1744981)) (lf 3227925) (lf 918820090991296540)) (node (node (lf 97318390292621) (lf 1130493676355878932) (lf 97318390292621) (lf 97318390292621)) (lf 14832738461) (lf 3391835) (lf 737338))) (node (node (node (lf 352267) (lf 918834384642424884) (lf 352267) (lf 352267)) (node (lf 11732417495893935570974) (lf 1130514568285077542) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 7584211051) (lf 1008922871206674443)) (node (node (lf 10256777044239291973655) (lf 105559156588602) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 99740291233317385788735498) (lf 138004682096720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 206716307161192) (lf 117653784674328)) (node (node (lf 2885984291) (lf 1080989262411497562) (lf 2885984291) (lf 2885984291)) (node (lf 1761367) (lf 118754235842592) (lf 1761367) (lf 1761367)) (lf 3260711) (lf 8265105201110486532124)) (node (node (lf 1958065) (lf 137998642249748) (lf 1958065) (lf 1958065)) (lf 53332689952801) (lf 3391851) (lf 131955086458956))) (node (node (node (lf 1216014782356914186) (lf 131948912001076) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 5033746499) (lf 1130534359763107882) (lf 5033746499) (lf 5033746499)) (lf 1657386792259289136) (lf 136347495776267)) (node (node (lf 48930482233353) (lf 126450683035706) (lf 48930482233353) (lf 48930482233353)) (node (lf 130305886871693) (lf 7969669054559328321544) (lf 130305886871693) (lf 130305886871693)) (lf 210014640652350) (lf 100066027552796)) (node (node (lf 10773132750418740527108) (lf 1103478674856214536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777753) (lf 1071957877524906022) (lf 1777753) (lf 1777753)) (lf 3309887) (lf 123156845821996)) (node (node (lf 132504104607917) (lf 1130534358420930582) (lf 132504104607917) (lf 132504104607917)) (lf 15504007363) (lf 3473785) (lf 15435874394))))) (node (node (node (node (node (lf 548869) (lf 15033253984) (lf 548869) (lf 548869)) (node (lf 12282388643) (lf 1130500273828397082) (lf 12282388643) (lf 12282388643)) (lf 57731139018789) (lf 3416479)) (node (node (lf 2214731785) (lf 105559156588596) (lf 2214731785) (lf 2214731785)) (node (lf 8338874188302428700867) (lf 134701986218032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175169712) (lf 1026906483658555416)) (node (node (lf 50031738740763) (lf 1035951066443415610) (lf 50031738740763) (lf 50031738740763)) (node (lf 8707854107422429315212) (lf 999900281473581064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195139) (lf 10469720092)) (node (node (lf 1026915284114751620) (lf 1130514566271811592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332287348761) (lf 972881985465417790) (lf 53332287348761) (lf 53332287348761)) (lf 3227973) (lf 136350985551916))) (node (node (node (lf 1409359877) (lf 94564040212524) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 138002265882656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 127008828350631) (lf 15033171979)) (node (node (lf 14161207443) (lf 1080981565829988404) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182341) (lf 1130522266477199422) (lf 125908377182341) (lf 125908377182341)) (lf 2056419) (lf 94561490010136)) (node (node (lf 86322065875085) (lf 8855392024062220468288) (lf 86322065875085) (lf 86322065875085)) (node (lf 12396716473473078771728) (lf 81370840432660) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326217) (lf 963856087936040988)) (node (node (lf 10994736873683535806474) (lf 1130500272888872972) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 52232909840411) (lf 999917871512141912) (lf 52232909840411) (lf 52232909840411)) (lf 3342673) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 8855355984270085161004) (lf 13221666949) (lf 13221666949)) (node (lf 532509) (lf 1103500666968145956) (lf 532509) (lf 532509)) (lf 1630363545429098538) (lf 100059450884107)) (node (node (lf 116558232961156) (lf 1035927976698921014) (lf 116558232961156) (lf 116558232961156)) (node (lf 118760544960648) (lf 1130522267282505802) (lf 118760544960648) (lf 118760544960648)) (lf 7986798679) (lf 1008918473160097816)) (node (node (lf 53328528793625) (lf 1080981565830021206) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531272257522515988) (lf 82470352060438) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522841) (lf 85769020981276)) (node (node (lf 97318390243469) (lf 134702523645972) (lf 97318390243469) (lf 97318390243469)) (lf 6510338127) (lf 3375457) (lf 16107044922))) (node (node (node (lf 81000833945388945089052676) (lf 1035927976698888244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356162593) (lf 134701315325990) (lf 35738356162593) (lf 35738356162593)) (lf 7449927759) (lf 117654858416139)) (node (node (lf 117659959222418) (lf 954875276826345530) (lf 117659959222418) (lf 117659959222418)) (node (lf 1663170) (lf 134705073422430) (lf 1663170) (lf 1663170)) (lf 136905708437688) (lf 123151745499160)) (node (node (lf 12013838499) (lf 1117019159479009382) (lf 12013838499) (lf 12013838499)) (node (lf 103367511432038939215052822) (lf 90166933454884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260715) (lf 1008892085552283676)) (node (node (lf 1958055) (lf 1130493676490096662) (lf 1958055) (lf 1958055)) (lf 123709958095064) (lf 3408241) (lf 125358553464916)))) (node (node (node (node (lf 548883) (lf 131956697071716) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 1130514567479771162) (lf 1499191) (lf 1499191)) (lf 1099008066820260036) (lf 3441023)) (node (node (lf 5436088337) (lf 963882476215304244) (lf 5436088337) (lf 5436088337)) (node (lf 11953868503918561476612) (lf 1130525564072607792) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 811059) (lf 11543085080)) (node (node (lf 85232590957989897410068490) (lf 1080989262411497530) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6376005711) (lf 828753600296828940) (lf 6376005711) (lf 6376005711)) (lf 3318163) (lf 10469851164)) (node (node (lf 1368103) (lf 1130525561388253192) (lf 1368103) (lf 1368103)) (node (lf 66526426865689) (lf 1071965575314260038) (lf 66526426865689) (lf 66526426865689)) (lf 3227975) (lf 13690830900))) (node (node (node (lf 2483134469) (lf 1080958476085526572) (lf 2483134469) (lf 2483134469)) (node (lf 16644513974) (lf 134705073340448) (lf 16644513974) (lf 16644513974)) (lf 1108016365720846534) (lf 1008900880973791243)) (node (node (lf 1220629) (lf 136347495645236) (lf 1220629) (lf 1220629)) (node (lf 1468220762757849154) (lf 138001863278660) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1859763) (lf 116553870114840)) (node (node (lf 990878240020267148) (lf 1008911876761583680) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107619411) (lf 7969732112650693017622) (lf 6107619411) (lf 6107619411)) (lf 3326221) (lf 85769020932124)) (node (node (lf 1417261) (lf 134699570495500) (lf 1417261) (lf 1417261)) (lf 1558295504352788506) (lf 3473749) (lf 126456051843126))) (node (node (node (lf 1188963496839159812) (lf 1116987273641672748) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1564735) (lf 1130496976098770982) (lf 1564735) (lf 1564735)) (lf 16175177933) (lf 6040272907)) (node (node (lf 30238247673875) (lf 864791190053584950) (lf 30238247673875) (lf 30238247673875)) (node (lf 1663051) (lf 1130534361910591562) (lf 1663051) (lf 1663051)) (lf 16712130775) (lf 963886874261880856)) (node (node (lf 53330676293657) (lf 9150593984532266614870) (lf 53330676293657) (lf 53330676293657)) (node (lf 117112149942421) (lf 972878684917268506) (lf 117112149942421) (lf 117112149942421)) (lf 3178785) (lf 8855301932278463594524)) (node (node (lf 1062946280693907620) (lf 1130512368053829652) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 15034212566) (lf 3514795) (lf 125357211287616))) (node (node (node (lf 112711552966797) (lf 112155286782004) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115624272048) (lf 1130507971483648042) (lf 106115624272048) (lf 106115624272048)) (lf 62129856913489) (lf 136347495645195)) (node (node (lf 48929945346069) (lf 112157300195386) (lf 48929945346069) (lf 48929945346069)) (node (lf 42336231399437) (lf 138004682096744) (lf 42336231399437) (lf 42336231399437)) (lf 2056413) (lf 123152416636952)) (node (node (lf 12013887651) (lf 1130484879457419272) (lf 12013887651) (lf 12013887651)) (node (lf 122609976533143) (lf 882806693175001126) (lf 122609976533143) (lf 122609976533143)) (lf 3309873) (lf 1080949679992946716)) (node (node (lf 62126769446957) (lf 1130507970141470742) (lf 62126769446957) (lf 62126769446957)) (lf 1859683) (lf 3424627) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (node (lf 101717107957911) (lf 137999044902938) (lf 101717107957911) (lf 101717107957911)) (lf 1099008066820014244) (lf 3892510731)) (node (node (lf 1812111379) (lf 963886874261880884) (lf 1812111379) (lf 1812111379)) (node (lf 15369543875) (lf 16443179088) (lf 15369543875) (lf 15369543875)) (lf 2056437) (lf 14362001432)) (node (node (lf 10470252690) (lf 131948912394298) (lf 10470252690) (lf 10470252690)) (node (lf 7449731147) (lf 675621310113693716) (lf 7449731147) (lf 7449731147)) (lf 3514795) (lf 7895981168451274506268)) (node (node (lf 1324114369164140578) (lf 1130484879725854732) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 136903762043093) (lf 999917876880851032) (lf 136903762043093) (lf 136903762043093)) (lf 3195211) (lf 15033172020))) (node (node (node (lf 9463472261) (lf 963864884029112364) (lf 9463472261) (lf 9463472261)) (node (lf 4228341787) (lf 1130496975964553252) (lf 4228341787) (lf 4228341787)) (lf 1108016365720617126) (lf 1116987273641295883)) (node (node (lf 46732801187861) (lf 1080990361923141684) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503777987) (lf 1130514570432561222) (lf 15503777987) (lf 15503777987)) (lf 2007269) (lf 125351036878872)) (node (node (lf 4228128799) (lf 8486511196778003169364) (lf 4228128799) (lf 4228128799)) (node (lf 14430134467) (lf 7969786155846221561878) (lf 14430134467) (lf 14430134467)) (lf 3260687) (lf 819740901202378780)) (node (node (lf 3020251173) (lf 134700106776596) (lf 3020251173) (lf 3020251173)) (lf 15101304989) (lf 3424599) (lf 13690830906))) (node (node (node (lf 1122436) (lf 1116987273641803820) (lf 1122436) (lf 1122436)) (node (lf 4228341815) (lf 138001058676774) (lf 4228341815) (lf 4228341815)) (lf 15906480301) (lf 131948912001035)) (node (node (lf 10256632915856673923090) (lf 8855446061760190873654) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 99739700883462732043010058) (lf 16442523728) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577650871) (lf 1035944469373550616)) (node (node (lf 87046201075363972919787536) (lf 123152416637018) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9002984002601856041108) (lf 122058139484192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227941) (lf 954848890023739420)) (node (node (lf 1450155) (lf 1103503964429336596) (lf 1450155) (lf 1450155)) (lf 1843297) (lf 3457381) (lf 125358016593996))) (node (node (node (lf 918828892453707908) (lf 123151745237044) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1597507) (lf 1130522265135022122) (lf 1597507) (lf 1597507)) (lf 1657386792662138960) (lf 1117015860944044043)) (node (node (lf 18143619751945) (lf 116555346772026) (lf 18143619751945) (lf 18143619751945)) (node (lf 1495237412451287052) (lf 7969660047360073564168) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 137455329968348) (lf 1117024657037197336)) (node (node (lf 55528894275619) (lf 1130493675550572552) (lf 55528894275619) (lf 55528894275619)) (node (lf 9076770979996205891734) (lf 972878685722574886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424567) (lf 112161729380396)) (node (node (lf 12953460909) (lf 1130522263792844822) (lf 12953460909) (lf 12953460909)) (lf 15504023779) (lf 3408249) (lf 131955757547606)))) (node (node (node (node (lf 1597603) (lf 94561892728876) (lf 1597603) (lf 1597603)) (node (lf 105015642742935) (lf 138000118136864) (lf 105015642742935) (lf 105015642742935)) (lf 57731273252903) (lf 1026906483658555403)) (node (node (lf 12013707411) (lf 1080980466318344244) (lf 12013707411) (lf 12013707411)) (node (lf 15369674949) (lf 138004682702958) (lf 15369674949) (lf 15369674949)) (lf 2056439) (lf 15435874328)) (node (node (lf 18143888236557) (lf 8486421113790339317824) (lf 18143888236557) (lf 18143888236557)) (node (lf 62128917192783) (lf 101165002129428) (lf 62128917192783) (lf 62128917192783)) (lf 3211529) (lf 85765799706652)) (node (node (lf 1400875) (lf 1103472078054785036) (lf 1400875) (lf 1400875)) (node (lf 15101272277) (lf 1071967769371410506) (lf 15101272277) (lf 15101272277)) (lf 3490125) (lf 16107044916))) (node (node (node (lf 10000375941) (lf 1035922479140782124) (lf 10000375941) (lf 10000375941)) (node (lf 483373) (lf 1103489671851704356) (lf 483373) (lf 483373)) (lf 66528037642343) (lf 6040223755)) (node (node (lf 117108525670533) (lf 918834384642457654) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277897) (lf 134703462809670) (lf 13356277897) (lf 13356277897)) (lf 8121147479) (lf 136347495383064)) (node (node (lf 6375596059) (lf 1035944469642133588) (lf 6375596059) (lf 6375596059)) (node (lf 48933972369429) (lf 7969885235038023893014) (lf 48933972369429) (lf 48933972369429)) (lf 3162391) (lf 954848888547131420)) (node (node (lf 130304007577771) (lf 1130494775867523092) (lf 130304007577771) (lf 130304007577771)) (lf 1826911) (lf 3440987) (lf 15033172026))) (node (node (node (lf 614411) (lf 954863182198259764) (lf 614411) (lf 614411)) (node (lf 12953575607) (lf 134701315129382) (lf 12953575607) (lf 12953575607)) (lf 7584211047) (lf 116555346771979)) (node (node (lf 10256777044239291965458) (lf 1008911876090232890) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 13691871426) (lf 1103503968992739416) (lf 13691871426) (lf 13691871426)) (lf 206716307161176) (lf 1008923970718318616)) (node (node (lf 6644080675) (lf 126450951569498) (lf 6644080675) (lf 6644080675)) (node (lf 52232775721031) (lf 122052770775072) (lf 52232775721031) (lf 52232775721031)) (lf 3309863) (lf 963856089278496796)) (node (node (lf 1400999) (lf 1103512760522489876) (lf 1400999) (lf 1400999)) (lf 53332287299617) (lf 3441003) (lf 136353133035596))) (node (node (node (lf 1140957193) (lf 136347495383092) (lf 1140957193) (lf 1140957193)) (node (lf 13624713411) (lf 134702523875376) (lf 13624713411) (lf 13624713411)) (lf 16175186156) (lf 10469212184)) (node (node (lf 10330573015638421454868) (lf 7114276922) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1062970472097464516) (lf 101164196823048) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 210014640521278) (lf 10469457948)) (node (node (lf 10773348923200854310916) (lf 1130500272620437512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53332287348821) (lf 972878685991010346) (lf 53332287348821) (lf 53332287348821)) (lf 3350935) (lf 125355869110316)) (node (node (lf 3691421747) (lf 137999044313114) (lf 3691421747) (lf 3691421747)) (lf 15504007331) (lf 3506553) (lf 868442))))) (node (node (node (node (node (lf 286731) (lf 131956428636256) (lf 286731) (lf 286731)) (node (lf 12282388627) (lf 1130507970409906202) (lf 12282388627) (lf 12282388627)) (lf 1603338648727339076) (lf 3359103)) (node (node (lf 3288473609) (lf 1080969471201902644) (lf 3288473609) (lf 3288473609)) (node (lf 1613893) (lf 138000521101360) (lf 1613893) (lf 1613893)) (lf 974947) (lf 85769020735512)) (node (node (lf 85231410240267290920763402) (lf 123152416636986) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1062970472097415308) (lf 8191327221019652587528) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3219847) (lf 123155772080156)) (node (node (lf 125355399856260) (lf 134699301863432) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526426882073) (lf 999903583229689918) (lf 66526426882073) (lf 66526426882073)) (lf 3342661) (lf 12214255668))) (node (node (node (lf 2483101701) (lf 1008900880973856812) (lf 2483101701) (lf 2483101701)) (node (lf 136902151184567) (lf 16442327072) (lf 136902151184567) (lf 136902151184567)) (lf 135805726941383) (lf 15301640203)) (node (node (lf 12013756563) (lf 1117010363385823284) (lf 12013756563) (lf 12013756563)) (node (lf 8412670172895966150788) (lf 1130525565012131902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403) (lf 94561892663320)) (node (node (lf 121506572181645) (lf 963875879414054976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728595) (lf 8191327227616722354196) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 85767947190300)) (node (node (lf 10994736881380184383498) (lf 1130507969470382092) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1558297154224275530) (lf 1071978764487688286) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375445) (lf 117659958689846))) (node (node (node (lf 13221798021) (lf 9150503889449974857772) (lf 13221798021) (lf 13221798021)) (node (lf 434221) (lf 1130522264732368932) (lf 434221) (lf 434221)) (lf 1630363545428901930) (lf 954863182198259723)) (node (node (lf 954848892909928580) (lf 100062672142390) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13289160840) (lf 1130525565817438282) (lf 13289160840) (lf 13289160840)) (lf 7986798647) (lf 1026932871938015256)) (node (node (lf 53328528777241) (lf 1117010363385856086) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531270608053633044) (lf 8191327228716233981974) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162395) (lf 1080949679992553500)) (node (node (lf 130304007577765) (lf 1130507970007253012) (lf 130304007577765) (lf 130304007577765)) (lf 6510338079) (lf 3408225) (lf 16643981370))) (node (node (node (lf 81000834017446539126980612) (lf 100062672109620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477601) (lf 1130534359494672422) (lf 4362477601) (lf 4362477601)) (lf 16175194343) (lf 123151745499147)) (node (node (lf 14362787991) (lf 112156226453562) (lf 14362787991) (lf 14362787991)) (node (lf 1679437) (lf 138003608305758) (lf 1679437) (lf 1679437)) (lf 1121531563521802424) (lf 125351037190168)) (node (node (lf 15235063971) (lf 9150666050922397696102) (lf 15235063971) (lf 15235063971)) (node (lf 122610110881991) (lf 828755801064947750) (lf 122610110881991) (lf 122610110881991)) (lf 3178801) (lf 1026906484061798428)) (node (node (lf 1958079) (lf 1130494776001740822) (lf 1958079) (lf 1958079)) (lf 123709958095064) (lf 3457393) (lf 126458065109076)))) (node (node (node (node (lf 548899) (lf 136354743648356) (lf 548899) (lf 548899)) (node (lf 34638307581975) (lf 137999044706330) (lf 34638307581975) (lf 34638307581975)) (lf 1099008066820260004) (lf 3473791)) (node (node (lf 5436219409) (lf 1008918473160097844) (lf 5436219409) (lf 5436219409)) (node (lf 11953940561512599404548) (lf 134701986414640) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 679987) (lf 426008)) (node (node (lf 10470252690) (lf 1117018059967332410) (lf 10470252690) (lf 10470252690)) (node (lf 7449747535) (lf 7453250294686092181516) (lf 7449747535) (lf 7449747535)) (lf 3350935) (lf 131951865233436)) (node (node (lf 161631833481250) (lf 134699302060040) (lf 161631833481250) (lf 161631833481250)) (node (lf 66526963769369) (lf 972888582535184458) (lf 66526963769369) (lf 66526963769369)) (lf 3260743) (lf 14227767348))) (node (node (node (lf 4630618117) (lf 819749694074175532) (lf 4630618117) (lf 4630618117)) (node (lf 136352328261814) (lf 138003608223776) (lf 136352328261814) (lf 136352328261814)) (lf 1108016365720846502) (lf 1026915279751708683)) (node (node (lf 29139004497941) (lf 1080987063388209204) (lf 29139004497941) (lf 29139004497941)) (node (lf 1468229558850871362) (lf 1130525565414785092) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1728691) (lf 117653515960344)) (node (node (lf 120956816359564) (lf 8265105231896812109908) (lf 120956816359564) (lf 120956816359564)) (node (lf 14430150867) (lf 828753600967917590) (lf 14430150867) (lf 14430150867)) (lf 3162383) (lf 1080949679992504348)) (node (node (lf 26941055131685) (lf 1130534357749841932) (lf 26941055131685) (lf 26941055131685)) (lf 12765570287405265141786) (lf 3490133) (lf 12214681654))) (node (node (node (lf 1188963496839159812) (lf 1035922479409578028) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 35738356244535) (lf 1103478676869480486) (lf 35738356244535) (lf 35738356244535)) (lf 16175177901) (lf 125351036928011)) (node (node (lf 30238650343447) (lf 9150449851752004452406) (lf 30238650343447) (lf 30238650343447)) (node (lf 58829979623499) (lf 134704670638160) (lf 58829979623499) (lf 58829979623499)) (lf 16712130743) (lf 116554273030168)) (node (node (lf 87045020344130017658339344) (lf 8855464093750886432854) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311307415701) (lf 8191327230915257237530) (lf 119311307415701) (lf 119311307415701)) (lf 3244321) (lf 8412634117704157593628)) (node (node (lf 1062946280693907596) (lf 1130514567077117972) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15034212566) (lf 3375461) (lf 126456722931776))) (node (node (node (lf 94568470126724) (lf 116553870164020) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953567416) (lf 1130512369530224682) (lf 12953567416) (lf 12953567416)) (lf 62129856913457) (lf 1026943867054456843)) (node (node (lf 18143619768329) (lf 1080976068271767610) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535388872717) (lf 5534689829625983565832) (lf 44535388872717) (lf 44535388872717)) (lf 2007277) (lf 1080987063388209176)) (node (node (lf 15235113123) (lf 1130485978969063432) (lf 15235113123) (lf 15235113123)) (node (lf 9076798002144061571270) (lf 891813892429758502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391797) (lf 11543150636)) (node (node (lf 1369129474381414416) (lf 1130512368188047382) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 6913040483) (lf 3506547) (lf 14362034262)))) (node (node (node (node (lf 1597573) (lf 16107044970) (lf 1597573) (lf 1597573)) (node (lf 105015777091751) (lf 1130534358689366042) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 123151744958475)) (node (node (lf 1812127763) (lf 1008922871206674484) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 134704671424600) (lf 125908377182403) (lf 125908377182403)) (lf 2007267) (lf 737304)) (node (node (lf 1269906) (lf 136347495776314) (lf 1269906) (lf 1269906)) (node (lf 6375989319) (lf 828744804740546580) (lf 6375989319) (lf 6375989319)) (lf 3547567) (lf 8264916049926136627228)) (node (node (lf 127005875298467) (lf 1130485979237498892) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101272279) (lf 1071975470918910040) (lf 15101272279) (lf 15101272279)) (lf 3244363) (lf 15301640244))) (node (node (node (lf 10000343173) (lf 94564040261676) (lf 10000343173) (lf 10000343173)) (node (lf 34638576050203) (lf 1103478676735262756) (lf 34638576050203) (lf 34638576050203)) (lf 9076870067985174806694) (lf 3892740107)) (node (node (lf 83417800140907063963435012) (lf 131948912394292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15503909063) (lf 134703462613062) (lf 15503909063) (lf 15503909063)) (lf 2007253) (lf 131948911951896)) (node (node (lf 6375612447) (lf 8855446078252865290324) (lf 6375612447) (lf 6375612447)) (node (lf 14430134419) (lf 972878684648833046) (lf 14430134419) (lf 14430134419)) (lf 3293455) (lf 8855256896282189807644)) (node (node (lf 26941055082509) (lf 137998641659924) (lf 26941055082509) (lf 26941055082509)) (lf 14832804045) (lf 3490135) (lf 14227767354))) (node (node (node (lf 106507) (lf 100059450884148) (lf 106507) (lf 106507)) (node (lf 4228341791) (lf 1130507971215212582) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 136347495383051)) (node (node (lf 10256777031044749778962) (lf 954868679756480570) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 99740291179273090748661770) (lf 16845176912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2039929) (lf 1080980466318344216)) (node (node (lf 1335331) (lf 1080987063388209242) (lf 1335331) (lf 1335331)) (node (lf 9003002017000365523092) (lf 6979977248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407) (lf 8855392004271011168284)) (node (node (lf 1450151) (lf 1130525562193559572) (lf 1450151) (lf 1450151)) (lf 53332690018385) (lf 3506533) (lf 126457528238156))) (node (node (node (lf 253969) (lf 126450682773556) (lf 253969) (lf 253969)) (node (lf 4765294659) (lf 1130525563669954602) (lf 4765294659) (lf 4765294659)) (lf 1657386792662138928) (lf 1080989262411497483)) (node (node (lf 48930482233365) (lf 1080980466318344250) (lf 48930482233365) (lf 48930482233365)) (node (lf 112713566560397) (lf 675614713043927048) (lf 112713566560397) (lf 112713566560397)) (lf 7449862207) (lf 94568469331996)) (node (node (lf 55528894341157) (lf 1130494775062216712) (lf 55528894341157) (lf 55528894341157)) (node (lf 9076798002144061472918) (lf 999900283486847014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522871) (lf 117659287601196)) (node (node (lf 16174686381) (lf 1130525562327777302) (lf 16174686381) (lf 16174686381)) (lf 15369789635) (lf 3424633) (lf 136353804124246)))) (node (node (node (node (lf 106663500726404) (lf 918828887084269612) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651925158) (lf 138000520839200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61029808136231) (lf 11543085067)) (node (node (lf 14161191059) (lf 1117009263874179124) (lf 14161191059) (lf 14161191059)) (node (lf 14295801989) (lf 1130512370872401982) (lf 14295801989) (lf 14295801989)) (lf 2023651) (lf 868376)) (node (node (lf 15944730714125) (lf 918839884214009920) (lf 15944730714125) (lf 15944730714125)) (node (lf 62128917192781) (lf 972858889278324756) (lf 62128917192781) (lf 62128917192781)) (lf 3227913) (lf 864776894657495068)) (node (node (lf 58827831877675) (lf 1130493675819008012) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711885013) (lf 118754235842640) (lf 16711885013) (lf 16711885013)) (lf 3178833) (lf 16643981364))) (node (node (node (lf 11074117765) (lf 94565114003500) (lf 11074117765) (lf 11074117765)) (node (lf 483357) (lf 1130511269615927332) (lf 483357) (lf 483357)) (lf 66528037642341) (lf 125351036878859)) (node (node (lf 85771907383428) (lf 954863182198292534) (lf 85771907383428) (lf 85771907383428)) (node (lf 14564253833) (lf 1130534361642156102) (lf 14564253833) (lf 14564253833)) (lf 8121147447) (lf 963875879145439256)) (node (node (lf 4228112407) (lf 8855473099850629562452) (lf 4228112407) (lf 4228112407)) (node (lf 46734814781461) (lf 7969903249436533407766) (lf 46734814781461) (lf 46734814781461)) (lf 3227927) (lf 963856087936090140)) (node (node (lf 95119232770189) (lf 1130496974890811412) (lf 95119232770189) (lf 95119232770189)) (lf 53332690034775) (lf 3473755) (lf 15301640250))) (node (node (node (lf 24740152582149) (lf 963870381587218484) (lf 24740152582149) (lf 24740152582149)) (node (lf 12886466742) (lf 137999850012710) (lf 12886466742) (lf 12886466742)) (lf 7584211023) (lf 1080980466318344203)) (node (node (lf 118209782145171) (lf 105560230330426) (lf 118209782145171) (lf 118209782145171)) (node (lf 13691871426) (lf 134704670769240) (lf 13691871426) (lf 13691871426)) (lf 206716307046488) (lf 117654858416152)) (node (node (lf 2886000675) (lf 1080990361923141722) (lf 2886000675) (lf 2886000675)) (node (lf 52232775720983) (lf 130849266532384) (lf 52232775720983) (lf 52232775720983)) (lf 3326247) (lf 85769021243420)) (node (node (lf 1564843) (lf 1130534358286712852) (lf 1564843) (lf 1564843)) (lf 1585320401457315920) (lf 3457387) (lf 117661971955796))) (node (node (node (lf 2214731789) (lf 918839882200645684) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 1130507971886301232) (lf 13624729795) (lf 13624729795)) (lf 132507124990128) (lf 774704900767711256)) (node (node (lf 10330573011789929414664) (lf 131948912263226) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 990904631520952460) (lf 972852292208558088) (lf 990904631520952460) (lf 990904631520952460)) (lf 210014103650366) (lf 112160655638556)) (node (node (lf 125905692565667) (lf 138001058430984) (lf 125905692565667) (lf 125905692565667)) (node (lf 66526426882133) (lf 101166479114282) (lf 66526426882133) (lf 66526426882133)) (lf 3506497) (lf 126455380754476)) (node (node (lf 3959857203) (lf 1130493676758532122) (lf 3959857203) (lf 3959857203)) (lf 1035953273856082082) (lf 3539321) (lf 16107044954))))))
set_option maxRecDepth 524288 in
private def p20329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46c07a80f7130a262c2208369177a1d7a633cc6112e6046c0a74c5b8a5e155c03d84651891054e0c581e318b631d4633821904be09840ef8a4d01c2213c5008a1b026231bc276801b01320b944de812914b6046c220875f00f60e942978a630a060f442a683d502a5319e0f18c7518b6279c6338133143531d602d81df1499319e0f189e7031631bc03d852f0a66140c284854d0a7e286c63380ef01d225dc61989bc98cf319c06a80d7041a0d6c12f826102aa0f541e783c314c531ce2208a5a98e3296c5e88a5898df0c3c52f4c6d80f630bc06e4c678122025c6334c6b86b60d841e98a6298d311c42378ad698cf045c5004c6597a22ae2631c1af133d3186012804c98bf296c20f8ab48a53180c2944847908e07c262eca01141a107c5e88a0a98b7023c52f45cf9572310c56944ff8812124427f85ce98b3180c2b14c2d985a15625e5ca5b130a31240438bca98af00d40374c5588b62442629c95f1226040c3b54c2989da00d401b812c8b270c5418c8ab48a1f164c03d850f0a7114362ab855d0a06143428d859118513146299807a989f01ec29785330a06142428d858d185330a40284c4d80f60abc2998c4b8be21632624c15f0321311e540841f04f60aca622c41f055d310e1b683d298830c5418c885395062f44540485190a211844294c3f97a22aea61eca0b17a2283261dc04d0002035261cc30f131130de03181ef0a5230d63018568986700dc02a4c318be214fa617c53f185b17c42994c2b82ce03522b6c50d0ad930a600282ae984f11044f84c2580b2016c5014c23811e021c4c44c218c0214f260ec04d181f01ec421c8430a35300e0cf84610f811dde3c084610efd062e0c581d91521062e3bb818b09d607ac0ef81cc90ab0dbc071477783c628cc60e818b038a2a446108993037e29ec533805b035a300c42a825f04c21dda3bcc7790aad215660e818b038a2a440df8a7b02be083460788549843307401f8054983f18042ab4c1d8316076460dc4eb03be073a60cc6010b11305e185813d00f614bc29985030a12167c2c68321077e0ab2609c6030a61141e2838a9d8a6201ea0c5c18b153930462a681509497022c0a7807b108615320c5c18b03be29ec0ec8a91035e06cc52589af007e01bc08c8c1304be09845198c11182e03d407789df13f602640704c178116300c0a7854f182b142428f80529827077c53d818b03b22a440d78a4b036626bc0f18a6702be083410c8c1313f5303e0c785570a06146c0438c03181e03bc000804c982700fc0c08019022e285c09c80971466303c608c0551325303e07780d5031e1504604c5e30ab520a606a804d0a7a1de6300851a89ff18242f544958116212a0d0c50d0ab9062e3c0877103be29ec0d0849510520fc430f877903160934604825f041a078c0ec8a671522063c2ac85090a6613fc03d8081010e26bc4c98c0d806a015227fc68d05a213fc221860b181718142ed4c09953a098430f818b04d62a443bbc77715b5301e10c80e0980b157403d850d0a6d062e6018a328307060c00a818a980704c40998a17109e27ea5ffc15f031d21565ff89fa909f028408b484b83de211e03d8567108718042974777811e07bc2b385030a5e01ec184830b0bcd1a3618b83130bcf2afc5e88acc892b125427584a5093a09340f181d90f0a2ecc23f842f0f0610f43bf44958bce097c275849d092a2bb4272826b152211fc3c1847315b5179e27584a5092a1ddc2f38993058210322f3c8430eee13ac252849d092a103c20684e5008e08644fd818100321a3407589df069e0312289c5130bcd210e3bb84eb094a12542068847108611f4425484395da125427584a5081a127421e8843057610b2425c85310960a6c14a8c031089210e427884905360a546018842908f129424a84eb108e1032426c017003a0602423c29b052a2154426884718070b8c1678acc8eef2ffc3bb4c0189da129c24a829d06a11dde57184a7093a27ec3bb8373177e0f423bbc77706be0f4c5744bb389722eca5ffc219153915de25b8299076e0d4228bc5170aed05a60b4816b0961138e259839f09c52ff61a28bfb8b5e137428ac5150bf9146628c860697f3051c1f04bf7897213f22b7c6050add146628c85f309b920ee26784b3044e139a414c83b047620a25fac4b909b92fce0b2801e8b930f8419485c917e316ac1a24bef898613f22b9c6090ae52fb62d486050b8d2fae195834497d31334259839b09c517b62f684908b5717e42d545b98b4e15d630485b88a2312cc27142118a2215d41084be7875212442de85f90bd92f962d385b38c1216ca5f1c01900360ffa5f0c4c9070a2f7e069836297bb129424b8bb897b713645ecc3df17af17dc2fc85c897ab12d420684f306a12e0e194834296232c440db8b8297a7027405f42dd84fe0b725e8c27f05c92f3e04c80be979b02fc00c8186979707c42ab86010acd2f261b683cc978f163c0b3c5e30a8105960b2816709612f1627184cb099a0ae25e1c47d03b6121219cc09f0671030604c80c089d312cc2744bc18b120dde300859e86e30ddc2508370977f13b41f54bbd930a0e944c64bbb897e0e3c26e4bb9877613d25dbc4db08122ed62fa85d18c0a17425d9c4db176313ec2f98baf8c12181a5d6c4bd070e1372088c0a902212eae1988333003d2ea61df832d074d) (ReplayFast.packedGroup 6 0x29b260bcaad136e2aac346813d00b2305c0ef81d519aa295c53f841f010e313a555c18b1555305e6698caf05c20b941738275182e29ca4dbcca903aa26dc559c08701122a1a4dbcaad195e0b9413e868d027a016403d852f0c02146c27b89b7156532a65568ca8995f2ab41d28acd0d1a04f402c8ac3011233e45388caf1542078c0ec8a5b0cfa2a0a67ccacd03be13dc5504caf874a2abe27b8acc955b2ab467c8bd105ca2aec13e8aaf00522b4c02c80890616079c553813b195d33e65568ac700b22b4c044830903b607940f381e1151a298c5538a7702be04ec0d84cf7826228ba67ac30904f60aba626c317189933be0438317083a313a556c1e503b60e9409e805919de33d45e882e105ca0b9c13a827d19ee105c234846b19f22a1c55c8aad010e0c5c0148cae99f304f402c8089061a01ec29786010b3e0c8a67bc13d00b233dc5438ab9010e0c5c6274cf7827a0164044830d182e32cc52c4cf595862a0c52d8089061a057c0d8c07b180a14bc20b860108d2159c23581b103e133ce156835b01c533be1d281e119de288a678c417180933be1d28ceb05c20b941738275182e33b60f08a72982f01640448c1699d707845384ce995d20d844fd4ce793f62aac04b823702193396002804e993713dc64d4ce399a229b229cc53900f5338627b8ac6834f08dc220824b034d337e4fb83a513e1337657483a50bcd336e55f84f7157533664fd831513e1335e1848ada99ab2a7c5538bd1074a2a82669ca23074a29da668ccc514f5333e17382e0999b03ac0274ccb81d6035a664c0ef01ad26565888995142d331e22082da998b13dc53b4cc3812e035a660c51f0b4532fe22081a9034e002c1258106997b2f445634c6981de31a22c9c593157e0c445664cbb8a5e01ea65cc00300a132de2758484996b30945018cb382be301261ec313062e30f2658c23711f130fe61f8ac6995f01ec29786010a360142656c44111f930166028190995727ec252849d035224442b184370c062f4429889f1062a01ea654c4f714f5329e0138050981330245ff4ca58b3e0c82647c253191d328e466825511b5328611b825a993f0214029404d804e013264ec0230099326e2208ac69933008c01289a1136626f264bc029009d325604280891451324e13281f299230f6c19248299876170c2ae818f0016000c4144c3b8a46150c61d468d86361a32616cc2d0325323e12888c0991b0c4c03d4c8994fe083c4f54c13802201ec60985048373322450b416382c606e2645c36901c5322611b8a7a8b0b17c42c24c8794d608dc53f41b9837206aa642c21704e1320e11d890c9903147c2954c7f86560d0a63ec05b034522de45b823b122931ee275847c98f3045c04d812e98e308ec12088de98d30214099814f01aa30c42a74c638b4a15f42964c5384761d12421c843009d30e60098035022b04bc08a4c2b84f60ab25fec32b071a2ff228ac5150b5d2fde135825e90cf08ec4334bd78972136a0a9c15314a116ee30285ba977f0f845eb84dc8bef17e42fb45378a6e01ea5deca07109e27b22dbc5b70b9a18422d4c6050b512c463e18ad784761e6a562c4c1078613f2523c1ab0032045a50cc157035526de01480509367026c0928114933303bc07589b68c0f18243038bf6932b280c2208a0c90a32ef44b843cb820a0f2c5094777862e0c4c63846298136045a309c6130c52265408d89988c53048c08e89b28c2726dc4fe811f13351586512813313e1142650e81310266280c42789e8843307ac10c4465985614d42ad807b08ca0652281c6010ac108660c581e3094a1274314808b043231e4284805d00f614bc281859f0c2610dc42880350072306c0ef87771432318c4d1485180aa0862309c05502a6078c0c584ed002600d401b8117025e184c27584a5093a11fc2178c69141e2b5c20d8c528c2700d460d803b0072022c0f1818b09d6129424e847109020afc1928323085e0f7417488511622291a284c2190c52062c0a981e30c2614245e884a5093a0afc2178acb177e2b1420d83dd1005184e0f1818b09d6129424e84370902184c601c2e50d3f005c02a46139586317c23888128a132f4456142198c52062c0a982190a1230e40c58153043218a4284808b03be25e402d867c8a13077c3098509061e0c5418c8c6513e203bc231869e944729c45e88a6e8c27016c30980ef13d11426045807b0a5e14cc28185090a36156433e89e901de013434f800308c2064233ec07b0a6614242ac852f0a06159c63d462982a6062c0f184a5093a19f46118c7d144a2f4421b8a230632107c314881103be116c50e8c03108d31f602e831500f614bc29985030a12159c2ac8c7b03be287263dcbff1892083422e825f04c207ca63cc30f18ef0c5418c8c65158531d62f8855898b703ac06a4a19836e06cc51a467d80aa13b40098035007200dc08b8c1b133604ac50c89b713fa047c0db86f68433086412f826103be19f40458081184630344cd467d909e30942768c5b140628740708013013201544df812912f2046c07a867c98cf153c28fc5f10a3d316e4278c5b13fa213c07080130036026402a82e5136625c450680f508821a7a62dc84f09da038407380130036026402a82e50252316c281851b0a9a31e46338c77139d319e63a8c6698f3289463bc4410f861ff4081870c98eb)) (q (ReplayFast.packedGroup 6 0x4f41e983d106b60f546814cbd80b232b403d852f0a6214cc30086030be2146c2a4858d0ab2321c11b8a5717fe0144029820d000a0ab41ad80d301ce27b2656ccad03c2016403d85330be2156429886030a9214bc30085670a36054c5268a6d1a1e014420b8001000611a4086818f08d6093c0f94cad84c607845354961954211044b04c8782a60164086800100a131be6438a9111fa313622d88fe985b2a341b089ea95c72584230895e957708dc3dd426383ae098a55cc3d307a22a961cb837494eb0d6c537836d06ce27a453a809701e6035a4a9cabb14ee2ba45e88237195a2b1a469c27b198d04f609d813d154d098e0ec8262855730b403d426384c60aac55148499556295c252849d0552107c21b895d11f6116c0ea895f14da07dc0cf88488557098c0a984a9093a0aac4a981db154a2ae45e88c43044a336456d8c6f041e118c4694aa586322b6a4a9c1db0d1a2ba418c8315197a336a155c13b00b20aac0ed807b0a6617c42c6853f12a6313453082ab04c604ec02c81db00f614cc2f8858d0a7e254c62683d306b60ef40d385ce92a70f4c1ad8d0515c50aae13181db19f62b4a131c95304c6295c155815300b20f4c1e881db06b60f545558aa5094a12741548d05083e10dc2c4895d0c02116c67b4cb18c061652131c26312a70c2c187830903b6179a131c2ab09da0f4c1e8826307a60d6c0ed8059027601ec29985f10b1a341429886030b2a14bc300859f0a360f441ea8abf06420b9c4a982e11569254e0a980591962331c0ea8a6e8557054c02c82ab136e254c5538a9f027a2f4455081db155601ec29785310c02180c28d8595196234324dbc30d061230fa4a9c2ab03b6336c02c813b00f62f4429886030b2a054c02c8d07136e254c6638ce0936f26dc27b8d089a1f01ec29786010a3601440018c049a1b331c685c1d514d934260ea8a769a0f14bc300851b1963001402842ab82a60164252849d05520c2c0ed843705562a9c52b8aab027a107c03d895d0a5e14cc22d86010be2167c2c6832507863412155c30b00b204ec155807a95db299c16dc41d15d90aae18582a903b614cc2f8858d1a0a14c430185950a9214bc300859f0a3604ec24e84a5086e254c15582e105ca0b9c13a832308ba0aba155c4ed07d20c2c154815300b20aac1578c5f083e0b6c5318a1b08b232424a9c4ed07d2054c5748a33136e0f6c65842ab82a60164002800d04f60aac0278109144a051c4a94d0585520ab4158827504f60b9462f8acc99ef167c1924c2f89d61204252849d19ee2a02552ca9f18860d9c4f68aa5012e04e4079807b185e035a681c30b03ce07845368a5702be33fc156827504f634061728aa099ff16242c886010b86167c2ae8325032211ac20b846882a7054c67ec3d307a213b467cc39707d52f0620b8bc0989b0c6415483d306b6313413a827b05ca317c1584c4d863231325e0c2b117820c9267bc471086e33ae4098461102d32fe408845b102532ce62a891291d723b423088ea995f075453946058a92158c3024ca9861e07942f34c4f84ca237a571c3d306b62afc6278367012e035c0798ae28b9f173c4f94c4f957e310c4fd41a7827601640d34a8b98be32ca302c2370276016465f45db8bb6181430584f894470b34511830b14e5298652c8c4313ce0f4c04b835b06ce035c0798a6081b7322454589eb01e6036a626c3d306b60ab2622c27b00f614cc2f8858d083e0acc1ad83d2982f13b4573c3d304c60f424dbc1d514f524560f283d3027624544db8c4306ce07845268a7513d22ab6079820f105126de4db8ab506122ae24dbc31106162b0a48ac13b00b201ec29985f10b1a24544db83d306b604ec02c8c4303c229340d389e8936f0784537491587a60d6c6158cea84c70d9c1f541a7812e083c6364153955a054c0d38bd115762b9c4db8915154e33dc5748263063201640af841f180924564db8059027608dc5748bd115760c6460b8a8d189e2b4c27584710902118448a4c1797a22ba455d831900f614cc2f8858d0ab2075c5748abb0632298c0af841f032a0ac4106820f06b6039c4fb4ae7955a054c57481a717a22aec18c805914ee0774531841f182e077c553813b15cd305e0a98a77010e07545464ae797a2313c55d41a782a6069c4dbc08915a50f2e5318ae9094a127455d84370353107c48841a7955a054c5748ac7062a069c55381df14ee11040d4826383c6298a0d4caad02a62ba40ef8a7700b204040ec8a8d0cfa0f2c3e141a7955a054c574831500b204ec03d85310c0615242b1826303ba29dc2208237034e06a4005810684c72ab40a98ae9062a016409d807b0a62180c2b18a6304c629dc220823702be06a2131c153155a2ba418a805902760754546826308de2b9a131c07b0a5e18042b3826303e5054e64a8aad195e054c654868d027a016403d852f0a6618042f8859f0b1a078c66a8c171545054e6578aad1952054c0438089154607645434153955a32bc4db8ca915560b9413a8bd10d1a04f402c807b0a6617c42c68c4503b233e4626841f02a531165568aab19aa311452b4cfb89ee2b6a0a9c15314a933e65558a9f14b219f45404ca9827a016427b8ca919a7022456d4ca98d1a01ec29785330c0217c42cf858d17a22afc3468adb182f0f241e082ad064209d417382e2936f26dc60b81dd03c6) (q (ReplayFast.packedGroup 6 0x274e64a89b7937e04344f4455b992a27cc4e9810d81d6318206cc0051622076c06c8a071556045c00d810d08823402086cd0b01b3075c002810d01b22f440b1c2e51416006c08b40d9821a076c5888163109e045c048809b03aa26dc1e9835b1432288c2208a5b13e2273c0af820f01d603642a085e30ab6065420d8aca9447213c53889e9027e1a3250cc9fb14f6299c09f820f12ba30242a049b783aa00140dc85e70d1a257e27b8c3e8d1b045c04d8091109e2c4402e8315088229344df89e901d6083c06a85410bc614d403d80851439179e00281b9022e026c048884f14f62ba44ae805b0d1a15042f1853519a601ea0b1c0051416285c60b859e821b076c002810d07a60d6c0b182cd05ca006c13a8117142e280462e8319056616442e1855d03aa00146248a0282c704341e9835b07a20aa40ed849d094e058c4278aa482c70aa42c98005142e28045068961083e09ec0b182b313fe16440ac85c30aba0642086c1db000a0434172801b022e179a086c1db05522c442c9810d12be0754668805b1936119608b8091109e00140dc89fb19d2299c1078cd318d904360ed82a90b2600140dc8b110112043442781170122026c0ea8cd108ca016c03d85330be2163429f8d0512ba0d84613410d81120aa42c98005142e2804506841f02192586002899492bf0014507495d93f6277c3fe8a6692a727c44e7805b004a03ac60e4915827e27ec4f888d3888227a23fec20f18b5119600281b915d229dc53189f713ae016c0af820f01d611923fdca7b083e29322f3ca170b3f13dc509450f883a285216cc04f04c70ab40f9cc190a3506e609f814313ee213c509410d80ba143c67a4005800a021c0448a8703b204320a9ca571556129424e8437153e107c4ae410d800a02240438153150e2a8c55d8cae800b00140f381b9000901d61328ca2800b01d40028c7715b5036e6208a9080eb054c06d8075021a062c0f181f30096129424e87bb0ffa11840cf844108b61fec5e58bd1086d07ce03a800503be29ca086c1e700eb00145518075021a00141318153046e23f42758481189a2b6a03ac07503ba0014539410d83ca01d600281f301b601640dc807b0a5e14c429986010c0617c42b385490ab20b642cf8aa302a6001411b88fd18ca01d46398a6680eb00140f9805902a608dc086809117fe3124106807501c2339a2cfc00515460b6400281f300b206e403d85330be214fc2cf8a6714c2321a2cfc00503e601640dc80db04c6054c2cf407588c2117403a88fc8b3f13ac539848115b6167c20b845d15c5167e03d852f0c02159c1558c05041a055c64781ab035a07ba16cc0050372098c0a982d88b2b06ac0d6884685b3127425282a9086e13ac52f848115b6107c469895e83e704ec55141b9837200140a98abb154506e60028cec81b700141318a86800b054c254849d000a0c2c1878309136e179c65481e703722f446218aa114b6036c48a41b9861e0c2c18485e702a62a7c55a81e11576288a06dc22513e208dc10788c0800b098c0a984eb05b21204002818b01b611c43ff40db8b3e098c16c800503c6062c61780db03be29aa06dcbd11506054c22087fc800b098c27582d90902167c0a9805901b600140ee8961027601ec29985f10a7e06e423884f711fe254c11b8a7507a506e616c800503ba01640a9859f04c613ac24080db12c204ec03d85310c06152429786010a3604040dc400581b6098c27582d90902167c0a98a81000a04ec09c8a3b0279001616c80db04c613ac240859f02a601640028aab14ae25842388ce1082e211c60281ad1431001616c805900f614bc300856701b6098c275848102a6001423888ff00eb09440f9400585b2016403d852f0c02146c2cf80db0bce299c028805900f614c430185950a92054c01080050002000c01182d5021231bc4d782e7023206b403a496195562a7c536847117a22582643c4f714c531be02c807b0a6617c42ac81531096063c1068c8e837306e46434a81894a127455f843719c1036e13184eb05b212042cf815300b229fc5408a9118de04ec0ee807b14a214cc2f8853f198e0f4c1b6835b06ce036a16cc1e703ca167c16c813b027204f454f8a3b988627b216cc59f197a054c02c8cad153e295c5e881e1154229b403d815f0a6233c430184690a9216542358847035a06cc0d789a7147600fc039806f05ce046416c819f021532b602c807b0a62180c2a4852f0c02146c67b8cac997b098c02c84eb14fe04ec0f081e514d629440af8cf117831214234459f84c6054c252849d09d60aa465e84810b3e078c0c5843719c22b8c528841f11a7116c4ae459f84c613ac65e848102a633640ee8c6f0b3e04ec09e8aab07a60f442388ce106b60f545e0459f997a33640ee815304c613ac2408c6f00b201ec29785310c02180c2cf859519b62aac536847111a60c8c6678aa099b732f466c81dd00b201ec29886030a9214bc300859f0a36054c13184eb090231bc66d8cf7846e321a66dca7b08e20c9427b83d507a229da66cc26309d632f424082a902a60164252849d086e336403d813b1556338453f4cd985521274252843709d6120429785330c0217c428d858d0ab234141ad83d319b2336c670c47115c5336e1ad8a6719d20144001818f041a039a66cca7f1522331e27b8a8c997b079c0f28cbd0276) (ReplayFast.packedGroup 6 0x337457484ed00f1019e24e84a5086e019c03b8aa114ae2a7c5558849083e1104086c91102061da4614805480ef13b403b8acd09ee0434563407789da01dc086c3d107a60da41f54077846e01dc22084f7079501de24e84a5086e2afc57483a500ed01e61f4807915b5036604685070c0901e611b84f711f20f6c5194077846e13dc57688fa80cf000c252849d12ee26044c28993046e110447e8851188610dc0d48982800b3094001897914e2076c53d8315000a019c538400580f60014539406794f60c5429985f10b1a338c62183d314de0d6c13d87fb056500160418c0d1345000e00181e301b206c4001800500ce077c5014067800a280406c8bd114160b34033807900ee000c0dc818b18ba143462440d98006077c086884f000606e40c5806716221424220856080cf000c64a81e302c606c40b180d917a2000c0028a011416019c0c58319083e077c65a41638006078c001816303b22aca0b1c16300062c440dc8463031506e60f3800282c7000c0ef816300b60174538416396220364001810d03be079c12b818b00f614bc300851b136e110433e8a5a821b000c0ef81e712c103660ec8003800a000c5038117003634040028003177a03640998a2081b303640018005177a281c08b809b138e03ac5598c610a36180429e852f00ba024403d80d706260d6c1e98aa680070364002800317a204340ee81e502c601dc03c81b907a60b9417089b106b609d4173884f140a282c50b82ad141e16241bb824e82c72f440028163037e06c40f8424f88e20c8a0f8c005140a27846128a17010e0c6403d85330be216341728275055a0d6c1b083d3142506fe002884f140a309450b8087063201ec29985f10b1a0b9400d827519e504360018bd1000a043403b807903720f4c17289b106b609d413e884f1412282c014826300a1043606c800317a20b34002810d10a6282c52c8087109e045c04d8828821b0364001810d0363045c0c9c01b05c9043603382cd000a285c5028a0118ba0c640438d0f0a1a001e003819080cf2f4400281e105ca006c13e8117141228145058a01140600a404380510a3618042ab850f1891000e58881b1000607744b0884f122a06c400181dd12c2045c04d80d91566213c127806713e2273c538802501d6016c421807b19522b0a033c1b1000607744b0811701360364559884f00ba0434033807a821b2c440ee84650a5e180428d8193088204344df41938a5e180428d810d13bd000e12781b101b20aac42789b101b206c412782ab022e026c559884f14ea06c406c824f0556213c254849d044a156c0018067862a335a001ca4700ba045c04d80911566213c03d852f0a6618042f8851b0a7e25742ca80031932279c66689bc8007017403d85330be2156429786010ace149c0d68b1103e2212c22c8c8f180a064c167800302b2083c03389e5037e265a2cac9eb13861ff4528455b822e026c048884f0d1a2862155c005142e25845028a0d1416280402e8315055604fc0dc8c4313c10aae0438005162201ec29785330c0217c428d85670ab2156c4f0820f0556063c22c81570b29156e04380050ab600640d581ad03e211c4507455b81c2083465c818e849f06c406c8b11049e07744b0884f1566095c48a8961022e026c42782a90b26156c4a98a708ab7017403d852f0c02153428d8b11109e119408b809b022604644e98441133228cc282c265029d119646989fa84af2a0c53584411521093e0d880d904ae213c4d880d90362095c24e884f0552129c55c81b101b2095c4278ab3022e024404d82a90b26119403d85330be214fc51d81b101b2095c4278465022e024455982a90b2614142ad8a47035a093a232c4a7093a0aa41bc84a5086e017456689f1158e317c1b08662849f0aa424e84a5086e11944258847083e315412782aa8ab72a0c64489eb185a0174636450584ae2acc15485930a0a33442f3805b1515095e154849d094a10dc2c9800509d6285c5068a01083e156c24082571965156e02e8005140a021c622859e8363079451180d90362213c4d880d9144606c44278ab3022e026c0f080910eee0f4c1ad89cd149a279c4de8a5b00b603ac06b853d0a8218042f1851b0a6a156c03d49cd81b213ac5e0877707a60d6c06c8a230362213c55981170136078404884171422312402d815f0aba33c42e185230a86156c4f8820f01b9156e184855a8eef036451181b1109e2acc08b809b03c227345268c9913ce26f4531805b01d61ddc60e49cd81b2288c0d8884f1566045c04d81e1142227344eb8a60939b32dc234482993de20a44e649d782be016c20b8cf118920c4c2ae89f713ae170c10780eb187528464df882913d106c60028a05141a282c500808703620f4c1b6836713c2284409f8aac836300140f08a0302be017450280870372284c61e81b094470794511884f136203645598117013607842828a7594b629864f889cf1053083c0758828936304fc09a89e28a0b09ec188805d022e026c048884f00f614bc29885330c02180c2f8851b0a0a14fc2ac89b7136228ee4f389bd18d6332a4d8c11701360244427815f002200944d8820f17fd26de08b809b109e26da511c005141a079413d831101b20014502808714020784501815f14460f441ea83d306b600141568cff141d288e0028a0100ba06e45098cef1429)))) (q (q (ReplayFast.packedGroup 6 0x46300801089cb16042b844918b021512232c5cd0b95118e2e685c0886f17342d744158b9a1672209c5e90bbd10462f485d8881f17a42cd440d8bd217521a8c60906a10f2e2be85a486ef15f42c343598bc615421abc6030b050d56301855286a717bc24843518bd61242008c50100210b6e26584e285a7010c5e942d1896a103a159c4b706a50aae25a840c84cf12d420a4263896a104212bc4b50825093e25b8358846f12dc1aa420f896e0d420f8c4b706ad06fe25984e4837312cc27341b3899614420d8c003131906a6001898a834f000c4c441a3800625f20c5c00312e9058e001897282a7000c4b74149800625b209ec00312e104ee0018990822b03ec0a8410d986a158a06dc45505f901ee01e80be80df170c2bd405f8c02151a002c00500be01bc082405f800a000c06d80050006045402f810d03ba09c4002806f109e000c4be8c2312de25cc09f8265027625b404980e90006213c4b7805d022604640a7854f0aa217c42f1853f0a6a035c03d835b06260f4c4c6413b800625e44be84eb136625ac0e781b3046620c208ac06f13090436002884f09521274112805f04e208a206ac09301d20352085c01b054d0416001897e81b701bc4c040d9806e13b461c405f800a017c037c4ed00aa303400980370229017e5888003130a076c4c9844103aa25e2002c05f000a07740f2899480bf017c550800503ba29b40f28aab088228840018981181a036202fc05f04e200140ee84eb01b62a0c5128a7104ca08dc46f81e500de2b3206ec161030d036e002805f04e2036c0ee80dd021608dc0828054821713ac2408a6b14f62874539826508e208d4470410589da13ac01b8035185200ec30983050e821d14167873a81bb079400240db83ba000c4be81e501b901d615b837480c300ec02a405f83ae001602f8a0d000a281413889fd00c2281c58884a9093a036c18882d1141601d4621822481b7017408280db141d0416045813500f614bc30085671925036e2398a1480c3001402f8a0704e228144fe8265142627f40018971141a2c4427684eb141e0fa41ed892b059e246c606830280bf017c0028aa11526018413884ed095212741e883d307d60e641b48225045d01865108a7f154e0e9413884ed15460fa41ed82671255017e03084ed00be2abc03c8ac680df116c24088e080bf0014030806f19fa001403080db181a017a06dc27109da04ac06d8a3309ee28ba06dc26501b613dc4d5811d046a1ce206dcae9135e0e9408e874a80df294450f80db152213dc546806f027601644d2807f00f614cc2f8858d07a60d6c0d389eb1886311a06ec003132625e44b98441046e313a030c1e1000a01845388237150613b41388a2504ca01e446d84ed158e0f241e088d911ba0e5c1f3406f800630344be40678a6a01ea030c061149a08dc0028a5109da09c450d826511b60e9403c8a6280c3001403784ed04e20184033807987a233e41e9406782760164033823702be037429886030a92158c0d181ad18ae01e408c810b020e025c66f40dd81ba2a1c5148ad30116323206ec30900f6023c0468a1e80f300d4276849d09d6129c62b807302520bf404c82c1057a2152033c4ed07d229ac50e8a7714e609941d283db12550186002827109da12a424e84eb060604ac03083d107a60fac1b4822500cd018627581cf09da0fa406e823700f20e943a088e711f2236c41b80610292266a06ec4ed07d229ac4d18a1d14ee29cc175826507b6246a037c13b00b2000c4bb898912f225f4047830900f614d42f18579046e04ec00184ed12e601bc13283d107a632841f5820f06d225ba06ccaa3154213b427589a7060604ac175811d0ea101de01c805480cf13b427583030256036411b806701ba083c52f8a1b00ee268206ec9e313e601dc4cb40d994e6287452689a313d20bac08e820f0e6501e64d58a2f15a601de08e82eb0e7501be27683e9000621444c6898912e60f6c47c4067918e230416788bc80bf000c4c984f7131900160ea84a5093a00140ed8995027604e409e8aa114ae29b455589ed1886110421b8a9f02a6107c0828910800b3094276800503b62654033807700be2a84555844115ce0aa466a807880bf12a424e8225046e017c52d89f1159a057c04b820f118e13dc2308ac7032a0f4c2ae835b0b86150c06e405f846e12a424e822500be01bc47e84650882083c533406f80be305c1d28cdf041e298a02fc2371182231c16883a508ca1104169809714ce2ba40af83d306b6069c06e85410a7e178c2f8850b0aca152c00881a3020e008402f81ad023201bc4d7407780ce076c4ca849d0006129421b807713022a8452b8a9f1556107c220810d02a501de24e81db094a10dc033899509520014112823700ee296c4f88acd18be083c462407780ce076c4ca84a9093a00141128c25046e164c03b816314ce297c06c8a1a82c7057c10789ef13c627cc4fd8465083e02346554077893a129421b88c7118a110453382db157d019e0ed899509521274002822514da29344f48a7b041e019c60b8cc480cf129424e8a6f086e1fec11a88c4800b00140ed899500ce310c154807715423354555844100f32a9c51084ed07d22a8c1ed895480ef310c1548995184a01dc4af823718860aa40658315088223f41d28605145e180c298807b011a173a03bcc430552) (ReplayFast.packedGroup 6 0xb9c312861f00e518962ba89df00ba015c229844f0cee16442f0841505ea0a2c32f86190ce6118c1e0866a8aeb091c2ba461f802e0b8a30cc4f30b49183e1798621077a118a2eec62702ee187a231c2470aea016402e85dd0c66112c31785910bc2118c1d5862a8bbb016402e8453089e19dc2c885e108c60eac33545758cf2113c31842f38c42016402e85dd0aea0ef417983ab0cd117de18f83de85e717744ef84f30b7e103c17986710bee0faa2ccc2410476192a2bac6210bba183c33885dd13be0bcc2cc85750b87016402e85c30cd1183e31084f307ce17de2ee839d0cba0e841cb867b0c32199428ac9d70a2a2eb22eec9df09e6016402e8057048e092431a8453138e17742f085f7082a118c17982f5050e183c337828b0cda196c312820f064e0eb4333462586f6278c31286748cdb13cc1f44625887e25aa307c9c7077a277c123863508a6016402e80570bc2104c20a84630c1e0bcc17a83ab08b618941de84f3132619b44f183ea93cb0e741f5463589e6017402d845b088e178420984150c1e0bcc31683eb07d20e841de89930c6919be30e896d0cdd278e1d0866f05160e7c32d49e1848e18ca4efc2470c3e115431149d7816620c24e9c393041d273e2508510939b17dc5eb49c780ba016c22349c38032004c0c349bf895a10ca0cac58d09bd057e0af8194937b2e445cc844116fd26de1d882b293630f7419240c1806e0302487c3fd003d22ce459823b121d26be37b870902ee1be24cbc3b5132d24e61c08385070e24e24bac4bb07de25d426d4995932a136a4d5c52b0a0e05f24d3c3b703e1269624c849306f1146628c84f8934712ac0f849a1876e0cbc0f8499b897a13724ccc58d17ad1ff63fe8bd68ad30d542b44997889e13d24cac3510be510d61fa82d0886310d424f8430932712e427c45df88aa177a4c8c46507c1263622582aa819f07ec13940cd819e0334609498b899e089c0df498981660d224c2c3570519260e0748af89303260407780f5162d260658e80eb1651182630485c489fb13f429fc53f0c2125fe229826692fb0fd42194547889a151a4bcc32912ee2f945f049778166180a44cc5210b1e3394156436b86d6038a0acc1590321165e1dc820e8a8b0c842a285a285ab0c2417482d5051a16142cb42df84fa0b7a141c28309611d4e00a80be8e57090443d46b5882616fa342c6b50e561a1405987528e5702bc05a86d28d6b1ad439580b1113125d62fa85d1080d25ce101810317cd25c619784d5096115de1cf8576891b1234105496f87e2101a4b6c3b507d1176e1e0896d091612242ed844292db0f04346895292d712e426c496189e604ac094803d00e5257e1fa82aa92bb13541b7495588b614261f885090885254e1e083a6923711641f98442922b0a54150801e8217004c08549118b4e16cc1b148fb816220c2473c39b02dd237e1a988dd886e0d0a469c3bb060521561ce820e80eb134403a485387620e442e7485184aa2eca424c3f10811211e16783a690870e2c5f5483186520e041a245ff89e604aa2c9c3110b250846108860c8a2f137428b85fe83730f041d4416f899a06e20b6c16d02de12c2414c05d0626139a0ddc1bb00e51ff630385f28ff70fc45db4779976a136a3bbc4770b1b144c2fd42b186161634158476980460bac032474b80860312083c139012e041a2a5c0310a951d161fd84d3096104360f7810d18f90c6618c8419055d1a3623186110b7e104c22d8443090e13e233ec1c900e5198e1dd806d025d19463ce879f087e1e5a320c6030786169c304cbaf09f118161be85c88c070ca41be83448be30ca42f844ff87de13fa300c37d0bf30f0c56283e108ca18422f8c37d158a0d142d5860c8bdf0ec410740c9899e06fa061c0c90026030a2f6c45b09f517ae25582aa8a13101c28485dc8bd30f041f045e78b521744203848b06850ebe1e483ae8bc70ca42d483428bbf01b418345d989aa0de22eac29d046f0cbc11b45d3853a093a2e7c32f05651736320823b0ca1111e22d84468b970a745ea45c387820eaa2e0c05900ba06841958bf10b7916d605e81f08b5f0fe41fb801e8b4b0e741f2459f83f61202179c05d00ae0bca2c8c05d00b616422cec5f70bb90bce18f82f28b3716f42fb84dc8b230fc422441a186560eb2003c591189606840038c50862b017418a84e68b2b0104038459384f60abc2c6c1f300a1162604380508b0f0ed40974583806a01c22c0c0a1021d0c1622a83048847006c04e809f0572108c21384b08afb0ffc258457b876e12dc27a4579877213d2286c3b305f9063e28685bd074d01360ac804d0ef2063a2b8c30d09cd159e01182ef009e159664080648ac7010c5e74561802601522aec393065e15da2adc277055915660c8800f055d155e17780648aab0f740a84553896613d22a8c4e71821152e1a080b88a93072c27a4547876e13d20c4c1650311151628f80508a8709dc1574541853611445ee82aa8a7f11941ef402d810200b40db853d80ae30da29dc089064114d61868c908a6712cc5e2453180862f3206ac13301a914be0998cc88007000c428410780b2041a0d2c05b0349042602c810880c7015c03142d780ba0b5a16ac05d05a9019602b80648a1f0c7c178450d8bf217b2285c5f90b6914262fc85d28a0f17c42aa45018be214ea273c6011975)) (q (ReplayFast.packedGroup 6 0xbc2ab41938326278a480c2e307ee09f412b4839848e20e2456c8ad0476240257acb0f163e2bd40778b189627024c06b4b0f95fe2bec07a8b2a95ff03a40758afe834b11040d24b0b81c6088a576c4a709e913de5c28b9509ee2e5a467c4d314ee12c2129c253119d235e11e87c69103220411d88d695d3088c573c0a509611d0e26a874294ef081453b4839847620e253bc207003d23e611d88f8928f079c00248e3897229da28cc4b90a31233e4718255119d241e1e189468cb7196c4834ae589d22b8e26782288f670ee45d5801f01760aca3c5c78b047209043c4478b8f661e2a469c06d11a52b6e1c488be8db71b6c37283c90db927a602280c49197232c120823910f9232e4f4888884a7094c12888ca813b027404f84b0860b0eec1824ad38462087a3d9c23b0f6518363068992959b0ed427a4acb870e1b5a4a8c9430dea0e044a8450b89920cb416783c91246142c1d340e181c20dd24f7c2c913de0152563c3b507d511260ce82cd08912b0e1188222957f0fc42214781848e1e02491c3c91245289619583291289210651288409577134c2174923865a2f7a46fc4c311bd226e44d8922899b0ed467c4399899a0e642884ab9899e27ca55ac4c106c613e244dc24111352ace26589f2955f091c3c14a87865a2a1a556c3b905652aae26884b1121f0fec48745b7889a0a6417e43638b6e0d8a553c43f0c1a28823b9c241048e1dca552c08f10952a8e1c985ce9543318c1904a939526137a54fc4d915272ed44244a91871a0dfc36e4a878992034c5434a8d899207f41a94a87950e0ea2512c2411449210642088868c13130422d860907c12a2e1e083c312891b6e1e083c30db511161f884449083091c4204a878a160d8a541c28105c91ad635a844285e30b3c17848e78452239a540c3d106e529fe094812b14f700f406249118652244253bcbb109b929d605280e494e70ad42164a718a162ea219ac335096129be22d8a1894db16f42d58c7e94d70cb41df8be094cf0a841314a6382e60a1c133442188b6130c27c44118bf610442104a6187ea295a52fc1010251210e0598842949b1344526497183ca25c252dc2b7059129661fa826294af0adc4b84a518896099a526c2b70865291e20785ac94772f6426e4a33863e116c23a459b859e166a0dcc32b037128be5cf8b5b07b62e92516c3c312f128a61e183c111411a36167868c84871e2c121876e9447288c3598387114528964168243110d288e1c783830d5d288622d899293a70cbc1dc89d28bb70b3c2ed4a1f87860e0c29f8992943b0cbc4e94a1b8792264a50cc77717ad250622889408d1b0cb41e4868d074d0eb608083ac8b930df42e44a1787862fe2285c50b0b79285626e85fd08ca0f041ef477b82ee1dea509c4d307fa12c2508c3c907822532507c047008607c246ec44d08f9167e227859e8ef31de44b745d791ba175a1a2c0b30689283614585e69417124c24b842c941320841258722898f0f0c27c435183fa131c1a84a0787da05cc1684a05899a1442501c4d1056e0dba4f9c3a10a210a0e25d89f285030a041414a0187e6118422149fd848e1c4a4fdc915055527de22b847e93e710ec26d45c9878617224f8c28b170527be161803b059127b61db82a30b69238611d88e093d708e443949e98476238a4f3c24111b708ec46d49e38e96045c09649e183fa082a4efc29b0ae927360598bfc938f08c451c49958036005c0624727847e1c9a4bac3f3097626522cdc4b90712166c42a460d939a18324b8c4d1085925ae255849f06dd250614d895e8e9b0a1c4af448f891e0d122dccba90b72180a122c74d048924fe1248756927b17d426d491b8bea137a482c3f51209179660585e508e9226644c8940920b132c216474d849209043a6489988ba24f243cc45b08c224fa319c45b0c65215619589528e870cdc2584739865606842dc83428bb30cdc06f85d88e5b179c2fa471f808e061a366c0b117f919ee00b81868cf307ec242467797f60d22318c6310476090446b463190de08e4440462b8c6218aa122c72f048a221a2efc1fb0bbd19ce05980b50d0518be12487548c4f17d426c459d8c5e189a223c59d088d19be43d823f0e5d19b604d80c68cd70e0c366465f94622b941ed8ad48cb71184482464b8c96092411d87428c9721d411f87288c83190411d82490e7918b631683d707ba28b2320c723047e21ba31ac413123518ce23088b48c630924629462f8482092411d87388c4f189c12282390e3918b651583db15b918ae43c823f0e59189e38f823f10d515161c4838b0d7114f604485448103020429e4625887625d230fc08911310b5613c82d4822b021408a460f89821902158c0890561176e22d85da8bc312dc4b845578106155a1d7c32d075d177e22684848acf020c2b34535811a14d22eec3b110a915d61dd85de88c702841b5441584a62fba179c0a101c1070617986210aea118c30785dd13c2015c02d805d161e277c22981c10cee2c2c2c885e1082a0bd42028b128bbb118c307805700ba113c22586210bba060c58545dd8896113c2ee460f8c42333c4ef454987e61122231c62105e6183c30f84f307d215d42a4824708c618b41e0862a8a93277c27984ef09d6017402b805b08a6113c2a481c30cee2d8c2c885e1082a0bd42028b808c3f1884179860f13be) (q (ReplayFast.packedGroup 6 0x2c5e0f0842e8e7f092411d873e8a8f12dc2a3407f826201fa2d0c08d0b41131e26084c6962b0e745634aff8616156a286c44d0a192be603e8c9c928f07ec5cf45d58726175240cc32f103110ce24e84a508d210cc5e8894695d3081c57449238982248a076c0ed15fd284e1d98cf88d630814509453780862fca03fc07f0d6104e609c8cc2827f04fc29b4af3817a02ec487429b88a20a6c17e45e785160e242f3472d8e5a137a27ec3c309f924162278578899715dc25084e28407034c1014255899624140f2897c84230d6c1e7420384aa080c1084ae387ea25f40f2842c94bf065c0b847778eee136a1d4c32b17d60ea40568a5e956b0ec44f24969856e1344197836e87cf0ed41f3496789d22b8c288496592ca259c230896892cb116c22e896481c30dd404c80e095232d4459780ef16010dde017828d06ee0192545c383153d299e414842e93230da4050498d84761f1246bc23b0f7d1e1646b878482cf0c2c0b3407980f20ed41e84957922a26323a9c72907fe2f8c3a940078616001a222c45b0889253616e82c4815302a45b14939825600f40944071807a01c2388c44f0e21184626084c7156a183c30880e91321123618f8474881317442b7848d081119e6227867892670a2c203492f8546269a3f6c3f514cd1d5e15b897c8e53006c00b80be8dc702c405987288dab1b5405880b30e5d1b563ab80af113919ae49c866b071a0e3c49746d18fda1b52335c939129a24e41c5893281f32a2c4ab40f38cd61bc436c837d0dc503ae07580f3162e03e457c40f381e603b4579466b8cd62a44368466b871219aa573c45304ad28f624f84a10b9526c611d8896933b09344714875847a21d2469c45511a520a6256849f043d15c604685708ab30c2c20e83250b46312c63a85588a870c2c2a1442b826e20a2054c54f0a3e2582053c0a70152109421584b092c3021407d804e9043028c573471380b63142192c08f08e60c92388c44d12c11aa607980f901f62c52352ca43147a0bbc4ce467f8cfe1a9438980b30e211a9605780b1104119fe354867f016a1a921d3c32d074d037625a80dc8b430c2c4d8417b98fa08ec0bd40c7807a031a220c041096a12dc5c542d785d22b4422085a119620b5a5d8cc150b452e2e13e8bb0938f12cc4e34ad185d22e2a542c79904761f024e2c4b3046227124dfc089064a3304027495598c60c8a49ec31f07c517ae14e85eb0bb91ad614e8a1c8ba70ec41ce85d2874f0b3c35a83a68ef711545dc46e7894612b4216408180460202369c4cf09c51af625189be8d670cbc1c883748d6304740a84303860e0c0c14382cd12a91ab614c83068d4701c40e84685851625ba043c089010e2a122a2c1d7085d0cf63bd8800846b1a8c11a80f7146108d611a84b30d7208ec35e42358d460dec25984b70d0a1ab42a286b3067a2b4435883bd17ae1ff42fa85bb0d5608d41d44685896e1a4c3518341067a24f4351837b015a13c425a84b70d0a1b4c19e83890dd22f5c2fa85bb15a20ef43738bb594be0ea2568c4f107c924f625c8b811279289e1bd862d144e0f641ee8ad097630bdc15349358112325a3fbc4ef17851b5649a838f0da91fb61c4838d0dd51d663ac80b30e611e7e1c4838d0ddd1a8e35184b3096e1a543ef838d0fed1a8e25a87ed0d460e3434d843f08761a845d8869c8d471fb4259879f01661a8a5d8c493092e2ec23f6c4b5092e124c25984b70fca1fb421f843b0fd61f9c5d8c2b708ce10b2112c4d304492ea60f5819c8af312dc2bc4627813a007a2f3c5e70c4d1d0e22982d08ad31d0c00f41af810e056c01381af03de15a40bd49938782264a562c4bd077e2f6a1b1c32909822b141e1837d06c52a961dc8aa490a700d4039484789721de240cc85307620e4440ac045041d204e1968846901f0ee40f84539826a023429c48099012203c40c843910292036407879f02ee1e12404c813101a10f44044813887610fc4094ba5803202fa084c09d017d025e04b81088aab04cc077814e8a5b044c09e410d82b606bc086437786ee14b213fc08d0aa9028605080e2801f00dc062400984fe0ae2003c007055e00240078c0487bf0c6c18783de973f113c0e644f988be0f1427c4b97813203925c5c30906452e1625d846109f1286622e843d10a109b65d98a19049a09b2552cbab041d050e186814315491036047830d109506761f8840d0826067420449e388b6278c13881eb143117962f28442948f171c30583df08da13e2287c37d0a1e291c5c145e386fe178a20fc41f08362e2a5c0c5d10b52102c104834696ff0c446154b6387b204dc08a4b5b86820a32589c29d08a6257a108c4c104222b124d1c4c1177d053e042814f18ce013a30fc29d1319145e0fe8517042506762228173033a07322f1cbf50bc617d2136c1eb04d916de22989a304ad14be14e895e85b303a416c430580da0c12180c3b70b6d05fe229817e85ff0c0427982fe85b304cc589416781de187c0b3852f001a000416c486790ce231a581c32d02060ea2075cb23160603ac59b474394ee1d0a594c3f7052e0aaa57ec4d30865284611d87a082ff0fe40bf82d092b304bc095809b0e95241e508890712b10cd626a833494db29b442a49838f260b3c3c6498193022bf44c18af2963f112c16848d98476236258ecc790255278e1268bb28aaf) (ReplayFast.packedGroup 6 0x6060c087df070e1a4a0c0c37f071a1a5204ec4d30fa203544af8047096a0a541fa809d00ee0a1c4a0818103520b8c15d8005042e25f20c0c8cf064e2fd42fa85a9068603ae3c780a784761eda052c95f008e0fd426984b503020fe455d897d08660adc053409d81aa257c14a87d1008e29dc269807707ea12d419a891504420dec08288cf032e027405280eb0d260dfc34a42218fa203544af8047066a245403b80d512be035414a828709a6088424181a8844329dc06a83f509a612d44678197013a02941108981049a1a4c34b869518fe0f2430385a6866b257c14a804714ee0fd43e7419787ea134c25a82b7066a065c4be409f813e27a23e8c0d507ea1d0c1e947cf89a6065c55d81e7043d0ce63cc843d0f390a8619c87d08123205404882a08dcf13cc15546b38d3a10f43504339887a1f3a150c263087a2a12131c98d0f39024606a80910a5e089622983d28123035413182a100aa035425a83f50d66098c150829514ee079426b83a303520244269842f014f134c0f388210449024606a84b504c60a841fa82950d66079426b83a30352233c16484d3041a065c00f80a70122027405286e70462098419c426381aa1acc1fa84d704c60e8c03b82ca8d67134c15b8ae286730f3c19c8b59169e2c9c5a38b07023631a2241c2bb15c50f9e1f383d2854b004c1528483165212d415584ab094a127c35948198176203a3e5c7cb04821e5240ac5b501a9202e441823910e11dc60eb81cc8dcf0f3c07586db1729189e46c88828b6b112c5e1455f84921c2a27bc4d5065e04a2241c26705a20a942d7443185261eca1f3c44f03ee121206ac3e701aa1efc21d8a84830b007400b818487cf10941f342b3848e0aca06ac3e701aa109633c83d3856608ec1d2c2470ee10ace3c4823d0edd088e1c783830d2904a625b84b109da0aca06ac3e708ce0f9c06a81d90905035626b80d5044608c426983a50dce10b411080a10b3a0ee45798128874b0f9c26b8231074a31ec06a8197056a109426984d7044608c41e9859c87f712dc5d588ce849f0a7c1658037049d0f4e25b83b90b6a12c41108bab014224e21d2c4d314cd088e197839314062ad41e8421d87920f0c47c41e595de1f7c1c187e282bf08e443740d581aa0f4c1e840d588620f4c26b80f3074608c40af81e509a62a6454b83e70446065c5c98b9508d6083421682b509ee087459b8b530a6a168c61880d51646027431389e90595088e21289ee82bf0f4c26b8431074608c40798b9315322a5c5ca83e709a6105c235820d16ea088c5748b6316fa057c2af83cb0a6a2d4a111cb9509a612b41fd822301422d3417280e3171e02641d288a30db62c8c05987e086730ce457a86da8ff331c43cd46bd981a074223ec4ef090910c60cc82b70d7a2bf44b5837b09ae08c42698431043e115c4ce43d387ce119c1f3847d09e60fa41e987f3856e0e5c4f741cf839a2b2c0e747cd81be02fa379c81505651bbe25c8a148d6714dc0f8469b8526007a1f3c3e7087e1f1426b87cc8b6b0ee42578a77053e16d228cc51912960e1c3774519871e0e0c37043e789ae202428c83e709aa0adc25c869b0762287440c86b30526037c00f890f17451a6e3fc869b0de61b343f246f389ae20241f382b70a320e5c384869b076a1bcc3f28a1d154620641498af317461eca379c4b90ff2135c3f943e7973a0f9c4a784bd0a320ed437988b11616279449d47f3939a19421f3c7f3097a146434d8ba7175a1f942f9839d175e0f9c1de8a2110152e9e26b869b0ca227343fc45198a3220025d1c19715f9146628c8c8311612c2e4e6895a948f0f0c41885a9148d1f3611d86508f7f1efc11c87cc8ad302ec2b445198ff21a6c1c784b9078214642368a3a95d32ba45854ba187860e0c28c4b9d89ae194435cc2490e110f961d883e487230e4435c43e587220f92137c27303b209ba555c06d077604aa506c45b14190eb61dd83ac8baf0e0c2eb49a3865e2aaa38fc1650e3d0bce17981288baf0efc4d142d585aa11d2244c48b1265101e14585e7090e12242eb840692370e3448d43ad80da0c1409682cd07592e2e22a806d03a128362898ba908ed142616785089237283448d4abb832e2aea5afc09901c5208641080e296bb09dc146440d881a11d2562c383158928a61d883ea91530e045c1484d983e146c2c442ad86160ab23adc34f13d110461f784108e370dfc5c145cb8e360924416410387920f04081875a88870ee412743f7888611d214bc49f09420e7c2e5425787ee213414b825687f30fe40b082d0867b0cf43ca48a39452228c4544b5796ba0f745d0442b97462e745af8ba707b610aa335c39d0762093a2b4cbab03e10cd619a856881e719ac0794a8b897a2a2a053c2b5014e007a0c3c29d030d2496492824111392bbe1bf83890fe12b2e01f818693f708fc11d873092c70dfc565442b861202342158ca491470f24451444385d2110a1ecc3d916ae0f5c5174627806e189a1ecc3d9145d1a2636a8689016a1ada4a1c31f08f51d661c48bea8db30e4c06140f181e22bba055c0df01551aae0bf89fa8d031b6434086aa8db302bc058886e8d730cbc2f7468b8d161d6405880af113d1a2e36c868b016a1ae235dc9630716250a340c6bb0e7a02cc34046bb816a02bc35d466f8cde1d1e11d82490e8d2d8e25684a303ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1162297c7b70f7a179c3da445988b20b3c18f85e48a33231c46188bd0672231228bc7a9063e1e8a1c3c7c50f7a1f0c3e083390f69088e11187f1070e1a620f1c1d703c609c228ac5af12ad143e4a483870dd9137626e812e8a1316b4167863489f32b6c46144dd8082123a256c4f912a1123e039812e891321e444c4285895e0a1223cc4390de9106e16e82c2827b1aec37a4133826204cc09e884f02a5106620c841b083a2e3220ccb6f08322dea142c4ad050911265c68b7b083a2e6221ec745121e233a203c48917010ec618f848d127a17dc23d83df026e292a0a2cbeb18fe02b40a2433387e21de41998848875b236c442439787621ad21c6c28b0a110d9605e80bb0b5d06764fb819c8287050c23a43438d121b5436b433988b21232199c173050e0792182c3f306a10bce25f851685af0e242034167810a059a04fc34d013d0a9e27581d183a607540e842a589da00d401b812e85430c2416b4273876e1ab210bc1370ae1084e5cb82f283cb2e2c224830483531fec3cd4181808a0a9a0bfcbd7141a17ea024c069009104260b98a9e814b0dec1f580f2800f0f9c00383d302fe114c0c081090672084c0f287b1097e02940d486a083cb0ce4048843d0f5a12fc3f386b3035302cc1c681a914c60792109c29d07722ca41528569003d079610987b1014a07943504213812210f43d686b30fce079625f838d0ced06061f3809107a6001c34b8b1309ae06042298109042607944af8287042e1f4419980d581aa227210bc4d70122001c0c083d30d2e114c08482131282257c1438b1301d609cc11d87c30f7a1ed43dc82170f7509ce3c8879b0f2a1e343c98217859e143a109cb15045a09ca0c0c00707ce084c1218453054217ac4af8697050e060449285e30f9d060604884b9030213742fa85f30b5216cc10b87a50d261f7c49187e08427024400383e70486114c1508b130d2e257c10989250fa21464143833397f60d0a109c0070122135c11782430f962504589869703ca0e8c07c831f172503e63c682410f91001e1f3800701f2042426b8b150fd619443508ac70a2a0e5c3fa400787ce001c3d880070665051614383ac800f0f9c26b880907ce135c084865103fa03e43508807071e2eec2f985b3028a1fd45358006828b2eec2fa85a9097e02443b887eb091e210c4ad40f989ae0f9c328843f11ad001e25f84dd0be615cc20b894501a6084c07c84dd0bfa11942f985b314760f841b2808d028a001a1bac37511c2221a1bac2390e550cce21f80910f55060621e83e703021fcc34e80a484e70ed44a08273066610d43f6867d0b0e04ac04d80c4866725641ba82f5838a01ca127c0e5172e0ccc4db4121872625a2084c3e70a5e0ce4297879b08f20f9c26b865112820fd437c810904961e3c3c6876f0d2e114c3c8895f06fe0a1c38d87930b5a0b3c207873902420bd2084c4b5073a0ec42e98c01147a093c084452f87ce0924297870f087a1c2a297c24908f20f9c30d839d0762093c2af852f0e11186e20b824704920f9c2af87090dee1a5c229874c8abf10fc387452f873a12dc2e983f5180228f408444f992c624c41c686e088f30f9c23c84f90a5e0ce458986aa8a5f1d9c27cc815087a157c23c881509f22504589852f09e61ad412482470eea1c5c18f871489f32054124843f0e1111e61f3874708f20f9c26b84f90c3611e43cd88150f2a1e3418f869710321e4230dc4790ecd13e64a08650892b1e541c4878e88f30f9c3a384790492205421f89410e1111e61f387470492205421f84790e121a5c0f244798122205412482470df612fc12084dd0bea17ec2f985fd0b52144c5d78465092a11e4229895f0e021a5c1438b830e0511e630d87750e321c5c18f85f7127a04dc27c845b08f1125612382490482205421f874f0ec60c7c24a482b849227f238ac249048e1c5438c88190e0d1d3612487010e061c2c3a685e28f6302443d84821914a0e1c35b473784921cda3a3c3390e8e10f42af474787ce1d1c19c476787ce187626b8650892b12fc26e85f30bfa11945d785fb0a260924383861d0ece28ec27c83e308b60f1c23cc49508f1206622d8a1e902b0f9c3374343944a0d0a3e7c7cf12511f4625e84bf11a11ae61d886b88d2f0adc1fa89710d2d1f3e12088a48f3f0e4c11b4379853a29421b9c37305760de230fc44b0772187c14e82a5095620642d7477397a20b1a34ec38d0d391aae35586f88ee30ee435c47578eae08f411d881a8eaf20bc12388568d73134415b8393065e038455146ab849608fc40e469789a21d5a159c2b30dee09243b7457b88aa15ea34acaaf032d181e434823b119117fe25b89a28b97092437d43498b960d24125872e891f02cc1c684dd035217d420285a91311120e35c87968867026c2ff43f983ba1dc2150c2a10671090e3b9824286eb00fc021812e854309041504349848e172a19ac82b047a21da112c247047620f2110c79f126e0e3c36b409d91221e6c16788aa8123024455a809c842f31fc34b88a90fdd065e416823d10f5035611d88f6813b205406a809d06720294359838d016612e426e85f50b5206a40b98197044a099a0d4c4dd0bea16a42b7848f0415065e1438348814b1f9c21e87ea813b035411287d101aa0fd4269881512be011c14a8a77014a1aac04e837b03020adc19b80df06e9) (ReplayFast.packedGroup 6 0xc5e5b7831716ed1226404813a88ef0e7c41d43878bd22fb45f540ab840e02aa17ac57511a60a1c1668a6c834f180c5f682f482ef1e0c0bb879c8317058c0d3818b070e06c2140c28105c511861c983fd089702f414f880e886b12ac2578ae8886327ec43e82490e910a8e0b686a280930a8c024442192de1e6a203c3c916050cde319879a81570cdc05543fd88622a921fcc3470f150fde606877287b30a6417f4335866a14da1d3c66300da0eec095809b08aa27a4183434789ae0d1a1c3c3db06790d1e116826e866b007433d42a782e60a9a15ac4d7080219420d4c78b000e06a2142c2b505090a961d989e483530acc5eb85fb035211543158a0d0cde06a422a819c83731cbc455889d115e0e243ac81b9023617a20d4c007054a06a419a84bf035605cc5db824907e21d4219ac2490e650a963c681a9800e0a9412481ab02e612e40d442a795261e6a152c4b9035605cc0038bd7176e17d424583f10ba215bc2dd879b0e6a102c4f08259050e02b43aa879f0cd61d7c3ae8765158a0ba44a9429780e207420d5c0330b39067e1e483a6823f0a2c1a340d987fa0cd201dc29709c500e602a82a5181a00e400a82a7006e13b4253803b03e226ec33f81ab146a28fc00b84eb060e0b8c520899f05da03644ff811f0ea2067c39d4349870a291a150c2790541089626084fc83ff04643404143877a0f6204fc1fd03fe1e82019c00700660f4c0d68261013e08941c383490762098c0a18bd70bf6144c1f9ca3316210ec611d87bc8693320c1d88bd70bf6144c11d8348876308ec4744387870e2c541128bd70bea00cc1e981ad04c20ec41f9825902850fce3f489e30fd50ec61128033013e08ec48689e3121508961c383d3089e07ec112890505c2001412689f7176508961f9838707a600cc11284b907610fce019809f11ad0ec611d852e870f0de40194383909223b20a1cbd70be62ebc2fd851309721f6c3ec86230bda29bc553845b028509662e8825886f309241b2c23b0df90ce611d87b485ab143c1c1838f0dbd00ce003836517ae17d42fd85d11816144c1c383390f3625bc424803306f20cec1d8888f11222a9c22d83c105aa2afa1d8cbd70bea17444b78c0b07e217ec28983b10f390de65eb85f50ba217ec28983f30f190ce61c383d306ca0de45eb85f50b7617441da83f706721e6c4b789e3050e0e442d288a5077a204c26c43f7870e16dc448433997ae17d42e8879b0d0a0ce21c3c3d3070e0d921fac9f7132508960fd822504e10fce34283f31466225a0cec1fb03390fce45782d711390de65eb85fb0a2617d42e883870f360fc44b78379181619bc1d8c45b07ed0e1e0fd844f17ae17ec0ce879a86f31c8411f886c86cb001c1e9809f0cf216dc4584349920628cc485429594661e6a136c77d087e1e0a12cc28b080d092e145840a844b09341d841eb83ce09c20cac67f049626ba04fc1eb013e135c12c874308a608c41fc826d032a20a20f5c09f048506560ec81cc813f09641a4819507ea29643f684350e8613cc275829507ea12d4467809f091d06561a481eb053a0d940f5829d0692274c1bc8007162a088c0ca41eb84b209741a483d308a6089413881fb03d6001c210827107a6114c0038349044a07ec26f85fb0a2607ac1c3847707e608ec47589430cb50fce537879a870f137c2f98baf0bf6144c2fa85bb07e622dc1c3823b0b5e22ba112c4b5044a2b321d8c3b112d9108625c86d1044211743bb43f3891211dc06a43b1877a1ff21a4c2b3069207ec003862b13c619ba1a4c25904ba09c20d7c2470d4d06560ca81ae8673157c3cd4335840a297a136c1dd0e86077c4144225920200120d7c2250d2904360d7823b0219096612c8007066a09b41bc8b1510ce181c19c823b117a230c4cc8a32867316cc1a4426d866a108419c845304da001c1d884f9086a08ec1f943b1866a001c136842110ce181c12c878b04c2046426f8349076217ec11d82870a26296428c43b189be17d42fd85fd0b52144c2328349047622fc45e88c30c8a0ec21a4c85b0692218a210c78b0cf20ce63ab833584da0f4c19c837906690e1e48988ff121211844c9433588a60cd413143398f160f4c136845306720cd600384bf09b617ec289846b086a0cd219cc6790fd6205c3ed87ff0b36201a19aca8514320e1a112c3350476091c41c8225107e0ce441943358f3610842be8339066909b612c84b5076a163422580070f16174c557826d0f01174e3cd826d0f391636229858d09e916de4f1879a86cb0ee457383650b6d112e22582588b670ee435a8a228b5f027442a88aa8b1b12943a1457d903e08f44364573904a08f4439455f93c6227226cc9e31155112e22584b5159a129458f442190ea209a1a4c4b909b2163451942598b6a09642b9855f04b20d2449f889c869309643ce825904921db439781fd000e0d242298761065625d421a876a84b3096437d82490f0d096612c82490abe1c0412c84bf049210843af89cd0d0d1086003878b04db135c22d822d04d91036229843484b31e2c3cd8007097e136c2f98baf0bf6144c13086210df2092c2f6842114de116c12c840c8ae71cdc43443b193120ec22b8c6f90ad308fc3c443f390c621a442d88650f360fcc430455f853a25fc15944599056282217ac385142d05960b2857c807f00fc17a43f387e6)) (q (ReplayFast.packedGroup 6 0x2d2c03d8b01006e02fa03dcb5100be2db404b8b75005e00041ea80f7015214841ac807f00f62c32063c0c71619035e02f8097005e000408885ef018502a6014896080e3025c02f82a918660b1202fc05f012e30cc164405f8a1e01c4586805f011303dc57c852106b200bc00083d5021e2d2c03f8b5080e303dc5b982bd160202245d880a880bf00bc00083d500be2c34038800916e502a60178b7300e200041ea808900c9002607b82bd16020224004405f81362d2c15e8b0116e6017c08e8b50812f0004017832480fb00bc00083d501ee025c49a8cc10a7500be0178b0d16a204945a58131023200041ea80f716e602340a8854f0a3e30cc2ba406585ce0bdc2b78320805f30cc0178b6d02322c045b9805f804603dc025c04b00a70b9c175853e805f04642c0802f01ee0dac025caf900fa1592000cb730002017c0a78b74800330cc5b98b5100962db40228b010002014c0b78b0c80a7023407b807100130b9c17b8b7106122ec4190400196022dcc5a8800116ee012c5b6805f16ea03dc08c8053161a04945a5813104fe00241088b2e80a7023407b802315f2147429480650ed20b9c29f400980022ddc02f8bc9059100060048001165e026402583768003059c08c8b7300be2dd407b814106be085c58080531842035c5a880010151085e02f8b7506be032c5b983d7077a012c5b680f7042d059e0b38b50842f0af41b886dc80a703dc044851b00a505be00480f70cda1464341416796e60234186805f16ea0f5c0258b6d01ee30cc580816706420b9c2ca8b0d00ae2be410b851a82cf023407b8bb080970dac02f828700960b2a067cb0101ee305202fcb7306d6017c13a409785ce0bbc0388b0c80bf03dc0b38b6d126a14941e5852106b2146c02f8c2100962d440468009015a295408c8567161a04940938b4b00b204c40a883db16ee14bc5af83a3165e033c09c809702de1b5c56885b882cf2d440b38221165d059e15d8b6f05822c040b3835b06c20f3c5bb42758012030a0b7c08d01ee2c0449a851b0a420d640a8831d09cd033e3888552801313e4004816f019e09d414e8b7916ea2dcc07b82c314b62d441ee86e90dd610ec37842c38012033c030827485231b1c365843b0d9109d65ba8b7301ee2db416182dd16e20ba4362814f87ba2d42067c55d09f100265b9833b069e0d2c5b68393019e0b9c004836a820f10ec23c400981ee294c52a8089005224d428e852506ae0f2c5ae828d05222dbc13a827916e22de40048323080a2dec5b08423084e14da067c107069e2db45b980f707261b0c36e82ef063e2c34370803d00e6033c35f82410d5d041e1a78b6d16e60cec07b84fd16de09dc0838c33160200a429a8934820f0d3c5b682ef161a00f40388b51023204945a5810700aa2c02083c13106b603dc0148935029e146c02f8b5f165e08e408344fd873e0d3c5b68b790ac20ba427e456181ee001c3654535930a147227cc0f7079e1b6c5bb439d87f2241a1bbc9e916d90c961ce80c281ef03dc5a8422181321d6a09ec221027903ee041895500c903de07d8b0101ee2cbc0748324862f0bbc1bb40f796f213e407d8b0101ee0c5c5b940f781f62c045ba80f7064b30cc590431781420d6c23182c113222dbc5b68b77062e2bfc1ed8c4b0b460c9429a8b6908da076c5bd44f981f62c0427c8b2101ee2dd408dc56105822db45a58b210236322c5bb82bf16e60c5c04683db0b1a303458644f981f60dae6198b0081f7012c07a80fb15222c845ba809906d613e22c0c2ef16e5156e28e805089f3160402580fb16ea13e407a8b2115220264071855b161a0e4c53d455b96960c5c5b7811d0132038c1ad855a8b03012c07d8b7509f20c5c07a8b21152226cc586858b023216022c5cb6f01420d6c04c855b8eb62db42ad858b0a52155c5b9458d85de2a842ab457d857e2dba2bacc9f160114be1b3852f16dd15be1848b708abf294c52a84f48a8f0d6c57f453f85be2dc2297c35b06d2059c59744f996a213e45804323861e0c8a28cc11d1695143e15e8b0089fb0b745b844f9952203d41b48b5f164113764ed89d909e90c0e0368302809b03d402644d98e021e3c0578692826704cc0b144d1828e0c02263c809173112ee1fc868a88cf0fe41294411878614fc2634283897610441414435802a2e921c3c4d7045702441a3822a864711b419142118a9e30c41088138869b060c4068a48866b001c5d9418f865a0f240c7430187160e1a12ac95f0576095216ac173006504ae097812b0136003a09dc00707f2134c09d41f1808e01040e8419987721374221413b8602113c0cc813b077212dc16a84df0bea174419a828715da07c219ac40b12de05cc3cd803318e10b5622783b9096e0dec55684430b9e129c1438acd108e0b52180c13b0802060c01982428333100409d8199069a1e2c2338300833304ec1fc83b90802135c19a820f094e06640198905030506661dc820f065e129c25b8231033210d219ac0bb017a0fe425b834b08ce31ec3588af314e6007a180c0bb096e00cc63d833482770c044f6854700aa04ea180c4b7094e12bc5418300897f0ae4163437d86fa0f0c1948610856f0adc26880e081e30c24174853a81db2bd435480f101da03dc57b40f18d5203c457844ab87020e143f1448f8f52034c3f84049817a012221ac4a10869) (q (ReplayFast.packedGroup 6 0x1e4411d87b881e324cc245811e81cb127428840e1932a0b2c0c089e908660b4206bc9c30e95033e1c28224818f260c3cd40c195f62cc415e841d167902e619780e0816f2b9427140a9828e012a051c79b000e212204ec4d9016202cc37c409b8d1e08ec3484099886e2a3202fc13500bd025e05884d080cb028c0324095806222e2049c4c1069102360488bd681130ec43ca4083865e1182006cb99001a32fa03fc45b082101f65388a6a80f706bc347407385aa2122038c45b0f35019610a80e480af0eec22a830280a72e5c53a89a680970e141e18608807f0ee435a40379222275a01ac24f161100c60cb8037113a00c401a8457066e012c14385e314c2229201ac00717ae17cc5d785f50b7621ec4558037113a1834428899314360ef443488af114a00fc1668bd1006a06842ec83b5020229fa025c03108a6257c19b403f8062114c25a8335049a001456680358e5e12e401b889d11561b3435b4031806a00fc4528037113a0dfc4cd85f50b5200c445783430c0500d601b889d007e22941bf88b1133617d42d489f1112212f401a4031807e229401b889d06fe22c44cd85f50b5227c444883b30d6e23ec397896d077a00c4455403f8c3a00fc45788b1006e227435b891b1426224201fc03f000e00dc44e83891162137c2fa8c0b0ba20b5c448879b07e221244b78173050e09140f28840807f00dc44e838907aa22c41a3809105ae137c44885f50bfa16a42dd8c0b08ca00fc02582870f360fc434a81e50371012e01b889d071222c41a380910e5900fe01b889d071222c41a38091054d00de337803711620ee401f86b5114900fe01f88af0d2a2e845898336806f00dc01f88af0096014c4528347012200cc0b98a8b0f35014e0258347012200fc45786b7071e137c2fa85d113a60a1c210404b807e22bc443804b114a1adc0a6838f056a137c2fe846507c20ef44e98121050e189445a404b910e00fc45786b7029a175c455403f807e208402588b107220a1c25c804f8f36001c3bc404b872e208401fc037097200fc45883f901220dd401981090f3500fe5fa85f5181600dc3cd809d140222d45898196806f19bc0038bd70bea302c2e884b90f3600dc4588849066605da01bc9df0d2900d660585d1000e1e6c1998196806316a42dd883107521b52017c32b0289002e0058cea805726c4479401182862d5c517400d8002107c224400b88ba116c408400983b61512000cb5100162dcc1ed808d001a2dc41898001164203dc01a8b6f00122db4018827905d200bc1908b010b460afc2c28b5b16e9002601a8b6f00222c340058b7307b604dc0008b2105760af45ba8b010056002401b403580222c340058b7307b6023409b800d16e203dc13d803516da00fc5ba835d055a163c62583590b46012c13f4035801a2dc413d800b16e60f6c046831301ee0ba401783211602168c01a8c4b055900fe0088b0d00162dcc1ed808d026e03dc16080cf0a9e168c0258150806f04642ca4035801600041ae803706c2014c5ba402b804a25846338114801700345b8800b06122dca005c03500162dec01f8b6b026a00ac5ba800d16e2017407b84e70a9a076c5b4826502aa0f745b9400b80160044586400b80162db401f8b6b00562dd45b98135001a2dc402e80f7011a0f7429c85510796012e08c80650b29002e0158b75007e2dac0058035811a2dca005c00d16e2017409a804b160209e40008b21068200c407b8c51153a0c54280858518b2153414682e705da2c3401a858310a604640d6805f0a962da400581bb034a2d9a025c085181e02a201fc02b16ea00345b88001164203dc5b98011011a0f7458681e716f6012c5808025005e25844df8b6d0a36149423880410a060f2c5b4806500e606ec01f81ad16ce2d840ad81a4809700ac5ba8b7303ce2dec046804b16de00345b8827b16f211b418c8c4b0b461682025c1e716f600345b881df03b22d9c5b484710542012a015cb7700562dbc0068b7100022c8402783cd06b60da45bf8057165d013e0008b21009e2db4018800d16e200ac5b7827b062203dc1ea83a116e6023417483210b46312c2c28b790a860a3c20b8401020e1434148404f801a2dc40158b6f04f60c440008b2101ee0b045b98b0116f20234012804f019e146c60c82af0832079c5b581350e2607845b3402b801a2dc407b82bb06ce2db45b982bf160200bc1ea83cc801b00045908b5100560034586402b80560b8202bcbc705b1014e08d8b2e80970af45b6402b85f60be42af401180022c84006c12300962dcc5bc800d08da11cc5bd81db16d100365b9800d00022c8415e8052801b2dcc5b685570a56140462580f70ace2c040008b21005601ec5ba800d067e01f405b857d0aae14ac2c28c4b0a4e0bbc02b807104ee2bfc2a1828f002213140ba8439040213fa03ec0011642024c04a8b2f1696118c050854716dd00362ab852b0a02020c0158317001a02e203dc5570a56140404183410a96003418b405380562dbc185805301f501c618582ef01f5012e5b98001164200ac07b8b010ace012c5b6405f8116141201bc35b06c20284597402f926a33040784001800200bc04b8037165e026451480c116020224063403796e630cc580803701362d2c0388b6f00be2db407b8a5314aa01f449a830f0a362dec610842306b604e201bc02f01ae) (ReplayFast.packedGroup 6 0x191a040c00f073e18ea035c1c1001e0dec02c805d00b6068439c85bf050e104c035879b0b2218fc2a4895f0b9901ae02e8059034216f42d5884300cb08ec30a40458c7a08ec32640438cea199c007837b131619243ca80430cc20e54015861701661702021c00f06f601641e48a870c2d01060a685e8807b08f43c4401f93a2270423889dc8023003400881210d720f42008c011003e003400cc78b068e10c2008c011120a007c006878b068e006414e896508d208b4263401f8726003400788e680331e7c1c98c33059500461c9800d0aba13b450e82df000a097c502849d065e12a4252812918020adc05c81e7057a167c244400d865e1354020809d001a0e4c0088019094a04a426a801f06e6020c298401f808e037c02a80aa8033003425b8041013a004426a832f0e3d004650e879f13a613b402185e10ea60e4c19787cd00e9003600c89d305260cbc2258065017600f402284d5096e007c00681dd02d208c427586bd0209003619780190896274c14980650176007c04f803d0726157404e80450082135425b800d06e6257416e806b02da08c456981e703b207345cf8619101200444de8804801b00f4022804109aa2b0c00c89d3065e112c14980650176007c04f803d013a011402084d5096e0db4035816d09aa08c456981d9173e2024006406b986602aa00cc06507260cbc035820f0de60062035c0650aba02fa032c3930aba027402084d5065e12dc55180810f3e13dc55684f309da0a7c03285ff00d500f61c9855d013a010426a832f096e027c05785e1007a2a8c0408aad09e601aa041cac707a100f625b80af09aa0104197809f013a17843a9808302da251c0b581f504ba00f2057c3930aba0cbc276820f05be0974002409f8726157402084d5065e01d406f80af094a04a41708c33013d02be1c9832f00ea037c2ae8041096e1d1435880af010610f437980bf89e60a5a057c79f053e007a006c469001902ae04f827d05c9027e0828c070009027619784d50baa0a741c985dd13a602742b18a80813b0a744e985d50aba114c14b4019803202fa035c3ff02ca00541514045872a13542884041808a010410383930f3e274c05580be808b0104103806b134202fc04f8aaa8083010410282070d3501060358045008e01040f880ab09e60e54097809c80d70cbc22a806b125e010c0e840ab865e1bcc27983b903e208dc1698296813f081c08b409d835610c2040c2930f3d019600c811301550066009801900ca061c06140658db2030c14c81ab140a10c2030c0b3013500f623481e88077080c40d403594ea0194258402d8186008e606812a801f03ec04d800f004600d41c2802d054a192a016c03d0f2600f400786f910761e1c01180fb05b61e6401d879707de0cb401683c912e61e2201ec83b01f6008c16d802d0076003c01e824903fa1c2438586ff0e0a1c341f782cf031d00f6007883b0b9500d601a809d004600f40078729086a03ec1ad883b172e026c16d819b00c21e1c3cc80d31662027c06382e3168100f62bd84a70aed00d601e80fb0046026c040810901a620ec1ad8b19015e2cac07681470246303401a8794813f107415c8b3c813b003c1594081801e018e1b286f88047026c007809d018603ec1ad883b004601843c380d301ce2c62030c00f06f1008e04d800f01f60e04320400f813603ec0078023158e12aa011c0fb0136003c1c2808907720faa007c00f0076003c0d9809b01f620ec01187870f32034c0f18511093e00f45a4806116622c6420e89950a662cf2030cb49165602b458780f5181a0304373812e807b03ec1ad883b01cd008e053883b01f6003c0d9802d0136027c011402d898a13243d640238166275c2d884e5041610dc11d832908020d4c0ae802301a61e82011c2470166275c2d884e50416124407e80ff010a009c0be83550ab5003e072800f06721e32007c10f01ca03ec1ad883b0046039c4fa8063001e241405e8198801f018c01680e5021e026c41d80fb06b6039c288849f00c2010c007803d01c101860768c0d00c22c2459d82ed08362cfa031c023005a20ec07d835b01ce026c031808113d201840764081821e20ec07d835b01ce27d40f1890503061444251849f07fa041c0b84063805a20ec07d835b01ce018c4e7859680c7026c062805501d900b607280190026006c3d9810b00aa0b2a011c0fb06b620ec073810f023213a41308b2b004609ac59a808b00c60204596802d181a2bec08a81c3021a2cca040c26109d2043c1358b35035a046403b8afb022a072c040402d961200b459a4063821e018c131402384c6043c011806383062cb45638b43063e0cf2011c271021e2cac4fa8119013606b40118111165a046c3cb811d15f6045404281c9037a2c24599806302b626aa08ec09b00c230cc2218b1901661f9208dc109021e026c07d811b181a01846198b0908862cec2c3828b05da1f8403e802a8237043c04d89f504e204445968023035a2cac08c8afb010a04540e481bd16122ccc031815b0a56149c283850302f5045604d80ed021e27d407285790aa626540c0812716762c24176894d167d04464e18077038e03b42bc874a8047008402a8afb004e008c59681c51611043e07d809b01a6042641d8a110f0d02060408b0881cb12cc072877b07a5041e0ef810183aa09c207dca0501ef)))) (q (q (ReplayFast.packedGroup 6 0x4c11d88c080270094009800f073e1fbc10e84c3004a003c1bd802700561b940698036804f009c516809a804f1b3c10188f0802700b41e78027004a004c493892b110a23341e186c1070a034c4bc863107720e7c1098b46805b009c012802d13161b02016c027008e013401683c312550136013804d0049011e0138025008e01364c58926808f009c012802d1256221402386d31101011e1c284c1041a0df44bb8037016608ec2d480d10be2171c1f083df0087096c0a5806f008500b64c58024804f09044f54025804a019401282390759009602e8025005a08ec013402d803e22b2013c8ad000e00944f188fc804b19e4455823b11fd0086045806a803f1e6c00389e2802b114c12a800e8027004c11d872680271d0412488728013023c0a583e2800300541bd80130002002427884b5096612dc2778499003e00b4240802106b601d411a880909b9008627884b7002a12cc052401f89e2000425b802d00260024277847f002a12d4259801f10122bac5478ad509ba11c41a1813d099a12b200fc4f1000212dc0168c0d00260024277847f002a12d424b84930966295c21780a1095a039c03b812d003e086c51c81d303290056009800909de11fc0098009004200545704021800201dc00082c1002600940108aea804b004c00082bf010900860008009151e2b542388c0d14922ac456a8009151e13c4277830703a626b417781b7108900565448adf08de098a009c00100ee004c000800909e212d425984ef002a0b0460681d3060e203435280c6802b0054010823506b602b400984b3096e1a2c0798001181a161a010c0130002002425a84b309de29144068c0d03a5005600084f1096e00b42778009002a074c00984b5096602aa009c45700260ef43068021096608aa009c013096e00042788022802b30340004013802a0094000800909e212cc25b84ef00260dec15f83a3090a26940658027138226d44ea89d1139613741ed855908e602443ca82f311a9009e25984b700b6197c01586730f29004e0108015004a12dc22b80090026009c0238a8914562b74567808f061a18b401587950dc602d402f88e2808f12dc1a08a270055009e00a84f109de0e1c26e4013896e009c513802b008e004c4e44047896e000424984b309320af41b780f2804f0e1c56f402589e20fa2010c00914fa2a6c23e80b91529005625b80c280031fdc000401386fe08d2000c013001202bc20b8047000225ec5348a4f010e312460f851b001212d425b8ca700a228dc0108025138603144e04001808e02bc20b8013001212d427780270306270c0d681cf002a055c0268087000229740c88c75183e15ac28d81ef04c202ea000c009010e13bc25a8183039e00540d689c304c613c425b84730002098405f8051004a031426e40bf8a4615b40f74001896613bc00484b50306073c0ab80151386105c05d851b183e06441188000817712dc0288025018a2712026c04d04c5009e1318027009b261c239898e804f004c131802714ba11cc5324027815e098c0268027082e21340ac404d948611cc5244047815e004c24b8493162d004e00484b5096613bc0c68047101207745478ad50026013452481cd101a1e0c3bf877d08e20a0a026c009096a13bc0b0804c802712d40d681830025011e05f898f017e030402384b50486060c20b8a0b08ae2b5455e80bb14920c2c019802705ce0ac45d0853c8183030405f842915aa2bac2388262808f02fc4c780bf157a030405f8417001213bc56a82c7008e074c5248441004e162456481f319e9030605f8009151d02fe05f84b3001208b46428230817f002453e8417017e098c237847315b210a455b82c70182011e02380dc8183002404384b5096613bc52180270b262b0422089a903a606dc136880c817f261c05cc47304c5021625a8497092612cc2168808809b073c0c1401394f206d452440098012004c0038a9a80270024259822d012228c406084b3045a083405c84f1096a13bc10d80e316be299400989c309ba0154524898f010a0132004c4b3096a02fc004880c817f0334004c1f7092e124c25981d703ea002411880be819b12d40c180cd03f2271a066c4b5092e124c25980bb00122022063c4b30fb903064fc809b09e213bc07780e9131e30cc26e40b98172125c0eb8a4c817f124c24d84b303b2076c10f825312ca2aa205cc7f7015f12d42598809015e1fdc05c40bb896a12cc1a640b9896611a44b28aea815f1fdc003846900162baa055c80d1371027e1c582f4813b02c40d3408381121efc048863105ae03e2040c8e50476222a03fc1db03d5019e007896680bf04d402f835900cd010e021813e80fb010c06640678086019a035c0431095017602e857280cb279c439405d8476091c41b405b8d16024425d4059863e01fa021c04300b2016c25c804280b7136c003804280b3016402e85f51816016c032405d80ba08ec02184d70b6a025202ec5b50ca901663c58059068e010a02dc59100f9016602d85f50b76017402c867080bb16ec2e1405b8086017402d84470119016602c805d0cd206841d783ab0cba19941de83e48087010c035407d95ae194a035c5990c7208e431b40658c9e08ec31f404380860194022c3a1001d010e021804500cb190c11d8656808b0114035808100ca01ac007805d073e0e6c32c898b00fa) (ReplayFast.packedGroup 6 0x5240818016800b001c0018113093a06fc27684eb0022030c00784a513160b0460682ab060e184c0028bf7183626bc01c4005800a1a7c171400389da0044011800709da262c02682130026003c1d083cf002206c40a9801d02c603a40a4899505ca18a400140118022001a00ec3c907821b7200cc067000f01540148006802f005c04d4011873e003a005c381006d001e003802d0129001e0058033002611ac00c8007002200ac010801d0ca20e32005c013009e016c02980470f2a002c015809f01350046019846b0032001c010801d07e2004401f819f002500963468012803301740098453012a00943ca804f00b6014c00c402d8cf200c411c802c804b00842ed8033004a277c02f4025800e176c019846b005a08fc012865100ad017e012802100be00ac04b809a80bf176c005803280bb016c33c8054805308ec0144007800e22ca02dc007119501560038784809f001c218403f800e229a019c007112500c60038888805b001c43e402b800e227a014c0070f8d009600387308043001c56b8916803b01c404a400d8656004a003c00d0052235c01483790a8200740158029000e0e240534007803a001c0128262800f001c00e802909be17ec2fe851308ca08ec3da8247128624f42fb83c5078e0904010402b805200741ea8541007e001c04d822309be17ec2fe851308ca08ec3da861f04c612344a1824704820f7c01640298052002c01580290ae2187c131800717ae17ec289801d07e61e32015c00d0f2d00a60068797003a0f5424a80290f1a00ac131831f0dde004a015c01d07aa1254012cbf50be62ebc3c5802507a500a62b485410df1007e03182490ad100763c5800d003a1e5c2da801f04c5007611d837900a21ef2006c3f9012202342fa85d10062003401581aa801b0fe404685f50ba2024400e83d30772016c00680a3081202b402781cb025d003601984af02e6129c250803100520fe40488013001a135c02a87f9059e08c45c8405b8066129c2bc801c809f00cc00e832f07720fe404685f50b7617440488013064e212420580a3050e102412080ad0cd60154313892d077e2ed2019c3f90f1602342fa85d101220074018803302e6102c143804f101e028c0568408809f024404685f50ba200c4019802b82e62124315400d80560d1c04685f50ba2003421f8031006605cc424805c801b013c00e803107a60034008805b0276017c0038919123a2f5c2f98baf123e004c1e48b8480bf014c482405b8062016c477400d8352024401881ab02e602342fa85d1109223b400981a9011a17d42dd801d07a60034018823b111a101c390404f84c200aa00ec01d07f100ae01880f8803b00c4015801d01f202342fa85d1012224cc243805e803b00ac04685f50b521744048801d01e20a2c499824b090e0824027401d806200cc0188091011a17d42e8801d02e60e0a02ac03100650076015801d011a17cc5d785f5181600c402a84b900be019411c89210bda08cc22240658472247a02fc08d0bea02441458259009d015656b808d0bea1744048803100e500ae0158031010100ae02a801d011a17ec289809101aa01440158295011a17ec2898091003a035402a8051005608ec51988f480ab0244018808d0bea17440d58173109218bc051401d812202342fa85d1003a05cc212803100aa092c048808d0bea174442480a30482247a02ac425012202342fa85d1003a05cc424889a803b0f4c01881ab084a135c02f801d04620154082405f80621094200808280bb2b5c476403187f202342fa8c0b01220f4c02e80310476174425c83330f8501761bc803187f202342fd809107a611543cd805d033a0fe43cd83d3012211540bf803080bb0fe404685f50ba2028c0b98c0b0f360f4c1f8809112de0a1c0f2859c80b708ec018405380a613ac0fa81d3181a014c27581f5039a068c082813304e2078410c405380a601562768c0d1639014e0828053000a0b84276800b00da064a029c26b0266068c0f3821880a301e44b6404d8736003a024c3c10025011e22a83b3009900d62fb848d12860c6c0164001800200d2014c001050100760008996803700043bd401980022b3200bc1ff0e7a02cc38e400b8996005c0058018802f2c541db801b0016005c097401b801615741e7839d00361574005839d079e002c14c855d00a608b459c8b8904c202f408c8055160a00a42aa8b548037097c00d401780da005a00dc22f08ce2e1a00bc3f90f09002e005845504e60a641db83f701b5002e00583b7002e0b9414d401780ba0a643b9800b00ba0a641db82fd07b213ac00b801b0486060c159806904ba2eac08080d8803700042698299076e269c358804700920aca00bc299001601742ae84be8017002c00b801b003a017415283b70aba113428a818500020f3c0c584f48017002c22882568017017414c83b700161dcc17e400b80be0cc402d8051054a0a642ae84eb05f6019440482fb05ce0f3c005842a80cb000400b801b050a10f202fc05d05321dcc17f405d8532303460182fe80b711dc121405180fe090a024c04915e60fea026c00109e9011e0008a0f031100b62fb893d001204dc035402583f6113c1fa8013804a2fa40094027865202644eb4013804a004c1d084e9002600941d0800f157208a2009c02d002622843ca868f10c2080c4394013805a)) (q (ReplayFast.packedGroup 5 0x171c2d4803b0f0e1e9c4eb87a4807700c41bd809b029a0f842e28baf082900e60198089006200541e180f6806700cc018403783da098a003c399000d00d6559800680670e84003403189d2001a016c511000d00ae267800680530e7c00340018002189a013c00110fd008e00088868043000442c401d800222ea00dc00110d5005e000880a802b0e6c003401197d2001a007c9f3000d003655c8006801303240034005800e00041cf80b6800708a4000c0170002098c11d8679074900060088001014e005a000c01700c2005c124801d01360004003801700060014004800d00260054386884306561c2c18285a6801b001c22980170036004c421832b002a169c2d8800d0fad00160038453001e0dec002805100260cac5f580150b4e16c4401800d89ca0082002c00504dd0026001831f0026114c00b8843065616b42d385b1081e13944f0802102e6099c206828705e22042001c00704de089c00b86fb00a2006c00980150f521e8c3d788430a121eb2000c007013600741378227001a0004028801b0012145c003801b002e003c1bd83450b52171c001804d00460c7c51687d28047014400b87f1004e0fc44024009800e007400080510036005c04d800f06f600341a285a90b8e000c2d68513048e0024003804d01360034137822700461e9c04987a88047001c00b800f06f60d142d884e5004607f44f0840311bd008e003826f044e005c202828b13c21e8a004c007009a09bc113800f002e0dec0088261164a11d423d8b97132a035c5a2818116ca123c5cd817902ea00d41ef8009051201f43d14003800e006c028800f06f620043ea80490bed00060038017049209bc113800103fa1bea000c007002e003c1bd809b001a0d142d884e504160134003826f0022030c00b8249001e000c11384e100461bec241802701a6100c1f680011635008e39f80168043005c4f08a0706a100760038045000e005c11d804d00f6005c11d87bd000e005c123823b04de089c00e882f145a005a00ec0170476091c41a4017803a1e341f380070f36005c0228795001e0dec02c80070f36005c347800f06f6262c434850b0025005e00b8790803b001c00e801b007a0084022881d0f2a1a3c4c5803a8043007400d801710e208f4411401b80a6006a00ec007003a004402285df11ba1e54347845708b2005c010837d0e4900760038017002201143ca868f003a229444e809d0e5d007600e86f9000e01143ca868f0043005c04e8790803b001c3478011002e225439180450f2a02a43cd4017809a001a002c007001e13844f987068007001c008800f00260e8402683cf0006030c00281b10a5a) (q (ReplayFast.packedGroup 4 0x6c3ca8001000e00dc01140078006000400d8795029a000c128800710f50006000825110e1001e025879a8007000c002800b0012001c3ca889d0716004c00888a48017001400480070f2a002c07580b10716004c0088724801700140048007001a002c3ca800f01d6009c009c36301d217e2007c021029a09a42bf84650082004a006c007002200143ca800f074e0032007c0cf0f210036002831f003a2234445814d0c01002e014802b0065001e003800d0ead001e003800b001a217a005c0050016003442e400b8f36130400584fb006a18ca005c38100160034434802510b5002e305801f0b7616a401780128013002c004800f0f2a00b40a68019002a00c42e48016806300140af402d80160024018802d000a03ac0078795002a000401bc07106f900ce1bd802c80630014004800b004622740078795029a0c04009400b8016006e00680288017098c002823b0762090407580030022000400d84c1078617c422f8605001604d4021402780220002004c02b0051000e004820d0005007600e80268053000c0044021806e1dba00ec31f0045006e12080010c1e03aa004c009006600c400a80290072022401d800101d60074010868f0406006a010c01d12f2026a00ec0210476007201dc033007202240188029002a0dec04d814d07c2) (ReplayFast.packedGroup 0 0xf9c04d80050002002405980ea8003004400280eb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20329 : (runProg 6 (evenMask 217) (s20329,get4 s20329 0) p20329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h20 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s20329 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5172 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1244 57),Z6244,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2560,Z3866⟩,⟨⟨(R u7 Z337 7),(R Z5342 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1703 65),Z6508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z599,(R (R Z5564 u93 93) u109 109),Z599,Z599⟩,⟨(R Z1973 u104 104),(R Z6808 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3317,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5996,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2246,(R Z7676 u116 116),Z2246,Z2246⟩,Z3620,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5198 u90 90),Z35,Z35⟩,⟨Z1390,(R Z6316 u80 80),Z1390,Z1390⟩,Z2635,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z5382 u90 90) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1754 100),Z6580,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2956 121),(R (R (R Z4765 u20 20) u76 76) u84 84)⟩,⟨⟨(R u30 Z660 30),Z5605,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z2052 u36 36),(R Z7097 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3355,(R Z4941 u90 90)⟩,⟨⟨Z1041,Z6052,Z1041,Z1041⟩,⟨(R u100 Z2285 100),(R (R Z7846 u104 104) u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3690,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5244,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6380,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2735,(R Z4295 u90 90)⟩,⟨⟨(R Z488 u76 76),(R (R Z5423 u93 93) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1859 100),(R Z6654 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R u7 Z723 7),(R Z5783 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2151,(R Z7281 u116 116),Z2151,Z2151⟩,Z3427,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨Z1109,Z6126,Z1109,Z1109⟩,(R u63 Z2404 63),Z3739,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z267,(R (R Z5319 u90 90) u109 109),Z267,Z267⟩,⟨Z1606,Z6436,Z1606,Z1606⟩,(R u63 Z2836 63),Z4595⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5518 u93 93),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6698,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,Z3107,(R Z4873 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5832 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2207,(R Z7491 u28 28),Z2207,Z2207⟩,Z3517,(R Z5033 u109 109)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6172,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R (R Z2477 u46 46) u64 64),Z3808,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5178 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1305 30),Z6264,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2582 u54 54) u58 58),Z3881⟩,⟨⟨(R u7 Z341 7),(R Z5350 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1720,Z6518,Z1720,Z1720⟩,(R u57 Z2940 57),(R Z4748 u76 76)⟩,⟨⟨Z621,(R Z5569 u93 93),Z621,Z621⟩,⟨(R u7 Z1981 7),Z6913,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3322,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6012 u104 104),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2254,(R Z7745 u28 28),Z2254,Z2254⟩,Z3642,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5202 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6332 u80 80) u104 104),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2658,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5390 u90 90) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1765,Z6598,Z1765,Z1765⟩,(R u121 Z2960 121),(R Z4774 u76 76)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5622,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u57 Z2086 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,(R Z4945 u90 90)⟩,⟨⟨(R Z1049 u23 23),(R Z6082 u104 104),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R (R Z2318 u46 46) u61 61),Z3708,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5287 u109 109),Z87,Z87⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6394 u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2744 u54 54) u61 61),Z4343⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5428 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6666 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u57 Z3034 57),(R Z4854 u76 76)⟩,⟨⟨Z774,(R Z5798 u117 117),Z774,Z774⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7288 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3443,(R Z4977 u93 93)⟩,⟨⟨Z1118,Z6138,Z1118,Z1118⟩,(R u63 Z2413 63),Z3760,(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5324 u90 90),Z291,Z291⟩,⟨(R (R Z1631 u28 28) u64 64),Z6450,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z547,(R Z5536 u93 93),Z547,Z547⟩,⟨Z1925,Z6708,Z1925,Z1925⟩,(R (R Z3123 u116 116) u128 128),(R Z4883 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5869 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2222,(R Z7578 u28 28),Z2222,Z2222⟩,Z3546,(R Z5047 u117 117)⟩,⟨⟨(R u87 Z1177 87),Z6188,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3830,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1364 u28 28),Z6280,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2610 u116 116),Z3885⟩,⟨⟨Z387,(R Z5370 u90 90),Z387,Z387⟩,⟨(R Z1738 u36 36),Z6532,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5577 u93 93) u117 117),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u7 Z1990 7),Z7012,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3333,(R Z4921 u90 90)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z6024 u116 116),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2269,(R (R Z7757 u28 28) u116 116),Z2269,Z2269⟩,Z3649,(R (R (R Z5079 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5222 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6342 u80 80) u116 116),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2662 u116 116),(R Z4239 u117 117)⟩,⟨⟨Z453,(R Z5405 u90 90),Z453,Z453⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z6622 u116 116),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R u121 Z2964 121),(R (R (R Z4791 u76 76) u90 90) u109 109)⟩,⟨⟨(R u7 Z707 7),Z5758,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 Z2117 121),Z7223,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384,(R Z4950 u90 90)⟩,⟨⟨(R u30 Z1078 30),Z6104,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u126 Z2386 126),Z3715,(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z5304,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u63 Z1557 63),Z6408,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u126 Z2815 126),(R Z4403 u93 93)⟩,⟨⟨Z500,Z5478,Z500,Z500⟩,⟨Z1885,(R Z6678 u104 104),Z1885,Z1885⟩,(R u121 Z3058 121),(R Z4861 u76 76)⟩,⟨⟨Z780,Z5814,Z780,Z780⟩,⟨Z2183,(R (R Z7413 u28 28) u80 80),Z2183,Z2183⟩,Z3472,(R Z5008 u117 117)⟩,⟨⟨(R Z1127 u94 94),(R Z6150 u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z3776,(R (R Z5124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5331 u90 90) u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6472,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2888,(R Z4659 u117 117)⟩,⟨⟨Z553,(R (R Z5543 u93 93) u109 109),Z553,Z553⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6733 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3205 126),(R Z4887 u76 76)⟩,⟨⟨Z859,Z5968,Z859,Z859⟩,⟨Z2237,(R Z7591 u28 28),Z2237,Z2237⟩,Z3570,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1205 u20 20) u23 23),Z6212,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u57 Z2512 57),Z3854,(R (R Z5158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5190 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1373,(R Z6296 u80 80),Z1373,Z1373⟩,Z2619,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u65 Z415 65),(R Z5376 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1749 100),(R Z6556 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2952 121),(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨Z652,Z5599,Z652,Z652⟩,⟨(R u7 Z1996 7),Z7049,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341,(R Z4933 u117 117)⟩,⟨⟨(R u87 Z961 87),Z6040,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2274,(R (R Z7768 u28 28) u116 116),Z2274,Z2274⟩,Z3671,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5228 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6362 u28 28),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2667,(R Z4263 u90 90)⟩,⟨⟨Z462,(R Z5415 u90 90),Z462,Z462⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6636 u104 104),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u7 Z716 7),Z5772,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2131 u109 109),(R Z7254 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3390,(R Z4966 u93 93)⟩,⟨⟨Z1103,Z6114,Z1103,Z1103⟩,(R u126 Z2393 126),Z3733,(R (R (R Z5106 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5314 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u63 Z1572 63),Z6424,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2826,Z4555⟩,⟨⟨(R Z517 u3 3),(R Z5512 u93 93),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1895,(R Z6686 u104 104),Z1895,Z1895⟩,(R (R Z3092 u58 58) u64 64),(R Z4866 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5821 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2188,(R Z7483 u80 80),Z2188,Z2188⟩,Z3501,Z5019⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z6162 u116 116),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,Z2461,Z3789,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1666 1),(R Z6486 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2902 u54 54) u64 64),(R Z4711 u117 117)⟩,⟨⟨Z561,(R (R Z5559 u93 93) u109 109),Z561,Z561⟩,⟨Z1959,(R Z6754 u28 28),Z1959,Z1959⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨Z884,Z5984,Z884,Z884⟩,⟨Z2241,(R (R Z7595 u28 28) u116 116),Z2241,Z2241⟩,Z3610,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩,⟨⟨(R u87 Z1217 87),(R Z6226 u116 116),(R u87 Z1217 87),(R u87 Z1217 87)⟩,(R u121 Z2542 121),Z3861,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5173 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),Z6248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2564,Z3868⟩,⟨⟨(R u7 Z338 7),(R Z5343 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1704 65),Z6512,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4744 u76 76)⟩,⟨⟨Z609,(R Z5566 u93 93),Z609,Z609⟩,⟨(R Z1974 u104 104),(R Z6844 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3318,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6004,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2248,Z7708,Z2248,Z2248⟩,Z3633,(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5199 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1391,(R Z6324 u80 80),Z1391,Z1391⟩,Z2651,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5383 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1756,(R Z6584 u104 104),Z1756,Z1756⟩,(R u121 Z2957 121),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z663,(R Z5613 u117 117),Z663,Z663⟩,⟨(R Z2053 u36 36),(R Z7133 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3357,(R Z4942 u90 90)⟩,⟨⟨(R Z1044 u23 23),Z6056,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2291 u76 76),(R (R Z7848 u104 104) u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3691,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5263,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6382 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2740 u54 54) u61 61),(R Z4307 u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5424 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6656 u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4850 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5786,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7283 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3428,(R Z4972 u93 93)⟩,⟨⟨Z1112,Z6128,Z1112,Z1112⟩,(R u63 Z2407 63),Z3756,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5320 u90 90),Z268,Z268⟩,⟨(R u30 Z1608 30),Z6440,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u63 Z2839 63),Z4603⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5519 u93 93),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6700,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R (R Z3118 u116 116) u128 128),(R Z4874 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5850,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2212,Z7506,Z2212,Z2212⟩,Z3519,Z5036⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z6176 u80 80),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R (R Z2480 u46 46) u64 64),Z3823,(R (R Z5150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6268,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2586 u54 54) u58 58),Z3882⟩,⟨⟨(R u7 Z342 7),(R Z5363 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1729,Z6520,Z1729,Z1729⟩,(R u57 Z2945 57),(R Z4749 u76 76)⟩,⟨⟨Z623,(R (R Z5573 u93 93) u117 117),Z623,Z623⟩,⟨(R u7 Z1984 7),Z6953,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3323,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6016,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2255,(R (R Z7752 u28 28) u116 116),Z2255,Z2255⟩,Z3644,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5203 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6334 u80 80),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2659,(R Z4223 u109 109)⟩,⟨⟨Z436,(R (R Z5394 u90 90) u109 109),Z436,Z436⟩,⟨Z1779,Z6600,Z1779,Z1779⟩,(R u121 Z2961 121),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5625 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u57 Z2089 57),(R Z7198 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,(R Z4946 u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6092,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R (R Z2319 u46 46) u61 61),Z3710,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5289 u109 109),Z141,Z141⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6400,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2809 126),(R Z4371 u93 93)⟩,⟨⟨Z493,(R Z5429 u93 93),Z493,Z493⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6668 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u121 Z3046 121),(R Z4857 u76 76)⟩,⟨⟨Z776,Z5799,Z776,Z776⟩,⟨Z2166,(R Z7322 u28 28),Z2166,Z2166⟩,Z3445,(R Z4983 u109 109)⟩,⟨⟨Z1121,Z6142,Z1121,Z1121⟩,(R u63 Z2417 63),Z3762,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5327 u90 90) u93 93),Z292,Z292⟩,⟨Z1637,Z6452,Z1637,Z1637⟩,Z2878,(R Z4639 u109 109)⟩,⟨⟨Z548,(R Z5537 u93 93),Z548,Z548⟩,⟨Z1928,(R Z6710 u116 116),Z1928,Z1928⟩,(R u126 Z3197 126),(R Z4884 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2224,(R Z7588 u28 28),Z2224,Z2224⟩,Z3547,Z5048⟩,⟨⟨Z1182,Z6192,Z1182,Z1182⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3833,(R (R Z5154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5184 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1365 u28 28),Z6284,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2611,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z5371 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1740 100),(R Z6536 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2949 121),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5578 u93 93),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u7 Z1992 7),(R Z7025 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335,Z4927⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z6028,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u100 Z2270 100),(R (R Z7759 u28 28) u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3651,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5224 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1449 30),(R Z6348 u80 80),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R Z2663 u116 116),Z4243⟩,⟨⟨Z456,(R Z5406 u90 90),Z456,Z456⟩,⟨(R Z1791 u3 3),Z6628,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R u7 Z710 7),Z5759,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z2119 121),Z7234,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385,Z4955⟩,⟨⟨Z1079,Z6108,Z1079,Z1079⟩,(R u126 Z2388 126),Z3716,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R Z5307 u117 117),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u63 Z1560 63),(R Z6410 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z2816 126),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z503,(R (R Z5484 u109 109) u117 117),Z503,Z503⟩,⟨Z1888,(R Z6680 u104 104),Z1888,Z1888⟩,(R u121 Z3059 121),(R Z4862 u76 76)⟩,⟨⟨Z782,(R Z5818 u109 109),Z782,Z782⟩,⟨Z2185,(R (R Z7449 u28 28) u80 80),Z2185,Z2185⟩,Z3489,Z5015⟩,⟨⟨(R Z1128 u94 94),(R Z6152 u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z3778,(R (R Z5139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5332 u90 90) u93 93) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6476 u104 104),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2897,Z4663⟩,⟨⟨Z555,(R Z5544 u93 93),Z555,Z555⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6738 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3207 126),(R Z4891 u76 76)⟩,⟨⟨Z864,(R Z5972 u80 80),Z864,Z864⟩,⟨Z2238,(R (R Z7592 u28 28) u104 104),Z2238,Z2238⟩,Z3572,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R Z1207 u20 20) u23 23),(R Z6216 u104 104),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R u57 Z2518 57),Z3858,(R (R Z5159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5193 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,(R Z6300 u80 80),Z1375,Z1375⟩,Z2620,Z4055⟩,⟨⟨(R u65 Z418 65),(R (R Z5378 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1750 100),(R (R Z6562 u28 28) u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2953 121),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z653,Z5601,Z653,Z653⟩,⟨(R u7 Z1997 7),(R Z7051 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351,Z4934⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6044 u80 80),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z2276 100),(R (R Z7810 u104 104) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3675,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5229 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6368,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2668,(R Z4275 u90 90)⟩,⟨⟨Z473,(R Z5418 u93 93),Z473,Z473⟩,⟨(R u100 Z1846 100),Z6644,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3020 57),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u7 Z719 7),Z5776,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2136,Z7268,Z2136,Z2136⟩,Z3415,(R Z4968 u93 93)⟩,⟨⟨Z1105,Z6116,Z1105,Z1105⟩,(R u126 Z2394 126),Z3735,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5316 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1574 u23 23),Z6428,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R u63 Z2827 63),Z4563⟩,⟨⟨(R Z518 u3 3),(R (R Z5513 u93 93) u109 109),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1897,(R Z6688 u104 104),Z1897,Z1897⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5825 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2189,(R (R Z7484 u80 80) u116 116),Z2189,Z2189⟩,Z3503,Z5022⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z6164 u116 116),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,Z2463,Z3803,(R (R Z5145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R Z5337 u90 90) u93 93),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u1 Z1672 1),Z6492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2904 u54 54) u64 64),(R Z4715 u117 117)⟩,⟨⟨Z564,(R (R Z5561 u93 93) u109 109),Z564,Z564⟩,⟨Z1960,Z6760,Z1960,Z1960⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),Z5986,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2242,(R Z7596 u28 28),Z2242,Z2242⟩,Z3611,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z1223,Z6232,Z1223,Z1223⟩,(R u121 Z2547 121),Z3862,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1276 121),Z6252,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2576,Z3875⟩,⟨⟨(R u7 Z339 7),(R (R Z5344 u90 90) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1706,(R Z6514 u104 104),Z1706,Z1706⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4745 u76 76)⟩,⟨⟨Z615,(R Z5567 u93 93),Z615,Z615⟩,⟨Z1975,(R Z6845 u28 28),Z1975,Z1975⟩,Z3319,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z913 u84 84),Z6008,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2249,(R Z7737 u28 28),Z2249,Z2249⟩,Z3635,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5200 u90 90) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1393,(R Z6328 u80 80),Z1393,Z1393⟩,Z2655,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z5387 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1758,Z6588,Z1758,Z1758⟩,(R u121 Z2958 121),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z683,Z5614,Z683,Z683⟩,⟨(R Z2055 u36 36),(R (R Z7165 u104 104) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3359,(R Z4943 u90 90)⟩,⟨⟨(R Z1046 u23 23),Z6060,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2310,(R Z7849 u116 116),Z2310,Z2310⟩,Z3696,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5265,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6386,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4315 u93 93)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5426 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6660,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u57 Z3032 57),(R Z4852 u76 76)⟩,⟨⟨Z765,(R Z5793 u109 109),Z765,Z765⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7285 u104 104) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3439,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1114,(R Z6130 u28 28),Z1114,Z1114⟩,(R u63 Z2409 63),Z3758,(R (R (R Z5112 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z269,(R Z5322 u90 90),Z269,Z269⟩,⟨Z1614,(R Z6442 u116 116),Z1614,Z1614⟩,(R u63 Z2842 63),(R Z4607 u117 117)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5532 u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z6702 u116 116),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z5864 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2214,(R (R Z7559 u104 104) u116 116),Z2214,Z2214⟩,Z3522,(R Z5038 u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6180,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R (R Z2501 u104 104) u128 128),Z3827,(R (R Z5151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5180 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,Z6272,Z1341,Z1341⟩,(R Z2607 u116 116),Z3883⟩,⟨⟨(R u7 Z343 7),(R Z5364 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1734 u36 36),Z6524,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2946 57),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z625,(R Z5574 u93 93),Z625,Z625⟩,⟨(R u7 Z1986 7),(R Z6961 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z917,Z6020,Z917,Z917⟩,⟨Z2258,(R Z7753 u28 28),Z2258,Z2258⟩,Z3645,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5205 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6338 u80 80),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2660 u116 116),Z4227⟩,⟨⟨Z440,(R (R Z5395 u90 90) u109 109),Z440,Z440⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z6612 u104 104),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u121 Z2962 121),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R Z703 u94 94),(R Z5634 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u57 Z2095 57),Z7211,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z1076,(R Z6094 u116 116),Z1076,Z1076⟩,(R (R Z2320 u46 46) u61 61),Z3712,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z5290 u109 109),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1553,Z6404,Z1553,Z1553⟩,(R u126 Z2812 126),(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z496,(R Z5435 u109 109),Z496,Z496⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,(R u121 Z3047 121),(R Z4859 u76 76)⟩,⟨⟨Z777,Z5800,Z777,Z777⟩,⟨Z2171,(R Z7358 u28 28),Z2171,Z2171⟩,Z3469,Z4988⟩,⟨⟨(R Z1124 u94 94),Z6144,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R Z2449 u79 79) u103 103) u109 109),Z3763,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5329 u90 90) u93 93),Z293,Z293⟩,⟨(R (R Z1654 u94 94) u128 128),Z6460,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2884,(R Z4643 u109 109)⟩,⟨⟨Z550,(R (R Z5538 u93 93) u117 117),Z550,Z550⟩,⟨Z1931,(R Z6712 u116 116),Z1931,Z1931⟩,(R u126 Z3198 126),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u65 Z854 65),Z5960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2233,(R Z7589 u28 28),Z2233,Z2233⟩,Z3550,(R Z5051 u117 117)⟩,⟨⟨Z1197,Z6200,Z1197,Z1197⟩,Z2507,Z3837,(R (R Z5155 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5185 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,(R Z6288 u116 116),Z1370,Z1370⟩,(R Z2612 u116 116),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z5373 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1741 100),(R (R Z6550 u28 28) u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2950 121),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5581 u93 93) u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u7 Z1993 7),(R Z7038 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3337,Z4928⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6032,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2271,(R Z7763 u28 28),Z2271,Z2271⟩,Z3663,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5226 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1450 30),Z6356,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R Z2664 u116 116),Z4247⟩,⟨⟨Z459,(R Z5409 u90 90),Z459,Z459⟩,⟨(R u100 Z1794 100),Z6632,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R u7 Z713 7),Z5769,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u121 Z2123 121),Z7244,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386,(R Z4962 u117 117)⟩,⟨⟨(R u30 Z1081 30),(R Z6110 u80 80),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u126 Z2390 126),Z3719,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5308 u117 117),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u63 Z1566 63),(R Z6412 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2818 126),(R Z4411 u93 93)⟩,⟨⟨(R Z514 u3 3),Z5491,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1893,(R (R Z6682 u104 104) u116 116),Z1893,Z1893⟩,(R u121 Z3060 121),(R Z4863 u76 76)⟩,⟨⟨Z783,(R (R Z5819 u109 109) u117 117),Z783,Z783⟩,⟨Z2186,(R (R Z7450 u28 28) u80 80),Z2186,Z2186⟩,Z3491,(R Z5017 u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6158,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,Z2454,Z3780,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5333 u90 90) u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1659,Z6480,Z1659,Z1659⟩,(R (R Z2899 u54 54) u64 64),Z4667⟩,⟨⟨Z557,(R (R Z5547 u93 93) u117 117),Z557,Z557⟩,⟨(R (R Z1949 u46 46) u54 54),Z6744,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4901 u76 76)⟩,⟨⟨Z873,Z5976,Z873,Z873⟩,⟨Z2239,(R Z7593 u28 28),Z2239,Z2239⟩,Z3575,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u87 Z1210 87),Z6220,(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u121 Z2535 121),Z3859,(R (R Z5162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5194 u90 90) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1384,(R Z6304 u80 80),Z1384,Z1384⟩,Z2623,Z4099⟩,⟨⟨(R u65 Z421 65),(R Z5379 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1752 100),(R Z6568 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2954 121),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z654,Z5603,Z654,Z654⟩,⟨Z2038,(R (R Z7072 u28 28) u80 80),Z2038,Z2038⟩,Z3352,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z1023,Z6046,Z1023,Z1023⟩,⟨(R u100 Z2279 100),(R Z7842 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3677,(R (R (R Z5085 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5230 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6370,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2671,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z484,(R Z5420 u93 93),Z484,Z484⟩,⟨(R u100 Z1848 100),(R Z6646 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3021 57),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u7 Z720 7),(R Z5779 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2140,Z7274,Z2140,Z2140⟩,Z3422,(R Z4969 u93 93)⟩,⟨⟨Z1106,Z6120,Z1106,Z1106⟩,Z2401,Z3737,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5317 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 Z1584 87),(R Z6430 u104 104),(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u63 Z2830 63),(R Z4575 u117 117)⟩,⟨⟨(R Z519 u3 3),(R Z5514 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6690,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4869 u76 76)⟩,⟨⟨(R u1 Z821 1),(R (R Z5828 u109 109) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2194,(R (R Z7486 u80 80) u116 116),Z2194,Z2194⟩,Z3505,(R Z5025 u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6166,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,Z2472,Z3805,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5338 u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1692 65),(R Z6494 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1971 u104 104),(R (R Z6783 u28 28) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z887 u20 20),Z5988,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2243,(R Z7648 u28 28),Z2243,Z2243⟩,Z3613,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z6236 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2548 121),Z3863,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5175 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1277 121),Z6260,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2581 u54 54) u58 58),Z3880⟩,⟨⟨(R u7 Z340 7),(R Z5349 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1712,(R Z6516 u104 104),Z1712,Z1712⟩,(R u57 Z2939 57),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z620,(R (R Z5568 u93 93) u117 117),Z620,Z620⟩,⟨(R Z1976 u104 104),Z6878,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3320,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6010 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2252,(R Z7738 u28 28),Z2252,Z2252⟩,Z3641,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5201 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1427,(R (R Z6330 u80 80) u104 104),Z1427,Z1427⟩,Z2656,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u65 Z430 65),(R Z5388 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1763,Z6592,Z1763,Z1763⟩,(R u121 Z2959 121),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z696,(R Z5617 u109 109),Z696,Z696⟩,⟨Z2083,Z7167,Z2083,Z2083⟩,Z3372,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R Z1047 u23 23),Z6068,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7852 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3707,(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5266,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6388,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2743 u54 54) u61 61),Z4331⟩,⟨⟨(R Z491 u90 90),(R (R Z5427 u93 93) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6664,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u57 Z3033 57),(R Z4853 u76 76)⟩,⟨⟨Z771,(R Z5794 u109 109),Z771,Z771⟩,⟨(R (R Z2161 u46 46) u58 58),Z7287,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3441,(R Z4976 u93 93)⟩,⟨⟨Z1115,Z6136,Z1115,Z1115⟩,(R u63 Z2411 63),Z3759,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z270,(R (R Z5323 u90 90) u117 117),Z270,Z270⟩,⟨(R u30 Z1620 30),Z6448,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u87 Z2858 87),(R Z4623 u109 109)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z5534 u93 93) u109 109),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1924,(R Z6704 u116 116),Z1924,Z1924⟩,(R Z3120 u128 128),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R u65 Z847 65),Z5866,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2220,(R Z7568 u28 28),Z2220,Z2220⟩,Z3545,(R Z5043 u117 117)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6184,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R (R Z2503 u80 80) u128 128),Z3829,(R (R Z5152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5181 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1358,(R Z6276 u104 104),Z1358,Z1358⟩,(R Z2608 u116 116),Z3884⟩,⟨⟨(R u7 Z344 7),(R Z5366 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1735 u36 36),(R Z6526 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2947 57),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5575 u93 93),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1987 7),Z6976,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z6022 u116 116),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2261,(R Z7755 u28 28),Z2261,Z2261⟩,Z3647,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5208 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6340 u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2661 u116 116),Z4231⟩,⟨⟨Z452,(R Z5400 u90 90),Z452,Z452⟩,⟨(R (R Z1788 u3 3) u36 36),Z6620,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u121 Z2963 121),(R (R Z4790 u76 76) u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5754,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u121 Z2112 121),(R Z7217 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382,(R Z4949 u90 90)⟩,⟨⟨Z1077,Z6100,Z1077,Z1077⟩,(R Z2321 u61 61),Z3713,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z5303 u117 117),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1554,Z6406,Z1554,Z1554⟩,(R u126 Z2813 126),(R Z4399 u93 93)⟩,⟨⟨Z499,Z5441,Z499,Z499⟩,⟨Z1879,(R Z6674 u104 104),Z1879,Z1879⟩,(R u121 Z3048 121),(R (R Z4860 u76 76) u109 109)⟩,⟨⟨Z779,Z5804,Z779,Z779⟩,⟨Z2177,Z7392,Z2177,Z2177⟩,Z3471,Z5006⟩,⟨⟨(R Z1126 u94 94),Z6148,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3775,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5330 u90 90) u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6468,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2885,Z4651⟩,⟨⟨Z551,(R Z5539 u93 93),Z551,Z551⟩,⟨Z1937,Z6731,Z1937,Z1937⟩,(R u126 Z3204 126),(R Z4886 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5964,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2236,(R Z7590 u28 28),Z2236,Z2236⟩,Z3564,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),Z6208,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R u57 Z2509 57),Z3840,(R (R (R Z5157 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1372,Z6292,Z1372,Z1372⟩,Z2613,(R Z4023 u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5375 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,(R Z6554 u28 28),Z1746,Z1746⟩,(R u121 Z2951 121),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z5582 u93 93) u117 117),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u7 Z1995 7),(R Z7043 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3339,Z4930⟩,⟨⟨Z958,Z6036,Z958,Z958⟩,⟨(R u100 Z2273 100),(R Z7765 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3665,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5227 u93 93) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1461,Z6358,Z1461,Z1461⟩,Z2665,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z461,(R (R Z5412 u90 90) u117 117),Z461,Z461⟩,⟨(R u100 Z1799 100),(R Z6634 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4796 u76 76) u90 90)⟩,⟨⟨(R u7 Z714 7),Z5771,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2125 121),(R Z7253 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388,Z4963⟩,⟨⟨Z1088,(R Z6112 u80 80),Z1088,Z1088⟩,(R u126 Z2391 126),Z3722,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5313 u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u63 Z1569 63),Z6416,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2825,(R Z4415 u93 93)⟩,⟨⟨(R Z515 u3 3),(R Z5511 u93 93),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1894,(R (R Z6684 u104 104) u116 116),Z1894,Z1894⟩,Z3071,(R Z4865 u76 76)⟩,⟨⟨Z811,(R Z5820 u109 109),Z811,Z811⟩,⟨Z2187,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2187,Z2187⟩,Z3498,Z5018⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6160,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,Z2459,Z3782,(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5335 u90 90) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1663 1),Z6484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2900 u54 54) u64 64),Z4683⟩,⟨⟨Z559,(R Z5548 u93 93),Z559,Z559⟩,⟨Z1957,(R Z6749 u80 80),Z1957,Z1957⟩,(R u63 Z3231 63),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z882,Z5980,Z882,Z882⟩,⟨Z2240,(R Z7594 u28 28),Z2240,Z2240⟩,Z3579,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R u87 Z1212 87),Z6224,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u121 Z2541 121),Z3860,(R (R Z5163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5197 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1389,(R Z6308 u80 80),Z1389,Z1389⟩,Z2632,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5380 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1753 100),Z6576,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2955 121),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨Z657,(R Z5604 u117 117),Z657,Z657⟩,⟨Z2044,(R Z7078 u80 80),Z2044,Z2044⟩,Z3353,(R Z4939 u90 90)⟩,⟨⟨Z1032,Z6048,Z1032,Z1032⟩,⟨(R u100 Z2282 100),(R (R Z7844 u104 104) u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3689,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5231 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6372,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2677,(R Z4291 u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5421 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1853 100),Z6652,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z3022 57),(R Z4829 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5780,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2145,Z7279,Z2145,Z2145⟩,Z3425,(R Z4970 u93 93)⟩,⟨⟨Z1108,Z6124,Z1108,Z1108⟩,Z2402,Z3738,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z259,(R Z5318 u90 90),Z259,Z259⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6432 u104 104),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u63 Z2833 63),Z4579⟩,⟨⟨Z535,(R (R Z5517 u93 93) u117 117),Z535,Z535⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6694 u116 116),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5829 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2196,(R (R Z7488 u80 80) u116 116),Z2196,Z2196⟩,Z3506,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6168,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R (R Z2475 u46 46) u64 64),Z3806,(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5341 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1698 65),Z6500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2926 u116 116) u128 128),(R Z4734 u76 76)⟩,⟨⟨(R Z570 u28 28),(R (R Z5563 u93 93) u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1972 u104 104),(R Z6789 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z897,(R Z5992 u28 28),Z897,Z897⟩,⟨Z2245,(R (R Z7650 u28 28) u116 116),Z2245,Z2245⟩,Z3618,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u57 Z1242 57),Z6240,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2556 u117 117),Z3864,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20329 ok20329)
