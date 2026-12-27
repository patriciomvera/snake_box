import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27435 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112155286634520) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8486421108292781178934) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 138003609108554) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 101166210170918) (lf 3227927) (lf 3227927))) (node (node (lf 221195) (lf 85764860084252) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 1035937872572366920) (lf 4228309023) (lf 4228309023)) (node (lf 121510263619740) (lf 101164196904968) (lf 121510263619740) (lf 121510263619740)) (node (lf 3375445) (lf 122058944872516) (lf 3375445) (lf 3375445))) (node (node (lf 100615985488019) (lf 3892674600) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933166964805) (lf 1130514566271811592) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084331) (lf 828753600296828940) (lf 61030211084331) (lf 61030211084331)) (lf 3408255)) (node (node (lf 10805829787) (lf 100061598367788) (lf 10805829787) (lf 10805829787)) (node (lf 130306155323533) (lf 1130494776672829472) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781975) (lf 7969741119849947774998) (lf 16577781975) (lf 16577781975)) (lf 100064618561590))) (node (node (node (lf 1335443) (lf 7113900056) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 1035927976967716918) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 630578719320277000) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 999917875672842278) (lf 3162407) (lf 3162407))) (node (node (lf 81605370723245044590002182) (lf 85767947124764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14161584323) (lf 9150621000632472748108) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 882780298453483528) (lf 6778806339) (lf 6778806339)) (node (lf 3539291) (lf 122060287049816) (lf 3539291) (lf 3539291))) (node (node (lf 48930482233353) (lf 1035927976698888232) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933703852041) (lf 1130514566540247052) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999)) (lf 116557292929048)) (node (node (lf 10805829789) (lf 109957203165228) (lf 10805829789) (lf 10805829789)) (node (lf 14966989007) (lf 138003608797220) (lf 14966989007) (lf 14966989007)) (node (lf 761917) (lf 999917874599100438) (lf 761917) (lf 761917)) (lf 126452897726522))) (node (node (node (lf 11074084997) (lf 125351036928024) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 1026937269984591930) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 7231799291609604079624) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424567) (lf 107764488126532) (lf 3424567) (lf 3424567))) (node (node (lf 10403094675) (lf 85767947239452) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115943860034904068) (lf 8486529212276024311894) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 125909316706469) (lf 122054918340616) (lf 125909316706469) (lf 125909316706469)) (lf 3457383)) (node (node (lf 10470252690) (lf 1035937872303685672) (lf 10470252690) (lf 10470252690)) (node (lf 58829979623499) (lf 122055723753492) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 720657308937617428) (lf 974931) (lf 974931)) (lf 85770967400476)) (node (node (lf 55528357437477) (lf 1117009263874179116) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027432137) (lf 138002265882666) (lf 14027432137) (lf 14027432137)) (node (lf 3260675) (lf 936833390257684506) (lf 3260675) (lf 3260675)) (lf 963886877550231636))) (node (node (node (lf 1368199) (lf 116555346771992) (lf 1368199) (lf 1368199)) (node (lf 2039993) (lf 1117019159478976570) (lf 2039993) (lf 2039993)) (node (lf 12765561280206010400794) (lf 7969714090555602108424) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162439) (lf 122060287705176) (lf 3162439) (lf 3162439))) (node (node (lf 117108525670547) (lf 9150503880653881835548) (lf 117108525670547) (lf 117108525670547)) (node (lf 8412670172896167502018) (lf 137999716098084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387704486) (lf 8781316788803793485836) (lf 130857387704486) (lf 130857387704486)) (lf 3424633)) (node (node (lf 88521223348365) (lf 1026938369496236072) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336231399437) (lf 1130534358420930582) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 936830093333495828) (lf 958565) (lf 958565)) (lf 9060565032)) (node (node (lf 100066766635142) (lf 963870381587251254) (lf 100066766635142) (lf 100066766635142)) (node (lf 102762974726248130400632900) (lf 138003609010238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3244301) (lf 882793494874718240) (lf 3244301) (lf 3244301)) (lf 1035953265466703883)))) (node (node (node (node (lf 548875) (lf 125351036780568) (lf 548875) (lf 548875)) (node (lf 11068532865973856010252) (lf 8486457137089800208438) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 135804653084887) (lf 138003609157712) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522841) (lf 909828290939273254) (lf 3522841) (lf 3522841))) (node (node (lf 42334217805837) (lf 918820090991149084) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564857) (lf 8412670172889455689804) (lf 1564857) (lf 1564857)) (node (lf 14966964382) (lf 855785093397463048) (lf 14966964382) (lf 14966964382)) (node (lf 3490133) (lf 114356189265990) (lf 3490133) (lf 3490133))) (node (node (lf 963857191810515078) (lf 117653515894824) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729796874311) (lf 137997836943368) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164705535475754) (lf 101164465569804) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85770966892555)) (node (node (lf 10671579287) (lf 1116992771199516716) (lf 10671579287) (lf 10671579287)) (node (lf 8117504253868195217548) (lf 1130511269347491872) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929)) (lf 1035927976698888203))) (node (node (node (lf 1089541) (lf 954863182198259736) (lf 1089541) (lf 1089541)) (node (lf 12013838485) (lf 954873077803057210) (lf 12013838485) (lf 12013838485)) (node (lf 5973401625) (lf 630578721601978376) (lf 5973401625) (lf 5973401625)) (node (lf 3326247) (lf 114361557975082) (lf 3326247) (lf 3326247))) (node (node (lf 13825720454) (lf 1116978477548273692) (lf 13825720454) (lf 13825720454)) (node (lf 1017928978064244931) (lf 963886875604074580) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789635) (lf 882780300735184904) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 50029859676187) (lf 112155286781992) (lf 50029859676187) (lf 50029859676187)) (node (lf 119311039013061) (lf 138003608600588) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960495) (lf 999881590580625428) (lf 7449960495) (lf 7449960495)) (lf 6039994379)) (node (node (lf 2885984291) (lf 954875276826345516) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 137999849930790) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 7010483408616565243930) (lf 1941725) (lf 1941725)) (lf 136347495383047))) (node (node (node (lf 13221601413) (lf 918844280247222296) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 117653784674362) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 999881589775319048) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440955) (lf 107764488405060) (lf 3440955) (lf 3440955))) (node (node (lf 12013723795) (lf 1116978477548388380) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311491) (lf 1117010363385987158) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 6051198665889813790732) (lf 125909249589412) (lf 125909249589412)) (lf 3457387)) (node (node (lf 18143888236557) (lf 112156226453544) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385855918090) (lf 1130491477466808342) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 8781370836397368541204) (lf 2056439) (lf 2056439)) (lf 100064618266664)) (node (node (lf 1368103) (lf 125351037190188) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 16845176874) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 7969732118148251156512) (lf 3449251) (lf 3449251)) (lf 1117009264881107028))) (node (node (node (lf 40134926082057) (lf 1035945568885194776) (lf 40134926082057) (lf 40134926082057)) (node (lf 11584834534455804051498) (lf 9150503904843137646664) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241869909) (lf 7969732104954111623176) (lf 6241869909) (lf 6241869909)) (node (lf 3293511) (lf 130854232637544) (lf 3293511) (lf 3293511))) (node (node (lf 14295474325) (lf 954848890023739420) (lf 14295474325) (lf 14295474325)) (node (lf 8412670172895966150788) (lf 1130480481410842632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 6125012663782550487052) (lf 66527500755045) (lf 66527500755045)) (lf 3539321)) (node (node (lf 720662262378037388) (lf 7114276904) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 100344827939109294114947084) (lf 137999044395034) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147495) (lf 7010456384819777716246) (lf 8121147495) (lf 8121147495)) (lf 3892674567)) (node (node (lf 1035927981061849222) (lf 100062672142390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307530437) (lf 1130514570298343492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 999917875270189088) (lf 3211535) (lf 3211535)) (lf 85764859985944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182366744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 8412679167994082541622) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621101266) (lf 16846143592) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3375389) (lf 101166210678822) (lf 3375389) (lf 3375389))) (node (node (lf 10470137988) (lf 85769020833820) (lf 10470137988) (lf 10470137988)) (node (lf 12752191648) (lf 9150548943038434689100) (lf 12752191648) (lf 12752191648)) (node (lf 5973352481) (lf 936849886690279432) (lf 5973352481) (lf 5973352481)) (node (lf 3424599) (lf 14899019846) (lf 3424599) (lf 3424599))) (node (node (lf 13745439023113) (lf 7113900072) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259986953) (lf 1130488178260787212) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 855760901994168332) (lf 7315742797) (lf 7315742797)) (lf 9060024344)) (node (node (lf 14966579351) (lf 117653516009516) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 138003608764448) (lf 1695823) (lf 1695823)) (node (lf 1693419988130267224) (lf 1071957876451164182) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1116992771199516683))) (node (node (node (lf 4630585349) (lf 1035927976698888216) (lf 4630585349) (lf 4630585349)) (node (lf 101167016476820) (lf 1117002666804314170) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120901717) (lf 828743704423596040) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 1071961172301299754) (lf 3260715) (lf 3260715))) (node (node (lf 2214731785) (lf 7822239228152575868956) (lf 2214731785) (lf 2214731785)) (node (lf 46734412161093) (lf 1117009263874228308) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 74773770584072) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375461)) (node (node (lf 50031738707987) (lf 125351036928040) (lf 50031738707987) (lf 50031738707987)) (node (lf 118761216090308) (lf 1130491477332590612) (lf 118761216090308) (lf 118761216090308)) (node (lf 16040902862) (lf 7231817312605183361044) (lf 16040902862) (lf 16040902862)) (lf 9060565016)) (node (node (lf 11208532131) (lf 1035940071326973996) (lf 11208532131) (lf 11208532131)) (node (lf 5436465225) (lf 138003608813606) (lf 5436465225) (lf 5436465225)) (node (lf 210014640652350) (lf 720660609754202138) (lf 210014640652350) (lf 210014640652350)) (lf 954873081225707592))) (node (node (node (lf 7231862348606289805445) (lf 1035937872303685656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653869361651925158) (lf 125351037190202) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962530504) (lf 693629114103578632) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244351) (lf 12348883014) (lf 3244351) (lf 3244351))) (node (node (lf 1220629) (lf 8412616103305648078876) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 1117019159478976602) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 85837127663781805736280084) (lf 1117004865827602472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13826097355) (lf 138001058545686) (lf 13826097355) (lf 13826097355)) (node (lf 2056419) (lf 972878684514615316) (lf 2056419) (lf 2056419)) (lf 109960223064104)) (node (node (lf 30239724216359) (lf 1035953265466703916) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430150867) (lf 16846143672) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 999890387479085088) (lf 3178761) (lf 3178761)) (lf 117656804737110))) (node (node (node (lf 79791760605869319544422404) (lf 126450683035672) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094124077) (lf 954873079279550536) (lf 4094124077) (lf 4094124077)) (node (lf 761933) (lf 828753600028393480) (lf 761933) (lf 761933)) (node (lf 3244363) (lf 936856480001867844) (lf 3244363) (lf 3244363))) (node (node (lf 30238650343447) (lf 1026906483659063324) (lf 30238650343447) (lf 30238650343447)) (node (lf 56630687899719) (lf 1130491476527284232) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 7969687071156861091852) (lf 66527500754985) (lf 66527500754985)) (lf 3391869)) (node (node (lf 990879889489035404) (lf 1117018059967332392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912724082829) (lf 137999044624410) (lf 114912724082829) (lf 114912724082829)) (node (lf 974935) (lf 720658408449245206) (lf 974935) (lf 974935)) (lf 136347495268363)) (node (node (lf 57727112224777) (lf 7896107283534492270646) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307415701) (lf 138003609059396) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 855785095276511268) (lf 3326223) (lf 3326223)) (lf 85767946993688)))) (node (node (node (node (lf 1597573) (lf 116553870049304) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 1035927976699183158) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951382) (lf 5682227753418909384712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178785) (lf 972868784883286054) (lf 3178785) (lf 3178785))) (node (node (lf 112160656171140) (lf 900805692213264412) (lf 112160656171140) (lf 112160656171140)) (node (lf 6644342851) (lf 1117004865827717196) (lf 6644342851) (lf 6644342851)) (node (lf 193519952724000) (lf 1071957875511640072) (lf 193519952724000) (lf 193519952724000)) (node (lf 3391835) (lf 972888577166475338) (lf 3391835) (lf 3391835))) (node (node (lf 48929945346057) (lf 918834384642424872) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333745221) (lf 137998104870924) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 7969903243938975268876) (lf 7315497005) (lf 7315497005)) (lf 100059182202891)) (node (node (lf 2214846493) (lf 7114014764) (lf 2214846493) (lf 2214846493)) (node (lf 5302214727) (lf 1130507971080994852) (lf 5302214727) (lf 5302214727)) (node (lf 136905708208312) (lf 972859988790263830) (lf 136905708208312) (lf 136905708208312)) (lf 9060433978))) (node (node (node (lf 2483200005) (lf 112155286781976) (lf 2483200005) (lf 2483200005)) (node (lf 34638307581975) (lf 112157300195386) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 666607518621007880) (lf 66526426865689) (lf 66526426865689)) (node (lf 3457325) (lf 104465953243198) (lf 3457325) (lf 3457325))) (node (node (lf 1543675923) (lf 900805692213379100) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150469) (lf 1117009263874359380) (lf 55530505150469) (lf 55530505150469)) (node (lf 107598678076773038304280612) (lf 936823496263729160) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 918844280247222312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 118761216090248) (lf 1130507970007253012) (lf 118761216090248) (lf 118761216090248)) (node (lf 15973843152) (lf 6125039689778361270292) (lf 15973843152) (lf 15973843152)) (lf 85770966990876)) (node (node (lf 15235080355) (lf 116554273030188) (lf 15235080355) (lf 15235080355)) (node (lf 12396576851988690042896) (lf 16845832234) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 101165405093914) (lf 3187075) (lf 3187075)) (lf 1035937872303685643))) (node (node (node (lf 319495) (lf 1117004865827602456) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 1035953265466703930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 828750301493461000) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178821) (lf 111063023288394) (lf 3178821) (lf 3178821))) (node (node (lf 10182728842672787832836) (lf 918820091930968092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 125908377247941) (lf 1117018059967381604) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 7674512144379207122956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547)) (node (node (lf 88521223397525) (lf 1035944469373550632) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535388921925) (lf 1130514567211335702) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 882786897804951572) (lf 1859763) (lf 1859763)) (lf 9060433960)) (node (node (lf 88859811084653856798556166) (lf 1117019159478976556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 138001460543550) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 101165808025632) (lf 3293449) (lf 3293449)) (lf 126452897726554))) (node (node (node (lf 109960357789828) (lf 125351439925272) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638576148527) (lf 1026930672914874440) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241755165) (lf 7969741112153366380552) (lf 6241755165) (lf 6241755165)) (node (lf 3178833) (lf 7969930296323065118788) (lf 3178833) (lf 3178833))) (node (node (lf 84022336846697872777953286) (lf 1035913683316555804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821735768226848774) (lf 138001058430984) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139051561) (lf 720652910891106316) (lf 57731139051561) (lf 57731139051561)) (lf 3506557)) (node (node (lf 4228128799) (lf 100059450884140) (lf 4228128799) (lf 4228128799)) (node (lf 130305886871693) (lf 138003608715290) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986667575) (lf 7969732112650693017622) (lf 7986667575) (lf 7986667575)) (lf 954863185621057590)) (node (node (lf 58827831877675) (lf 900819988146356278) (lf 58827831877675) (lf 58827831877675)) (node (lf 972894631594852500) (lf 138004682096710) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277077) (lf 7969903257133114802212) (lf 3277077) (lf 3277077)) (lf 2953117720))))) (node (node (node (node (node (lf 286725) (lf 116553870016536) (lf 286725) (lf 286725)) (node (lf 11068316684945203691532) (lf 918834386655871030) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12618104419557713788998) (lf 138002266128458) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 352267) (lf 819740897712603164) (lf 352267) (lf 352267)) (node (lf 11732412989545260630046) (lf 9150620998433449492552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967029966) (lf 972852292208640008) (lf 14967029966) (lf 14967029966)) (node (lf 3391829) (lf 111057654333510) (lf 3391829) (lf 3391829))) (node (node (lf 118209782145171) (lf 109955994976296) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729259987013) (lf 1130517864806744072) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 747674508655378444) (lf 61030076801099) (lf 61030076801099)) (lf 3441023)) (node (node (lf 10805829783) (lf 1026920777309929516) (lf 10805829783) (lf 10805829783)) (node (lf 121509793800333) (lf 137999447048224) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 999890386807996438) (lf 16577781943) (lf 16577781943)) (lf 100061598367755))) (node (node (node (lf 1597587) (lf 136347495268376) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 9150620988537844842550) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 7453115184498247565320) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227943) (lf 972868785957175334) (lf 3227943) (lf 3227943))) (node (node (lf 1302663) (lf 1026906483658686492) (lf 1302663) (lf 1302663)) (node (lf 15235326147) (lf 1117004865827848268) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 7453367386077380771848) (lf 6778806307) (lf 6778806307)) (node (lf 3318163) (lf 130856782774376) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454868) (lf 100062672109608) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 57729796874249) (lf 1130517865075179532) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960551) (lf 828744804740546580) (lf 7449960551) (lf 7449960551)) (lf 117656804573208)) (node (node (lf 10805821596) (lf 1035937872303685676) (lf 10805821596) (lf 10805821596)) (node (lf 16040730831) (lf 137999849701414) (lf 16040730831) (lf 16040730831)) (node (lf 1711431637323710524) (lf 972859989864153110) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 126450682773515))) (node (node (node (lf 13221568645) (lf 126450682773528) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 1035944469373550650) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 675614715594063880) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522871) (lf 909834889216999492) (lf 3522871) (lf 3522871))) (node (node (lf 12013707411) (lf 1026906483658801180) (lf 12013707411) (lf 12013707411)) (node (lf 117111478853827) (lf 9150611998930776129622) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 5534689831825006821388) (lf 130307497435301) (lf 130307497435301)) (lf 3309929)) (node (node (lf 10604470418) (lf 109958276907048) (lf 10604470418) (lf 10604470418)) (node (lf 58829979607107) (lf 138003608666132) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091)) (lf 1035913685262712860)) (node (node (lf 15369281699) (lf 117653784674348) (lf 15369281699) (lf 15369281699)) (node (lf 114912791199944) (lf 138002668585002) (lf 114912791199944) (lf 114912791199944)) (node (lf 3293443) (lf 84669375234074) (lf 3293443) (lf 3293443)) (lf 116557292978260))) (node (node (node (lf 1122313) (lf 1117009263874179096) (lf 1122313) (lf 1122313)) (node (lf 34638710399003) (lf 136347495776314) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558295504352788506) (lf 999887087333539848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211591) (lf 118759604682840) (lf 3211591) (lf 3211591))) (node (node (lf 14295408787) (lf 954848888949997596) (lf 14295408787) (lf 14295408787)) (node (lf 7822338331541218279556) (lf 16845283370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255434215590) (lf 6051207673089068548108) (lf 135255434215590) (lf 135255434215590)) (lf 3449251)) (node (node (lf 121506840682645) (lf 1035945568885194792) (lf 121506840682645) (lf 121506840682645)) (node (lf 59928820162629) (lf 1130491477735243802) (lf 59928820162629) (lf 59928820162629)) (node (lf 958549) (lf 972858890352525332) (lf 958549) (lf 958549)) (lf 136348502523944)) (node (node (lf 126455045701766) (lf 100061598400566) (lf 126455045701766) (lf 126455045701766)) (node (lf 102762974726248130400632852) (lf 138001460822078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260685) (lf 972865486348402720) (lf 3260685) (lf 3260685)) (lf 126450951569419)))) (node (node (node (node (lf 286739) (lf 126450682626072) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 954863183674900534) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 138002668781648) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 936849888703545382) (lf 3195163) (lf 3195163))) (node (node (lf 80999653353768227677749252) (lf 954848888546983964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819308705) (lf 8486457149184428113996) (lf 12819308705) (lf 12819308705)) (node (lf 122609909481630) (lf 882806691161735176) (lf 122609909481630) (lf 122609909481630)) (node (lf 3539285) (lf 122060286918726) (lf 3539285) (lf 3539285))) (node (node (lf 963870385950048390) (lf 6040158248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355929156955920744490) (lf 909828289194442764) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 9060171787)) (node (node (lf 12819095707) (lf 109955995090988) (lf 12819095707) (lf 12819095707)) (node (lf 8707800064226900869260) (lf 137999447277600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13872496543863466164312) (lf 972878684648833046) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 100064618692662))) (node (node (node (lf 872488965) (lf 963870381587218456) (lf 872488965) (lf 872488965)) (node (lf 12416491669) (lf 963880277192015930) (lf 12416491669) (lf 12416491669)) (node (lf 48934106505241) (lf 5534689829625983565832) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457321) (lf 118759604551722) (lf 3457321) (lf 3457321))) (node (node (lf 1140957193) (lf 819740897981153308) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 9150548947436481200212) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 936823494653034504) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 50029725442067) (lf 116553870164008) (lf 50029725442067) (lf 50029725442067)) (node (lf 114912455598217) (lf 1130534357749841932) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927759) (lf 675621314945531924) (lf 7449927759) (lf 7449927759)) (lf 125353386082328)) (node (node (lf 2886000675) (lf 963882476215304236) (lf 2886000675) (lf 2886000675)) (node (lf 1071978771065200842) (lf 1130514568285077542) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16779149532) (lf 7231844337501482516506) (lf 16779149532) (lf 16779149532)) (lf 136348502523962))) (node (node (node (lf 11074183301) (lf 954873077803057176) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 1026938369496236090) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117012018962530504) (lf 675614717875765256) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3473723) (lf 114361557975110) (lf 3473723) (lf 3473723))) (node (node (lf 14161207443) (lf 7527172387765978988572) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 125351439925338) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062975421309026468) (lf 6124985642184786214924) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506539)) (node (node (lf 33537319477275) (lf 1026932871938015272) (lf 33537319477275) (lf 33537319477275)) (node (lf 99740291233317385788735498) (lf 1130493676490096662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651)) (lf 3892641799)) (node (node (lf 25841275035683) (lf 126450683035692) (lf 25841275035683) (lf 25841275035683)) (node (lf 6107619411) (lf 138004682096682) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795)) (lf 1117009263874179083))) (node (node (node (lf 79790579942186610048679940) (lf 117654858416152) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11584834534455804051482) (lf 7896161336625625464904) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869901) (lf 999889286356828168) (lf 6241869901) (lf 6241869901)) (node (lf 3342663) (lf 882809985267433534) (lf 3342663) (lf 3342663))) (node (node (lf 14295408773) (lf 9150539909450900865052) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167501956) (lf 1130484879457419272) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 7010456379322219577356) (lf 57731273498697) (lf 57731273498697)) (lf 3187075)) (node (node (lf 990879889489084564) (lf 136347495645224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100344827939107644646129676) (lf 138001058578458) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147479) (lf 693636812966674454) (lf 8121147479) (lf 8121147479)) (lf 109960223064108)) (node (node (lf 22542605918217) (lf 1116992771199549494) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330785989) (lf 1130517868833275972) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244303) (lf 972865487422292000) (lf 3244303) (lf 3244303)) (lf 85765799510040)))) (node (node (node (node (lf 1106053) (lf 3892674584) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 8486466144289054965814) (lf 7449468967) (lf 7449468967)) (node (lf 999917878962176150) (lf 138004683014254) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3391773) (lf 1071957877524906022) (lf 3391773) (lf 3391773))) (node (node (lf 112160656171140) (lf 1116978477548240924) (lf 112160656171140) (lf 112160656171140)) (node (lf 1597507) (lf 1026932871938129996) (lf 1597507) (lf 1597507)) (node (lf 193520221225040) (lf 972878683709308936) (lf 193520221225040) (lf 193520221225040)) (node (lf 3490135) (lf 130856782774342) (lf 3490135) (lf 3490135))) (node (node (lf 48929945346069) (lf 136347495268392) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852101) (lf 1130491476795719692) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 882782497476739084) (lf 7315742765) (lf 7315742765)) (lf 2952986631)) (node (node (lf 14966841503) (lf 6040272940) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 137999447556128) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 882787995034877974) (lf 136905775325369) (lf 136905775325369)) (lf 112155286781959))) (node (node (node (lf 1409392645) (lf 100062672109592) (lf 1409392645) (lf 1409392645)) (node (lf 11946721428) (lf 112156226453562) (lf 11946721428) (lf 11946721428)) (node (lf 5973385241) (lf 666607516339306504) (lf 5973385241) (lf 5973385241)) (node (lf 3309867) (lf 6979895338) (lf 3309867) (lf 3309867))) (node (node (lf 5435957257) (lf 8412535038512355262492) (lf 5435957257) (lf 5435957257)) (node (lf 55530505183301) (lf 1026937270387376212) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7674755336560062316552) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 85231410240267290920763402) (lf 126450682773544) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 972891882211803272) (lf 1130494775867523092) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1958125) (lf 693635711173345300) (lf 1958125) (lf 1958125)) (lf 136347495104519)) (node (node (lf 12013838499) (lf 112157300195372) (lf 12013838499) (lf 12013838499)) (node (lf 5436448841) (lf 137999850209318) (lf 5436448841) (lf 5436448841)) (node (lf 25636552766) (lf 828753601236353050) (lf 25636552766) (lf 25636552766)) (lf 963880280480464968))) (node (node (node (lf 1105927) (lf 109958276907032) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 126450683035706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 7969687068957837836296) (lf 136354006221000) (lf 136354006221000)) (node (lf 3277119) (lf 130854232637510) (lf 3277119) (lf 3277119))) (node (node (lf 46730922074131) (lf 8486403079600620503068) (lf 46730922074131) (lf 46730922074131)) (node (lf 125908377215173) (lf 136347495776346) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 7231790286609372577804) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 963886874261880872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13691871426) (lf 1130507970141470742) (lf 13691871426) (lf 13691871426)) (node (lf 2056403) (lf 882786895523250196) (lf 2056403) (lf 2056403)) (lf 116557292929064)) (node (node (lf 56628540153895) (lf 125351439925292) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 16845832296) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 101165807747104) (lf 3211529) (lf 3211529)) (lf 1117010363385823239))) (node (node (node (lf 79791760605869320014209030) (lf 7114276888) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4094124061) (lf 9150539933640156676168) (lf 4094124061) (lf 4094124061)) (node (lf 761885) (lf 7231871349203642138632) (lf 761885) (lf 761885)) (node (lf 3375437) (lf 972885277557702724) (lf 3375437) (lf 3375437))) (node (node (lf 47830836387863) (lf 1116978477548650524) (lf 47830836387863) (lf 47830836387863)) (node (lf 98530627489893313900199942) (lf 1130493675550572552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 6125039685380314759180) (lf 57731273269289) (lf 57731273269289)) (lf 3416479)) (node (node (lf 1302559) (lf 126450951569448) (lf 1302559) (lf 1302559)) (node (lf 121509793849541) (lf 1130514567479771162) (lf 121509793849541) (lf 121509793849541)) (node (lf 974903) (lf 7969714098252183502870) (lf 974903) (lf 974903)) (lf 100064618299446)) (node (node (lf 1333122667058085924) (lf 900819987072614454) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 121510330671253) (lf 138002265882694) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 972878685588357156) (lf 3178773) (lf 3178773)) (lf 1026906483658555416)))) (node (node (node (node (lf 1204359) (lf 117653515894808) (lf 1204359) (lf 1204359)) (node (lf 1499315) (lf 1116992771199811638) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 5903588682303826657288) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 122056931328038) (lf 3211553) (lf 3211553))) (node (node (lf 253969) (lf 918820090991181852) (lf 253969) (lf 253969)) (node (lf 5033746499) (lf 1026932872340865100) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 855758700689211400) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 122059347525706) (lf 3440987) (lf 3440987))) (node (node (lf 18143619751945) (lf 954863182198259752) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166948361) (lf 1130507969470382092) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 999910177346502668) (lf 1941733) (lf 1941733)) (lf 9060171800)) (node (node (lf 2214830105) (lf 136347495383084) (lf 2214830105) (lf 2214830105)) (node (lf 7449731147) (lf 137999715713060) (lf 7449731147) (lf 7449731147)) (node (lf 16711876792) (lf 122055857586198) (lf 16711876792) (lf 16711876792)) (lf 6040272907))) (node (node (node (lf 4630683653) (lf 116553870163992) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 1117004865827602490) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 5903633718300100444168) (lf 8120901705) (lf 8120901705)) (node (lf 3522861) (lf 972881985465417790) (lf 3522861) (lf 3522861))) (node (node (lf 1812111379) (lf 918820090991296540) (lf 1812111379) (lf 1812111379)) (node (lf 55531042021381) (lf 1026938369496268886) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678058756990325784612) (lf 999917873659576328) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539301)) (node (node (lf 87421711769747) (lf 954873077803057192) (lf 87421711769747) (lf 87421711769747)) (node (lf 972891882211803272) (lf 1130511268542185492) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 958563) (lf 828750302298767380) (lf 958563) (lf 958563)) (lf 819740903148535836)) (node (node (lf 1017911383462019235) (lf 1026937269984591916) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 114912858317001) (lf 138001460477994) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 972878684917268506) (lf 3195139) (lf 3195139)) (lf 109960223342664))) (node (node (node (lf 581639) (lf 963886874261880856) (lf 581639) (lf 581639)) (node (lf 1515703) (lf 125351439925306) (lf 1515703) (lf 1515703)) (node (lf 1558296054712647754) (lf 7010483398720960593928) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3195205) (lf 122059750834256) (lf 3195205) (lf 3195205))) (node (node (lf 83418980732527781374738436) (lf 8412634117704157593628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 117111747289221) (lf 1117019159479009382) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 7969660049559096819724) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3252619)) (node (node (lf 88521223397517) (lf 116555346772008) (lf 88521223397517) (lf 88521223397517)) (node (lf 59928820162635) (lf 1130517865746268182) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 936830091722801172) (lf 1728691) (lf 1728691)) (lf 6040125451)) (node (node (lf 88859811120685952419553286) (lf 136347495776300) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1744981) (lf 1130514569895690302) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 1071957877122252832) (lf 3326217) (lf 3326217)) (lf 126450683035659))) (node (node (node (lf 13422895238) (lf 1117018059967332376) (lf 13422895238) (lf 13422895238)) (node (lf 4228341815) (lf 1117002666804461640) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 999890385868472328) (lf 14832804045) (lf 14832804045)) (node (lf 3211601) (lf 936856481612562500) (lf 3211601) (lf 3211601))) (node (node (lf 84023517438318590189256710) (lf 9150620974244193681436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768159698950) (lf 1130507969201946632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7969714092754625363980) (lf 66527500509225) (lf 66527500509225)) (lf 3539325)) (node (node (lf 2080595991) (lf 900819985864507436) (lf 2080595991) (lf 2080595991)) (node (lf 121510062301381) (lf 137999044902938) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130791) (lf 738672809240461334) (lf 16712130791) (lf 16712130791)) (lf 954863182198259723)) (node (node (lf 90067113590792198824411146) (lf 9150485880549023481910) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990909030104334484) (lf 1130517869235929162) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326229) (lf 999917875538624548) (lf 3326229) (lf 3326229)) (lf 100059182333976))))) (node (node (node (node (node (lf 548869) (lf 117653515862040) (lf 548869) (lf 548869)) (node (lf 11068532865973856059428) (lf 9150503894947532996662) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12618104419557713788950) (lf 1130534361910591562) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293463) (lf 882806693175001126) (lf 3293463) (lf 3293463))) (node (node (lf 614411) (lf 85765799608348) (lf 614411) (lf 614411)) (node (lf 12819292319) (lf 1117002666804592712) (lf 12819292319) (lf 12819292319)) (node (lf 122609909481630) (lf 74773770354696) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424597) (lf 972891874627551302) (lf 3424597) (lf 3424597))) (node (node (lf 118209782210711) (lf 112155286667304) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 101164465340428) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)) (node (node (lf 12819112095) (lf 1035927976698888236) (lf 12819112095) (lf 12819112095)) (node (lf 130305886822541) (lf 138001058627616) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 882806692101259286) (lf 16577650871) (lf 16577650871)) (lf 1026920777309929483))) (node (node (node (lf 1597603) (lf 100059450884120) (lf 1597603) (lf 1597603)) (node (lf 12416606373) (lf 1116992771199942710) (lf 12416606373) (lf 12416606373)) (node (lf 5973401673) (lf 7674476113383164837896) (lf 5973401673) (lf 5973401673)) (node (lf 3260711) (lf 122056931606566) (lf 3260711) (lf 3260711))) (node (node (lf 1695879) (lf 1035913683047645212) (lf 1695879) (lf 1695879)) (node (lf 14161633475) (lf 8412679184486756958292) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 7674728314962298044424) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 10330573015638421454856) (lf 1116992771199516712) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 57730333745161) (lf 1130522263121756172) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076833871) (lf 675621312663830548) (lf 61030076833871) (lf 61030076833871)) (lf 117653515730955)) (node (node (lf 1335331) (lf 109958276907052) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 138001058676774) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 122055857864726) (lf 2056429) (lf 2056429)) (lf 7114014727))) (node (node (node (lf 10000375941) (lf 7114014744) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091735) (lf 116555346772026) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043093) (lf 7674521149379438624776) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359035) (lf 936856486981271620) (lf 3359035) (lf 3359035))) (node (node (lf 14161191059) (lf 1035913683047759900) (lf 14161191059) (lf 14161191059)) (node (lf 125907571876035) (lf 1035945569153761366) (lf 125907571876035) (lf 125907571876035)) (node (lf 129757741859012) (lf 5682263784414951669772) (lf 129757741859012) (lf 129757741859012)) (lf 3359083)) (node (node (lf 1286173) (lf 1117002666804314152) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 1130534358286712852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 999887088138846228) (lf 679987) (lf 679987)) (lf 1035913683047514123)) (node (node (lf 15369281669) (lf 1035945568885194796) (lf 15369281669) (lf 15369281669)) (node (lf 1728595) (lf 138003205521450) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 999917874867535898) (lf 3318163) (lf 3318163)) (lf 1035944471588290644))) (node (node (node (lf 22541666230281) (lf 117653784674328) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638576115739) (lf 8486421118188385828936) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810525) (lf 720650714149552136) (lf 1810525) (lf 1810525)) (node (lf 3227975) (lf 14899675240) (lf 3227975) (lf 3227975))) (node (node (lf 10537312389) (lf 8412670146501176623132) (lf 10537312389) (lf 10537312389)) (node (lf 8412634141899923931268) (lf 138002266234954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255904018598) (lf 675616914617319436) (lf 135255904018598) (lf 135255904018598)) (lf 3473785)) (node (node (lf 121506840682637) (lf 1117010363385823272) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535388872717) (lf 1130493676758532122) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543)) (lf 100064618266668)) (node (node (lf 1035927981061849222) (lf 1026920777309962294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726246480931749908) (lf 1130534361105285182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326221) (lf 87967910117408) (lf 3326221) (lf 3326221)) (lf 1117019159478976523)))) (node (node (node (node (lf 548883) (lf 7113867288) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 9150539923744552026166) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415255) (lf 1130534362313244752) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244315) (lf 972878685722574886) (lf 3244315) (lf 3244315))) (node (node (lf 81000833945388945089052676) (lf 1026906483658653724) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564833) (lf 954875278302806092) (lf 1564833) (lf 1564833)) (node (lf 122609909481630) (lf 101164197134344) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359063) (lf 118754235842630) (lf 3359063) (lf 3359063))) (node (node (lf 963870386419851398) (lf 125351036813352) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57730333745223) (lf 1130484879725854732) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 936849886958714892) (lf 1941613) (lf 1941613)) (lf 136348502523915)) (node (node (lf 14966579355) (lf 112155286781996) (lf 14966579355) (lf 14966579355)) (node (lf 8707854109071898132620) (lf 1130514567882424352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1693419988264583272) (lf 122058139942934) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116992771199516679))) (node (node (node (lf 1409359877) (lf 100061598367768) (lf 1409359877) (lf 1409359877)) (node (lf 12349489316) (lf 1026930672914726970) (lf 12349489316) (lf 12349489316)) (node (lf 66526426882073) (lf 5682263782215928414216) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 14899675178) (lf 3195179) (lf 3195179))) (node (node (lf 2214731789) (lf 7379517370382741323804) (lf 2214731789) (lf 2214731789)) (node (lf 46734143692867) (lf 1026937269984641108) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 972852292208869384) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 50031738724379) (lf 117653516009512) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502109321) (lf 1130485979774369812) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 6125012668180596998164) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 126452897726488)) (node (node (lf 3422904355) (lf 112156226453548) (lf 3422904355) (lf 3422904355)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (node (lf 7986864191) (lf 720660607472500762) (lf 7986864191) (lf 7986864191)) (lf 136347495383051))) (node (node (node (lf 13221666949) (lf 963880277192015896) (lf 13221666949) (lf 13221666949)) (node (lf 135802505322647) (lf 1035945568885194810) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311374647496) (lf 5903651732698609958920) (lf 119311374647496) (lf 119311374647496)) (node (lf 3506491) (lf 118759604551750) (lf 3506491) (lf 3506491))) (node (node (lf 12013756563) (lf 7822320292945868685340) (lf 12013756563) (lf 12013756563)) (node (lf 117111747322053) (lf 1117018059967332442) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741613220) (lf 666609713483513868) (lf 129757741613220) (lf 129757741613220)) (lf 3211631)) (node (node (lf 15944730714125) (lf 1035940071326973992) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263389532354) (lf 1130494776001740822) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023635) (lf 999890386673778708) (lf 2023635) (lf 2023635)) (lf 9060171816)) (node (node (lf 30239321546787) (lf 7114276908) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839151123) (lf 138001461477438) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 747685503771656224) (lf 3547567) (lf 3547567)) (lf 1035945571099918422))) (node (node (node (lf 79791760533807327459983364) (lf 1117010363385823256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11584825526706189451290) (lf 954873078205808712) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869853) (lf 738665112659066888) (lf 6241869853) (lf 6241869853)) (node (lf 3457353) (lf 936853181466984510) (lf 3457353) (lf 3457353))) (node (node (lf 954848892909928580) (lf 8486466129995403804700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 47834058006599) (lf 1130485978969063432) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498665) (lf 7231817308207136849932) (lf 57731273498665) (lf 57731273498665)) (lf 3219847)) (node (node (lf 990879889489084556) (lf 1035953265466703912) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912724082885) (lf 1130507970409906202) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 828750302432985110) (lf 8121147447) (lf 8121147447)) (lf 112159246352428)) (node (node (lf 57727112241189) (lf 7527172402059630149686) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510599237829) (lf 1130522266879852612) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687)) (lf 900805692213133336)))) (node (node (node (node (lf 1204357) (lf 109955994976280) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 9150548930943806783542) (lf 7449600047) (lf 7449600047)) (node (lf 1108004270019068054) (lf 138004682096744) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490077) (lf 882796791127900198) (lf 3490077) (lf 3490077))) (node (node (lf 13691363460) (lf 819740897712635932) (lf 13691363460) (lf 13691363460)) (node (lf 4765294659) (lf 1035940071327088716) (lf 4765294659) (lf 4765294659)) (node (lf 193520221224992) (lf 122058139828232) (lf 193520221224992) (lf 193520221224992)) (node (lf 3539287) (lf 130849266532422) (lf 3539287) (lf 3539287))) (node (node (lf 18143619768329) (lf 100059450884136) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 7969876222341210996748) (lf 7315693645) (lf 7315693645)) (lf 2952986635)) (node (node (lf 8191210140627843104918) (lf 125351036928044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436465223) (lf 1130534359092019232) (lf 5436465223) (lf 5436465223)) (node (lf 16712122584) (lf 882787997316579350) (lf 16712122584) (lf 16712122584)) (lf 112155286781963))) (node (node (node (lf 2483134469) (lf 1116992771199516696) (lf 2483134469) (lf 2483134469)) (node (lf 12349374612) (lf 1026932871938015290) (lf 12349374612) (lf 12349374612)) (node (lf 66526426865737) (lf 7969660047360073564168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375405) (lf 118754235842602) (lf 3375405) (lf 3375405))) (node (node (lf 5436088337) (lf 8486322014807327686684) (lf 5436088337) (lf 5436088337)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 7969903241739952013320) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 85232590831888008332066826) (lf 7114014760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114362699776136) (lf 137998641741844) (lf 114362699776136) (lf 114362699776136)) (node (lf 1958097) (lf 7969687075554907602964) (lf 1958097) (lf 1958097)) (lf 136348502523928)) (node (node (lf 15235063971) (lf 1117004865827602476) (lf 15235063971) (lf 15235063971)) (node (lf 5436448785) (lf 1130534359494672422) (lf 5436448785) (lf 5436448785)) (node (lf 25636487230) (lf 101165404864538) (lf 25636487230) (lf 25636487230)) (lf 1026930675263766600))) (node (node (node (lf 73735) (lf 1117002666804314136) (lf 73735) (lf 73735)) (node (lf 9076626847213796245654) (lf 7114276922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006204616) (lf 693629116385280008) (lf 136354006204616) (lf 136354006204616)) (node (lf 3350935) (lf 936859785516154954) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 9150485866255372320796) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111478853765) (lf 1035953265735155812) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 666609715362562060) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 85837127663780156267462668) (lf 116554273030184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13826089154) (lf 1130511268676403222) (lf 13826089154) (lf 13826089154)) (node (lf 2056371) (lf 7453367392674450538516) (lf 2056371) (lf 2056371)) (lf 117656804573224)) (node (node (lf 30239724199971) (lf 1117018059967332396) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916691) (lf 138004682702958) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 972878685319921696) (lf 3227913) (lf 3227913)) (lf 1117010364392734806))) (node (node (node (lf 9195012228) (lf 136347495645208) (lf 9195012228) (lf 9195012228)) (node (lf 4094009373) (lf 963880278534307912) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 747672309632122888) (lf 6241820749) (lf 6241820749)) (node (lf 3440973) (lf 107759119417412) (lf 3440973) (lf 3440973))) (node (node (lf 47832447000599) (lf 1026906484061798428) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217785703672605851654) (lf 1130494775062216712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 7010483400919983849484) (lf 66527500738633) (lf 66527500738633)) (lf 3441021)) (node (node (lf 2214846491) (lf 1117019159478976552) (lf 2214846491) (lf 2214846491)) (node (lf 130305886871749) (lf 1130517866014703642) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 999887088273063958) (lf 7986798679) (lf 7986798679)) (lf 100059450884107)) (node (node (lf 58827026571307) (lf 8412616117599299239990) (lf 58827026571307) (lf 58827026571307)) (node (lf 990910679573217476) (lf 138002668585030) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195157) (lf 101166076461092) (lf 3195157) (lf 3195157)) (lf 85769020735512)))) (node (node (node (node (lf 1335431) (lf 6040158232) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 1026920777712959542) (lf 1466531) (lf 1466531)) (node (lf 5973401685) (lf 6124949611188743929864) (lf 5973401685) (lf 5973401685)) (node (lf 3244321) (lf 91266445000742) (lf 3244321) (lf 3244321))) (node (node (lf 385041) (lf 954848888547016732) (lf 385041) (lf 385041)) (node (lf 5570617411) (lf 9150611993433217990732) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 7969849198544423469064) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 972891875701358672) (lf 3473755) (lf 3473755))) (node (node (lf 48930482233365) (lf 100061598367784) (lf 48930482233365) (lf 48930482233365)) (node (lf 57729259970569) (lf 1130511268005314572) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941709) (lf 999917873928011788) (lf 1941709) (lf 1941709)) (lf 109960223064088)) (node (node (lf 2214797329) (lf 918844280247222316) (lf 2214797329) (lf 2214797329)) (node (lf 7449731143) (lf 1130514568150859812) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 82470351978518) (lf 893021) (lf 893021)) (lf 125351036928007))) (node (node (node (lf 9463472261) (lf 117653516009496) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 963886874261880890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973286937) (lf 6124994647185017716744) (lf 5973286937) (lf 5973286937)) (node (lf 3359031) (lf 122058542874686) (lf 3359031) (lf 3359031))) (node (node (lf 1812127763) (lf 954848888547131420) (lf 1812127763) (lf 1812127763)) (node (lf 97926090784102505085681668) (lf 1035945568885227606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 972852293282758664) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079)) (node (node (lf 86871888846994) (lf 963880277192015912) (lf 86871888846994) (lf 86871888846994)) (node (lf 1663051) (lf 137998641971220) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7010483405318030360596) (lf 958547) (lf 958547)) (lf 900805696441352220)) (node (node (lf 1351717) (lf 1035944469373550636) (lf 1351717) (lf 1351717)) (node (lf 14027448525) (lf 138001863180330) (lf 14027448525) (lf 14027448525)) (node (lf 3227907) (lf 122058139975706) (lf 3227907) (lf 3227907)) (lf 1117002667811340360))) (node (node (node (lf 1122439) (lf 1026937269984591896) (lf 1122439) (lf 1122439)) (node (lf 16711622839) (lf 1117018059967332410) (lf 16711622839) (lf 16711622839)) (node (lf 1558296054712647706) (lf 7231844327605877866504) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3227973) (lf 114361558171728) (lf 3227973) (lf 3227973))) (node (node (lf 10182981044251920580612) (lf 8486421093999130017820) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125907840311429) (lf 137998105485324) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 999880490532110348) (lf 135805726941351) (lf 135805726941351)) (lf 3375481)) (node (node (lf 121506840682651) (lf 1117009263874179112) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535388921869) (lf 138003608682518) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126035161941164210) (lf 81370840350740) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 126452897726504)) (node (node (lf 88859811120685952352403462) (lf 900819985864540214) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734814781461) (lf 1130517868430622782) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 855771894828744736) (lf 3178765) (lf 3178765)) (lf 136348502523994))) (node (node (node (lf 13422895236) (lf 1117019159478976536) (lf 13422895236) (lf 13422895236)) (node (lf 4228341791) (lf 8486529204579442917448) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 747672311913824264) (lf 14832803997) (lf 14832803997)) (node (lf 3244369) (lf 999917877686108228) (lf 3244369) (lf 3244369))) (node (node (lf 84023517546408279848181766) (lf 1116978477548781596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 720652913172807692) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359103)) (node (node (lf 4228112411) (lf 918834384642424876) (lf 4228112411) (lf 4228112411)) (node (lf 114912724033677) (lf 1130534358689366042) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130775) (lf 828753600967917590) (lf 16712130775) (lf 16712130775)) (lf 963870384875814966)) (node (node (lf 90068884532267570048622602) (lf 7822338321638029361206) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990910679573102740) (lf 1130522267282505802) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162391) (lf 972867686445547556) (lf 3162391) (lf 3162391)) (lf 3892641816))))) (node (node (node (node (node (lf 286731) (lf 6040125464) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 7896161326730020814902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441748119) (lf 1130522267685158992) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 101166210400294) (lf 3326231) (lf 3326231))) (node (node (lf 1155085) (lf 900805692213231644) (lf 1155085) (lf 1155085)) (node (lf 12819284126) (lf 954875277229064268) (lf 12819284126) (lf 12819284126)) (node (lf 14967029918) (lf 1071931485487185928) (lf 14967029918) (lf 14967029918)) (node (lf 3473749) (lf 122059749982278) (lf 3473749) (lf 3473749))) (node (node (lf 819742003734659206) (lf 116553870049320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 48933703852103) (lf 138003608567816) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164705535475786) (lf 882806691430170636) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539327)) (node (node (lf 14966595743) (lf 100062672109612) (lf 14966595743) (lf 14966595743)) (node (lf 8707854109071898132676) (lf 1130507970812559392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117028512710705334) (lf 101165136658454) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1035927978913873974))) (node (node (node (lf 873787397950718084) (lf 900819985864507416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416606357) (lf 918844280247222330) (lf 12416606357) (lf 12416606357)) (node (lf 8120901719) (lf 7969624018563054534664) (lf 8120901719) (lf 8120901719)) (node (lf 3309863) (lf 1071978768245833766) (lf 3309863) (lf 3309863))) (node (node (lf 1695903) (lf 85769020866588) (lf 1695903) (lf 1695903)) (node (lf 15235375299) (lf 8486466160781729382484) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 7969876220142187741192) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 1269787) (lf 109955995090984) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485861384) (lf 122055186882572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960527) (lf 7969669061156398088212) (lf 7449960527) (lf 7449960527)) (lf 9060433944)) (node (node (lf 2617548835) (lf 1117002666804314156) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 1130507971215212582) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 6125039693076896153626) (lf 2056413) (lf 2056413)) (lf 9060565050))) (node (node (node (lf 11074117765) (lf 136347495383064) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 1117009263874179130) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 7969669054559328321544) (lf 136903762043081) (lf 136903762043081)) (node (lf 3391803) (lf 122058945527876) (lf 3391803) (lf 3391803))) (node (node (lf 10403111059) (lf 85769020981276) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289283) (lf 9150621006130030886998) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757741858980) (lf 5903624713299868942348) (lf 129757741858980) (lf 129757741858980)) (lf 3391851)) (node (node (lf 18143888236565) (lf 954875276826345512) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 1130488178931875862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13651122103079349665842) (lf 720657311219318804) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116978477548142603)) (node (node (lf 125355399856260) (lf 1117010363385823276) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 16846143530) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 972862188887408666) (lf 3350935) (lf 3350935)) (lf 1035944469373550603))) (node (node (node (lf 40134926016521) (lf 1026938369496236056) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638576050203) (lf 918844282260521032) (lf 34638576050203) (lf 34638576050203)) (node (lf 761947) (lf 828752500516749320) (lf 761947) (lf 761947)) (node (lf 3260743) (lf 130856783380590) (lf 3260743) (lf 3260743))) (node (node (lf 117108525670533) (lf 8486457122796149047324) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670170696942895236) (lf 16846143605) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 675616916899020812) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 121506572181645) (lf 126450683035688) (lf 121506572181645) (lf 121506572181645)) (node (lf 100344237589254090412032012) (lf 1130494776270176282) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 991351) (lf 828747003898052630) (lf 991351) (lf 991351)) (lf 100059182366731)) (node (node (lf 126456052375686) (lf 1035927976698921014) (lf 126456052375686) (lf 126456052375686)) (node (lf 102762974726248130400518164) (lf 138001863196740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162383) (lf 909815092638990368) (lf 3162383) (lf 3162383)) (lf 85764591550488)))) (node (node (node (node (lf 548899) (lf 136347495235608) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 963870381855916086) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 138003609223256) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277083) (lf 122058140074022) (lf 3277083) (lf 3277083))) (node (node (lf 112710479093893) (lf 1035913683047612444) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515681) (lf 9150539935839179931724) (lf 1515681) (lf 1515681)) (node (lf 6241787937) (lf 909828288926007304) (lf 6241787937) (lf 6241787937)) (node (lf 3408215) (lf 1071975465952673862) (lf 3408215) (lf 3408215))) (node (node (lf 18143619768341) (lf 126450682658856) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933166964745) (lf 1130485979237498892) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 122058139861004) (lf 7315742821) (lf 7315742821)) (lf 85770966892568)) (node (node (lf 12819095703) (lf 116553870164012) (lf 12819095703) (lf 12819095703)) (node (lf 8707854109071898083468) (lf 1130517866417356832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583256) (lf 101165136936982) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116992772206690358))) (node (node (node (lf 2483101701) (lf 1026920777309929496) (lf 2483101701) (lf 2483101701)) (node (lf 12349489300) (lf 109958276907066) (lf 12349489300) (lf 12349489300)) (node (lf 5973385289) (lf 5903624711100845686792) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 12348882986) (lf 3244331) (lf 3244331))) (node (node (lf 5435957261) (lf 7527091322972686172188) (lf 5435957261) (lf 5435957261)) (node (lf 55530505150531) (lf 116555346821204) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 122054918062088) (lf 15504007331) (lf 15504007331)) (lf 3539297)) (node (node (lf 50031738740763) (lf 6040272936) (lf 50031738740763) (lf 50031738740763)) (node (lf 119311039013001) (lf 1130488178797658132) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911055) (lf 7010456383720266088468) (lf 16040911055) (lf 16040911055)) (lf 126450682494987)) (node (node (lf 6644129827) (lf 1026932871938015276) (lf 6644129827) (lf 6644129827)) (node (lf 5436465229) (lf 122056931713062) (lf 5436465229) (lf 5436465229)) (node (lf 25636552814) (lf 7969714100451206758426) (lf 25636552814) (lf 25636552814)) (lf 918844284206678088))) (node (node (node (lf 13221798021) (lf 109957203165208) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 1117010363385823290) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221012) (lf 828747002958528520) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522875) (lf 14899675206) (lf 3522875) (lf 3522875))) (node (node (lf 7748434236364146507923) (lf 900805693421453340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 126450951569498) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 18143888187405) (lf 112157300195368) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263389532354) (lf 137998775959574) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023603) (lf 101165002440724) (lf 2023603) (lf 2023603)) (lf 3892641803)) (node (node (lf 56627600613411) (lf 136347495645228) (lf 56627600613411) (lf 56627600613411)) (node (lf 6107586579) (lf 16845832262) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707)) (lf 1035945568885194763))) (node (node (node (lf 79791760605864921497911300) (lf 125351037190168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11584834533905444192282) (lf 8486457146985404858440) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761941) (lf 747672307753074696) (lf 761941) (lf 761941)) (node (lf 3195211) (lf 104460584534078) (lf 3195211) (lf 3195211))) (node (node (lf 1237015) (lf 9150548916650155622428) (lf 1237015) (lf 1237015)) (node (lf 56630151028807) (lf 1130488177992351752) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 693631313126834188) (lf 66527500755017) (lf 66527500755017)) (lf 3375485)) (node (node (lf 990878240020267148) (lf 125351439925288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510062301387) (lf 1130511268944838682) (lf 121510062301387) (lf 121510062301387)) (node (lf 974951) (lf 7010483406417541988374) (lf 974951) (lf 974951)) (lf 126450682658827)) (node (node (lf 57727112241161) (lf 7822320307239519846454) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510599237781) (lf 122058944979012) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293455) (lf 999890387747520548) (lf 3293455) (lf 3293455)) (lf 963856087935844376)))) (node (node (node (node (lf 1335429) (lf 112155286667288) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1026920777310224438) (lf 1466419) (lf 1466419)) (node (lf 1108007568621101206) (lf 5460866824533992112136) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3522845) (lf 936839987327451174) (lf 3522845) (lf 3522845))) (node (node (lf 13691486349) (lf 85765799641116) (lf 13691486349) (lf 13691486349)) (node (lf 5033730115) (lf 112157300310092) (lf 5033730115) (lf 5033730115)) (node (lf 193520221159456) (lf 101164197412872) (lf 193520221159456) (lf 193520221159456)) (node (lf 3359067) (lf 999917878088761418) (lf 3359067) (lf 3359067))) (node (node (lf 48930482233367) (lf 900819985864507432) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120437257) (lf 76973666025484) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 76972793839628) (lf 7315693613) (lf 7315693613)) (lf 100064618266648)) (node (node (lf 1318945) (lf 126450682773548) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 137999715483684) (lf 7449747535) (lf 7449747535)) (node (lf 16712122552) (lf 936831191234428950) (lf 16712122552) (lf 16712122552)) (lf 116557292929082))) (node (node (node (lf 4630618117) (lf 109955995090968) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 1035940071326974010) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 999880490263674888) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391789) (lf 14899019818) (lf 3391789) (lf 3391789))) (node (node (lf 1204243) (lf 9150404801462079504412) (lf 1204243) (lf 1204243)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 7969930263337716285448) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381)) (node (node (lf 85232590957989897477251082) (lf 136347495383080) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 118760746287240) (lf 138001058529300) (lf 118760746287240) (lf 118760746287240)) (node (lf 1941713) (lf 8781343814799604269076) (lf 1941713) (lf 1941713)) (lf 136347495104523)) (node (node (lf 12013854883) (lf 963886874261880876) (lf 12013854883) (lf 12013854883)) (node (lf 5436416017) (lf 12348989482) (lf 5436416017) (lf 5436416017)) (node (lf 3162371) (lf 84669375004698) (lf 3162371) (lf 3162371)) (lf 1035937874518523976))) (node (node (node (lf 188423) (lf 954875276826345496) (lf 188423) (lf 188423)) (node (lf 9076653869361651826838) (lf 136347495645242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 6125039683181291503624) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 122059348181066) (lf 3547567) (lf 3547567))) (node (node (lf 46730922074117) (lf 7822338307344378200092) (lf 46730922074117) (lf 46730922074117)) (node (lf 125907571875973) (lf 9150621013826612281444) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 85837127663781805736230924) (lf 1026937269984591912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1679437) (lf 137998776188950) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7674728321559367811092) (lf 1859795) (lf 1859795)) (lf 117653515862027)) (node (node (lf 88858040197222780681601030) (lf 126450951569452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 1130511271360757822) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 122058140024864) (lf 3260681) (lf 3260681)) (lf 1117010363385823243))) (node (node (node (lf 109960357789828) (lf 1035953265466703896) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564735) (lf 9150548940839411433544) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 7674593206973476683784) (lf 6241820701) (lf 6241820701)) (node (lf 3457357) (lf 7969903274725300846660) (lf 3457357) (lf 3457357))) (node (node (lf 47832446984211) (lf 9150611967044938924060) (lf 47832446984211) (lf 47832446984211)) (node (lf 98531217821732469624815622) (lf 137997836435464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 7231844329804901122060) (lf 66527500738601) (lf 66527500738601)) (lf 3473789)) (node (node (lf 2214846487) (lf 136347495776296) (lf 2214846487) (lf 2214846487)) (node (lf 112713566560397) (lf 1130522264061280282) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 720658410730946582) (lf 7986798647) (lf 7986798647)) (lf 900819990092513334)) (node (node (lf 58826892337187) (lf 8486403093894271664182) (lf 58826892337187) (lf 58826892337187)) (node (lf 990910679573217428) (lf 16846143558) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3227925) (lf 855774096133701668) (lf 3227925) (lf 3227925)) (lf 1116978477548142616)))) (node (node (node (node (lf 1597575) (lf 125351036813336) (lf 1597575) (lf 1597575)) (node (lf 1466515) (lf 9150611981338590085174) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 7231754255613330292744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277089) (lf 999913477626265638) (lf 3277089) (lf 3277089))) (node (node (lf 647185) (lf 963856087935975452) (lf 647185) (lf 647185)) (node (lf 13624713411) (lf 1035940071595622476) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 855758702970912776) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 122059750178896) (lf 3490139) (lf 3490139))) (node (node (lf 48929945329673) (lf 1026920777309929512) (lf 48929945329673) (lf 48929945329673)) (node (lf 57730333810761) (lf 137998105100300) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 972854492306014220) (lf 15906676941) (lf 15906676941)) (lf 112159246352408)) (node (node (lf 10625473221738958618640) (lf 954873077803057196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027448523) (lf 1130517866685792292) (lf 14027448523) (lf 14027448523)) (node (lf 892989) (lf 936831192845123606) (lf 892989) (lf 892989)) (lf 125351036928011))) (node (node (node (lf 10000343173) (lf 6040272920) (lf 10000343173) (lf 10000343173)) (node (lf 11437512780695877238806) (lf 116554273030202) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901657) (lf 828744803935240200) (lf 8120901657) (lf 8120901657)) (node (lf 3408183) (lf 104465953521726) (lf 3408183) (lf 3408183))) (node (node (lf 10134659219) (lf 963856087936090140) (lf 10134659219) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 1117010363385856086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304034852) (lf 8781623031379431981064) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424615)) (node (node (lf 10604478619) (lf 1026930672914726952) (lf 10604478619) (lf 10604478619)) (node (lf 50032947060803) (lf 1130514567077117972) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 7231844334202947633172) (lf 974947) (lf 974947)) (lf 954848891969896476)) (node (node (lf 55528088969251) (lf 116555346772012) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448521) (lf 16844898346) (lf 14027448521) (lf 14027448521)) (node (lf 3252619) (lf 882790194058133530) (lf 3252619) (lf 3252619)) (lf 1035940071326973963))) (node (node (node (lf 1237127) (lf 1035944469373550616) (lf 1237127) (lf 1237127)) (node (lf 16711622839) (lf 126450951569466) (lf 16711622839) (lf 16711622839)) (node (lf 1558296054712582170) (lf 720650711867850760) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3342661) (lf 1071971072872398928) (lf 3342661) (lf 3342661))) (node (node (lf 10537312403) (lf 918820093004709916) (lf 10537312403) (lf 10537312403)) (node (lf 125908377182341) (lf 137998776573974) (lf 125908377182341) (lf 125908377182341)) (node (lf 135255904018658) (lf 666609717644263436) (lf 135255904018658) (lf 135255904018658)) (lf 3408249)) (node (node (lf 86322065875085) (lf 117653784674344) (lf 86322065875085) (lf 86322065875085)) (node (lf 59928551710789) (lf 137998776467478) (lf 59928551710789) (lf 59928551710789)) (node (lf 991349) (lf 7674755343157132083220) (lf 991349) (lf 991349)) (lf 126450682626059)) (node (node (lf 127005875298467) (lf 918834384642457654) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 1130522266477199422) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 882793492593016864) (lf 3195149) (lf 3195149)) (lf 136347495645195))) (node (node (node (lf 106507) (lf 136347495776280) (lf 106507) (lf 106507)) (node (lf 4228309039) (lf 9150611991234194735176) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 8781397851398063046664) (lf 14832738461) (lf 14832738461)) (node (lf 3342673) (lf 972885278631592004) (lf 3342673) (lf 3342673))) (node (node (lf 84023517546408279781031942) (lf 100059182366760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120453701) (lf 137997836664840) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 7969732107153134878732) (lf 61030211084363) (lf 61030211084363)) (lf 3383707)) (node (node (lf 4228112407) (lf 954863182198259756) (lf 4228112407) (lf 4228112407)) (node (lf 121510062301325) (lf 1130493677161185312) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130743) (lf 747680006213517334) (lf 16712130743) (lf 16712130743)) (lf 963870381587218443)) (node (node (lf 90068884532267569981440010) (lf 8412634131997808754742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 122059347632202) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 122056797388836) (lf 3211543) (lf 3211543)) (lf 109955994943512))))))
set_option maxRecDepth 524288 in
private def p27435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a44228a550aaa065c795818102860304117826108ce298c2af843f1d963fb678084949e570a3c5b547079fda1c1c3d38f2b1fde2112795c7070aaa08cc1448ffb16723cac42247078e0e0a247f64bcd8aaa08ca383cbcd1ff61c1c801822b16723cac41950078ace1632383c7071fd940162aa8fda8e0f4014115826105123fec59c8f2b10fe3fec59c8f2b0432401c135864f0cae1c1c79a500784e22082802c555045a0a24801c55504661d845b68b99018205040a180e5014601d457d81f117c540063808ffd8de61a62795cf2b0222010457d4ff982362bb27f8c0411db93fbe0688fef16da0a2c7fc8b63022a3e745774fef81823f540a08ffb02b203945c38075022a2bea7f6c5551fe22f32795c1111dba2bea3b0cfef1fda1d845b6828b16d51d867f68ffd1fde065c4b487610302050c00a80c1101a01d42338f2b092a04640898aea9e571a9c35586f30d5a1a643828f2b1d693fb67fe80ef126a15542a4827704f6248c7f682528dc31b8c3704ffd9ffa3fda7ffc5ef01413ff67f789351fda0a2c7fdcb6d1eaa2d4a7f6c27b1fd93fbe49a8fef04ee09ec491825b05213fe67fc818f1eaa091408380bf165d3fe65a38fd516593fde5a88ff59eaa2daa7f9c6930d5a1c12341c6f30d053fbe7f782890aaa3fc61178fd516d53fbe5b68b871eaa2d4c3b0880d022a043c57d8f9d16713fb612d89229fd70a245b54fe98ae216ca7f3c18b050d3f962748ebe9eab06247aa4fe38182057c0a04fe1843209ec1354fdf822a04445988f7d16193f761be80948beb17d437685d29fb73f541174fd996d214145b94fd7875212227eac0c11ee53efe7df8fd5161a051c5884fd5829e05245974fbf96622d8c0a68b129f233efc5a38175169114ae7c880590bda1894050852b03b93f4e015808c9fa31b6c3114fcf969e2cd457b8fcd822203e27e5cf5f16253f2630e85d58db617527e3c50517553f1608a819e9f87015c0508f9701fd191637f86449f83029c1434fbf82ee05ec5b14fbd807e105a7ddc5550a9206141458255050d3ee65d584d717e5177e37685de9d83151c2d18ec10da93ed67da85b29f6f157c79a8fb58b463b0437e4fb3808e02427cacf950c453e8602c8fa09f6305d40a480a1011a179c37585dc9f5f012404a4fad80be01dc7c5c5a71ecb00f401f816e8c430e7c7b245c787360e745f945c58cd602842e385f08b73188431385b90b8a17443348f8a9f5717ac05045bf8142179c2f585b90b7e17443328f8b9f1601ba7d4c0a105ea17ac7d3c6db0cc93e9602c805b17513e8e1d2848c9f4306ac0ec4f9f80d6000407c4f9d807e01d27c9cf9301413e6e36d86009f33018403a4f978c023e5636d85ea9f2717b47c8cef501f13e3e0f18f8d8aa2152426f4f8b800a0bd27c4c08101062da27c3c1611e9d3e1637585fc9f07015c01780b1022a01ac0508f539ea617427c0c6cf0c1d3dfe0bd80f89efb056c09f4f7b874a12227bcc6eb0cc13dde3058f758dda17a27a6c5550a92017c03082551e993dce0c581429ee302fc0834f6f8c061b3c3124f6d81f201ac7b5c5fd0dd617427b4c19f01b2186c7b0c6ed0be92f567b08bd504b60a1a7b3c0b518193d961b883509ec717143134f618326304a7afc03d00e93d7638086c78de61b1a7adc0b5033d3d6631380a10b8a17ba7abc1ab03ad3d5606381429ea71bac2f34f51828a051c0a48b4516563d3e02280909e9b028c1434f4b80c23d260d881e09e8f09842cb4f4580c206c40f14f438ace16c4757858a9e83010c7684eb38ace3aca321c2cd08f60fd22e6c5cd0c853cfe0db81b90ab93cf622485949e770f8c344858f0b97172c3734f3988e6066c24a4f378ad213bc2c545cf8dba173c37e8f358ace16ca788cf110c893cce2bf8f3184be165a178c57505e2100a797c21b045d3cb62bf825f0b313cae2a085b29e5306cc0134f27892a158c1e386a90d0a0f8a792c5730b653c8e1e8847d1e4303a41fb4f1f8dfe18f278ec4931e371a0c37986a69e33157c2c74e8f884a0bc47474f1781ea08f278ac47f0daf14742d546978dae151a342c6e30d09184634b86ff0c21193634f86ad0c993c4e37f86969e231bfc36e45c98b92190411e4f0f8d021a3637f868c9e1b15e42148f0b81ea1012784c5511d8d3c1e23d851f05b20e1a782c58b1e07124c780c6e10dc61aa277fc4c50b520fd277ec01500460b8a77dcefb196e0c246564efb863e32e41868caa9df3029c0d1431f863e0c1c6584ef78cce3bd636786029de7061c2444ef1814a009a777c5a30d6a1b8c37a41b3836606d42ae4eed960e3bae1d283549dd315f42414ee780ba0cbc03b4ee58a720ea40544ee387423b860c384849dbf060c0d14edd80ba01d276dc05d1db30cb403b4ed7817e03b220bc05d00f1104e20b854d08253b3e0c381a2890f0a7c7674483890e029c2414ed5830e3b4e1d084889da3017419580769d9f0db41a6c39f06993b360e281c3004d3b2e2b6843f0b1d3b262a98ec788fe16aa762c46b06821444761c45b0b461a5c760c6ff0ddd3afe2af858d09723af636f86b38de61aca75dc2051d73168c31c86d30ded3ade235834108c13ad6233845c9d671634758c5b11d5f1b74756c6ff0df93aae2ab854d03c2138a754c55f0ada163a753c3d307aa009a752c4670796116a2c5c55f0b15) (q (ReplayFast.packedGroup 6 0x2d8426b8b568c4b06ac5a745ef832217f40c38b49016203dc5a38081169a064c5a9821102e6015431386a30bde028431186db0c5e029c2a88549169e06ac13381ff0a4e2ccc5b0460584ce2d3a2fec5fd1f06189430280ef04ee03dc0ca8fd3851e2f42302c60501ee3f4a312c0ef0bfa18947ddc18703262e1a5c9c0e907f518965f08fbb1721181611c8211030e02f40b9805509060ffc07f86030d9e189430281ef17253f4e5bc818716c53e0e2fe8b81030e2ec258ac28f174917f658a85fc9667138c2984b15832619461448bd08bfb045405880f702e601547c1865116da02f456f87070bfa05140a486eb1fa62c6c2e8806d1f6600bc5cc465182e63e0c58a81150162015410885d903d607bc59980bd15be1c1c300814502921b6c328828304ce2c647d98b96966703dc5bd4b159f06065c07780f7032a04545b38ba7017a406c3838b331629406613382829f07065c07780f7032a3e0c5b38ba720362c5480c8b33828a051c7a78b32a03303dc5b3811502e6015480c501b81ee2d9c08a817300aa052480cd01704ce2e8a80bc0bd010218340994f83832e03bc07b8195022a02c40b9805504722db405e9017028a3e0c0cf501784723f4c80780290056024458d500f81ee2db405e819701de065408a80b102e6015403685d10dd617f431e4fd385fa403c5ee8fd317ae0c145ec4fd381ee2db405e8081032e03bc0ca8115016205cc05380550a4a03ec2fe86eb0bba405c1e1835706fa3f4c58d5017828e052459c8b1b008a40461be80929f073e0c30e500f86162f627cac37d078518363068f838db6180431ec0fb0a4b0ffc24141e984560a4207bc0f70c7a06040c6818b02e601545f08b91178e02c4041820d03d202842f385eb0dd61b6c30c8601201d07a60c68bf7072a0e746048535182503de31e8525030206340c58173014e028c02a823717622f845c880b1022a2f1c041820d1f2a2e8401781a920223e0c03585d10dd619842db901318020d545fb802505260a7c0f4801117e2133c07b830505ed404e1cc8bf6a023063411b852517623e545d081f11821403602a8031063a01b27cfc21517953e560518f489edb0c1417a4f57899e078a292c18d1eaa14945ae46059eae2e0a2ecc0550bb21a8c31381d70016000c7b64525a02206040c6817300aa149480682111f2a2e4408a85d90d46189c7ab8bc68bb301542ec86051f3d3e56292900d042240440c0817300aa02c40558b131fc62cc45c1811101723d5c7b780f883b73e540ed4525830207bc8098525179140563678652a02702c45c94525a022049c2c78181031a05cc05380550a4a1b3c301861f1726403e0b98055022a03e40cf80b7201d4046808863d9eaa18f2808c2392019403e0a28140a01b062c0c68be08a4b082c0d580830bda189405081dd099e14942988c12a01302f40bd808304ce08e40998adf1f3618327bac01101423dd42dd5007817e08ba7fccff916f9400e02f8191081604227fcc2671795197636d865c8cd719543354fdf8dda17a40504f7784ce02847bb81329fb700b402a80b1028e01b42fa80d89f1b099c0994b37816202ac5bf8fb316252cbe2ea85e095bf02f407c483388ce1e9e1e5845c8c5706040a1801b00423d542aa8549051a1e9c12c41f38f1607cc31586e48f4f02a43b081e28f17157c80347618a5e3e322c7c08704b6163a323c6f30c8d1c1e02a80b102ee067c07c8f9b0c3918ce36786308b1f163c7aa80870aaa15247ed82528b1f163c5978f2b0c662bba34cc67f0caa1792319cb7b0b1e2cbc3b081f115be2daa2c7c0d1010e155412d822e810f1c1c59b80870d322cbc2c787a72006046c57740878e0e2cdc0cb86990b1e169c3198833031a04fc0b880870f161e9c8018fdf15d51e2e383858f0d322cdc3c5863290671c1c2c78699166e18cc13d8b43021e20ca3c5c10f0f4d18ce7aa863d1eaa1e2a2e1c63300221a8c2e1478b965a1e2c0a180150f4e01d47fc4ff78b1a2dde2d186df0de61bc2315c6d30c552cde59b858f04f61c1a59bcb3716ed3d4e0508f5300d92cde34c8ff7051e2cda7fbc7070b1e1e9c8048111051e3fda804d00920170a3c57c50098d32163c38390038f16155403a804104652dde34c87070b1e1e2c2d38b6316623d545a48b7715e201d47fdc015007a3fbe0b8814096ef044441946998e0e163c34c8f55018205040a18159031a1e9c37e8b5d160e04545c8478b84f61e2a34cc58f0e0e1a645a387a716ee2bbc795c05d1f392dde08a8b6b051e2d8a56fc22b16c91e9e13d88328dfb028c7ce469980be1bf22c7c7a71e56163c5a386990dfb02fc083819116f11a66795858f168e169c2a98b790906102c1fb8b77148a10cc422458f9eaa3cac2c780c1028618f60c68b5c8b1f3cac7aa8adf13d215cc52a87610b4e154c7f783f708363fec53186fd0b1e1b7c36e86f30dfe1a6431e823f1d6b151475a46fd9ff6298c20d8adf0ae607240e98a5f0b1e1b7437f86fd0aa215242d7852109cd3fee222848316b93fbe7aa8a451e563fdc52a846907922b7c4f4857304c2211453184390b1e1b7c379869908b93cae38389e9047215cc3d38a5504ee2114795829104c2298c7f780d11e76291407480e3118e05040cd8b629e77157c1e4843908d23cea2e5c5cb0d113fbe2aa82331e922e040878b329e57) (ReplayFast.packedGroup 6 0x7ec5968b3b1f0e2d2c1008b0e972f099c80f4b479f122d0c09c80bd16b92d0e1338bc6837f051407b8f8916b605cc02a860316aa0284599812b030e060c0df85e90dda182c0968b43205a029c2d385a50122025c00c804906aa0e1a5a1c0a30bde180c07b8f8916b605cc02a8b5501422ccc0958183030e40cc2a98549083206fc5a182fd061e0c2c6038beb07e211325a1c0f70bde3e245ad817300aa180c5aa80a10bda1b3c32985eb0db61994051902f099e40a259dc5550a922cd67a4822b04a52cce5ad86030bde03dc05380a3202e0d545a3829f16dd04ae07b8f8916b605cc02a860316aa02842f386eb0c3204ac5998f5717052cce09581bf01ee3e245ad817300aa180c5aa80a10bd21bb430582670266003481883110616302a58ec3f108a904ae07b85ef1f122d6c0b980550c062d5405085e90dda182c051814502562c747df8b3104ce40cc09c80bb167601240484b319706051c59a4b1d825605140df80f71f122d6c0b980550c062d5405085e90dda18b43058b3104ce2ccc09c8f9f001a2c74048903106162c8a598c145037e03dc7c48b5b02e601543018b550142179c37585d117862e0c185814916323ecc5cb802f033601b2095c0f71f12180c5aa8b5b02e6015405085e90dda18b409685eb0db62ccc7cf812b028a18045a1819109060ffc810903716922cc408880faa06f051c8088b2ca04305cc81090111e9e2c4a810cf4f161d404602a811501f53e7e0a48b8316fe06a410081fa9687180c07b81bf025a2ccc0a28277014e169c2d28553032a2e440a3814916862c748088f9f1dae0fd416383551e9e0e32808c1bf0bde029c05185a70aaa169405f8b1d01da08b41f88f9f048e40841c34f9f81262ca258ec5ef0c062d545ad80f71f1205cc051804d008a40cc58e4b338bde028c2a88549036240e20dfc0f71f122d6c0b980550c062d5405085e70dd618645999017206e2f0480f8b831f3e06fc7abcf57178d06fe14d85e90dda19bc2dd85e70dd619642e88b5b01ee3e2402a8145028e3ecc59a8b97008a00bc8088093177a0d5c1828345057e01bc09581bf002140e626f81e2a06f180c599901704ce03dc2f78f8916b605cc02a8b55014217b43678653014615442a4903589be40ba818c0f70bde3e245ad817300aa180c5aa80a10bda1b3c32985eb0db619940519030a067015405085ed0d9e194c2f586db0cca0c1414a903185ea133c817c1e7046e0a0a816cb5d16862ca405e814d026540ae0d781ad0a323b0280bc0f71fd7163c7ec8b7c869714141a54f5782e63d5a7cfcb8301ee2da40b98b1902922f1c7abc1911f8a2d3a5aac20d1f3d2cce5ad860301ee17bc7c48173014e028c02a833d06a20d541b6862106ae2ccc5e58bbd042a2d1c0504b3385260064011802516652d1e2f586db0cca0a4c0128055060a3d5c17a4b3381ee17bc7c48b5b02e6015410680a10bd61b6c33280a3168e061c7ab8b32968f03dc7c48b5b02e6015410680a10bce1bac32c85dd0b4e05b45a38b89162600c418282bd011a0f6c0768fbe968f08345ad80f71f1201545a3819116f22fc480b8b28968f08345ad80f71f1201547f58b55161e2d1c80bc0311f613fae07b85ef1f122d6c0b98055041a02842f586db0c02179c37585d1014604547f58b6f00620c140364feb95be2e7e11b81e096b7180c07b817300aa0e741ca85c716fa2f2c5ea8c13181a18845f2818703222cac1338b9516c2052431ec115202d180e07b8173014e015403185a70aa2169429a860307320e546048bc316ea302c5fd818703260644188835106aa2e3c5ee8b5b053e099c08a8335098a2fac1c79017145a051425a8fb3173d180e05385350a62133c07b8f8902e6015431e86031792302c106830b01423fac2f583b90db60d5c332835105ea0a6c601460380aa029c0b980f71f1214c4267863d0622180c0c3902b178d180e3018055014e05cc07b8f890a62133c31e8311170640ae10680a10be219ac814460380aa029c0b980f71f1214c4267863d062240a433286670db61b3c2f58603014208345b48bc70322120c5a783ff022a02f407d502980aa0be417a83ff0536120c5994feb8cfa19fc36d86550cca17c417a80a105260a6c1068355178118f607b863d1fd62db231ec63d17c6064c608463d8c7a403e7dd8be1030a2e4231ec311014e14c4267817300aa409c0c98f83022a02f480782f50cce1b3c301863ca01f001480750278ca22f82812c28916a1408e2ea867c86870834133800d001e04e41a181fea0430d5401281e08b7f01542df4b33814e0154600835517ee0a4c14f8b32a03f061c5e3501d830e2fda383c1150e0d406e08a8ade8b8f171c5fc839918093e0e5f0819116a53db62f380a09eb33e245b481ab0c4d2d360598535171d17be05385ef0bfb14c42a8854909c517be2fe818f0bde18be3178213042a2e9a317cbb504222f922f7c5ef182618bc2fe818f0bde03dc5d88be116f22f1c1338b4d16bf0e745fb4b4d978e06ac07b8b79010205cc0538055014217a42f586ed0db618b433281ff0a0a30041aa8bf705260a7c26b8b339eda2fc2317c5fd030617bc0588b908bfb17bc2fe8b5c8c4f3d640ec45ef8bfa06445a685ef03de2d7a312c5510a92139c52f45ef8bfa06445a6862503262d4c10880a700aa17bc0ec84cf0a62))) (q (q (ReplayFast.packedGroup 6 0xa6c3108be70cc604e6376866e825704ac1c88395072e17f45fc412b826a0274244817d026a020402a83a9074a18bc05085eb0db619940958ba917560a6c5ad412b810205f402a80a10bd21bb433783a50bde04ac18581af17e62c7c1a48505177d04ae040817d00aa02842f486ed0cde18b430585490752154427383a5014a17bc0958bf3163e2cc41a2412b810205f402a80a10bd61b6c33285e90dda182c2f7809d1f1a099c09c8a53016e003405e84d705e604ac5b04f8d96a62f2a5f3c34b177504d609a8bf6963f0d5c1ac835d17ce3ebc58f4b3182fa02041a18bbe826b2f8409a85fd0c5e0e54040809d00aa05f405080f70bd61b6c33285e90dda19bc1ca85ef01022cc45878f8d1f72135c1a58ba29f1b17ac36d8665072a2cc45878bb5168f135460a4b318536300209acbe1072a020404e805502fa3e3431780a10bd21bb4305813507fe2d1c7c880a50bde02745984b47810205f402a80a10bd21bb430585ef024e2d1a09ac5eb0db619942f486ed0c16179c37585d102fa0c2c1ca85ef0102027402a82f305f20014006806d027204d413381451796066c26b81a317013e4605285550a92043414782509f1b05f41ca808100aa3e34050821117613e361d383950bd217ac37686db0c1619947ab8b0f1f07304426a8bb0966304240be8081016e02fc09c813504ce2cc27abc17d0bde0204006829b02722fc61338bc08bdf17bc04e8bf109113d36149829b06aa2fea7a4c12702ea3e445c3824b050d301e76a828d17b92fc62f783a907422fae2d28538967314144f44ae187422fd256ec061015114065fd8c0d0a0a140231ecbc31daa2e0a005c60b0c5a19bc00545018aa2152459c8bac83fb02741c8848883f705f4040863c835f0ea45fc41ad8c5a182c040800d001e0a7409981ff03f611b413a85011d85002e133820d02fa020422c8457068614141a381ff03fa0d5c28c800b035206bc0d685ad0266051413a80891d822b745708be5808e02625d0c7010b5d2e5e1d083a918192d6e02a8b5a96ff2dfc5c4c09d09112dfe14d805507422f0c5adc30b0a4a0bca5a9c215010205f402a80a10bd61b6c3328bc117462efc04e80550536135c17d862107fe2f0c5a5c3a10919176611c85d88f432efc1cc8bc08c7b02f411c8fc28bdf17bc31e8bc7204e06fe0df808102fa099c3d041bf815602cc0df47a19696304c5fb839d041e015405085e70dd617ac36d86650c461e8403085e90dda18b433c809d165a30245a98b0f099e078c0d2852303fd2d4e1498353169b0d5c1dc47a19826083c5fb839d013a01542a885491762139c0d584d703ba1e8417c823704720ffc0868b5c96972fdc182830b17e2121c604463d8bde304c2a88549180218f40588b91051a2f845e3850504ce2fdc26f8c111693134452f4b3b9762304c2a8854917ee2ce62738b3789ae297a31ecc01204e17bc609839b010201540be8215014217a4376860b0c5a19bc5e3850504ce18f459ac1ff001604ca599c289179d2cb61cf80f696532f545f245ef813a17bc58dc3a701ed17be29a85ee8c430e4c02a829b0c412c3e02a862186160bd22f7cc01181217bc813460da0362d722f7cbf706160e4c059808100aa05f45e3820d0142179c375867907720d5c1ac835d17e23ebc59445c38dd619e41dc413181520a247a6412b87fe042207bc355003e02a204ec0f7025602ac059809d16222dd43108535202d027604e901d026102760988187025602cc05581bf013a30020dfcb290c42302204ec12b015604c40c38bc7030a2f84133818316ba02f42e1809d01ee3e2414d8c13165214140df8ba103423eca2e1c535026204ac0c380b318110cfe29a8bc2826304ac058813105122e12098c12b016202ac58980b3171e18845c68b8302622e542828b870b86099c14b8a5517120cfc1be8a388b8704ac05880ab162602cc5c78621171a17bc5c18131172a141404e80f71f12028c2d385550a922e1c1338b9103222d2405e81bf166e2dfc59a816a837f015401781a90b8607fa098c12b01622d32095c0f702562dc4095901d026206fc3064ae79ea22e522f8c5f1014118f623682670a0a11641a181fd03fe0d1c57385ad04ea40aa306c191032604ac07b8f8902e601545c58b570c7a02f408a860c8c7b2d5c5df8bd9017a3e320dfc12b037d180e5aa8b96837f05145c5814702922cf47a78b1e82632fdc095c0f71f1205cc02a860316b604ac5be8b691666083c050412b961e04c4596812b02e601540df8b1b03263eec31e8b5296372c3c5968b5b0c0603dc7c4817300aa2c6c5a580a0963706fc59c8b0f82562c3a098c1bf165a04ac5ad860301ee3e240b9805502622cec0508beb16352cee596812b01ee3e240b985e90dda182c09a80bd204a2d4a098c1bf165a04ac5ad860301ee3e240b9805502622cec0508b4b17d7064c5cbcbbb041e2f925a5c0f71637065458d8bd4967704ac0b985eb0db6180459c81931f763e0c29290109673179c3758619165a03dc0b9819505122e147e28b5d165b04ac077818f1f0506fe09581bf161f065c80741bf837e064c5874b1b841e2f1a587c651037f05140958b87028e052459c8f4f163504ae5ad860301ee17bc7c481730146015413b8b55014217a4376860b0c5a2ccc0958183030e2d1c0df8b9702662f1c00580bb017a) (ReplayFast.packedGroup 6 0x1f6021807c8bdf17bc2fe463d815e18be7af8b188a5714ac106820b174d14ae5a18bba835f3e941d483911f1202842f686cf0ca62f1c1d481af046e017c0328107002a01d458341af87522b8480c8b78813b0bf403d4065835e14ac04e8287048640140d780650a5517e606c86cf0bf118861d485fc8b1f0ea45bc4065813a0a1c121806516d514ae0d78065013a15542a4828705123fd412a434580aa0d14050434b87322f621a2c0550bd61b6c3008620837f14ac5b041af80ca163c04e8345035e2db45948143004606fc2828bdb06aa0e945f041bf977606be0d7809d091206bc04e88730c7906be0d781bf014a0d141a5809d028600847c7434b80ca163c04e8b7516fa2cb47ec41bf835e06fc032858f07422e5c1d28bfb0a0a2f0a0dfc1af013a06fc5968c08837f01942e183450c5e163c04e81bf1eaa050c05b80c10ca202c40558bc7166614145c68f7d164106fe0328fea835f06fc5fb80650b1e06bc1d2834b177d19461c880650b1e01543288083014217ac36d8601167a14145d58b5916a62cfa59ec05516c22d145a98bb48ca30e4402a806317822e8c5a78085047202847cb8fce837f02941a280650b1e02743288f55028600840608b55037e078c2678b3d074a2d7c18580b3072201540958bc116b22cfc041802d02223d4a59ec345167a19420dfc09d0286030405b8f5500ca163c59e83a5037e2d7e0bf8b6116b214ae2828b4e837f2d54059839100ca163c02a852b163e020c05085eb0db618040df805509ae2d845a28b5384723f32295c0b3072201540958c0517562f045ac852b167d2cf604e814316aa008c18580b3075a0e4403280550b860eac1a98357178e020c0984b33972a3df4595452b810606ac11c81110a552c7e5e584d7174519460328b7d0b1e3f641d28b788c7b01945bc434580ca027458f83450c7a0d142fe463d80c2027405443458c7a0d145ad463d80ca0ea42e18391014a14d4328809d00aa2efc5b88083041a3d540a180a116ae02dc06085eb167a1b6c088860101f218f411c8ba8868b0ea41d38c01166601941d485c30722029429a8651013a0d140a1802103c6133c306812a868b01941d485c3072214d43288b69041a0d141ab835906ba2dbc7d78b1096670ea41d38c0100ca0ea42e18391166608345a1c21117452cce29a86511f0604aa58fcb6d0286006c0548ae187522f82439c1430cdf006c054465180ca027405880ab01662e3c5918f7d16e918f6032809d00aa2dc47aa814316ae008405b80c1167a0444310cb9f01f117be1d48bc68bcf3de42e845c382fe2d747aa8b78868b02141858055026302842e185e68257015404285c50c410196032812b01620d12032c63d013a17bc09580b30cde04c4596865116522f6c28289690bde04ac31e866f0ca22ca4059809d02622cb45ed850500ca21ca3eccba7165215442a484e717b2135c56746518bde194431ec12b016202cc31e8bc682632f746068bc304ce2954604850517f60e94098466f8a6a04ac05985ef17ba2f0c328c267125e04ac2f78065107d0d2e2828bf2867f0ffc24641bf9f8e2ed209ac357078504ae04e812b0fb20e440988b2d0a6a171a098c489181104ae095809d026a04c40be8f49051a301c5984131826204d45a18ae117ed04c604e81bf026206fc09a85ef010201545ad8bd50ca20e841d28bc317f6083c050834b027217a20dfc1350bde020404e8055037e0cfc30180a10bd21bb43378b1f16a50cfe02a85310a6a0cfc2678bdd1e9a302c10683111f5106fe09a808100aa2d6c30180a1037e2f741d08be0837f17a4376866f026a2d6c2f78081166606fc1d083a5172e0d2c5fd4b5b87520e8c6044b5397762f745948b2d06962f6a09ac12b00c2027409a80a896872e245fb4b1f8bd21bb4337809d091206fe2f7808118262f1c0df834b180104d609a8289179e04d4095809d050e092c11b8277051a3d24040805506162c7c5ea8651074a2d0c10780a10bd61b6c33286010a4a2d4a1a5c29b06952d4e179800d053603fc5ac4b4385122ee258fc13505122c7a09ac135075a2faa599cbc7074a17ac36d866516fe2f0209ac3a9166204d45fb4b3182fa2f8209ac135163f0ea45e84135874e0ea409a828f172104d60408055026a02845f0860d841a2f1a09ac12b00c201542f586db0c0204d426781e7046e091c30641358bd61b6c33285e90dda182c3108b0f1eae2f6a095c09d025604d41c887d90bfa2f541ce8bf5165a171a3ecc391072a12245fb4135826a04ac04e81308693157c7594135826a2ccc095434585120a345c2413582560a24146813502ea2e1209ac13502562f541448ba5013a04ac14382370512020402a821309ae076c0f78bd283b7076c050413587521944095c12b026a2f742f7809d17c20e8429a8bd903fb2ca45d385510a92135c27387d9015104d604e8135072212240fe8b5f182507f61c885fc826b04d40958b890bde15442a483a107520e945cb8ae1175a2fec27384d7159e14145a94135976204d42fe85ef0aa2152427381fd17ed04d609a8bf70aa215242738bb10bde07f660984d71686294a09ac17d0256020402a83a707462fec5d68bf50536084405085eb0db6199409a82f50622302a09ac4d5181504ae09a81fd02562e9c09a809d091217bc04083a9074a2f645948bdb09ae)) (q (ReplayFast.packedGroup 6 0x14967b38b94873701842a885490b4a154c5e58b83016a02b45e18b19074200f45df8add1da201e40c8832f169e2f2426f84c50b2a2f1420a84d10802258c56084f7158d098e03b8f89025e0d2c0be860300c215442a4826304ce14942f686cf0ca640d2131c60317922f2c1cd80610aa215245df84df00b60a6c26881e30142005c131452b825e2faa292c5c70142016c3d2850517f10d2e301806516162bdc1cd850504ce295400586ed0d9a2bfc1cd80650a5a1344584412f868601dc03080650a6a0ea429884cf025e2bec5ed8b8706962f7431e8bd917c6016c14d830905ea19843758679077212441ac8bdf0a562f5a097c343075214c426785351f1205f40978bc117f619445f98c03041a016c1ca8309014217ac36d86650a4a0be2295c0431db104be29a80770b863e241a183a90a62133c0be850300c215442d28ff1098e14ac13385ad025e3d7c2f48b8f015e2c4a2f4c0b5015a2c8a2e1c39907262fd22d6c05b0e961e743b481c1173504be106817d00c202842f686cf0ca6406411b812f03c114ae29a806117062f0c3d08bc9177e02d4184805b05360bd433086eb0cf20ee41ae862e8a07019457b848d16062bfc584820d0726016c14d850186123ea21a1cbe1180201dc1a1809d00c215442a484df08b304bc0f1434380ee027429a860d202611641a180610a022e3c0568f5f1645140603080b5015e3f2a22cc05b17ed0d0e29a8b311f12302405085ed0d9e194c2f586db0cca17a4376862d0c1601845e38c1104ce0d0c81784cf17ee0c2417a4457830e3f5a132c05d04c90e36241819108290996020807884c717ac36d866500f20bf417a41af8bda028203bc077035e2db47f58b730a6a2dd41c980a70a62133c5bd8b6700ca2bbc0b98263015e07f45884263842201640328aef1eb207b47f88b6483fb00f476e41bf80b240220d7c077014e17f40d78bdb165206fc2828bba837f15245d380a70bfa2ca45ec84d700ca2bec2a884e70b4e1f6452f812d17c223e40c386fd02d506be2a48077014e17f42a884e70aaa098c03b80a70bfa15242aa81fd04b209942a4855109ce06bc0df8ba917462ecc1338505169109962a4855109ce2ed45b08bf90472305426a8ff913cd098e5d58c051f72098c12c8b5904722fc44f34263832230020dfc2390c0a06fa0d7c1af04ce2ce20fec077014e17f40c88b33178d06b61d080a8826f0074097c01700e901de2a8854900ee04dc7f5817d17b62e9c5dd8b290a0a139c5ec87d909ae04bc52f4137826e2db431085c2826f1884598407783fa04dc7f5854900ca1544273807715f62f6c5d38bd91652017426b8505035a1f6203bc549026e154427381fd1fd6155403b825904ce098c5d58b59180a3ee411c89e684c707f409b8feb0aaa152403b82590a563e2459984890742099c13282630a9215442738b15037f08e45ab8b61037e2cda132c267071a29544f1850504ca2ed21c6c2670b8e3e941318265176a2eb459e8b8084cb08e45ab8b61037e135c31242638a92154427389e913ce14145da8b4717f107f609b8feb0aaa152403b825917762f045d18b4f047206be5e58ae30aa215245df84e7163e279c50c8a2104ca098c22c84570b5a140c27f8ec0826f04dc3108b78826f01dc2f785550a9209642958f890c4202745f085530a92188420c85fd0a6a099c09b81fd035e30020fec9e314920a3c41f80f516a106be2a985490832169c2d28b5d17622fdc11c89e913c20d0420089df181e0e341c3803d1db504de7d2839116ba2ec45c88b5b017a08e405a80a10bd217ac37686db0c161804099819b01f102760328b0680ef01dc0d78feb013a15242a884e71642017c09b8bdb174e2f6459481fd09ae14140d6ca5f025a21cc47c4137826e1224600413789122cca04ec1af00ee0274590805f15c1027603b81af16420e4402f852b1f1215442a48b3b07423e94273813717b62b945d58bf30ca2301413384d70142294c2f485eb0dda1b6c0d68665013a0bd209bc549035e15447c4807716422cec2738fa507420e442958137174e2f6431e8b290536135c05085050bd61f6452f86db025a199447c82f505fa3eb209bcfa50722099c2808b2b14aa14145ca80b5014217a4376860b15ce04da280c50117e92cae13385490aa2139c7d28391165614140058a5f0dda17a405080b51702135c5c54b2b8722017c5da8b95035602d405085e90dda182c31681ff06823d44099800101763ec45a28b2b008a01d259ec0b51fbe002a59dcc0117c22cce60982670a0a2cea590c0650aa2152457a8afb16022c2c133850509ce2cdc57f41af8bfa0ea47e981ae95c33b7c439cf8b00e906be2fe852b075206bc5c880b516b519465fd80b5171918f65ee80b5170d12360328af1016a2c0a03bcf890bde12340328af717822f2c1cd8ba300b2017c295807701422f1c76a863d178501de0328af717960e6c5d1805900be17ac36d8665177e0a6c58f82f505f60bf41ff8077002a0422246cbc10bde2f2c1cd8ba300b2019457b805f0a563e245c18651091a0284056862e891b2f2c1cd8ba300b217ac36d8665178e12345df83ff05362c7c17d465197062f045e5839b174601642958651014202d45e183a1178d19465e5839b174601640328af70bd61b6c3328bc7177e0e8414d8b1f17860bd417e82ff177a) (ReplayFast.packedGroup 6 0x1d12590cb210fb52c8e25580269643159c040808515da117a58fc45f0fb52c6658787da962b3ce43974b138cda2c463738f18961f02040428ae307922c2e34d8b098d0a0f8a583c50b0fc52c162b38f1896070afc317867a81cf039c1fd4b01895612a40134aff8ca61892571c46915c52bf620d8f1895f703a41194ae78a1a2b9a57cc4650b552bde5bb858a95eb1f8c3f08ae5810a020c5724af3840e2bc60e0875e95df20cc576cae90d352bae0cb829095d31b8478c4ae7810a020c28d87e10fc62b9624f850a84df086413d826e95c70f24230400780b219a47d38f631f56001c0ec4ae18092024a56fc29b06222b5617a85e700dd022e0198057015a022c03a8f850bb9022e0a7808a944300c418282f513cf179c03649e1807a024a4efc04f038e009407482e8819b033409e48f98312041a439c17f047203e23ecc1c7043a08ba3d2c5330b551e86197807a8f3b064c24544b1896215723b4c47f01291166041820d1eed075e11c84591ede075a36cc0bb0db211623b0c6c105c51d2e10d822c8dff00ac18b836500da1bee597808c8df3064408346f7802a3b72131c05f04c51bd629b85aa8de711ec2d5464388860f4432146f1852a0bca377c5f70bc11b6636c80d8883f17542fb8f9b083e01b2376c36501191bae0b3837f01251b8e01282e48db706cc0e346d99f0a17ca36ac3df01b51b3636681068da71354368c29505e91b3e77784bc8d9b032411746c9859e1b1628f86c39e1213122a3c6770a8d178e0ba85e30c3e067a20fc0db083e03ea360c2a30542157235fc047070a02520ffc14d03fd1af6316867f09251ade12b81088d6b045430e42578b0a09420ffc0bb03fd093e127854f04ad0d160308344891b05d4246462780b2189a0edc05903b504ae1cc812a8b73016c2dc41ff841a07fa0fdc21103f51ab605d8fda80eb05dc03a46ab82ee4042351c395161d0c7e190831e80df0154037406b80aa01aa038c05500e101b602a806c80e7015403944bb8ac212ea25ec5610979075e02c81d685ef016c17b42f580b60bd2045c07f01150d1e042834685e7016c17942fb80b60bea17cc05b05f1077602c81dc83b301640ec40ff80ae03fa07dc05701f503f602b80fc81f3015c07c408d80fe02321f3c56307cd0f962b183e487c7158c1f1458d8abe16322c8c55f0b210f862b183e0897f158425f44b78ac212da25cc56109711a7e02f8f9c8d2f1b8c34b46938dc61afa348c6e30d21190637186408d131b8c35a462b8de618aa31bc6f30c6d184e37986128b7b1b6c2de45f78db617da32bc6eb1ed916de37585b68c9f195c327463b8cae18ea30bc6570c2d182632b86088cff1ab435546798d5a1a7a33bc6ad0d2519b635686888c2b1ab430a46658da61b22330c6d30d81197e36986768cb71b4c33646558da61ada2e0c6ff0b81194e37f86c48ca31bfc35e463d8caa19fa31cc6550cbd18ce35186d08c631a8c361461f8d9e187a2ddc6ed0b7518be376865a8b471bec2d1462d8df2168a315c6f10b45189637785a28c471bdc2d146218dea168a2a3c6d90a8d170636a85468023170400845bd8b7a00422ddc5bb002116de2db80108c3b02f402b8f7e826705d409941e180c207820f2c06103c9078e03081e283cf01840f3410780be041a086c05f021901ee02e807a8217017c085410980be042230dc57b0b29183e0218eda8c1b0194582460b80ca2c02302c06515fd180e0328afc8c03019457b45ef80ca2bca2f6c06515e117ae0328aec8bd3019457545c780ca2ba22e1c065161116b630e819e8b1f017c7b84133810202ec0a381328a571b4c31c448d8236051c246819e8a4b111c281c57d0b2907fe041817d04ce07fc099448d8106187c30d86cf0dda18c43058b3488b305f402c823915bd07fe0ff86330c1d0e3605080878512002a03bc3c1070d01d605c810f01f1002e03b8061001601d40c08143004218ac0f0407580ee002c03a806515f60d0c7cc4075852201dc030800b024e096c04381e1002e01d403b800b00ca2c0457b838d0a0a2c2a1cdc02305d106b60c681ac871b01945788179010a018429a8503099e14c40f180a70042050a03bc00b00ee060409f815906971554147822e8143019457c4077801601dc03280a115f50d0e01f85a71ff501de0058f550aaa152412c8077014301742d380751ebe005401f8fee80ef049c0438f5500ca2bd45808af115da08440bc823900ee2c2c2828af680ef021402c80650a6a2c0c2468393014217ac36d862300ee07740d58af680ef019458484d515fd002e0058b7300ee3fac5b8829b07322db45b4820d00ca2bbc7c4853516ea2dec184834b06862d8a1a5c05b02f202d405085eb0db6199417a84cf0b1e14c2097c03f0465002e03b800b025e0d0e14780610aaa15247cc801703c2078c129876104c7060c054412f80ca402a03cc1b1038d002e03b806100ca15442a485a5025e002c57d8bdb17762ca4282852b17b2137c5f181e309a2005c0d88ed11732131c5eb84b515a9002e097807700c201942a885490b4a002c5808bc1180a099c2958bf309be300c0f184d1002e06c47688b9d098e2fa425a8a58801704bc1a1807700c215442a485530696098c1cd800b09be078c00b8079035a0cbc1c6400b84ce027c30180610a4a141452a800b0dda1b3429684cf08b1)))) (q (q (ReplayFast.packedGroup 6 0x2dee2be859696f304b46da4b298a222ca25bbc49d0ac23b025bac57b0b2d2dce07a8d8c96e3156c1174b6f83460a423c4c78909292db610c827b0c892da629085b096cf18ac5b2c6df0b212d8e2d1864f1fc12d7e2c0841496b7157c13d8eb296b334441008df696af2ba43104b51893e12e25a7c62116871b845824b398682116a59bc433166b0f241f14b318af23c5a597c3c708460f8a594c49f03f2142e1a0850a8c9719943254adf87322b7a583c1f915ff2bfc284464584e2191257acaf5160d2c7e2b68b1e95eb2bd469e814d19e92c96323863e8b9317243814b07960e36a258fc23d1e321ba62e686e8963315f42cc4b099612188258acb5907c12bde2af8af6960f34bc0a78cea95eb051c0a48cd095e7053467d4af1863a07c425a893e95d740347b580f887d73d140d881e10b06071c28d84a7098a0a3410d85ab0aba08bc12983eb02c63b5a322c51303f21894322826895cf3ff4353849495cb135c17c4ae38ade16c24f3c18701511f9675e858c8fc7017c20947e187a23c823edc49f09791f3e1ae835919a51f1e4f382f28f7f400422e47b980560d7404647a3a0460ee23c4c67f0c591b5601d86d48edf121c66b45f586360f7c2fa806c8ebf02e405e8cc48beb17d406d4381870202523a2c04f004d1cbe25686cb8b061572357c39d09a20bd233ac53f0b5d19ce13d8ea91d5e16ca328cead0b5d18562d0836b0c2a18d613b8aea8c2b168420e8f268c27065c24a459f893a12e229dc6510d610dae1e3836a886f1254215c67f0e090dae20e8fe907c60ad6342870284bf15fc2cb415584be1d1459a8155056a1b2a0aac43702aa0ad65a78615085505565a7836b0f8e158c0aa84370c5905561b587c70b3e055429d86170d5e0ad412f87450ebe1f9429287cf083a2c5229dcb4f0857097c58f874482ab167c5a7825f0e8a020403f842b16b60552215c25f0e8a2cbc30b86af08362d3c24a436b969e097c3a2808100fe14ec2cf836b08361cbc0cd8f3902a6184c353436b8a760dac23d8b570f7d0dae215836b0fc114ee5a784370c5a0214041853b160d10de12f8b3685d715242d5425f84be1f6c040808508ce117c34d869d0d0a199417587c707922b9c21b87e10ebe1f9415a85250b2a1f3c2a5841d098a118e15583e0886f0dac04280810fb6119c22f869d0cca2ce2175c08501021f6c233845f0d3a197c12f847d01d20baa215c2b50a360b4c1fa83798aae13121b5c50f0fc50bae15a808500fe0ff45a182ab059a1f843df851506d5097e3ed875f0fca0204042841b08ce117c34d86791ffa1a4438286a7092a065c17587c7088a1f3c39783cb1fd23c3413b878904be0a42175c41b08ce0214040845f1ffa1a9c24a869b0d221d7c3f283c9161e0bac3e783678afa3d1a175c41b0ae21014087872e856b0ad406887b90102021403f82eb08ca2b8c3e3847b08fa1efc3a287db0766117c34e86a10cbe185c1b4859f02a90bae3b787a305d60de43e383f506ce154c2d5851b0fc10d9e1fa84630d3a14ac1b342eb85d61dba1bcc2b501a21ee4237842f16310bae15a82eb06f21f1c21b87a3085510de28987e288571ee415582b501a2158c237842f070b2d641f3437985b20de43f0851706ce18d43298b3886cf145c03f808315e50bae15a87bf05d60d9c23c8b2886cf1efc1758b570556021403f836b0ce6194c1b382cb15e90d9e15a82eb07e60134172851b06cd0de613a8b2886cf1d7c3f285ab0a921652175c7bf056a0aac06887b9010a01fc3e3847516a219d4342843707cd0b86170801905d50ad63dc842b0f8e10bc2378ae3010a01fc3b78b5f0fc20ad428b838517da39dc68a85ab010a01fc1bc87bf0fc60ecc1b38b3115c90e165af87b908561f1c217808500fe2bc4592804f05d60dd41c28d1895e32d7c3f087b908561f1c3b7842f15e2021403f8cff1bf201241bb82ea96bf1ee421587c7085e2b8c28d8b5f16ca2d8c59284c496cb15442d54b258f7210ac3e3842f15c601fc0278b6516ce0ddc59285aa96cf02145fe85aa96cb1ee421587c7085e021403f82e3053e025468c4b63810a01fc67f8df9099a2d860248377053e0b8a5afc75f0fca06f42ca854b098d2d762ac84ca96b319b43164437886e1cba571c081010a2d645714b5b81aa1cba5acc7db0d361a1421784650b521d7c3f283c907c20aac15a87e1098a152c2ca442b8102021403f87db0856119423d87bf0766117c34e865f06d22d5e28887e288571f6c042807f07fa0fdc1e884630f9e3ff4353842b0906119c2498e971a3a0ecc1bb87be885710ac3974afd88ce12523afcb570dbe1e2c57e875f0fc12d5e57e87e10d8e1f8c2878ae496ab1a0c35984b70a860f82231c081010a0f1423187da96a7146c2d547a384e21e8a58fc08100fe2cbc0a94afd95fa1b7c7fe8b1e95c72b8c3ed4b1f810202145a78b1e96a30ecc1b34b4f88ce1f6a5a4c2d907f52bf657e87b90ace10ec78c4b218b0a106257ec56715fa2c842b38f190862109c3e387cf168f0b4c5a2c3d107f12d0e16983fc967f188c332850a967b155c26384c5009e0a841714b3b87a20fda3afc4f70ebd2c865908b3b08de1f1a59dc0e90e8a11cc5904b3995ca1f8a59bc745166b09cc3d14b338c2a18b2598c6530ce52cbe0cd872e96432c8421f872e96570b4c77f4b2981d2) (q (ReplayFast.packedGroup 6 0x2941e18c070b5611ec6084c198aae152c20a4c118036004c76380ec981f07ec02e8c0f1df632e2607c05d03f60bf42048b1d194a0c0c65c4bfd893a12da2ecc2110bb12fc62c08bfc97bb2f7c2d544e589ca07ec17e8c07014a2fc45ee8325063a303c7398c051d09303e6038409163a39c45f1cbe308a92f7617e840918263a245ef8c0708123a345ee845497e307ec17e8c07081202941828311061e2fc473f8e7b07862f7c3798454980b0f0c5ef8bca97e30c3c20482fd09ca2c7418880a503f62fc474e44e583f60bf405284e5060a0c446b08d5917e30f0c5ef837b181913960fd82fd180e02946ad8d5d07862f7c18e8bcb1aa51386272854b09c112ee23d8b3a888f111c18e83051ca1111e72083111c9107ee17e840900ba303c0fd8c8d0642111c72684bb163a353a25dcc0f00ba07ec646805f1b0e04441908e4d05fa102425d84528ddf01fc015808d0bc217742ea8f9b0cae01ac0e880f8876f053c37743b1876236b40a68cf88763053c0a38cee83f707ec608832105fa102405280a308a6122c60241fb98220c5c1908c0f07620edc17e840900be0ffc60c8c2d03f62fc458e8d93022a377a0fdcc070146018402f801f0026068c0ac816305162d4c2d5851d05ca364c70a8e6b03f636fa616cc1918220c8c607805f185a04446ce4c2d981e30441918d5c9843046c08a8d249837017c6b881111a81306660884bb862e0c8c1908c0f07660bf420487350e3e164436f86e50dba1acc3308ead097630643954b4987a211ec5a44c199d1a39d4273c2d908a912ee25d872d09ce305629087318ace16ba25dc569093a136c25d81eb0e21139e030858109ce126c25b850f0e6130462048c11182710ec21e87349823303c02e8cad00c231d402f8c4307620edc17e84090146114c1ff8c1118be068c1458c9b02fe08e410881fb18a2056c0ac8c21186601fc05c8fc298230bf42048c0f00ba32b422a805f18860ecc658831519422c74619810f0e6a1c7c27a82d90e55303e1858309060e0bf4204805d197a115402e8309060e0c2c65e82ff19520fb417e8c0b181b301c2d54c0b803e004c28e851b05c9302623e8b92980f0294051805d09120272601cbfb185e305c0a48c2c97f72fec60d814d18992fee0a7814718311bbe04686ef01b52f6e02e8c8d0612325a56ac00f00062b525ecc05f00ba312c1848c428813098420485970af62fec3968e4f00c22f6c7074bc38a3613125bec2bf0c5e174a3dbc51716f91d462338fb4888f0c2c18b8e4088131d4420483ad00ba3ccc3db844708920cd415582610ea2106c2cb85650af62fec7278bd917862f6e26a8e6497871e1c3e287cd08de0f1c07a8bc28f6f2f6c3db4bf786160c246604bdb881209842cb8bfb17b60c2c72747b780c2017c3bb8bf704c2165c2bd8bfb0f6e360c6cd84d51b492fde07a83670f651df60f5828f18051d466038409075a01743a88bf318121df40308bf71c4130263be805d17e632ea603c77d08122fcc602c05d19760c2c7454bf180be0c2c6cc81151bc52f4e1e383e08ea30ce43a8477d80c23014130859916322fc45f9857b0e462f3c3be8bd30802386a602c57f04ba2f02510c2951441300e02f805d1af231a408a8dc89803018402f805d18f2360408a8dce97fb017c1e8841497f70294051857d09152fe608a8bce881309842044bf783de3a825fac62f05792f4e030805f1b062f4c3884bcf8e222f3c38b477d80be017465d8c49080232ba204c40917e6017c20980611cc2393c6c68e0f080216542bd857f0f9a1df40e9875497e70294051848897e30294051805f17e22fd408c8bf31b192fd605280a31cc22fce58c848a97e30294051805d1632122c64a4bd19926045c61f440988122f425f6c10f187d2fae5f581150236348a5f5cd3b022235b25f4cec70e85102605280a3091610247a34be7822236225e8c26117a12f8e5ef8bdd87de16aa5e8cbdd00ba02745e880a51cb60f0c5ef86f297c304546eb4bdf814a14741e14bdd97a20d9c2264bdb80ba32525eac05f00ba31245ea8c6297a309845e84bd5821e30da5e9c1ef1b492f465e880a3014a111c2458bd904be2dd45ed8bd30a6a2f525edc0a3014a122c02f878716e61f325ecc06104c2383a5ebcbd51c4a386c2688e2697ab2f5474884d31d252f5626a84d71d452f4e0308e9f1d0e135470f4bd1814a028c130825f0e2e165c2be848b050e38f413d871a8d4b1a947864bcf83a61cb25e5c37b0b552f1e2d5847d08fe0b8a5e2cbbf0e552f0e2028f0f07c12f06030805f043609525dfc0610a8f129c27142f18aea151c17846a58d1a1a925dec5d70cce0c2c179800500d916e62dc81d88377155c2ad81ba97770a5418082f2976b00f420b465d8cba19c25d9c29f069d2ec679f81e081ff05ec05e80fe975b082c0ee4bab809a0b9417483f106712ea60bf80fe974f0e9c153834e8d3b199434e4ba38dbe1acc25b4b9f87a22e762c2855c897b127c25b43dd8a860f7425e436b88de0daa5cdc5a902da05ac5ccc04501292e5e25384c4972b16142084b91843e038c1194b8f88ce116a5c6c2c505ae009a1cdc01507352e2e6388e05060a381a26cc52309b12e267008e090a0a384a5c3c1d31c212e162af843b08e62d5a5c1c47701aa2cba5c0c46f0ac62db25bfc4c70ab208b25bec1c1097d) (ReplayFast.packedGroup 6 0x32f220fccb3181d100e44d88a3056e22721dbc4af004d0c9e2b3865085db145425b42ad8ad212745d1858c83f710c421387c080d7145475f406780be019c15682fd00d60c14185831103f60bb46cf805f00ba17ac5ee42ed80be0bb41bd8d9485db017c6cf41fb85fa0c44185805f014a0f0c6cf406b80ce0bf4052805f00ba07ec1e1806a83f7019c02f805d055a0bf40fd8c4517be0bb41bd8c4085db017402f85eb0b5501ae5ec8c4480cf0ab4033830506160c441768e7b09ca0bb403580d105fa029420183c31a9e111a145c47b07f5019e27282ad00ce0bb420f810f0515024e0ad809285170a2c17e805d1a7a0eb41db83270606317220fc2ed00d6139417e8403083e111e2048454883f0344051805d0036004c1e883fb08fa11ec0d1870f027a024c5fd44038812114a1b9c0fb0bfe3d8406e42ef88d20f241f042ed83f60bf40358067055a139417682ef1816044417e837307da0a2c2d543738516007c00982e705c631341b984a7177e34ec2c984508517017414585ec86e7018402e832706e6135463b83b718ad0dce3e280d517d10c9e02e8cb9076e3192177c40905da07ec035841b0aca1b9c33f849885db07ec155806b0836139405c80d105fa043c0bb840908a6115439a856507fe0f6c37280fb0cb617fc7b082ed16921cac27a8327005a0372176c4e5021e01ac20d84090aca1b9c33f81fb0e3e11c424941d58b5e3abc78c41cd8b8616aa0e5c3730b5504d61828e7a81f3053c0a38cf080d701ac09a84e50222102439a406b85fa02940e583c306ae0ab409a830f09ca0444188830b00c2014c2c886e70cfe33bc711848700d63a6468f8399053603e424c41cb99ea0ab209ac4e5026a044c204843b0e6904d627280b9055a01740e581cd18c205dc09a839505de0bb41cc8cb70e5a1c8c07d8cb517e217fc24387210bbe329c158803b0e3e35e41b88c26826b072c02e84e5039a31840308c79055a0bf4052805319d632f41818ca7090e01ac65a8c27053604d407c41cd855a33d402e860d05fa0eda0e5c05d055a30cc02e84e5021e318430682fd0146007c00981a3178e0bf4605406789ca019c02e80a1055a0bf402f81cb187e0c141858d85180a2f9a0e5c4e500ce0444624805d00ce139408882fd01423014648806709ca04445ed406780ba019c5f98c9481f300cc03f80b902ee35e405685e10bba3e6c2de865703aa03e2035c0a51f29019e03580670e2101ae15683110616397422382fd055a0c44052806b1cb201d61b683c280d70ab4188840309ca0184708805f1b1e02e4016806b00a602141cc829b039617fc4398e3f051a376403a81770bc607447d541cb80be363c0308e1100a616ec0e681cb1f2605dc0bf8dd9051a38fa201c2ad06220c2c272802d05fa0294030805f00a6174c2238e111b1e397405c83c306da396414d8d811c5d0c8e7338e570a0a38b2156ccaf055a111c65784e500be0ab46c3811100c2381c01682fd014a028c00d8e51064607bc72583c306ae0df468480ab00d6174c2ef808d028a053409e8db8855b0a3c15643b7814a028c5ef81a31d8e0f0a18ecd23062e0c7474442ad995e13941568dd301a2306c02f8d7100c2373412d82890e2e08e46ee42ad83f60edc1568caf09ca018402f8e4b1c2e365c05c828918261c1a1dbc2ad09ca028c00d8145028e0edc09e8dc0876f13940a28caf06460edc00d80a302790ede0a38dc286ff15ac201867716210ab61568177195e139402f80611afe046c058802d05fa02941e183571b3a0c740f78d9300d60df42e98ce50bbe35e2156ccaf09ca046c058802d05fa0294051801b07862f7c1ab83b706fe344423d847f06f604f41d887090e7e107c18e82ad1a0617846bc8d169a07046c058802d00be014c2ea806b1b3a178e7cd80b900ea07342de441f9a2636fc2f18d7886ff029417e8bdf07860dfc68843b7814a0bf41e18caf09ca01841db8d0306fa385418e8e1c876f017c0308d7f017202941e18357023602c4016814f1af20edc2f083db1f36107c3558e1907fe10242254d79829e35e26c0c083035616ea6bcc0ad011932be02e80a5014612246574d5b86c202326acc4c50aae0fea6a9c45508a6353e23d83d107f5312602e8c489a7b30b465482ff197131266248c8c9a770184697c58109c530b61848c2c988331041818c4a9a4b3b2423f83fa9a4739c41918e749a33146c5cb4d1580be155c2a584188ddf045405886ee9a23017430285aa980b02946024cff8ab6153c20c4cfb8ad63c62377c0bd0ddd33e6186831919410a2e052801f06aa0a2c0054cf580ba32cc77d8ceb060e32e2617cc2f1ce60c9473a4c2f863630ba677c30506220c3c73f4cb3861e32ca675c05d1df632f2659c30b06223a72634c1ab0c4d318e1058fa098bf173c3c54c5199620c046544c2599660d846124b3588d22cd2626c01f00260b9c28f82e29893325c1818c8a8ca3162c32886dc9867329c1818cbc985f0c747464c13847239b2607cc0f06420c8c7464c0f9d0a0c947444be38dbe1a0c1f346ef82921bba2e0c58b0b821b72272c05d09ca2f8c5f98c3697c7304c603840909ca07ec17e805d181e32ac5f18cac982710246094c2d860632925e2c49f0a1e12e22b2c7351e323cdc2c885650e5a13d45e24c0f89ca303a608c4a7098d303e17e8c0f17be))) (q (q (ReplayFast.packedGroup 6 0x13c43c740c981921052620c46b18813c06009801f00ba0ba419b4aa99552108421c886a8883110421a8439102911064cf8441103121862188a71088221824dbc9b7084210e440d49b7936e10b440c4aa9955210b44304efb9382271c21188228df3105437c84109ddf0ce4626cc4d1db91dae033876a9ddb15bc5634b698ace1c045b44edf87963c2a605cc0b05dd389e71386249db715c474e85ae9db315c42b98a1485670acc27c87b69d6f0f241e58aaa8d3b1a7475b4ed1884e10fc4334ecb884e2a925a4c55f169130b67208c2c9d8316042ae83b7895a0eda03bc51d059a01da6cbcd97004d3af62b68cea9d670b1c1fd4eb1809e0b94757c025038d3a767f984049ceb151422e4d239cea20ca675c49f0a1e348a34bc5670d2d12e667584b892ab11bc4aa4b439fd22d0c3814b518a1e2d42577c42715dd2196213843f10c92cee2218b3a8af30f2c2bc4e99809e1b6a691c4f71a453a5e28e838e9d270f5c2568d869d1f0dac53b4e8d8a2e143c4ed4e8788de376473fd0011e4913962b084e49b3f145c28789be96a3162c75e8b508af315e407a8d9e9cf70f2c6cfcd9f08b9302e60587c48f7f15c41e587bf0b6539de08784049ceb049c0b54437886e16ca33ac6750a1139b6233842915ce3a926bfc46f1afd2ab623784671559367e6cf840487770eec05444e589ca1882681ccf51a0536b61e58dad106539ae7f8833494d70aac5e1485b90b629ac214884a9ccf3ac478c4e5d8cda1b9c5824e5b887a29ca577c56b15dd396605383c29caf0f5c7664e4d87521212352c6a50925392e6cf8ea49c93043c24a4d138d4e1c046894e41874a0d42717c3d70ab938b61cf83509c4f3c4c22e485b884a10f442d442f81ca071411943b38b2e166c2be844c85630ac41d9842f1e3a0bba689c5711a25387e1e58f0c9c3b0b5c2644e1b8362138a5d0c62b17410d3e1d2834e8b6f16dc32c82be9c33129c2644e178b06138a70ac51b182137e628d84cc950f11bc5434df79e063c626f1cde30a3214444df4de3951a144c4d44ddf802e00941714a8788e2119c54346cb894e1b2a6eec34115d937661e4845c92b3256427784f11275373e2198bde92b329bc27d895897bf21542178862970f112c5c38ab88e3b019c38e4bbd977a2f7c6e74bdd88de2f726e9c4671561373e555842514e53736084824e96af157c5ab4b9388fa146c2628557172537264118429138d370643a8429157d213621f842708762132616c351185a10626dfcdbf0a22144c4da4dbf93b614645514d0f9cae391c1b08d0e97e3147c5f84db9854e1312557c46f08ce2aba6d7c47308e2237a6d6c69b0d223c326d2c29f06a5367e348869a9b3b11c42338a9691eb23d428b88a69b33119c2388a989b2f160c257855c9b2b119c23988f29b273fb478c4d8985560fea48cc4f712312d3e2af8b4e9b0f16042ae4d858a1e144c4514d8388e611c44704d8188e211cc46d4d7f88ce26e2471c46708e6238a3f2cf030b2112f628787e5097935e62838f5d1a9135c628b862a9a9f0f1c55f46338c6619a2689c5af1a26124a6a4c5230ade16ba69ec3c90d1534de15b8b549a47070475f4ce5874e14e2318c6310cd11ae667286b89a3f12742b48fe4970b144c5c24b23899a131c16e8b22962b160c12a468b8ac62c52091c0f50d1618240914d17878214e2689c3ad1a23148429c4d09982213842238f4a99eb143c67a4507894a148c2834b6996d214e2272c68909c9340e68185170a2a26ca681c9d30a322a6a67ac5130a2226ba678c3c507c533be75c820691af11bc239847111ad2a3e4758479151d33ae75e859099cb19b41f34cb39a6e35240a48ce0995f10745614c5d8b02137a626c33100860ce2624c3a70a61311677784b892db13ec277896c91a304b44684c418ae23ed2619c42b092530be24a8f010b15039e23d82db01cd1ef603387bc8f77019c3dd426d8c9a09b2616c0a7020d2d262b58b4898370f5c0134c138ada1632607c5810821302e33686b895db159c2188aed171d30162ab854b08212fc61678b9697d30aac2624be78dbe1632599cb3302ad2eb62198bac97bf109c21d8a6a971f0f245c7441f87b2157218fc41f063d2e1e5398ab7170e2aaa590c3d902062c825eec43107cd2f6e78085908d2f173c78c46498c92086434b42d185a20e3a5ecc62b0dbe1e2a5e3c49f0ace3afa5dfc6df0b151cf6033873c8f63019c3d84b3f8ac22cfa5dec42f0862107453b4bad885e10744264ba3884e216a5c3c5231d1d2cfe287849f167d2d262138b568ce715cc339445982fa116206ec03b01b9196e192865a855b13a41564b3781662ef2588c4f1170d075e10881d6825702cc09544e58a1e139224cc3ad09312c3e1888c2c95e733bc6174ae588d22cda56ac39d15c91bb605786ec91f3119c22f46ff815e1bfa356c11b0d59125e233849690e706347bd47db830604223e2c50f0fb51f0606388f88e7f11a4587406580ca3bb2395c55f1d951bae02286ea8e1310741f0470788860fd233bc4ed0382145c2cf40dd87be037232dc30f1c3919460d881e48bd704542ec45e38ab6095217bc29505ed16e656a85b88bbb0ea40c984888b7706ac5d645659cb239a42828e2e89cb0adc3ed40f981f22bcc6d7449986160c72223c583094e137a20fc41f1df50c7e20f8cb9063e) (ReplayFast.packedGroup 6 0x344479889b509ee13ec4d7899d1c2a34640e282ab058a0b4c79b8f591352226c23b822f01a2205c21c8e5d07cd3cc66888b75135534464d589051e6225f413089b509ee13ec4d7899d1a320b4c15589a9102e10e439586df0d060bbc4d649ab920a3cc44be89b109e213cc27689b5133a26bc13085251356146c2cb859b0a96106c2248bc31352205c19483c701ea344476d4f319e623ccc4da4f31920a13c427b89b1135e38542c189051ef626ac79889b509ee13ec4d7899d1a320aac16989a908de36ea7bdc90504361db47998eed04b626d402584f7135e129c72b8f779dba02827b9c4ad09c53d460748f2e903310fc21888189e1f270421988229df726dc77d4f0388f60e3a776c25b1e5d3bae139862a9d6f157c139847917b13a7e12d874a9ca33bac208464d8c9a11726ddc4211b762c1271dc4d709a639422e4c5730b923c926bac39905360bca2fac02d0be934a670682391c752f5602f8bd51aea351408a8d289aeb044408d8d749d1f15c42e48fe89d173d8c0ee4e8788e218aa1e6c0b9079a10125f0cd8d17c23252717c2770d2d20ce09688329c57086411d419f8162067c7e4806c9c470b4c5e14d9388de10c46c94dfd8222043c6324dcf80c2017c2ac854b04a9049605980b5024930ae02f805d1a5607bc6154dbb8dbe35ce3418bd29ae3018402f85831c2e156412c4d518b062f026a7c25b049d34f628d8b3785a62e5a3e3c10f0f8d01de23d807691c711bc47147db817e1f6a377c0570ddd123602b8f92871702c42464389871616a41c447c782ee0592355c317006201b2000c115166e0c2c77a86ab001a00043e34d278ac235c2215c493085616ca618c04d1dfa03b25f6c04d05c52fae0de84be97d314c429c45cf8b9e16425dacaf3194e3adc65e4bad9d423a2c1888cba970f3c9c7a84b498a9a153c0674b1b89520b2c262495988d234f2129c5590a96094a430c5671dd91da61cf83c28ddb0b7c6e745ef88e22d222f6c181028517a62c28e2e888337f465e81eb1c45107e0e28f58856b086c39742b197d631645f68c30849b0b2c1e983fa83d314642898a38837f119c2388a328313160420f416d83f209a20b1c189021103de02784c4810f146c263401f810e007c28d847d0b5603dc0d0851b051a002c58d8b2d0a71057601b86ec81ef16ac2a885ed02ba132a00fc0870a3617a400f85ab02ba068422a85490aa60994146800b0c1a03dc5de83a5082105760b681711faa07a200fc01f08aa17a47f8815d02c6068423f8465028a0a3c146824d045e3cbc10f8f4b020e324c6dd8e0d1c56354471d8d8b022206fa00fc47f08ca17a400f824d97be1104218876904e2157c0de88611bc607e475d401f88fe11942d385e9010e146c0e181c508aa105c15882910bde034411480df170e0a144ac8b3d0d96078c5d6851b167a1b2c148828504ee071426082e30d822e7400f824d01522ed418f853505692ed67478a7292b3070c13b81c512b12eb6262854b09520954778810909122e524acc4550a36159c59e86cb12b20f0c77884a9098a0aac5d68e6292b3146c5b485390d0614842988f431de225642548be907cd2e1e04385e9038a105c158829108aa0a1c0c98e608bdf05a47978fe6856311fc232822b04b605a422a87c10696049c2f7887510c620d41588e868bdf3d2c2f78b618a4207522f7c51b0a720f0c73380a707223a840a180c71dfa0d2c0ea8d1d197639f46f48e211d16134c0568a20856b0e842098eed170e353c1f182b50b6517a6043851b0bd216ac22a807b0c1a171c2f78441040218022f6cc0702da05c47b880c11faa0134005829f004d17a628d85e902c608cc2ac84c68bd3021c2f485ec8ed310c474f45e98a36304423f84c7099a12a477e82e30bd214c22f6c47f0a36131c266853909523bf41e182e30bd3029c0268f0285630ac413d8f0e86972d846a18c35022a349a0b2c0b901f5021e043851b08fa03a42d585530aaa0fec21782d90129021e5da851b010e17a40b08165069616aa2f4c0470a361da42d585ed0c0211543068bdf088221840fc85e901413186218883a8bd3146c2d5822b1ee617a4301811d07be20ea043c0870a3611fc0b382330ab23ebc2654b6196c2311c08d8d7296c3043c0888c60810f146c5da85ab0aa202842658b61010d3dce5b0851b071a16aa7b8c0250042050c7b980a71edf0d540054f6d84aa09440c781089caf2e747a88e568cf703647b0867a9ddb15c47764b678abe2d9a35bc21b0d6d2e7610d8b9c8d6f1adc1274eb7860632b26a7ceb71a9d3dae75b8d4f15613d9e1b5893a9ebf27bc21889fa9eb33b3479b8f589ebb160c793855c9eb3037c1174f57886225627a9c51904113a7e21d8a2881970954065855c97ef3a445fb8e9e9ea3161420f4f4d898e156425484ab04663d2606f80269e6f087410f80269b9f0b2c6e74f2784423c9a024c0491fb9103620684070ab911062208bde9e4f088c0134e6787420f0a425c431087e212a72dc5671ccd07562b381d49b9f03a47904bdf9b9e396c5ef4f21972208cc10e80269e2f03a411a413b827605a25f1c58507b2088c2ae4bad9e322f8c4ac485b975a216a158ca4714ae28ec1588a309e1f286c5028a0d056227ea785c57f1e15030e06180c50ab93b662b38ed89e17088c1284f03828605a23c3c7870e92)) (q (ReplayFast.packedGroup 6 0x33143af8211047202047d5848d1f4e045460b807b05fa0cb466f86d319a5001e123800309223362001c0051996000c60b8cdf1cf23fbc66381b719b6001c30381811986335408b8005199603f4575830c8303000c60b818119be0014665818f1fe233446648211034e04dc0ec41b780061e8460b41818c52001e335800719be000c60b800519960bf4197832b19b6335466984d505ee1004351413789aa3352003c00300f6305a001ccdf000a332c0f780070162331c0c18181030a330c6628cd104721ad409b81d71dea000c2eb81b6800f0a940028ccb03de05cc66a84d50622001c1088aeb19a10a960028ccb03de027c66e8005199605cc0c88193030e330c1528cd0861b08e466842a58bd6331a123cfef198d06de038831119a904de0c18181198618746624005800a18c40db404384863342002ccc3000a04dc0f1830d099e33540219013182d010e66f8cc31fde3b7403d8cc70082010c17e811719a63f2466d87a1052a33641ca84fc826f005c76e84dd1986305c08a82a4800b00146618137182e3b7400b863103c104de0028cc3199e1dbc1238f4a800b3fec09b8c17000a404e08a84dc9ff7078400b81b11dba1dbc60b4137826e077c0778028800b337c60b81f11992333c7a58247198600147f3c28f198d0c360f18cdf061a3f9c66e8191030e330c0028cc69fcf337c76e860f008238647e48808861b33540f18cdf19b60c340f08237099e33740c881871986331c002840101fa3b7430380430cd60bdc6694aeb832633723b7ccc903e2337a35ac4dd022a1a8e661819119b916fe1ce8cd489bb3fac66341b7836e0782152ccdf000b305c0588173054a07c46648f4b1e8a08dc2678cd5062233740c68cc50ebe1ad457586071dea334c33585d700da001435182f519b20e643b742a58b7e338460b80b1014e2c347f382371e96332401781e703c2133c26e8f3f19aa2b7c1528cd69fcf305c0588cd5062201cc66e85d1031a3e1435a8cc48b7f305c05885bf198a063466e45bf9fce05cc60b808119aa13441ce83110b7e3fec0f881b119913fee05e808102e60d127f3c20f19990c6611b81e08053078c76e8cc319be0064014804100863f2418c8cd319be336418a8cd5072a0a547fd86630c5e0afc1ab8fe71abd0c660218cd3099e3fbc6638cdf046e1e8466d8319022e335420080fd1dee0bda808cccf201f0a24668500d822a041c661500b8622337a804c05d01514016041820d1f551d163608744a003333c1238cc29ff70bd426784d5199604de09b81e29ff306440844ff589aa337a0dbc1b1036e08ca7f9c491198d01be059806e89fb13f417a4fef851e333a318c247199d13f631884fc8487090c6674c69810631a27f5c18719b93f9e1a78cdc9fcb337c73cc1ed1fe2332265bc4d7052a0e7417d4b9b8a3a2e6a653ccb7194e0c2c73c4cb785fe0c1465b4bdf97be212e21d884a9f8b08b47978dd5809603b26b6cdd518b204646b64d218232047c0908d209e1f02c47e24d5790323c3a1c3c47f070d1f3e3e78d569abf3f946af836119b13f961b2835919ad3f7e2198ab8837300940dc808705d13f7614a86ae81fb05dc20080fc9fb7013c174439386b20e4a6facac709ee258a34cc6990771325e6338df51c2207ac64b4c679fb607bc0f68c669fb737b40f88c709fb3063409f4fd58a3218aa028c559044e089410e821f055201440134b0b87922c2c22d4bfb823e2fea7e9c2610b3532a618582ff19513f3e23b8479151534d61e3842107c503e607c8d349f9b10fc5a74d178a3a345a7e5c26116e934ce2a7855909bd0c76188831c99e7053467943b1876234ca7e4ccc9096a334a280c05b015e1402591c51f16453f1e2a7822c9f87147c2624fbf8a2211e43154fbb84ea11cc31545e78bce35d27dcc5e700e13ec67bc86589f5b0df45704fa582fe0592355c0b30d5528ae13d8a2a90bf10fc42f4d8f9c22363c11c8e3e8193032437c4b9f83822f12152c2a506a9032e1288255031e032c5cf810896ab2d545df46e3802e1b8a7d0c04501313e7e0f08f4b1f3b08741164f9988f60b641fa4b87970e009a374c27b0ada13c471586e90f1538ae0e98e2a9e0b15ac7824e9d8ae23a742d94f97878e15c47f4841d1d39197614b83470cba0afa7cac04701293e4e7b7829f00153e4613d821904d12ce61e58b389c73147c2664db788fa0fea383c3d10e0d33a60a7814719d136c671c84d51c0536ae04180811b6d350e20087c696fb00c414b836116fa02ac0374d3982f202d42f84cf788f60ff2676cced029a051c67b4ced99da053c6d54d339a663352696cd2d199534d666d8d350292350a699cd41029234ca696cd2d029234e20ffc14f029a36c20d5c1ab03fd2bd613d8af497a32f4409081151b153e3e0f381e304923cfa7c6c0bd01f535866b0830b1ab92ece1d28bb29f1705dc08a819e9ad305e46b4428398ea326c108823905053e2614d839905e93e0e015806c9eff02244114f59802a3d627bec21904d53dee0c8810c9eb3008c17245e58c721792769c1911da5058e06381628c67042c00a84168c4f01e4004c21b04b6012c1174007800e0bd4004800f0c4d14b6319852c9e630e5c2494e5d80ae016411f4d11817e042a5a1c18f0219172e2e58cfa87270e4c1dc49af88e61e224d5c42716851db63b689051356) (ReplayFast.packedGroup 6 0x2fae320823a97b315dc7154ba984f63ed22fbc0f5174516b67f68cfa879b15ec2a38f4b182103661e3856b086211bc78c8d930dbe1b7437386830d1a19fc69a8bd3080a0f34249803b02ee043c06c80b50bee16b25d1c27b04323a3a2fcc5f9035d2cc610c8b309613158c5844b5d88da04b47134b4988ea34da58fc58107a21042586c55f17b12bae13a862095cf0b6468c42f785ee3a1256fcddb1b22045464c44d9894a1362104c275011211e475c820895bb14647dd4ad5859e2f0a4f3c415017e1be211fc1d301ea08fa0ebc1d704a9233e6e58d7d022a31c22ccc261045a153c2cc485f8436395a42bc27b13351dbe1ca83b88bcb00dc15e85e501191d7e21f8b048ebb109c67d4001872a0002111c40b1ef508862ac822304422e345e146d3859e38e2368cf350e02191c7fe8e7504d51ad613a8273133516e61d285b8870b158c1c241fb874607ec39a46a3994a0d74651466f802e0084076464b804200946ef8b2305cd18c607280df076d18a61aa838886bf0d641af86bc8beb02ec2fa4509818a306a134c5090c9609a215ac21b056a365a30eccfd06c23782123c5a9048e2d7411946078a3214544e445eb953214644e7445d88ce2b9c22e45d9804200540e345bf84e62d5a153c2a706a507c623d86d683d707ac0f88def03de31aa0f8c1f103da31ea0f5cdff198207ac71242ed856e0bb216dc2db051516ee2538e1c8013002474f44ad895a137a2dcc29f06a913f623b88ce874710fc1d144dd8862217a246c3a513cd0e8e214843315550d1618c8863083a21b218cc43117450c3642b843110b10bde6538317195900be030802e854b2f446b6424987a23e62123c2cb05be0fcc790424384ea1464044847919dd09061668cf683bb0b4c1fc85571785036e2fb80da83b709ec10c81d981ea10b458f41b783f2086413d827104d106b62a7854d01d236dc09bc23305562faa095c1f91c6903fe22983f681fb11bc6e940c78ab2152c128406f808e02547638fb280873bb47a5402f83621d12007cc191a75001e6a98e668007337c0018007199604ac66a84d103b1001e09b800381fa305c0038061199607bc3ae8ccf000e0a2407e8c1700c2332c0f7805f0086330c007800319a235c40bf85d9201a091a003c0fd182e003c0018b0d000e07bc0f88ccb1992333c56e8f4b036209241c8824100861d146698cd5144203fc7f34007835a031c27080c7035a000c56e8cd51a6613f407e8c170622003c5868007005e33247a581b10b061d1466981a7006219ac2ed806e818f031c665812b1e8a33240db802f19a9075e79f81e2805f03f460b802f15be335c1d28cdc818f06b467080fd182e084c0638cd5073a0c442dc41b7818e03f607e8ce100ba06b600181d7015103f666f80fd09a2335207ec0fd19b233541ce8cdf1e82334c181829505ea19a47b181ad199633347f28c62835b03f466c807b00060efc56e40fd80f6137466d8cd519be0c24003832d19a6069c7d38cdd0cfa03f41c98cd6834f0e5417f86d08257000c56e40ff822a4002079c3290785031e60b80438162091a014c3110d5d003e66a80ff198a003c1cc8cdd10e6335a007ccdd0b76031c661800f02ee05fc18c8cc6801f333c8078cd5018e330c0148ccb19ba08e40078ce1036e0ea47fa82a50052332c17b81da801f00a46658cdd01fe331466a80c71986015c152801b09ae010c7d58fa71fa2077400781a7035a0bd46648cd906163fc460b404399ba006c001808519ae0e94054402981e6123466a80c7198602dc0108029182e0c2c18684cf05f2199c77a81e1046e2ea402140f3891a337466a80c719860a9401083ff048603cc0148c17022a331c2f58cd7074604aa121c243182e00a6063802100520782121c0c719860ffc66e85bb054a02dc01085bf068a05fc6688021048517ae1d28ee08b7f337400180851f46335a246ccdd0036000c24645bb8036000c003848d81520e8466c43a3899e078a18cc28d19a106de0418ccc81ff03fc67080031fae337207fc319018e330c07f8ccb036e33541ce80c7198605ec152808100ae17c43358fff1ec603fc66584d7016e12340ed81dd001e069c17a8cc905fa01a41328c168633006c00185ba81ff03fc18642438486078207fc01b000603fc1c880a881ff031c09385bf0746330c0bd808100ae0a9400181af1dea0c6407f8cdd07fe39322dfcb491a66137c2ab80ce89bb3fbc7f9431980420c6217bc5eb19bd031e80884dd03ae13741d180c7198a0bdc66585bf099e335466f85eb199a05f4152802318d20e641aa8cd68bd7000c0f79009182d16fe29884dc8747006c001800701520e8c66c44dd8036000c26e85bb800e02a427eccd90742337226ecce1018e33140be82f71996016404082a50b7e3eac7d384dd07fe335465b8ad519a60bf403e900b182d137666e85bf19aa3dec17b8ccb09ae01640638cc501020a940be8fff1ec608dc2dd8ccc85ef18c417b430d8042078a17bc02103c10a96152802103c20a9417b8ce1042a010a17bc1d70036000c05442a5800619bc665821303b333840ebc3a919b906de11c901083030e5c10a8faa822f0e7426b82f481fb0e941d6800320120cd2003c0b5048d000e0018cd4800b0bfc37840038d46000c66c8395000a332c02c8173000e336c7f58cc7016a33740c9818d19a2))))) (q (q (q (ReplayFast.packedGroup 6 0x106c38d400f802607ec2b3801308ca0a74190829104ee1a5c6b2841b09e2003a190c0a3032e068c6c9847d0e410a7621f875f0d2e1b9c13b867f0c260a420fdc465014a028c02f805d09161c8c21f875f0dce19fc3098be083d7301c030805f04b60c841278dcf1aa22e7413b81eb0faa1c8c21f81fa83d7028c052825b1b9e301c02f806106422e74245824f04ee3bb4068801300ba0a7439a81eb08fa068c5f0429d80be096c030824f04ee26aa0fdc7cd09e23d0c29187d083d71f241b587d480a72d54119401d81d22bec2ad8db6803703a457d855b07ed004e00d80530886301c02e8013003a16ac29b833505a6071c05280a300c2017424581ea80a7301c02e86f50671006e051805303460a74227829d03f6014c02f805d0036004c076834b0e6a1c3c39087230ad611cc27c85c585560ccc247c3ad1bed0ed61438290853b014c051801b00262fcc68a81a301da0ed42e2822f0c820a74247870b0e1a1cd4030805d1a762f3c39684f118f91c36030805f00ba066c0878c3d03a634ec3a1470b8e76066c38b448f9a2a01742478d3b0f0e3192247c06100ba315c02f8c3b04720a2462d429d8c82014c5f9805f0fc60ed420d83ff05fa00b438580b30e1a046c24787350e1e1c8438b806d03323aa42e886df1ef23e143418165053a366a386c05317e6028c0d180611ba2014c5f983b50c82028c0d18d150e191c2e05181a31a2a01843858dd10e1b07bc69d8cc7179d1c2e3f1841b02361cd4387871708e615b46fb464180a62fcc1da801b002603b405181a300c2017461b8d4d0c8216045ea8bce8c83006c00980ed0146068c68a81ef00c2351c61584e317f1171602f8cfe876b34540e8cc0700c2017c12d83211739014e029819703a217141da87208b8b17140e8843f00a6065c3af86e70cfe2bf43e145c583a2014c0cb83b58ace364a141c0d11dd909fe1da8f7483a3014c0cb87350f921eac219846f03a2096c3c7857304f610da0e8cc0700c2017c0e8827f0f1e0c846e78b9c84ff1eac051806100ba08dc13d828704f3380c64481ef1c7d07463e4873508660294051844f091639820cec7c90f1e15cc5ea80d10fba2b943408ead0b6603c613d87aa80a72f0465c841b089e34dc1ff82fd01460174029828704f21c343c787c90f5611bc10c827b0ae63c9421585c90e021c0c38280f10d06190433f81d1092a067408a8c9b072a171414e42798ace09fc3bc877308de30342868b5704e21d920e8c21903a209e411d427f9d521b9c33f86df0d0615b41ff82fd00a619cc34b81d504ee09fc14087970e1611bc6c98df71e6206741d68d39035e19ac80a8283053b001469a829d07c10a0e030805f00ba34a46108283188534a675486df0d0601740688d2907cd34de39a871b8e2e19cc38d4cb9980e34dc2d54bc180c2017c02e8eed04b62f04068824f0b0a09dc65c82a50e460dac3904d6598be1cd2623c0ed1dd9300607682328efb017c02e828f051230041a5822b0efa311c11c8c9c9ab308ac1a5400f801e1cb25fec4ed17f934de28e851b1e01108e2118bd2998f017c02e8cc69a6b0e541794d2985560cd265cc0e9089d2d562ad83fa801f017c0074ad781d20ff204dc09b00d9172e28a8b5489f310842e5847709f125d66948d8a92e303a45b88db689f310845e944eb84e209cc4544309861213ac56b84f9150513ae27984ed14fd0c264a2897109d625d209ac309197204d47444bb18ab2153c2aa855b1762138a658c04f0fb11266138827311310c2624c8309196122ae4bc8275115534ce28f82d908f635621fec47d07f92cae2a5854d08922caa684cfd9019d0e7625581b1098d0afe1b2803705fe0a540d38fb1057d0be61ce82f88747161420a8c190aa6156c1d1461d8c3a379a5c3c5610ac62ad22f4cea707f50e8e2f48b86868b0e8c1a24cfd8106016c1ce8fa899f7030c776417d82fa05ec0bb817f1b5105f667d817502fa35ba67dcd691ac9062e2af8ff6819b062c0664cf799ee224c274888e99ef13b427b88fa99df39a471d8e10951f2a3c23b847511c1100e23b840299c309d44c74cdf831e33760c182908d730c1435c4cdb87fe213421488548d731bc40188fb885db11d415b86b905d93366426886d087a29da66bccd7153a14644ea4cd78a2e14544da4cd59d1a27542898ad885e310941e582f084d7191c7fe8eb504d5333666686de99a722bc28a88b299a310c459a4ccf91a613c4443464d8c9a3df2368c12d08da1b42666c6831669332e23988ba95c73ab45714cc99a8e331e6fe8d76998b3b7419b420d842208347004cc38652306265bc27b1fd132a613d8f24969314545a444d98ade136218cc43f063116be2b885ae961711a45854309861232a259cc46b167132b60bb8f0e800b0e5400244ad8b0212b2653c47b1d6532960558f82994716047b94b4788862d1a63dc1611f4131ae1978fbc89cb145427246ef82ee1bba634c5711dbd21964328dc098c711a46ec496d89ea25b260dc04b1e512f6e0bd8f8c8bc70c0c7ee43218a9a178a18dc51b0a5e342217bc2f7194e0c3c183830119490bde17b832106360c4c65543219ce20c8465042f785ee39ca5aac471056e10c45aa445b887e2f6c79c435f8c5a256433c835f08b5305e249845b14d70eb419e8386878b0f142ab8a6b07c111162be84450b29) (q (ReplayFast.packedGroup 6 0xbc1718b1b07a21a5c7c9828501510b8e2c182e3167a1154256877d082100be68c8e1505b211545ef802f04ca1832017cd191c2a013c164848b094e160c3658be3005e1dda3acc75908622a92493c47511b9234e23784711515234621f842710d12176218885c919b09d44d7484f8a2a3a1a3eac7d509d213dc21f880a8fab10fc43b47c98fc61d4a370c0250032071a2dac47915110eae3ea8277075614843e4884f10ee16d438186e10ebd213e2af84e909ee213c499890f12ce159c138875090ef2024278887690bf25842788ac0909f13a427b8517121d0eae3ea82850f9202943de85390a3a02a40048e9f038e009476e885f109e120c1a983aa90bf0ba419a484f88863bba3eac25b1d3e3bb43ea82910c4e16143ed824e8fc713a427b87e188e225323eec4dd09e213a421f88088e4f068414840a592da02944b68727127d1e063c089268fab086c12d8e9f0c4e094226fc52f09bd1f4629780a88f9b091412a47c99d3e00242ec8627076e385a3e1c43f084e219c27b88048f7b0a143d947bb8aba169c1fb47b5853a1a5a3d9c3bf01511ec66b987008f5f10c43d584f71d951eae21389528f3300541cd8cc48f2f08bc3a68fc4848b086c122900702111e3e318822e8ebb03ac3ae4787910a13dc461478189ea24c23becb5f020a3f5a3bcc56708ce37da3bbc5571c2d0fee38583fa8ee714bc270476b818205022d6c4670b591d9612d8f508ec71464104475d81c6009a3acc42d084221723aac1df1c2d1d4e238846f15111d3605f82548e93109c0ea45098a12361a376c3d70dd91d0606080ec8e5b234c13a89a28e4729ec135c27304f63c94096826b0e011c763688a7f13f628c453d8a850432158413d84670c8a269a368c7410e461c7439687490da210fc42746d184f61b423a4c43f106d1cb63a087230e3e1c7658286df0c8e1d2438e827b04e63df4096872d08e61d4a38ec749160a1b7c516871d0e86262a3a4c67311711b4613986d08e8709d469347238e921c8a3a0c7430e8211f420d87e110991d2621f88268e831c8c33987490e4727d44ee8b050dbe1c8c3a0474397be1d0c339874c8ea71cf44d0474d8e861d262b68a2d1316249c6758a2e8e8b3ab4792474393ea27744f78f5f160a11bc36f874192f61cf61388d268e7703d42e44739825a11b45b1472d91a229e20a5c14b0e5a233239ac5731f691cb623b846d14d909b60fc826c8d3b29940e9893888c304b41e5869c84db0d041e5812d04da11822d6c4270b591c9e2788a7c8d3b1a74594472388ce27ca2bcc12d0af11c861e886ec8e3f235421f87ec8e3b11cc45c471b88e611c446541719f5e05c238bc47d07ee0f54030416f82de1c46388835d06b2341a388ce4306ca342a02ec05d184a0d641b28c2282df343472a83611c890186030816e8e1f119c782470d844a32c22f4c66f0465003e00785e88747003c1d1470b801e306a110c00f04411236007848c8c97003c3254509801e14221dbc00f076d1bb60078ec08c63003c3184247801e091a15ac00f05691a8e00787448d2f003c7ae4641801e2c02028c00f00a1184e0078f4c883f003c20f45ef801e217a2e2c00f1e6d13f600786ec89f3003c790448b801e3c9a1ddc00f077512160078b22886f003c5c64409801e3b92190c00f1d9902a600780a8804f003c013429d801e3a9a0fdc00f1d5507462b5842115d106761388b5682db2d245df414b88d213f2078c27102d9029627b84e91281028e5a48b6480cf336c66c40618bda05c202fc00f01ca3d2202ec6a3183d003e204800e80270a5415e400f801e1d8c38880130e9215b403380d1087e1cac373867f00ba07443a9405d81d2052a009c06100be004c147828d049d004e0078711014a028c02f805d04b6004c2458be080cf003c3b18711033a03c43a480670e55067600787110ec63bb43a4872b0dba3ab40ce41eb878e2c220e8cf3b0eb106763aa8cb70e99052e79c873881e3096c00940678dba3ab43a48f2504f61d32009cdcf03a1003e00787bd0026003c0a587b10872019c078877708de115475486e70cfe017c02e84950efa2f420a5c01300ce003c07887770abe301c39586df0ed6052c2d586f308fa1ebc56e873c8297019c00780f10eee1dac033851b0f6a3af43dd40f18026003c03380f10f6610b405280a308a6122c12d8e6081e3003c00980f100be0f442c28415083638bc02f80611a9d03c6030805f0f62353c21c8e2e80271c74007c01308ca003c07884270ad61d7436f86e71ffa19fc0ce81eb08f611f438f870f0e4e2bbc7528afd1bee052c1ad85ee83d70674078800f0eba1b7c341856b084e0ffc009846500ba1c8422785c517a50676078800f03d61d74373867f084e0ffc009819d03f6113c3c0805f01ea1df46c541fb88fa3ce43a0419d8eba1b9c33f86dd0d1a109c1e58f391e1a036439d847d0ef103c600783ff03d6004c05280a300be1cd43c7842901ea12146d08d8d089e0fbc1478bd4801f07ac007878f0ae61f540098465014a028c24487e3083606740cb80f1086d06760078735014a028c24487d50fc6110c0f5819c801f07ac0098465001e07ec21f875f0dbe1b9c341867f092a065c21f80a5014612245ea829d08fa0fbc3be870a853b034414e8cd10ef219cc3cb429d8f0219cc3cc41fb814a028c39184890fc6) (ReplayFast.packedGroup 6 0x212e13a82730e351eae2ec8dd48e37240427b89948ddf052c38d8d030782345c29086ef03a917a610e85e88e3707442b6802f0e3617645ab841b0f5e16043b9c6f90aae1cb670d81fa8e3700bc5ab841b0f5e16045d8823313ce19bc0fd46ef88363bba0e8c1d10442144c13a855f0c561b7c368c02f0da213dc3af882e8da33f343fd464b805e2ec4119438f805e245427b89e486ab14741e08d1708f60b3403b852f06aa0e3c00c80908a8f00bc48c89fe89eb11c445744ef9b3e26ec2898ab289bf137c4fe84791161137e23b8475115d0eae325847709bd09262c08546844300bc4c184f711fd077e1e082cd066107460178a1d09ee248a0a5c1d10b121c6c277814b03a2157c66784f50756077c278890315ba1b7c395824883bf074427784f502960eac667855f13462b7436f872b10a1052e01781d109de1b440ef82210ad213c40a58903199e212c7ab82750ddd08860a589f704421cb4537856d08622d5a277c1d109de162438d42d98ad615b450941df88f6147416c8d331bf2038c0ef44fb8a3214444eb44ef89de13ec0e88773121e09d444747738ee615b40e887aa8ee713bc27d81d10ee5212e0e8894309e22a02080c55f1e32040436f47ab89de13ec4b9890f170a223a3b9c02f12411c6e00f80a48da3074405244f5805e245c27889f687ab11f4074824d00360fdc1ea832083a307443688d1905be38540e1829d0a362c6c3ae85c509ea2b9c42581bd0b12007c253802f0f561c6c2b688ad16ae12643b948ad8836019c2c087ba8f57162400f855f0f55212e425899d0a222692425c5130a32299a3d5c9f912f622b44f6851304111b4627a86d0863b0b2c10e875c862b0c745878ca1062a32aa27ac4f503a2346416f851b1636129c3d58e15005e070c2e282650eba369411782891c2a346428d800b0b560fb421a8535063d1e0649188ff11061fec0cd8513119913d621d84f509f624ec7548f110f011dce4c5849904ea22e221acf4b09c107464658e150a3600bc2af843503a227bc132899f14e228a410c827b03f219143008af883a3212c01788cb0a3638547a584351a320aac2c4801f0ee6151c2a485ab08ca1384290891b03a109b610c826c923736ec5158e5a83a327e44bd851303a11dce01788cb1c2a3d2c13284a70b02328c3b98bb106420d541ec838d0ab910d621a84fb11963854017855f04ca246c4ad8907125609ec0fc82190c0219142328b52886b13ec21a88cb1a320aac017893f119634641558589003e238c4a68935112209ac4b4494d8ada25344a98b570a262204135890a92a709cc1388880929b2404442892f0a2609d44ac493f924623fc48a851304e2256448e4781921a25bc0db878083a3157c4f7897b13e222b423b81d115d51b4601785890da124ee017891f09f627d2465c02f0b121b4427d84f50f02232c4ab896f17022432465c02f122e13d448f4899817e3fe2122c4c104890b261648fc28f7b030c07647ab85b23f0a3b6c4a907a63bfa377c51316ad192e4a384791115137e23a8888818f152c2ac85510aae075c05f8109031e031a256c4310f550fee0b7893885bb005416f81df05b90eae49c84f114c9088654085131345077e58d84c50aae15442a583fa820318ac7df85130ed903860708db6805f0eac28d810103be16241d58221005d0ad668e8dc5029237a2110c51b0012096c7768e9f03863d14110844f056a112e21b864109890ad605f8eef0f7a093a110ce9f0386096c00482210a36161415a86ef1dba10dc3de8334888f1a0c31583e71bc5108e26e84f1082f10c421f8802818f12ac0f180c683bf16241d5802f0a362e5c69e8e1506360b1419081df068a2d8422341df83be111c59085dd1f250fa62138a3c856b096c77680bf05690e4644c851911950de6452851911b909161f4855c805f0eac28d802f02032c6c74f8eed01c60c82017c25b020216241d5801f005e3bf474f804f188d00be1d58589003e00bc08083790a3613142ac854b09561bbc14284ad04890de628d82e31786086c77e8fc485c7156426f42dd899a131c16f8640849702fc1194249849213c427d885084931ffc277880a8203096c1d5851b08960de41c8802f0492162400f84170592040477680bf064104061d5841705920b74245807d0556146c1bc84c7090a192c2a581010dde09dc12582e3192e2da418f893b127a1ffc341814b08451bbe0f18250882f146c71c84c51e8a031c1428109017e3bb21bcc2d906f23e621c8c02f0492213422585890756007c12d83570a36002474f8eed04363f1420b82b509063d14060860d0a96093c2d58bc3050a0e0c054828d072237146d08d1d197638843778de889bf152c15a4249889616241d5824917be146c49f810309be09943068941864212a42f7493f8a3630645e184c700fa18342f747b5989214e23becce50711137e26682c9090912b62c2825b04363f1408182b4889716241d5851b08aa2c6c16c8d33098a0e76255875c856b0ad412a42e3877a02a215ac39d03c500be2c4802f0755077e25385ee805f346470a804f094e160c28d802f056a2c6c27181df1fe21ed4241809c856b0b8c68c8e15009e146c59e8efd08962ef47f8860d05690b8e68c8e15009e129c2c182d90592112c5de84e303be3fc4013860d19f500be68c8e15009e129c2c1851b09be))) (q (q (ReplayFast.packedGroup 6 0x22b622a86f88193153c22a80c8914b25c4165841e89b3074c26c48a39e2e03a46588970911f11c4546488394b605b451c48778a9e032242fc5130a2225f2319cda3021a344431981831ac632f408d8dea8c2710bc309485d8a263eea414c1e913310c2623388d885b7156c16d40a38862028a052c0a506111c3e213870e800302c400044858592121227ec4fd1725006e23e801a859312a416447e38abe2e1a3eec467182d140603f850080a3156c02845f5823e17d2272c47509c9107e20f81fa8fab1f541398ce08fab22f4138889c8843108413a8271118d1f4613988948843266413988a687d30fa4210843910791f263f5842d117d1f0e7408e91060a33023a2c55b044e1d123dac3451cc51ebe36087ab809a0ba23ccc58107a2110c37c4787803a0b5457d4781837a08ac6c484be8ee7119c23988f08e8b329c16dc21d0eba0b6c2e246ad9b8e358c6f586ad19791cd613d8b308e37005c58647178ffa24544978e1f12591bf64a9888504ea2402368c6d1118609d44ca46d184e209cc4514133966a2bf40998c628d47207c13888408c8b33c42ae434388fa0d0a314c46f08e2251a2ddc1e1049116d60868b4319b9151e1e58b5c8a13110c58f44f1838a16ea274c431087e20a20dfc1bf1f9e249a211c42311d211d446f442388ee11e454642dd911a11e44a542d984e61ce20eec443168907461698df8829734b46748cf31b4d04ee1e086d3059e2b547d984a90c5104063d581d080ef15a416c40178296040403b801701c3146c23e8e2305a60b742ab80e10c81005e03b8101002e159c0a581dd044210bc2118f190dba02547568c150a36088421786130386112c011841f0a720efc147813b015108ee2898a9e8443156410e821f03bf10dc5e141dd80ee0404364814a80ef052c0ee80770836077c21a810080ef04040ee8017029601dc110847d02960e7413d8219047621dc0ed885f068703a459d423b8abe13a427b87e3121e19144b942218ace340c110834316ad0776080802f002e159c0a587dd03ba340c3e48b0516ae1b741108f1f073a09c410c827b0476396c269890f09ee27421cec39d126213a4499439d89ee13c452c41dd8a3a0f047638be90a72029c1d38287001507462da88e4837f3f3c473410183a2005c0a5810108361f5428d8e2316360e740ee4101837e052c0e88e230956154428d8b1b002e159c03b8b5308ca040478c86df0dba1a343ae8b470a8e17f427889530a1117f62fe88a504e6265a2fec27504e223122a3c02f0abe1e042788a01130a2b7445a41bf8a8e159c0df8f188a8f052c00b81d100ee220c2b3810080ef14741e087b500ed0de62188a0882032d3c1bc84f10a6604044a78519122114ce4448511112114be21f885c83a3074400b842283a3052c0e8852f0a3614cc24085aa86f30de427d8101153d14ce2a8808717860b147f88353071914be0e888d71a06159c78c8b4f037f1b7411081bf0e89006601280230032071c60041d1829614741e08b610a7106fe110827b0f0e09d438d40178296074400b81bf0836077c21ac0e907fa3ebc38b438f81d225c411782d585aa0b0c2e241bf8ace17f40a581d1002e34f423e80e91676340c1c78b57086a06fa1c7cb050dba1a3436f8ffd04420e3c138850909ee296c51a8a4b16722942284c7fd125a31a44974435868615b478c86df0c8e3e446ce81f9071d0d0e2388546802f005c0a58bf10869005e00b8a8703a2052c1a187af08360f0428e85811d92303c20a819108110d0e1a18435950e005a1a1c02f03a2005c232814b0b12147468b8ec91e1214bc05481a10b5610d4227860d1dba0d0c7b244358a92138c18d81e1051200947b7431b99be0a440c984188193156c06441fb845a08d407285c480bf017c11941b980be1714117418f8326063c20940178bfa07440a580170636346470a80a9058a3ebc0d0813b83860c8402f813a802f17f40a58589002e07ec0dc844f1ddd0e3e339871a837300bc0a581d1071e16940dc8533086906e60178bb1046606e431887d118b90e3e017814b1762160439a81d10a720a2429787d106a2002c0dc85d91cd63d2c35184af09c506e62c082330c62039437e850909c606e419a4017805e005a0fdc1fb044215b42474221844209c41c741fb8bfa340c0a5855f0c561b7c01786d10ada3c6400bc41b0f5e160400b87990ee5005e01785810f321be42ab81fb09c6005c0dc8cc48bfb14740e8814b005e345c2978ec70f860a247b7802503c217f23e1c555045a13d67f880a086ab11cc27a41d1829607443e18d3d06aa220e6c084f7109711c423988888f87238c0e847ab88ee11d446d4735976208b411785d9009601e41db84e283a307440a58d3d17e2385468c82d7005e3d2c12485891dba0d14227860d0e4312045a9464b8c96260c28789868c97144c28b8a1c841308b43d5822e83a3074432581d104121bbc3e187868ddf361447a464b8f0e254c13884f711450826017888309ee22ca0e8c84b02961bbc1aa81d1005e025c104888f1a062e442b6855f16ae192c0758f2b044e1c8438d827b0e691c862af862b0dbe1c843e1c27b1f6d1c8645680890b8e1c843e14209837a340c2af862b0c461b7c29582090e361ce4395881c8413157c1048205115a07e44a784f7153522b63958838911f2ec411646ef8dde) (ReplayFast.packedGroup 6 0x10c0bb82610256114c472412b82ee098422983eb0416013c0bb822b008604ac1fb855307a607c45a982e4825705dc105822b00860fac130825b08ca11ec75881c315c20ac418f806702560fec17842b1808605dc105825b04c208ac23d806708ca396408681a3069604ae0338483175a04aa105c17704b6098422980670c1a0ac45a9820b0c1a1bd2158c04302ee0fac130806708a618340f8825b1722042c1f9824704661c7418f871d00ce114c72c8bb10346079c052834b08820ac22a6cdfd18950fae0bb83eb0456098412d804308a60fe42ab8bc30a9a18ca1f5c17704c2019c0bb826108a605dc02183eb04c22ed424184530aca39f46fd8af1197516662a983d3009e07c4172447988422d4436843eb88f20faa29bc80f119a249223cc51b0956132a1f5c51b0996156425483ea88a324e44818945110e11e4212c27516190fee2418cbb1a3a0fec49c89030112221a1fdc1ef03c2388211ccc4b047231f21f5c75d046505de473817686470294731430b861631c20bbc04302ee3a7c11682350aaa0c8c1f8831d07e616641bdc71d0dea0c7a191c177045a010c74f85590ab60c8c2cc83f500ce16a4265850086470b9c22942cb9b2a208c4e789891336271c2bc88a882ef010c0bb845300ce18340f88323009e3ac40e182cb08a10c8e021817708a6019c1f5842501d6346403c82510a0105de2cd80430b2e15242a7854b03e208bc07583f107de02645e185ab0dc214dc09a85970a9207c43d2832282df04d40b783fb02ee2e241bd869d13ed0c8e77483530646343c533442587d618cc07581c30eda1142033c42500cd18ce7e980a50aca10945da456580ce13362418ea088a3171446c4425909a10921f5cb7107f1046670681191af90ef61de84d309aa394a1dece0709a2384a1bdcadf1c76233a185ce070616382a178c9231979010e03d8042824714745e540438086048c14782f10a362dfa091c12305e3010c1738e9f05e1048e02182e708a22ef43068e9f0a3613340438b530ab212a4232823317da34441bd831f0256048c00b8deb197a04546d142f1977a114438e831f0c1a1bd44748bb485cf09847e385968563203c40587fd100a20343fd88070abe129410c82f0819b25ec4d389a30dd2262a00cc227009a0064173404384ca010c14780cc84a7096c38e40cd819a1f34021844d1fa62ef4306828d04a607141f5824f12ea0c7c4fd80171cc5094e104821b041503362268fd3177a094c28d851d04120b84066425380861f342268fd3177a18342d581a3030a39641bd82b1038a3f0c1f5825312ea2ed448b876913f10ac65de8209019b086c28040c58a9e0822021c0cd04c22ef422880c51dda010c02781c50a01010e02180cd04c22ef422880c51dda0ac41a580ef0c66005c18f81228563010c066826108a22ef430682b116a6119418f812a8563033402180c504c21144776820b863e1c72021c0cd018a010c1308451177a18341128eed0dea0ac4105436b802e235215ac7ff10a2215441b86e9104d082e2328451177a18341058bb5024604ac00b863301de0d2a105c587041504ae42a801702550ac629a84e08257214c3f6881510aa09d445a40cd818a1f341588291045e3ecc066854f0b2e11445de80f90fee1fd43f587e9002e04aa062c0d10456012c3e6822901da030406282911f6611341d982a5077a3d2c15a836b063e1ffc42888551622209a1b5c2770b0e0daa15ac22b052208a47d9804b01da031406087cd077a3d2c226885b054a1384465853505690ef6104844d10b618343e682a505220a1436580a9018e2f0c61883bd09060ad618f82b50fd914065da871c86d7166c5de860d0dea082c5da890f0ed20daa105c37b0ec105de2b288b30a02082c6488c8d18b2326461f8c81191602d426a829502ee33f2280cc5718ea31cc63f8c1d187a31bc63b8295072e134410781770a0122ce0f78e071b96384c7028e0b01620e5c2688a208acb14742b2834f1cc91da637a853506de15945c481ef11650dbe1b7876891d30dec170470b809606cc2ae870b0952071a105c20b0426321a388c36f06991a761c488e90e221a7249ec1d314c924ee71e8d8d0472383a108c20b04260844718493380ee2bda491c9231ac524b675782e6924f09cc2a34923822218ca322c0d1044e191248dc5bf04ea204a3e6c5b50436231a128c21b0b060944142821b0b061f3248cc02d0056000a487cf6712790c566418cbf0a0a32d209ac31502691cb65798c508a9b155c2a6872c91ff3a8c71b85051d3523d674a8e830a0a38ca16dc3f1058e0b6a212c43d084a21b2474ce5f1caa141471448e79f7a099411a46f38a3e1bca472cfbd04ca01f4119855b07f123663ae822e919b03d44b2412390b629dc46a8a7310aa27ec0cd8b8301aa048a465c193050d231e116822f00963b5a25bc2d309e22cdc70c85a9045612da1b5ca7506d629c230ac3c70c2a2c220b7c16f14cd231615b83e4917b11c42338a94913b227423c89a888d722f423c846b114122f644d846d1359223e665847908d6230225bc1c3001d0abe237888e84ff0abc13f43e58d661a0c25b854307c922d62898b6685bf14444c6424d849a014c16f84f89167323c64c8505190122c6164832109090b6e16d822e902f144c28888169037109c40d443b88761fb23f7c4270fdd)) (q (ReplayFast.packedGroup 6 0x1c001801b006a2dec00f4035800e000c00d8069011600d411780e5125a2dec1054035800601a42a7855b0bb2022c01a801a8117001c00188a280d3001c001801b1e2e08d411680df0ab6153c01ac5971159001e00180a10006006c5bd801b000e00247768e9f000600d202ec4eb0d6a232200cc8f7159a297416c8a1e800f001c001801b00d2000c003805d0452006c22a80191d9e0a440c7828680d30324117405d80360324116405188f22bda003c1f1000e000c5bd801a800f000c00d80071d3e3bb400480358436161401a8455118e30643de40358b0a086c1e880e30e15001e0018007014e2dbc7e08006803311544638412800f001c001801b003202a466f829108aa3bcc2094019803602a422a818e800f000c00380a71df20ed2003c00300360f440548007045e153c66f831b1de61062003c0030152337c00d800700320a44779841300a20fbc5a98034803302a40038351051a000c66f8f9f00360f4404b831b031e152c2c0805107de0aa42d587a502dd001e72c81a31cb20ed4001c0070032000c130801b009e115407485531b6e039c130801f051e05aa027cf2317be183200cc0031e2a001e0018261003e0a3c001800702ee0b840748170800f000c1fe8261003611541e88c088007098412d801b0512000c2a985490016001c00c804f09ce15442d2805d0995013e005871d009e16e404e404f8c0a180c18185c280331be40118e50800f30b4011835280070a3c130825b0036000c003812300d20064783851f17be16ac22a8383048e08ac18f81ab0199006600180070032013c0f8892c80330064001800704c22c7422a874504650066003800300360064115804f097624b200cc003000e0064119821f0036096c2ad854f0df101a61ba81ca803307c400c40078006098400d800711620b243798e391f860f6422a8fb30a96306472883891da6301202ec22b1aa500d609a871c800f0ff4001826107e9000e03480070006098401a84c30b560fb422a4035800e01a401a800280a30fc46184035810e2d4c2ac84a907da2fb411940078512000c00381c3003608940e2837304b63d2c1158069051e098404b851b16a62f0c2ab854b0952190401a87c10816017409a8539056a2e9c028801711aa28c457a89fa80a30b1c18a805105b6046c30e405d812e14d4388805d002e094404588d514621c8c4fd408b82920c1202ec7c3058e23fc1e940359a121062003cdf90007001c7588069000e0b841f886e304b6098438e823300360fb437a81e11eb22ec40528ae107e20a24147800320062fda001c3db07fe05040be800300ba00d448c82e51ac100d66368c3918fa327c6148c55180600d436c405d9af635dc6258d2b1ad6339c01a80b103fe10f2001c003047231b404582011909001e003813504c2094a028cc7d00ba0ec2003c26100d20144115800704b63d2c7d983ad08360a3c2ec85351cb2138408380a5027a330411c871d02920ac2028c06904c2025c37a845506de0fbc028823280d3006c17b837b00d203e411281c50386130c26083730b560c7c232825b1f6608ac112828f04c2006c15a814b03571f047ec841282970e445ef871f07a21eec6018bfb1a4204842078d4481f30bdc12d801b0a36091a034c37b05ee096c00d8fad0dea16a41238225038a070c1b98068819b1ab407c836a80d3006c12d85a9048e14d47a5822b08ca0eb4144828f04c2399c1b784130f8201a415a83910e3e052c066890280d306ac03483250cb60c3c6e182111aba39bc6f28e3311ea099c1c5406981f20ac403485331126005c1264247848e131a1bdc01b04b60bdc1bd822b07ee2d4a1bdc24709910bde1bd8eb104c2096c17b83eb06f510f605d8f6887d708ac00d8b4504b63ecc147826111ae2f7c73383eb08261f041c8437b84b6006c1bd843b90ee08ca1bdc26104b60ff417083f306f50bde17b871c87fb098412d83eb0e390fee13a80891ea50fde5a28480872303e445c839111aa12645a7434b91b6237c44d88e11d7a22ba18ac2c713da289c53486e914c9093637e824c8357300c0d5843d069506ae18a81aa84730fdc664408b993e312c61c8c2918ca08e404543f78236045469543f583e211520d5cc3518a631e46418c27035632721f5cbb515e633e439643d3950227e454286e9145d000e0018dfd19cd0ec649e89ec82972fec1d8814b000632cc26b808914c90dce25382f0869710ec3fb430589e623ea128c945112605261d88c03060a33b40018251029234c2178c1890dda009a172c0b906e50b6e6af87cf1aa90b1e48184510a3224e2158c7f70ef21fc2128cd3f060a3502126cb671125091e2ab85590a96279c119420b88aa2f7c280412b848e0932063c3f50b52132a00dc07b0035010e25380c68037010c00d845304c204ac45283b2825704ac021801b08a611341308f1705b63ac20b5c0e908fa05ac0f882c71ee2071c27c401b9fa6006a0bbc47d08fe0b8200dc12b008605dc00f820b01d2006c2cc83f68417010c00f812b177a0b8430686d682ef04ac021847d08fe007c170412b8256010c229826112e21132095c04302563f4c4b88bbd02ee007c5da871d1fa62ef43138251064505de0218fd3025625c45de801f1d3e1402095c0431fa6007c12d817704560ff4095417784b6010c7e9801f003a04ae5de85008087) (ReplayFast.packedGroup 6 0x2642af80c711ae18ac182842109b217f2066c0030b02129c6088bb109e216943de8232818f20a40f482de81330eac37e80170006159c2af858d161a1b7c1108df91bc608cc15580d1088e10e41b9405180060f441698b91168e110c12380c7019a152c0dd40198132014466b805d003215840ff40199b0618b433f80191192211c52780e788523ce2052c90d0a32252a028c09900a2340c2b380a501ce040477d8ceb1551040608088d716ad040627b87d502da0bda073cd0307561bf400b818a814b1b440808759169d014e374897c80a3014c5d8805080a7014404c80030ab6087416a821f0216079402982270ace029407385a1060a1b4437e85fd1a3e074c16381c11afa0aa407a86e91321039e2b3816b03162d5c76884f7056902960738ed10149014e2b3805307f2119420d80a5169e1b4437e85fd1e32347c36e86e703821a3433f82b0814b159c0738f1905b61b7c3398ffd0395026602882210005014602880a5033a2a3c02e8015013208cc06880bf03b2021c2a88720833b02940288015046606741cd8003089e33120cec01701a2159c043855116a637e423282ab068a162c36f868307ce1f546f18302814b2e44028c051046602940ce8a8f00ba3e84068810b1c2a076666b81d9068a1f8c2d181eb0b9a08e20f5c1eb070a099c561423990c62aac39a8a0c833b029411980510ace0344076800309e2005c0ce84230756040425e8ceb080622720cec0170b1a1b7c681818b0faa1b4437e88c505ed0296119810b1f4202940ce805d19ae00640ecc9eb1192211c52e8a4f133628ec49b80f50382022467140199b06006447b88f3116e23bc470856104f6310200cced9003215843128f1f03b228542a38a1a83b3086413d8739047208f200cc019143e2b3429e827b025a19320cec233014a08b47d080171a06159c2c686dd0d1a08fc18286d10dfa108417b819d19d63adc10c827b0fd2076444f423f8b1a1b7c323818b06aa11ac4478f9104f60a245ac419d833a1f2413a8813085a26420cec5a1033a246c13a899318d226420cec7eb117e31a446040a580a2000c25b822c80a3091402882b5047e0294214886500ef23bc527826b14290146681816b00ee159c0ce80170b161b74373868d0cfe014414342458466161c0dd80030bd2113c0768437007e0cda0ddc0eb0c82000c16984cb0b4a15740f381bb05390506074847d15f609142ec806180c2011c0a04373902e20320b5c84b1b0205ac0e0846a86df0eec19c436b9e560ce2161c2c31b910c563608314869721d41a08858856b0ad4407842912c909b644989510112244a04ac1b309610076074847d01fe09b403080951f5e0072192c9d104e22962191c43f18c10c7633b8d56803b011c00e426d8bb22e420cec017056a162c36f86dd1ffa1a3438b819d12222414485834106390676136819c82933d540a440ff800603a427e847d07aa110c07f431f873a2454498856d0635091627e88a507aa2e4c1128244863b2424752890a863724ac2e5892883572d9c0d5818a862b1eac7ed8232860b22ac13887d084cf099c55543038abe188457b86850a8215ac2b683e3140d0bde1a5827504e62632028c01700a2070415840a3802e287450580a314050b9600b888314890b860f286511f390b6e52588c3108229440cd85ac85b310fc3f742cb995e2ad2164c841169220e2126c43f084e20f20e5ccd303962792105c1c303bd07fe0ff8acd14ba04b447b40778596082c12681c100ed08fe11f82c79da20704161c43f10350ad621f842710090ac624a8b570552066c45088951c3e227a154c91b0fd10a1e00b86d11b022d9a136c46708e22522133c2b71521094e4d6816d1371082e02e8d810415093602e824d122509462568965083a25720efc64103bd09364b5889308da25ac4bb889312ca249449b826d12a108fe6818ed11a3e234203bcd0302d601dc02e82cb014a082c1268251047e1ac45e286771bea298447d8a230af22b4211fcf1f04a6286c5688a57157e08642bb823e84a7194c34682531652281470f8a9084a727ac70f8a4e84a3298c5648a2511fa15e456940779a0601dc00b8479126509364b58965124a224c2bc893682d7360c0b58d8081ff070c0e2800f053a0b4c07f424797221e62121cab908ee23f211ccabf01ea21d2108c5610d9d082e54e8ad914ba23dc50f8acd13aa09b4561420188662ad20ffcacd158621ec6d68a1e83c3113c3da41d58a7e03220e5ca17106628420d5c5690ada0de20c7c55f08720f242e0417d9e6207520bbc607152505c628e83c1059a3c0a0b7c4730fed05ae68f88bc82970b0c3ae41498472153461c4141812a018209ecb81144504d631183850d1619541ee41238ae616c45f5870281f303e428a8517135103e64dd85191511039e28b8515113626344be826b135903362ac855b063a031a064c5611889029643f87f710da21d4423887b10b21184411409d87922dda034ced30665013e22784831cc100d652d827113a5006e43e8433156d001e550824311f5000e03d801b006a001c0018f5100d23ccc0274069806a001c0348f33003d01a600380351dda037c00d85850436002474f800300d22c6403c870b0117101c12a4069806a006c2c280090436001c0018f511dda037c74f8bdf08aa01e438587770645013e22a804e806b)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1433f87010d0621f439d85c9158e0d0c55b801b15ca043c57e413b8ae609ec3a8406991f6001c511826b15a1001e09d8ab7050621f45688ae50d023ab400d82ad032e3a7c0038eed01be096c7f88291014209dc113894100d104ee3b28006804b119c31687890cf2065c69140079d3e06f412d8eed02762b6c53080071e8a0094127413b850a2b6c47d8a6113b207e41448ad1027e2de2003c9d903f2000c09e8007012f146c1e082cf02760aa43be400791f627645508007012e022458b413d8006088428d89d901c2184c2178ab70416037c776813c82d709742bf800306ce2dd40b58230863b30cc2d7431b802e0d22186c43305590766291850f03b10c2613d8bd884d309ec13443058a22141a181c0671c460d1217bc85713110b9628d834d090e36e2171c35907260a5c58142df81d23bb400e42dd859e007a16dc41d08de0f1c2d78edb0e021c14341867f1c922cba168c1c112490b2641181f9108d0b1e276849d09b50aee2c089e684bf097c54142b185fe1dba12ac29d07f1009e797804b0386009c2f740698b0a086c74f80090006189c034823904aa1b6c20382b10f5e3312158cedd06dd01a62c283d1036601a20b5c4491e59009e2ab855109521614245816b004d0abe78e8b34855b2bf478d8b348553024400a804709090a961e082cf1cd61b4a143c3c912b21af476182ab14d5099e15587dc839b0aac108412f8b0604ba0a5c0250472000c10d85850f66095474f8ff11dda00240e386e1036a052c4ef8353071a086c2068332829711fc28e81cc804b086c2c282551d3e3fc477680030012231c22183d100d21b6c012814a849f093c3ed829084a71584427424788ce255211fc5710f1218d47da41358ac204d2118c21b048a08fc11885d91e8a3db2122c21b0e963cbc07280df00f23db211fc66f03c61d347b64239850a041412742299046066c454422790c216ca10fcf0b1b99072e1428726835b1ec42d7414b9ca20e320a0c473039504be58a80bf1ed9028e7d8801280d3110c1e8821b045a012c0a58b9507463b74034408f88fe023c168401d802e000c00c8589014603a4097801c8147028c10f8003064613a40f48b5a8147000c00c84b301460e3c07487870ace162c36f86b3025e340c112847d0f0206b42a98140825f14741668d24814712cc00c812f002206f42b38b51014619cc172412f88fe1b5c09785c2843f16246ab878b0dbe2a1c39e8322843b356415241ff94be09c44eb41eb825a318a00cc01700061e2c36e8ead00321cc40f4c5211a2d0756139899280d73344631814715f9006600b806b002206f42598d0303d2075400c41e9802206f45e38dae80d7005c0088515037a159c035849f1b5e108458641d5802206f42b381d51d7e09d424f89b283b3167c57186b083af33342c841d58ace237c4448ceb1135072e2388308837f086c43b41bb96563cf2097cedd00821554097419d8ae22ea20bec2290e1905b6213843f10d503e61d68778819b0d0430540998336055a00cc1d50315004674f80170006033400880190c5201442b38099033a09c418d4011803203e400880f90ace33ac157878b0dbe03e42b38ceb0e7a2912008c1c10f161b7c35987b7056e0aec237816d0ace145c75f84a30942150c3c586e70cfe1b7c7fe868300a21cf41f187930f2a0b2406980111f0204cc519416d8b1210e418640f98b12355c07c897f0ce6263a07cc5891aae159c0b6897d0ce6263200cc0510ea606fc00c80f902fa2c3200cc1bf00a214bc3a981bb0032340c5868271146900660a2878b0dbe1a0c00c80510a322c3413881cb01b2292a0e5c581176208b41198f2b0c62170c32241bf80a214bc4c186731329067602880a5120a241c3c586df0ace0adc0b6847507ca106c4db80d1087503363c381ba803303342c480030f0e0062066c0170ace033420b8051033a18a43c586df037e1cf418f41bf920a05b4483419d80a218a404c890d04e20c7a066c78b0dbe1acc0288589019a14bc18e84dc819b1e2c36f80cd033a1acc0df89bd1486234c39e41bf8cee25fc374898e833b1e2c36f8b490d66067446989b10e7a28da0cec67700a62632066c0510ea6033407c89bb035605f61388a40819b01443a98567019a06ac3c586e50cc20c940be827113ca136401a417d93061ba44ca40cd8f161b9c33f86df0d06000c17e805119ea06740bb8b35007616740be877915da0d8c32e40a5819a02920ddc589003106762c586df0d0603e417781770a2e094a0b5c10303ad042e29184a5160d040617184c6818f241c28c894680a301446fc405f8ab212a4255805e80a3014400182d7058a171411980df0c82021a028ce9f0b12006436980028033006402880c6819b145428b8904818f005c06380cd02160c14080878b0dbe1acc0b587d5033a26345a484391025067613a87b7056e22ea0b5c78b0dbe1acc00182470bfa19dc44b845b1025042e2b38d030316223c1aa810184f6317a066c5670da23604681818a818f1bf406380170131031e001859d08ca0eac16e87070556091c15687e08133159c3c5818b0dbe029469385151209014600c8051019a026400b85670b1a1b7c063810102162c3426f86e9037d042e18286e90bf9040634180031bc608846fc8233055603445ee40c78ace005c2c686e50cc21b7c00c8051019a) (ReplayFast.packedGroup 6 0x17cc7c28d431c0d00de63886ab0ba63d8406e40139e8231c2000c04101460bf4000804d1c0a00fc02a814500260d5c1b88d01006e01146388c6b0d3e38347038d7d080201c404685e11f362f6c12b8e0e80e3028c000804105fa01540a2801306ae00fc1b88d01009a381401b804518e2381c6358e0d0d3e35f4200809f015a2eec6e5866702b23bd40864045994a02ac37d40139c2200040228d01009a381405182fd0082381c14a80131c1a31ac6388ca50ba23de435780638a6a384a009c04d014600fc20d83370b361a7c0098e410825004e0098344808b00045d280450dd60e042d54055807e000402a83711f41015602a8d0101460bf40208ca50ba238447bc8001009a381429a8e130bc6381a01fc03f00c6044c7064063807e1a7c026841b066e028a01fcd7d1c12013470280a305fa38440318e0d00e2011401f804b1a0231c46f68c97096a2df2031c04d1c0a000405182fd008231ac6388e070732018c05e8d750d7234043338c971dea04447d940638002028c6358c71009a381417e83ff1c1e0e84031814500e63b846e5407380623e2a031c0010146381c0268e0518d631c40188e1105fa018c2e88f791f1214d41de40719afa01c42008e0680e335f4704804d1c0a028c17e80411c0e35d433186670bbe3bd45ed8db300e205140ac815f1b96340401b80ad1ab501c602080a305fa381c6ba86671dea2f6c6d980130e81018e638804100e2329464b8fb31a01013600080a305fa004c020804d06520cac7068c711c0e01cc6be840100c6382405e8d751a02199c7d68ef50223057c086406398e2381c7068d7d0802018c14f82e505d103ee1d0833e80e700047698e0e800300041b580a280df3de47c282f3001a03ea015cc7100822e942ea806e8003382c01580550002372c0398e05014604447a78d008223010435585db0c7a02d417e82831c0d01ce02080011c0a2e940a286ff1a02057c0b381108003372c00080731afa044e05f812080e7028c1968c71016a0bf40208ba50226175c037cca500e6340464b86bf00dd044e0a2861f195900060518e07065a31c40268dcb002603b405f8d7d00020ffc08f402b9c16028c17e81131c0a0cb408d8e0b18e202cc020814502c234040158ca50ba6177c04687b906ae382414f841f1755044e02a811b008205140b081128147004c1d980a282271bfc6804111973616aa051c0a300261152051ce0d00262f7c58c8e0d0026216a031c04106fa0db468081111c11004e0098002800b001401b83650145004e00980630672004c0318c4c8027018c70583db07e238140898357002601567958c708027015402080310d56174c31780131c0d044e1f88e0500c6382c1ed804102260bf47038295029a3cac6388031027a1aaa0a6c3f11c0a0bf41b28d0118f601147d08dcb028a057c6d9814d1dba31c20a6c175008200c40cf41139c0e0fc470280631c160bfc089413d97ea174a089c04110920d945cc8d0080c7000c08980631c12047c17e8e05052e0f6c1ff87070dd6340401b8361057a19647bc8d751c0d047e2418e0e80c7018c716411387e62e9437a4111861e02f2086cbdb1b65041e1878401017b179c6524063974a07c2020c0631b9601047058ed51c1d010602081fd00c6372c05e81a3030635f40208c7102223e1c6a540bd8082018c6e581611a9602f46388111023e35f47068e0f0816120a05ec1fd0083018c6e58041030e383a020c1071afa34040318dcb0082383408c811318e2352c7de8e1105fa02f41468e02817b381c2008057015e01fc0bf8e0f08ae384c1de81811f4e0be2020c0631b96041c6be80411c0a183c63881111a960a3470180571a02068c0a281591b6602f40578e07072a0a82083c1070546087c1d6830b00c6372c3ed8d4b1a02058c6d9814d03060c44019810d1c2200bc09e8e0904c60ef4270825e8547018c6e581830dee042210fc2fd00c6372c08387db1a9634040b18db3029a060c1888033021a3844017813d1c12098c1de84e1000e0a3410f413d86ba01ea083cd0100c6372c09e8311015e381c02d80631b96060c2c78d4b0f8236cc0a68107016e0a3470182a188b2380209ec13d1dd9098e1d38262827b010470280631b962e9409e82a105462e7209ec04d051a04f208dcecf1c1d01ee057869901190106020805585fa0c5c03d8c708083340402080631b960c441b280af00aa051434c815c80ab018c6e5831106ca02bc1dc863d00c6372c1468e0318e2015403f81a302e608342f840419a023b740208ded1c2212d470380631b960afc08d83bc86230e5c709811b88ae383a031c06318e2046c6be810f1e56352a08ec3650bc9046e0318c710236352c08e8e0d0dee04868018e0e8237018c34f8c7080c7018c0cb81211c1a046c707430d8c1e3832154c4911c150a162488dca85070e541b283b88237372c08d8c7084bb0c3c703425790e636ca123cc711c0e089e1888e108237233c08d840b1132352a07ec465044e3a7c123825701fa00740288aac84af09842d585550459091e28e8a86844f2a1c28e8226846309841758596844f089c55688e3150e000c16786c2844f119411380fd04c213d42d54227848e35fc2b38ceb155d04fe0178c5e827b122c12b4007800e2982034c19b0619006e233842a800f01a4568800714460864001827b1e4a)) (q (ReplayFast.packedGroup 6 0x1fdc221886d10ea120c037856110f6388c0e88d33054e2f9402d806d1a3501be49388468087005c03780730886010a037c41b0b221b7c037844300ea1fcc42088671ffa20cc43740758eca01ce0378443083601cc433882b0a36388c0e882d30ada1544735858b075a1b9c33f807480e701bc20d856b0b161b9c33f80730a36388c0e882d30aa239ac1d680758b56119424940738ad6162c36e8ead105e32dc420406f803a1d9420d85910dbe1acc0378071978a06f474f406f8fea2084239874280db0d2c43f406381ee131a02fc5131619016e42c8f7f0fed01561de8cee809b0b4450f4049802e170a022c1d30001010e0018eed04b6010c711404185560e1a01fc11709ae3a2c334403d85c2000201cc4a50a4600b2013c25b004e078201bc51b1e660f32016c51303f208641344027805a09240158029004d00b601684a7005606c42dd8029014217ba016c02b00521944013c0a1004d00ae6fc80871c2a146c16b802b005a04040818640805b385404385570aa23e3c0158df905ae152c2ac864102060a2412c402b810e152c2ac85571bf20b5c28d802b0c82029c1df840904961062015c0290056021c2558e1503ca325c6fc851b005a2fa47698cc2805b021c2ac8df905ae190411980a9051e0a2406080bf032900ae028852512261b4c028852512a207444ae84750ac6021c4bb8e15000e126c015827500be224a015c52312a2144457f81f9126d00a67f88df9010e0b5c19685591832092c32040139b6238fa006c87f1572035447e4001801a00a40098dcb03060004366402980023bb2006ce070026372c6be802b005210047078e0d1d9e05140fe8d010f420032014ce0f1c0e00dc704829b073235f4014802d05f6133c01c83a90a6100e670380371c120a6c1cc8d7d005200b417d80390bfe04e41a385231c2500e601b8e091c0e35f4014802d1aea0bf414d8399005600046a580b900b602140208fa51c1e380c1328ded007200f41a386710b7a06a4700403d8bba00dc5c4402d8002352c01b8e0905360e6402086630cce04e477a83471f4a383c70185dd171100ae6be8e07006e38240008d4b008231c4016802b048e00fc6ba402b98e200a40098dcb07fe383c0c3802b16960c2a015c0011a9600b401b8e091c0e0e64020802b1c1602cc3d1806c8057004c7718dca805300046a58d7d006e382470383990026372c02083570052382c0158e0506c2340401e8c711716383c0c380fb00761bc401fc6670cd63bd42ed809b02c900f60008d4b017200dc70483990026372c020803d13c2024c77381451b6638340bd830108021b5403785f2805735f40148e0b06ae381c0158d01007e31c41958054807f00dc7048041007e041c706403f86520152015c0290092382a014c357006e38241ae83591a023ebc7024013806e382400983991c0d004e0098e130056383424885351c15004e0098e01041e00dc70485051c0a384470385e309a214b2009c03f002600ac706825d0002352c01f80491a02053c0148e10807f00ac1548e0c8057383c0018e07006e38240008d4b05fa00ac01f83ff081635d40318d7c80570bf401b8e091c0e0a6c1cc805b0002352c0208329065a382c6388e11016a00b4036802b0ba23de417a83bd0bba380c0bc90051c0100fe17e80011a96381401f83a1065e31c4054818d032236cc6be814700e500fe70280371c12382c1ac80b51c0e384401f8db3031a0ac433e8fa7034e39341de403f9c1602d40008d4b008200fc0a380bb007619ea01fc0371c120d64158403780e2340403a8dcb0002352c0a7800d007e381401d8037008201341ab87a118e22e2c02240719c0e01d46e5807b06e2382c0008d4b007e3814020807d1b66020405d8175028e023470780710152064c1068e02811b0e5402d80b5007617e203ece0f00e20634054407b86a201c61d28e0e80c73bdc3e3403f806e01c40318d00806f383c0008d4b1c1a00fc6808e4106ee38141ef803b06e2382c189835700f636cc05d8041006e02440a286d50bf618e416084b30fb2000401f8d011c820ddc7028d4b00f636cc05d835706e2382c01b8091028a010470686d500760c4c1ef85fb0c720af414981fa806f00046a58e0d008200f401b407b80f6382c706803f1a02383c7ec815b050901ee01f8d011c1e0dc40c6834f0046050a01fce0f04ae01d46e58e0f0002352c0a7800d1c1a00fc0c88b2c80eb12347074029801a004c0068041194a17447bc85351c26121c7048e07053600a2006ce0b015e00046a58033008201f470680751c0a0c4c1ef815d023a178400680da80eb01f47068e0b0002352c0198e07060e0e5403a807a80fb381c70580011a9600cc1ca807d1c0a0d9417f807a80fb183c70580011a9600cc0208c710dfe3814185804500eb0d5c1ae8e091766383a038c3771f5d018e14f806305fa0cb41948e0718e2382c059802b0cfa01c2031c0631c160e7c03a406380c601f46384063815e018c70380011a9600cc14f804100da176c31e8071872a383c5a6834e80c70eb47038307061a0c2a02ace671c1d01361cf8055009a31c202ace0700aa17447bc80711c0a38442f1806280e30e7c0794055816200046a5802d1c0e0104113806c809b0cbc1e1403f8002352c01f8c71016217d42438e04807f00046be8d4b017601047a08e050daa) (ReplayFast.packedGroup 6 0x143c2b087330c46189432a865f0cca3c4c021886310460704159821110aa0aac15c802515ae21d403687f700b63b1404388f906d20f3c0fa81f70252028a021c0ab09ca0704411403b8086020401d8017010601fc60987848077020402180c100761d7c38c403b8102010c39580430b1200ec394827b00cd020e04080bd0085020604286df0c8e010c03f801d0f0a027c3cf407f810201fc041825b1dda34147f18db481830304021408580861b7c04280c1805e000c0048e9f1dda070c0ef80c11b5502167fe86470c6e020404280e311f21e6a071c04300a206f4071809f0ecd038e03f808304e2080a04fc081010609ba03dc41d1a25019e04080851cfe23e2021c0670e6e019c3ef84670102021403f800311f21a8430b80430fae01ec3e583430ee21d1c13a819b02a501ee03387df0102021447c86790e0a1a6c3428467079210cc1f180d11dda1e4465487ac8087019c3ef8081010a23e47fe86a70d361a4421483cb008615c473680e7080a1e443a3810f04b63d4439f87ca80cf3f4c20d800304c20d9c7e58f3305c211240aa806701fa01ec04f857501c61d6c022878281c7020404283cb0086117473d877b021e1cfa03dc0810e521c9403d8718813f1dfc022875680cf1d3c02287748097120c732403f9e5e3ccc0038627049e09dc09f402180ce00743b2803f003a023436f86b3005e019c01085170966157c00881bd1a3e12fc15580031dda096c10d8627013e012c097409f8bfa3a1c46e403f803a00bc11b856700ce008428b84b3013e3a7c0018eed04b6002410d81bd0c4e071c17e86431a3e3afc0978001034a0b64476854309421d2401f837e813f00743b28067803a12cc74f8eed04b606f431380d1043600bc03380fd0a2e159c0468b0d1d7e347c36f82710a861a0c1f483e3025e290a033c0fd0a2e12cc00e802f0b0a3a7c7768009037a189c06881c7036a019c68f82710646164425c86df0a861a0c1f184e31485019e01780fd0a2e2c32010c1450031005620d8021002a038c12a82d300cd02560a886110f4d012e221858507a21c1c0ee85a7009606cc07d80950822027c7698ff1066503ee22183d116be14243978103020a3bc424440f785ae0b1424584a7014e0bc2058c0f70836005c2c48319016205b476883d505b20b0c2898424816305b428783190836005c42680fb0f161b7c35980b081f7143c07b8017161a0b64139824c81ef16242338864807f084c01f40f3930600744c440bb88521a9205ac00305fa067a01bc037017600ec05a857b0afe164c42188250156074c1708e251196088c6c740dd854a000a06dcd17000502ee7e9803a806f00dc01d80ab000606ec012884109da186c421403781b620ec05d8841083a03f44228003054a20e428880371086148c6bc81ad06b20c7201bc0370075036e01d8367107902ee05584ed108600ec2bd80b59e8e00ea059c21b04b63a7c2c185d90c4e3db201dc84700762112056c2dd0d8900ee056803b002e02ca056c567002e2f9a01dc55f0a2602d4138862b08ce00ec05640b58abe217401d87ea8167207440980b30dbe1c040468ca9102102ce23387130e2a02d40598818816b3ff423385670abe0c9c3f285cf185e14a429380b504fa195c30c8f5b1dd604b427f845e816716242af841b0586000c32188171dd63c8c3f4403b8a26005c2b3855f0d661a0c7fe80b3107e119c315800301560bf45cf86a301c20c8c41d87e503ae30bc1778b8f016a00ec17140b38a2616242af82710c5603f423380ff05be21ba056c7f110ba2072055c0ad0176203c05980ab10120074062cf1504b600247bb40ad8176203c05680ab1012200412986df017b023400e40bb9e8e02cc05680ab101215842a4857d0afe3c5440287fb10021454238819d0ff902ce0558809017602cc0558261017303142cb40b3800602e40598261101d02e60558809017202ee00c880e817300942cd40b38156006440440b18f0e0e3c56b80e9044a04da056c7fd04e21fe2055c0ad016202ac1b38804816302c407e8803015a146c28188050b2a0f1c20e854b1a2613143418462816302b4057c1bb000502b605680af056a000c0398b46815f203c58286df015a203c2af80ff0fce1fe442e880c815b203c056841701fa20043fc880f0a322d3c13887fc815b02bc00180ad059e0f044028029067502be2278455059e0f040148334815b203c057856b07fe0ad405882ab162602b2058c80f00a20ffc057844f1fe20cda057c02505a6005c403870f075a0cc2056c80301fa0f1c38440ab8a36106c00181bb054a03f41738261037a026c0e181c50b2e008c0dc854b17860aac19485390a42344c0d68637128e241c1fd888a800b0bfc002406981aa01a2053c4af0ea9028e1d7827e813f0f5c20a409b838a082a049c43f0401024608c8c70807309c401c408d805e1e2a045c08b0db5021e288850a80fb13b433b853b09b101ee13d87be80eb0b84022406f949e211c07a89ea809b01344c440439c96387a012c4490886010c436841b00de11f407080e910f6158443a88230a2e0094138884680df010c224806f1046144c43f406f808611240b787f7088621b42b8880f0e6e1ccc20d82fd104609d4037807310f615840e086bd0f123ed45d08397016a066410a8763026101ce07180eb04160742037c4490086))) (q (q (ReplayFast.packedGroup 6 0x13e218804f014a2d3a027c01d04e22432010c021125610c458286e70cfe1b7c7fe8683005e013c02c892900d224d2010c02f009e0084138890700be241448880699bba006202fc431160a1b9c33f86df1ffa1a0c02cc51f00af027c00c402180a2070c010800301fa015c38d80c7013610c401181b900322bb43bc835b0ce6096c42f894e80af1b24001404f81fa2214440805f112100be0a286fd028a03f400e802f126224ac0018431169e240428c8097125100be0178431160a1b7c7fe81eb003100be07e890700be256a010c1c500a10076010801d0966000c038802f1332013c4df8765005a229c6818eb71365013e00e8eed01a2159c03880191e762082024c0570f1a1f4c5d187a8803f00dc52e8019009223dc096804f00b201a450f8ab50b0a3bb412d8e9f0012007c3b58b6a8093000c02783430091013e52e8ac300ea287c776825b001200dc04388f70eca029c027408781a200640a2846d04e604b43b58dbd012a226476e8d67022a313a03aca5d043209ec561873b006d019e11b8075000d012655a804911ee018e0348018809301240498ab508de1f8c4ea851d14ba335400c8271050d012666b8a9d01262ad43f189d5003201141388a5c808b0f24237835e80870384001402d878200b40fe8170805b0b3419a401f87a21b6a00cc0030032149400c804b005a00640b582611f960b84021801f141e257c022803e808700647e580ab105a0314438401f8906007c48e8a1909da399200fc483003d00b6241886f157600640b58261142e007e2da8b728033006400f802d003a133c04686df0d6600bc74f81bd0085007e0168019003a12cc0048e9f038e06d400f858300123a7c03c84e2803f00b400c8021139500660248063005a005c3c586df0abe006400f86c900ce27346ce8a9704e23f52033c019005a007c028851b028a021c48580ff044207140e189b91fe2030c06c85c31302270c37480671395021e0fc805f17922be2031c049005a005c3c586e50cc200640a28a55125e007c07f822100a228fc21781c301363fc406c80df0b862924776806713c61364529404994a200b400c80c1159500b60168d99139e295c1388049159a25ac0e0802d153214542b086230caa14ac56981f9167e1f141b08206809300b46cc851b139e17ac00c8a5704e2012400384a71a323854031801f01fe0b145588ad30ac607e45c0862d143619b47f88601010e1a5c18183c48093273c52b8271005a36642f5801901fe2ac42b1810b15a500b600c802d015a2b32016ca570092286c569849f139e09c4016852101b501264e7801908fe2b4c28e85ab14ae07e412d8bb880330124001801904c23f4c03dc4490171006600c8d9500922b342b0896b01c6273c28b81c10c4614ac1028a5703f22b4a024c0030032012c479800f1562158c4e7809715322b7404484811b2a146c03d8abf005600a45f285c70b55006602480030782006402882cf1cd5006600c821b0006012412d8e9f1f6605c410440198092006405e8a51000607a407b40bd81ba01260a0804901c61c6a024c003017a159c00881c50386077c2ce85891fe201242408073168e0b4c00a848f1cd501260248b5281ef285c13d831a81c7038c0ea88a081c709c413a88c0818b074c01e405f802e09c402f40c38006014404d80df1dd90306060807113922a4c28880170ace163436f864704e206dc5868a170eca1d4a060c07100060f0428e80c1011e1b244e481f91e2a3b7430040c1800601c40608513054a2722060c0170ace163436f8003054a157c47887731dd501c600e8567002e163436f86b300e102f60bb86070a2e26b205bc00f0005029e3ac82ca81470adc09a409f8792099c177408b903e144c43c404b8a36000c13082e7013608c4011841f03760a94240403f809600fc4b18f33007a09840f7805b09063252025c03f04c2012a01fc007007e2b04045800310d2038400b845b11d9022e0038aa708622c1436f868301163bb40688b351579022e5098ac5154e27145c08a4c807f001c00e84b304b600fc74f408781ee2e5a01dc03b0b6d021601d81ae81072a8c4da81f9147502062538bc3058a0b5c2458583094e029c3a58ff10142130c22580c3045d01fe2c2821b00f2022a036ce990465019e17884a7038d016e7f882e680b323dc1358a5c80872f1456789cd0cee25a201ec2611f9600f201cc92112c603d439d85451d3900ce73284d51c9d003e03982d301c212cc17e8b470906365409581c3038a0a74007828b0b522f9459b80070ade388c0ef82a7016e078c6df803317ae148402e8ba0806700ec5938b41175e2fbc5ff826d006601640e7829706c216da01bc0670086019c42c88230a32000c0368037000e385469e81bd10c621fc2b1805a806f21fc0368037104609c403388590a320b2425280390a462bfc41a825b176d019e001803710ea0a9443d856100fe019c4318823079221fc0628271093e0b2441a85730c923e4203fc003054a21d43fb807f0c86020c41a80811d3d020e13580368103086c12d85850c4e1e5a03fc875006e1fdc096846d04e621b43d386a10c9e3f8441a825b1dda1dac2418dbc80db05bc07e806781d201b4033800280db03fc0214067804a090202dc823006e0b241388eba8087208c0218271006d010e01d80ab10b211c443d887f093e) (ReplayFast.packedGroup 6 0x9c4043401b81260344237856304b612cc00d81bd009a08cc10b8bb1000e148c0308b6d04f6026401d401b806e096c04a801b000e018404280ad00ea00ea030c05f00c201f4028401b8966096c01b84330126034400180950b022ec411983151fe20cd41d6801b010a01a415b8c0b0031006e05680570ae6006c00c408588de158c5b6802384e2008c0444053979a3fc4300401184b63b6401b8093086611bc2b180950022014c02b805f011a09c41e3862b0f121a3c73b40538ac602540298045011609c409d801880a710cc23783c705b617dc07a8f971e1a085414080bb0d1e1a5434883970d063ff430486a9024a02147c08133003100d601780350bee014a049c0370866024c156801880e700bc0398b6d00a5024e0cb8019001a00dc219846f012a0f240498b0b15ca2c241d6833d06821a1c340805d0cca3ab47898c63024e2e6c29c82890a42002c33a8f150105029600c800715ca1a047568d49001902660e98122812b025406e801f0a1e0032036ce931c2a129c0c48320800b000c0078005015e00140368bb1046617643cc4005888a110c791805d088a110c7918049003e001c2b0802d012e01b405381bd009a168c310862d0c2e1a24349867f000a2ff42218f23005a111405282d5013208ca052c4431e4600b42228b45013300dc0688098800b11142218f23009215bc01683db07fe0aac5a280370032034404c81c103a601cc05282c7092e00140ab40998092026403c40a7888a00dc2218f230092007c003849d005a025c0e6844508863c8c024801f000e12742b0802d012e2d1406885a30192185c2768cf70133029c04c40af888601b41e882ba80db01b405780b100db16141e8806d01d63a7c36d822b09e901b62c283d10436000c59d81dd0b4e01b2007c1bb001d02e62378614812711a415740498126012407e40b780e209ec02c407589da0762027c04f004e1454011401d80ea11ec038801d04d6016203ac075011209ac0344049805a000a008c0110091019e0088066803f004400f40b1802202da03bc01100ed020e0088082801f00440074037802200da026c011009901be008806e815b004417b40078022001a053c01104d902960088228814700447b5405d8022017204fc0110a6d025e0088cd6812b00446df40938022360a047c011155502360088a1481170044527408980222812043c011136901e6008889280eb00444704073802222a2038c011141901ae00889c080d3004451d40618022266a02fc01113d501660088a4680af00444c4405380222322028c011126d013e0088950808b00444e340438022259201dc011122500d600888ee805f004445b40278022257200ec01111d5003600889db14c609c4001801d11fa00dc013800f1572090c006856301ba2a8c6df808903362cca013c011003a23f44bb800314c6276c00f81c1004e001c33b86b10d763c7c31d8309144a3a7c0048eed0bb203b401683fb1545009e00e80271d3e0024776825b0436160c03c85d9076e03b47bb80ca804f0044512801d11fa298c1358018803b004401b801d01ba36fc0088003006e00740078ab913b6298c1388fdf1546158c0228018803b00444bb800313b6298c138801f19aa15840e0801d1546008c55c802580861e1a011c4710866028a00ec011000600b428e8019155e2ae47ef8286802f008c04d86e0802b07bc649401180220054001805105a600640398ff103ba02c407c8334802b004400e80150b12014401080b1002e113c26640218b7606c41244015802a03740084015803a004400b801500a206f43c586dd1d5a008401280270a461cc2013c0fd0ace005c01389e903a607ca013c01704e2062c28c86e91405009600b8025130e1ba44cc40258f161b943308027004a014a013c4d912f100963c586df0d8e00641a08304804300844de89d700d226c2010c0fd002e00840d5827103fe290c0348a36804313ec11d401d8022005c2c480270005004600180250042004400e8017005a340c6c08b0c804b004400e86d08043004401080fd003a005c3688b0c8043004437784ef00420062008c01d002e000c17e802f002214342ce8d03004a192c0458ec706ae00b41e0808f0ada086421f8ea900321554277818f0dbe1b7479d80d701a60f243418f1f01a20f8472e82330532071c0d2803a8023000c00b8035002214741e0808f1e2a3b742e14035805e000c2c4801d002e00547f8804301fa14bc5868b05006a1a8c3728661009e170c78a8057045618c47a58d2f03c1015e00180431fe21b842ec80171fb6015c19a83bf1f2a05a40d080a880af17b40a4404f803a1624027827101e61ba44e8404f93ca136452c40438bb211f4074802d00c100be3b2802f011a1b7c2c4801d002e157c07e852f0c561a8c7768e9f04b6037c31381cb1fe21adc0a5844f02120a3410e402f802e1434681847f1d3e096c175862702960912012ca5b0a262652010c431160a1b9c33f86df1ffa1a0c0354015804a008402186fd000600b4021884b002e01442c48b0d0f161b9c039809b0cfe2d1c00a80ab1e7214ca012c021003a24c4012801d111a000c016894b08e2159c055843f014a16fa012c003005a00744988435068600944b081db0eca247a010c01d01fa00bc010888d1262255c02784310ace3c64373867f0dbe3ff4341851d00ad)) (q (ReplayFast.packedGroup 5 0x3c547ed8c951c8e00c46eb8be101690006002800903ce000400180070a4a002c004800d000e02ac01f84290071003626781e700aa133c0f380070026133c7e08530801738fc0e481ed04f23fc46f8400996ea0012003c00506ce3f2c13b8291032e0024003833d091a0064005800d006600f2006c03f1cda20c2005c00506ce09dc1488007091a00242da8fcb05c224ea003c00b000a000c7e9800700f5002e002800704ee0a440d0800b00063c547a387b30a9e0b9c02d833513be08ba004cf330009001e025800580120014001802d001e007c2b0800d1d3e096c7a881bd009202cc04b862700ba001c000856f093a00442698ba08023017402480c8801b000c004801500ba003c0168097003e158401b801100190056004800f004900460248009000a18b433f80e700ee0062006c009000a00d2004c095001a0024008823501a2005401382510172010a00ac009068a000c74f822d0442007c00480370b6a113c6c58df300de01340e085f7008900460068009000600447a580170036005420f8221118e00dc2278ff10122362c6498e6303de027a00ac00d0036002407e80950fc6005401d8043047e09c40284015801a00447a58001003600242278ff1002a078200dc009068900460048345001203f404a801b00d6009c04780110fc608fc138805880373bb4068800901fa025405c8045011609c40518b088023000c0048eed0386026c04080bf03c600dc2278ff103c2005404840098022000c00d8e9f0012189c7f88239014201fc3d98eee80370074116801b083606fa00ec011003e03f400180950dc2008c02e8209042e2ec40be85c5000e0084023856f06ae0f0400c8e97013a0072011cff101423d2c78a802117621e3c6974021806e004400f81bd00420254033807100ae008c02f402180760144138804e8037004400f8037045a08d42aa8bb101a20b8400d8f1501ca3b7401080a5004d0086003849d046a03440338c6700e20bb4044401b8036019c0388063005d006e013806300f100460018029054a00ac0508b530442026c11780df09010036008825b00e2009c035800301fa006c02c80b704e2010407780210fc62db40064021844200ac04d822b00420f640678007024e0c245928fe0808308642b9823d0c7e191c078800c8037096c0388037011e17dc02c40118ac600dc12d846f01260354008801b00e6003200dc00d006e10cc04980d10006006c28e8f1507820a9400c8bcd1fe2007c0de801700ca0104605401b81260344001801b00322f347f88053002e01940668082803711bc2b18003012a006c00f8221003201b40038d790ade148c1a08ba100d2) (ReplayFast.packedGroup 1 0xa09840028f33000a000c000804b0a4a166c2cb8b43089215242a78fc10f3a0b9c7f880a9002e08240b98185028a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27435 : (runProg 6 (evenMask 217) (s27435,get4 s27435 0) p27435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h47 h48 h63 h64 h69 h76 h84 h88 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u85 := (R (R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93) u117 117)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27435 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4757 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5459,Z1082,Z1082⟩,⟨Z2198,(R Z6664 u47 47),Z2198,Z2198⟩,⟨Z3425,(R (R Z7568 u28 28) u85 85),Z3425,Z3425⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4904 u84 84) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u63 Z1572 63),(R Z5698 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2396 u109 109) u112 112),(R (R Z6819 u28 28) u85 85),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3707,(R (R Z7815 u47 47) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z531,(R (R (R Z5059 u84 84) u86 86) u93 93),Z531,Z531⟩,⟨Z1820,Z6008,Z1820,Z1820⟩,⟨Z2723,(R Z6961 u28 28),Z2723,Z2723⟩,Z3882⟩,⟨⟨(R u71 Z733 71),(R (R Z5214 u86 86) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1966,Z6300,Z1966,Z1966⟩,⟨(R u121 Z3058 121),Z7223,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4780 u76 76) u86 86) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R Z5499 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z6724 u99 99),Z2245,Z2245⟩,⟨Z3498,(R Z7627 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4929 u86 86) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R Z6856 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3741,(R (R Z7849 u47 47) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z564,(R Z5097 u84 84),Z564,Z564⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨Z2825,Z7038,Z2825,Z2825⟩,(R Z4010 u76 76)⟩,⟨⟨(R u96 Z787 96),(R (R Z5250 u86 86) u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u71 Z2012 71),(R Z6392 u47 47),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3193 62),(R Z7287 u47 47),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4820 u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,(R Z5545 u93 93),Z1369,Z1369⟩,⟨Z2262,Z6756,Z2262,Z2262⟩,⟨Z3575,(R (R Z7741 u28 28) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4971 u93 93) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1738,Z5802,Z1738,Z1738⟩,⟨Z2596,(R (R Z6881 u47 47) u116 116),Z2596,Z2596⟩,Z3789⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5133 u84 84),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1879,(R Z6157 u47 47),Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R Z7075 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4090 u109 109)⟩,⟨⟨Z877,(R Z5275 u86 86),Z877,Z877⟩,⟨(R u120 Z2068 120),(R Z6472 u85 85),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3323,(R Z7378 u99 99),Z3323,Z3323⟩,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5579 u93 93),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2320 u61 61),Z6789,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3642,(R (R Z7763 u28 28) u47 47),Z3642,Z3642⟩⟩,⟨⟨Z473,Z5010,Z473,Z473⟩,⟨Z1759,Z5898,Z1759,Z1759⟩,⟨(R (R Z2662 u99 99) u116 116),Z6900,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3860⟩,⟨⟨Z689,(R Z5159 u84 84),Z689,Z689⟩,⟨Z1931,Z6232,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7165 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5422 u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2157,(R Z6592 u47 47),Z2157,Z2157⟩,⟨Z3375,(R Z7466 u116 116),Z3375,Z3375⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4762 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u24 24),Z5468,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2221,(R Z6680 u47 47),Z2221,Z2221⟩,⟨Z3439,(R Z7591 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z267,(R Z4910 u84 84),Z267,Z267⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5711,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6839 u28 28),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3713,(R (R Z7825 u99 99) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5064 u84 84) u86 86),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1824,(R Z6024 u116 116),Z1824,Z1824⟩,⟨(R Z2741 u61 61),(R (R Z6994 u28 28) u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3899⟩,⟨⟨(R u71 Z742 71),(R Z5220 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1972,Z6320,Z1972,Z1972⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩,Z4351⟩⟩,⟨⟨⟨Z35,(R Z4803 u76 76),Z35,Z35⟩,⟨(R u90 Z1322 90),(R Z5522 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2249 48),(R Z6729 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3506,(R (R Z7647 u28 28) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R Z4935 u86 86),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨(R Z1706 u99 99),(R Z5757 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2541 121),(R Z6861 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨Z603,(R (R Z5104 u84 84) u93 93),Z603,Z603⟩,⟨Z1855,(R Z6092 u47 47),Z1855,Z1855⟩,⟨(R u63 Z2840 63),(R Z7050 u47 47),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4019 u76 76) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5258 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),(R Z6424 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z7298,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4838 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1376,(R (R Z5551 u93 93) u109 109),Z1376,Z1376⟩,⟨Z2282,(R Z6761 u47 47),Z2282,Z2282⟩,⟨Z3593,(R (R Z7746 u28 28) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z427 65),(R Z4977 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1744,(R Z5812 u117 117),Z1744,Z1744⟩,⟨(R (R Z2610 u116 116) u122 122),Z6887,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3806⟩,⟨⟨Z654,(R (R Z5140 u84 84) u109 109),Z654,Z654⟩,⟨Z1895,Z6176,Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z7081,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4130 u84 84)⟩,⟨⟨Z917,(R (R Z5286 u86 86) u109 109),Z917,Z917⟩,⟨(R u57 Z2089 57),(R (R Z6488 u85 85) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z7407,Z3333,Z3333⟩,Z4582⟩⟩,⟨⟨⟨Z161,(R Z4871 u76 76),Z161,Z161⟩,⟨(R Z1469 u61 61),Z5661,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2354 62),Z6802,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3649,(R (R Z7768 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u90 Z485 90),(R Z5017 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1763,Z5956,Z1763,Z1763⟩,⟨Z2668,Z6919,Z2668,Z2668⟩,Z3864⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1948,(R Z6248 u85 85),Z1948,Z1948⟩,⟨(R u57 Z3020 57),Z7179,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4197 u86 86) u93 93)⟩,⟨⟨(R Z969 u87 87),(R (R Z5427 u93 93) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2164,Z6608,Z2164,Z2164⟩,⟨Z3384,(R Z7483 u47 47),Z3384,Z3384⟩,(R (R Z4734 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4769 u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),Z5475,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2236 u99 99),(R (R Z6704 u47 47) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3451,(R (R Z7595 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R (R Z4917 u84 84) u117 117),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5723,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u48 Z2472 48),(R Z6843 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3719,(R (R (R Z7830 u47 47) u99 99) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z548,(R (R (R Z5069 u84 84) u86 86) u117 117),Z548,Z548⟩,⟨Z1828,Z6040,Z1828,Z1828⟩,⟨(R u62 Z2780 62),(R Z7007 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5226 u86 86) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1977,(R Z6340 u47 47),Z1977,Z1977⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7256 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4808 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5530 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2254 48),(R Z6738 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3522,(R Z7659 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z339 7),Z4956,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1723,(R Z5766 u109 109),Z1723,Z1723⟩,⟨(R Z2556 u117 117),(R (R Z6867 u99 99) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3775⟩,⟨⟨Z618,(R (R Z5109 u84 84) u93 93),Z618,Z618⟩,⟨(R (R Z1865 u99 99) u116 116),Z6112,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7060,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5263 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u48 Z2035 48),(R Z6440 u47 47),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7305 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4474⟩⟩,⟨⟨⟨Z87,(R Z4844 u76 76),Z87,Z87⟩,⟨Z1389,(R (R Z5560 u93 93) u109 109),Z1389,Z1389⟩,⟨(R Z2292 u76 76),(R Z6772 u99 99),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3609,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z440,Z4996,Z440,Z440⟩,⟨Z1751,(R Z5830 u109 109),Z1751,Z1751⟩,⟨Z2619,Z6892,Z2619,Z2619⟩,Z3824⟩,⟨⟨Z675,(R Z5146 u84 84),Z675,Z675⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6196 u28 28),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7133 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4142 u84 84)⟩,⟨⟨Z922,(R Z5298 u86 86),Z922,Z922⟩,⟨(R u121 Z2112 121),(R (R Z6560 u28 28) u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,(R Z7420 u47 47),Z3351,Z3351⟩,(R Z4606 u117 117)⟩⟩,⟨⟨⟨Z165,(R (R Z4878 u76 76) u109 109),Z165,Z165⟩,⟨(R u62 Z1509 62),(R Z5668 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6808 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3665,(R Z7798 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z499,(R Z5030 u109 109),Z499,Z499⟩,⟨Z1773,Z5972,Z1773,Z1773⟩,⟨Z2675,Z6928,Z2675,Z2675⟩,Z3874⟩,⟨⟨(R Z704 u94 94),(R Z5181 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1954,(R Z6268 u99 99),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7195 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4247 u86 86)⟩,⟨⟨Z986,Z5445,Z986,Z986⟩,⟨Z2177,(R Z6620 u47 47),Z2177,Z2177⟩,⟨Z3390,(R Z7522 u28 28),Z3390,Z3390⟩,(R (R Z4743 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4774 u76 76) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R Z5483 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2241 u99 99),Z6715,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3469,(R Z7614 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4925 u86 86),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u1 Z1669 1),(R Z5730 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6847 u28 28),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3735,(R Z7838 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z555,(R Z5091 u84 84),Z555,Z555⟩,⟨Z1832,(R Z6056 u85 85),Z1832,Z1832⟩,⟨(R u62 Z2792 62),Z7023,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u48 Z762 48),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u7 Z1990 7),Z6368,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7274 u99 99),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4815 u76 76) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,(R (R Z5538 u93 93) u117 117),Z1358,Z1358⟩,⟨Z2258,(R Z6746 u116 116),Z2258,Z2258⟩,⟨Z3531,(R (R Z7734 u28 28) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z389 1),(R Z4967 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1731,(R Z5784 u117 117),Z1731,Z1731⟩,⟨Z2582,(R Z6876 u116 116),Z2582,Z2582⟩,Z3782⟩,⟨⟨Z625,(R Z5127 u84 84),Z625,Z625⟩,⟨(R (R Z1869 u99 99) u116 116),Z6136,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7069,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5269 u86 86) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u56 56),(R (R Z6456 u28 28) u85 85),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,(R (R Z7355 u28 28) u99 99),Z3318,Z3318⟩,Z4495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,(R Z5572 u93 93),Z1393,Z1393⟩,⟨Z2313,(R Z6783 u28 28),Z2313,Z2313⟩,⟨Z3632,(R (R Z7757 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z461 u26 26),(R Z5004 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1755,(R Z5858 u117 117),Z1755,Z1755⟩,⟨Z2635,Z6896,Z2635,Z2635⟩,Z3840⟩,⟨⟨Z679,(R Z5152 u84 84),Z679,Z679⟩,⟨Z1925,Z6212,Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z7150 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨Z940,(R Z5305 u86 86),Z940,Z940⟩,⟨(R u121 Z2125 121),(R Z6576 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,(R (R Z7451 u28 28) u116 116),Z3357,Z3357⟩,(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4890 u76 76) u117 117),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1564,(R Z5681 u109 109),Z1564,Z1564⟩,⟨(R u62 Z2368 62),Z6814,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3689,Z7808,Z3689,Z3689⟩⟩,⟨⟨Z514,(R Z5047 u117 117),Z514,Z514⟩,⟨Z1790,(R Z5992 u28 28),Z1790,Z1790⟩,⟨Z2682,(R Z6939 u99 99),Z2682,Z2682⟩,Z3878⟩,⟨⟨(R u7 Z713 7),(R (R Z5208 u86 86) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1960,(R Z6284 u47 47),Z1960,Z1960⟩,⟨(R u57 Z3034 57),Z7211,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4330⟩,⟨⟨Z1032,(R Z5450 u117 117),Z1032,Z1032⟩,⟨(R Z2186 u122 122),(R Z6652 u99 99),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3417,Z7553,Z3417,Z3417⟩,(R (R (R Z4751 u76 76) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4758 u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1097 u24 24),(R Z5460 u117 117),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2210 u47 47),(R Z6668 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1574 u32 32),Z5700,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z6825 u85 85),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3708,(R (R Z7821 u99 99) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z535,(R (R Z5061 u84 84) u86 86),Z535,Z535⟩,⟨Z1821,Z6012,Z1821,Z1821⟩,⟨Z2731,(R Z6964 u99 99),Z2731,Z2731⟩,Z3883⟩,⟨⟨(R u71 Z736 71),(R Z5216 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1968,(R Z6304 u85 85),Z1968,Z1968⟩,⟨(R u121 Z3059 121),(R Z7224 u47 47),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4782 u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),Z5501,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,⟨Z3501,(R Z7628 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z327 71),(R Z4931 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1695 65),(R Z5748 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z6857,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3756,(R (R Z7852 u47 47) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5098 u84 84) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨(R u63 Z2836 63),(R Z7043 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4014 u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u112 112),(R Z5253 u86 86),(R (R (R Z806 u72 72) u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,⟨(R u71 Z2013 71),(R Z6404 u85 85),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7288 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4821 u76 76) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1372,(R Z5546 u93 93),Z1372,Z1372⟩,⟨Z2270,(R Z6757 u99 99),Z2270,Z2270⟩,⟨Z3579,(R Z7742 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z421 65),(R Z4973 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1740,Z5805,Z1740,Z1740⟩,⟨Z2605,Z6884,Z2605,Z2605⟩,Z3799⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z5134 u84 84) u117 117),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1888,(R Z6160 u47 47),Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z7078,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4102⟩,⟨⟨(R u90 Z899 90),(R (R Z5277 u86 86) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z2078 u72 72) u112 112),(R Z6476 u85 85),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,⟨Z3325,(R (R Z7381 u99 99) u116 116),Z3325,Z3325⟩,(R Z4558 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4866 u76 76),Z141,Z141⟩,⟨Z1450,(R (R Z5582 u93 93) u117 117),Z1450,Z1450⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6790 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3644,(R (R Z7764 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u90 Z476 90),(R Z5013 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1760,(R Z5906 u85 85),Z1760,Z1760⟩,⟨(R (R Z2663 u99 99) u116 116),Z6903,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3861⟩,⟨⟨Z691,(R Z5160 u84 84),Z691,Z691⟩,⟨Z1936,Z6236,Z1936,Z1936⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7168 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5423 u93 93) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2159,(R Z6596 u116 116),Z2159,Z2159⟩,⟨Z3376,(R Z7470 u99 99),Z3376,Z3376⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4763 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R Z5469 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z6684 u116 116),Z2222,Z2222⟩,⟨Z3443,(R Z7592 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z268,(R Z4911 u84 84),Z268,Z268⟩,⟨(R u96 Z1638 96),Z5712,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6840 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3715,(R (R Z7827 u47 47) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5065 u84 84) u86 86) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1825,Z6028,Z1825,Z1825⟩,⟨(R Z2744 u61 61),(R Z6995 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z3919 u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z5223 u86 86) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1973,(R Z6324 u99 99),Z1973,Z1973⟩,⟨(R Z3092 u64 64),(R Z7253 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4804 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1328 90),(R Z5523 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2251,Z6731,Z2251,Z2251⟩,⟨Z3512,(R (R Z7648 u28 28) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z335 7),(R Z4952 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z6864 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨Z606,(R (R Z5105 u84 84) u93 93),Z606,Z606⟩,⟨Z1857,Z6100,Z1857,Z1857⟩,⟨(R u63 Z2842 63),(R Z7051 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5259 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2024 u99 99),Z6428,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7299,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4839 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,(R Z5553 u93 93),Z1384,Z1384⟩,⟨(R Z2289 u112 112),(R Z6762 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3594,(R (R Z7749 u28 28) u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z428 65),Z4991,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,(R (R Z5824 u109 109) u117 117),Z1746,Z1746⟩,⟨(R Z2611 u122 122),Z6888,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3808⟩,⟨⟨Z655,(R Z5142 u84 84),Z655,Z655⟩,⟨Z1897,Z6180,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4133 u84 84) u93 93)⟩,⟨⟨Z918,(R (R Z5287 u86 86) u109 109),Z918,Z918⟩,⟨(R u57 Z2095 57),(R Z6492 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z7413 u28 28),Z3337,Z3337⟩,Z4583⟩⟩,⟨⟨⟨Z162,(R (R Z4872 u76 76) u117 117),Z162,Z162⟩,⟨(R Z1470 u61 61),Z5663,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2356 62),(R Z6803 u47 47),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3651,(R Z7769 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u90 Z486 90),Z5019,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1764,Z5960,Z1764,Z1764⟩,⟨Z2669,Z6923,Z2669,Z2669⟩,Z3866⟩,⟨⟨(R Z701 u94 94),(R (R Z5170 u84 84) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1949,(R Z6256 u28 28),Z1949,Z1949⟩,⟨(R u57 Z3021 57),(R Z7186 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4206 u86 86)⟩,⟨⟨Z973,(R Z5429 u93 93),Z973,Z973⟩,⟨Z2167,Z6612,Z2167,Z2167⟩,⟨Z3385,(R Z7484 u116 116),Z3385,Z3385⟩,(R (R Z4737 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4770 u76 76) u86 86) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),Z5476,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u99 99),(R Z6708 u47 47),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3452,(R Z7596 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4919 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1659,(R Z5726 u109 109),Z1659,Z1659⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6844 u28 28),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3722,(R (R Z7831 u47 47) u99 99),Z3722,Z3722⟩⟩,⟨⟨Z550,(R (R Z5071 u84 84) u86 86),Z550,Z550⟩,⟨Z1829,Z6044,Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z7009 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3981 u76 76) u86 86)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5227 u86 86) u93 93) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),(R Z6344 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,(R Z7265 u99 99),Z3107,Z3107⟩,(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4809 u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5534 u93 93) u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 Z2255 48),(R Z6741 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3524,(R (R (R Z7671 u85 85) u99 99) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z341 7),Z4960,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1724,(R Z5775 u117 117),Z1724,Z1724⟩,⟨Z2560,Z6869,Z2560,Z2560⟩,Z3776⟩,⟨⟨Z620,(R (R Z5110 u84 84) u93 93),Z620,Z620⟩,⟨(R Z1866 u99 99),Z6120,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u120 (R u88 Z2908 88) 120),(R Z7061 u99 99),(R u120 (R u88 Z2908 88) 120),(R u120 (R u88 Z2908 88) 120)⟩,(R Z4041 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5264 u86 86) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u48 Z2041 48),(R Z6444 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,Z4478⟩⟩,⟨⟨⟨Z88,(R (R Z4845 u76 76) u117 117),Z88,Z88⟩,⟨Z1390,(R (R Z5561 u93 93) u109 109),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u112 112),Z6775,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3610,(R (R Z7753 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨Z444,Z4997,Z444,Z444⟩,⟨Z1752,(R (R Z5833 u109 109) u117 117),Z1752,Z1752⟩,⟨Z2620,Z6893,Z2620,Z2620⟩,Z3830⟩,⟨⟨Z676,(R Z5148 u84 84),Z676,Z676⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6200,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2959 121),(R Z7145 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4150 u84 84)⟩,⟨⟨Z926,(R (R Z5299 u86 86) u117 117),Z926,Z926⟩,⟨(R u121 Z2117 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R (R Z7446 u28 28) u99 99),Z3352,Z3352⟩,Z4613⟩⟩,⟨⟨⟨Z166,(R (R (R Z4879 u76 76) u109 109) u117 117),Z166,Z166⟩,⟨(R u62 Z1510 62),Z5670,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6810,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3671,(R Z7799 u99 99),Z3671,Z3671⟩⟩,⟨⟨Z500,(R Z5034 u109 109),Z500,Z500⟩,⟨Z1787,Z5976,Z1787,Z1787⟩,⟨Z2676,Z6933,Z2676,Z2676⟩,Z3875⟩,⟨⟨Z705,(R (R Z5183 u84 84) u117 117),Z705,Z705⟩,⟨Z1955,Z6272,Z1955,Z1955⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7198,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4314 u93 93)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5446 u109 109),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2180,(R Z6632 u99 99),Z2180,Z2180⟩,⟨Z3412,(R Z7527 u28 28),Z3412,Z3412⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4775 u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5486 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3470,(R (R Z7615 u47 47) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z304 7),(R Z4926 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1672 1),(R Z5739 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z6849 u99 99),Z2507,Z2507⟩,⟨Z3737,(R (R Z7840 u47 47) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z557,(R Z5092 u84 84),Z557,Z557⟩,⟨Z1833,Z6068,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7024 u47 47),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u48 Z771 48),(R (R Z5233 u86 86) u93 93),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u7 Z1993 7),(R Z6376 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7275 u47 47) u99 99),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4816 u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),(R Z5540 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2259 48),Z6749,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3534,(R Z7737 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z392 1),(R Z4968 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1732,(R Z5790 u109 109),Z1732,Z1732⟩,⟨Z2584,(R Z6878 u47 47),Z2584,Z2584⟩,Z3783⟩,⟨⟨Z626,(R Z5128 u84 84),Z626,Z626⟩,⟨(R Z1870 u116 116),Z6140,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2935 57),(R Z7072 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4062⟩,⟨⟨(R Z859 u85 85),(R Z5271 u86 86),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z2057,(R Z6460 u85 85),Z2057,Z2057⟩,⟨Z3319,(R Z7358 u28 28),Z3319,Z3319⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4859 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5573 u93 93) u117 117),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6784,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3633,(R (R Z7760 u28 28) u47 47),Z3633,Z3633⟩⟩,⟨⟨Z462,Z5006,Z462,Z462⟩,⟨Z1756,(R Z5864 u117 117),Z1756,Z1756⟩,⟨Z2637,Z6897,Z2637,Z2637⟩,Z3854⟩,⟨⟨Z680,(R (R Z5153 u84 84) u117 117),Z680,Z680⟩,⟨Z1927,Z6216,Z1927,Z1927⟩,⟨(R u121 Z2963 121),(R Z7153 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨Z942,(R (R Z5308 u86 86) u117 117),Z942,Z942⟩,⟨Z2136,Z6580,Z2136,Z2136⟩,⟨Z3359,(R Z7452 u28 28),Z3359,Z3359⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4892 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u63 Z1566 63),(R Z5685 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),(R Z6815 u47 47),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3690,(R Z7810 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z515,Z5049,Z515,Z515⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨Z2686,Z6942,Z2686,Z2686⟩,Z3879⟩,⟨⟨(R u7 Z716 7),(R Z5210 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1961,(R Z6288 u116 116),Z1961,Z1961⟩,⟨(R u121 Z3046 121),(R Z7213 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4331⟩,⟨⟨Z1044,Z5452,Z1044,Z1044⟩,⟨(R Z2187 u122 122),Z6656,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3420,(R Z7561 u47 47),Z3420,Z3420⟩,(R (R Z4753 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4759 u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u24 24),Z5462,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2212 u47 47),Z6672,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3428,(R Z7589 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4907 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1585 96),(R Z5703 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z6827 u85 85) u116 116),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3710,(R Z7823 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z538,(R (R Z5062 u84 84) u86 86),Z538,Z538⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨Z2735,(R (R Z6972 u28 28) u85 85),Z2735,Z2735⟩,Z3885⟩,⟨⟨(R u71 Z739 71),(R Z5217 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1969,(R Z6312 u28 28),Z1969,Z1969⟩,⟨(R u121 Z3060 121),(R Z7249 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4799 u76 76) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z1316 90),(R Z5504 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u48 Z2247 48),Z6726,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3503,(R (R Z7630 u47 47) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z329 71),(R Z4932 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1703 65),Z5755,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨(R Z571 u28 28),(R Z5100 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1838,Z6088,Z1838,Z1838⟩,⟨Z2837,(R Z7046 u99 99),Z2837,Z2837⟩,(R Z4015 u76 76)⟩,⟨⟨Z811,(R (R Z5254 u86 86) u117 117),Z811,Z811⟩,⟨(R u71 Z2018 71),(R Z6412 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R (R Z7290 u47 47) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1373,(R (R Z5547 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2271,Z6759,Z2271,Z2271⟩,⟨Z3589,(R Z7743 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z422 65),(R Z4974 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1741,(R Z5807 u117 117),Z1741,Z1741⟩,⟨(R (R Z2607 u116 116) u122 122),Z6885,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3801⟩,⟨⟨Z652,(R Z5136 u84 84),Z652,Z652⟩,⟨Z1893,Z6168,Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R Z7079 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4103⟩,⟨⟨(R u90 Z910 90),(R Z5280 u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2083,(R Z6480 u85 85),Z2083,Z2083⟩,⟨Z3326,(R Z7392 u47 47),Z3326,Z3326⟩,Z4570⟩⟩,⟨⟨⟨Z158,(R (R Z4868 u76 76) u109 109),Z158,Z158⟩,⟨Z1459,Z5658,Z1459,Z1459⟩,⟨Z2348,(R Z6791 u116 116),Z2348,Z2348⟩,⟨Z3645,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u90 Z483 90),Z5015,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1761,Z5930,Z1761,Z1761⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6910 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3862⟩,⟨⟨Z693,(R Z5163 u84 84),Z693,Z693⟩,⟨Z1937,Z6240,Z1937,Z1937⟩,⟨Z3018,Z7173,Z3018,Z3018⟩,(R Z4194 u86 86)⟩,⟨⟨(R Z967 u84 84),(R Z5425 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2161,Z6600,Z2161,Z2161⟩,⟨Z3380,(R (R Z7472 u99 99) u116 116),Z3380,Z3380⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),Z5471,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2225,Z6688,Z2225,Z2225⟩,⟨Z3445,(R Z7593 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z269,(R Z4915 u84 84),Z269,Z269⟩,⟨(R u96 (R u88 Z1640 88) 96),(R Z5713 u117 117),(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6841 u28 28) u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3716,(R (R Z7828 u99 99) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5067 u84 84) u86 86),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1826,Z6032,Z1826,Z1826⟩,⟨Z2772,(R Z6996 u28 28),Z2772,Z2772⟩,Z3967⟩,⟨⟨(R u71 Z746 71),(R (R Z5224 u86 86) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1974,Z6328,Z1974,Z1974⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7254 u28 28) u47 47),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4361⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4805 u76 76) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5526 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2252,Z6732,Z2252,Z2252⟩,⟨Z3519,(R (R (R Z7649 u28 28) u47 47) u85 85),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z336 7),Z4954,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1714,(R Z5762 u109 109),Z1714,Z1714⟩,⟨(R u121 Z2547 121),(R Z6865 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨Z609,(R (R Z5106 u84 84) u93 93),Z609,Z609⟩,⟨Z1859,Z6104,Z1859,Z1859⟩,⟨(R Z2848 u56 56),Z7055,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z828 1),(R (R Z5260 u86 86) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨(R u63 Z3229 63),(R Z7300 u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4840 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1386,(R Z5554 u93 93),Z1386,Z1386⟩,⟨(R (R Z2290 u76 76) u112 112),Z6764,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3595,(R (R Z7750 u28 28) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z430 65),Z4992,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1749,(R Z5826 u109 109),Z1749,Z1749⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6889 u85 85),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3820⟩,⟨⟨Z657,(R Z5143 u84 84),Z657,Z657⟩,⟨(R (R Z1919 u69 69) u109 109),Z6184,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u121 Z2956 121),(R Z7104 u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z919,(R (R (R Z5288 u86 86) u109 109) u117 117),Z919,Z919⟩,⟨(R u57 Z2099 57),(R Z6536 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,(R Z7416 u99 99),Z3339,Z3339⟩,Z4602⟩⟩,⟨⟨⟨Z163,(R Z4874 u76 76),Z163,Z163⟩,⟨(R Z1472 u61 61),(R Z5664 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2358 62),(R Z6804 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3656,(R Z7777 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R Z488 u76 76),Z5024,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1770,Z5964,Z1770,Z1770⟩,⟨Z2670,Z6924,Z2670,Z2670⟩,Z3868⟩,⟨⟨(R Z702 u94 94),(R Z5178 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1951,Z6260,Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R Z7192 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4210 u86 86)⟩,⟨⟨Z974,Z5443,Z974,Z974⟩,⟨Z2173,Z6616,Z2173,Z2173⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩,(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4772 u76 76) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),Z5479,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2239 u99 99),(R Z6712 u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3456,(R Z7605 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4922 u86 86),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u1 Z1663 1),(R Z5727 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R Z6845 u28 28) u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3724,(R (R Z7832 u99 99) u116 116),Z3724,Z3724⟩⟩,⟨⟨Z551,(R (R Z5088 u84 84) u93 93),Z551,Z551⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u62 Z2789 62),Z7012,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3983 u76 76) u86 86)⟩,⟨⟨Z754,(R (R Z5229 u86 86) u93 93),Z754,Z754⟩,⟨(R u7 Z1984 7),Z6348,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7270 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4811 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5536 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2256,Z6744,Z2256,Z2256⟩,⟨Z3527,(R (R Z7683 u85 85) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z343 7),Z4961,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨Z2576,Z6870,Z2576,Z2576⟩,Z3778⟩,⟨⟨Z621,(R (R (R Z5111 u84 84) u93 93) u117 117),Z621,Z621⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6124 u85 85),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u120 (R u88 Z2914 88) 120),Z7064,(R u120 (R u88 Z2914 88) 120),(R u120 (R u88 Z2914 88) 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5266 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u48 Z2045 48),Z6448,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7333 u28 28) u85 85),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1391,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6777 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3613,(R Z7754 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z453,Z5000,Z453,Z453⟩,⟨Z1753,(R Z5853 u117 117),Z1753,Z1753⟩,⟨Z2623,(R Z6894 u99 99),Z2623,Z2623⟩,Z3833⟩,⟨⟨Z677,(R (R Z5149 u84 84) u109 109),Z677,Z677⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6204,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z7146,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4154 u84 84)⟩,⟨⟨Z928,(R Z5301 u86 86),Z928,Z928⟩,⟨(R u121 Z2119 121),(R Z6568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7449 u28 28),Z3353,Z3353⟩,Z4614⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4881 u76 76) u109 109),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u62 Z1520 62),(R Z5676 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2365 62),(R Z6811 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3674,(R (R Z7801 u99 99) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z503,(R Z5043 u117 117),Z503,Z503⟩,⟨Z1788,Z5980,Z1788,Z1788⟩,⟨Z2680,Z6937,Z2680,Z2680⟩,Z3876⟩,⟨⟨(R u7 Z707 7),(R Z5185 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1956,Z6276,Z1956,Z1956⟩,⟨(R u57 Z3032 57),(R Z7199 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4315 u93 93)⟩,⟨⟨Z1027,Z5448,Z1027,Z1027⟩,⟨(R Z2183 u122 122),(R Z6636 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3413,(R (R Z7529 u28 28) u116 116),Z3413,Z3413⟩,(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4776 u76 76) u86 86) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5495 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u48 Z2243 48),Z6718,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3471,(R (R Z7616 u99 99) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z305 7),(R Z4927 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1674 1),Z5741,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z6852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,(R Z7844 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z559,(R (R Z5094 u84 84) u109 109),Z559,Z559⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7031 u47 47),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u48 Z776 48),(R Z5247 u86 86),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u7 Z1996 7),Z6380,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R (R Z7276 u99 99) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4817 u76 76) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),(R Z5542 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2260 48),Z6751,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3572,(R (R Z7738 u28 28) u47 47),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z398 1),(R Z4969 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1734,(R Z5791 u109 109),Z1734,Z1734⟩,⟨Z2585,(R Z6879 u116 116),Z2585,Z2585⟩,Z3784⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5129 u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1871,(R Z6144 u99 99),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z7073,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4074⟩,⟨⟨Z864,(R Z5272 u86 86),Z864,Z864⟩,⟨(R u120 Z2059 120),(R Z6464 u85 85),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3321,(R (R Z7359 u28 28) u47 47),Z3321,Z3321⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1424 90),(R Z5575 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6785,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3635,(R (R Z7761 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z464 u26 26),Z5007,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1757,Z5878,Z1757,Z1757⟩,⟨Z2657,(R Z6898 u47 47),Z2657,Z2657⟩,Z3858⟩,⟨⟨Z682,(R Z5155 u84 84),Z682,Z682⟩,⟨Z1928,(R Z6224 u47 47),Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7156 u99 99) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4170 u84 84)⟩,⟨⟨Z943,(R Z5419 u93 93),Z943,Z943⟩,⟨Z2145,Z6584,Z2145,Z2145⟩,⟨Z3372,(R Z7454 u99 99),Z3372,Z3372⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4896 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u63 Z1569 63),Z5693,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2393 126),(R Z6816 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3691,(R Z7812 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z518,(R Z5052 u117 117),Z518,Z518⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨(R Z2689 u56 56),(R Z6944 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R Z5211 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1963,Z6292,Z1963,Z1963⟩,⟨(R u121 Z3047 121),(R Z7217 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4334⟩,⟨⟨Z1047,Z5454,Z1047,Z1047⟩,⟨(R Z2188 u122 122),Z6660,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3422,(R Z7562 u116 116),Z3422,Z3422⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,Z5464,Z1101,Z1101⟩,⟨Z2219,Z6676,Z2219,Z2219⟩,⟨Z3430,(R (R Z7590 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z247,(R Z4909 u84 84),Z247,Z247⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5709 u109 109),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6828 u85 85),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3712,(R (R Z7824 u47 47) u99 99),Z3712,Z3712⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5063 u84 84) u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1823,(R Z6020 u47 47),Z1823,Z1823⟩,⟨(R Z2740 u61 61),(R Z6993 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3886⟩,⟨⟨(R u71 Z740 71),(R (R Z5218 u86 86) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1971,Z6316,Z1971,Z1971⟩,⟨(R Z3069 u127 127),(R (R Z7250 u28 28) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4350⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4801 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z1317 90),(R Z5521 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u48 Z2248 48),Z6727,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3505,(R Z7631 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4933 u86 86) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1704 65),Z5756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6859,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨Z599,(R (R Z5103 u84 84) u93 93),Z599,Z599⟩,⟨Z1844,(R Z6089 u47 47),Z1844,Z1844⟩,⟨(R u63 Z2839 63),Z7049,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5256 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),Z6416,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z7294,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4824 u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1375,(R Z5549 u93 93),Z1375,Z1375⟩,⟨Z2276,Z6760,Z2276,Z2276⟩,⟨Z3591,(R (R Z7745 u28 28) u47 47),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4975 u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1743,Z5809,Z1743,Z1743⟩,⟨(R (R Z2608 u116 116) u122 122),Z6886,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3803⟩,⟨⟨Z653,(R Z5138 u84 84),Z653,Z653⟩,⟨Z1894,Z6172,Z1894,Z1894⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7080 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4115⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5283 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u57 Z2086 57),(R (R Z6484 u47 47) u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,(R Z7393 u116 116),Z3328,Z3328⟩,Z4571⟩⟩,⟨⟨⟨Z160,(R Z4870 u76 76),Z160,Z160⟩,⟨Z1461,(R Z5659 u117 117),Z1461,Z1461⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6796 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3647,(R (R Z7767 u28 28) u47 47),Z3647,Z3647⟩⟩,⟨⟨Z484,Z5016,Z484,Z484⟩,⟨Z1762,(R Z5942 u47 47),Z1762,Z1762⟩,⟨(R Z2665 u99 99),(R Z6915 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3863⟩,⟨⟨Z696,(R (R Z5167 u84 84) u109 109),Z696,Z696⟩,⟨Z1946,Z6244,Z1946,Z1946⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7178 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4195 u86 86)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5426 u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2162,(R Z6604 u99 99),Z2162,Z2162⟩,⟨Z3382,(R Z7477 u116 116),Z3382,Z3382⟩,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4766 u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R Z5473 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,(R Z6692 u47 47),Z2234,Z2234⟩,⟨Z3446,(R (R Z7594 u28 28) u47 47),Z3446,Z3446⟩⟩,⟨⟨Z291,(R Z4916 u84 84),Z291,Z291⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5715,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u48 Z2469 48),(R Z6842 u28 28),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3718,(R Z7829 u99 99),Z3718,Z3718⟩⟩,⟨⟨Z547,(R (R Z5068 u84 84) u86 86),Z547,Z547⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R (R Z6998 u28 28) u47 47),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5225 u86 86) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1976,Z6332,Z1976,Z1976⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4807 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5528 u93 93) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u48 Z2253 48),Z6733,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3521,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z338 7),Z4955,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1718,(R (R Z5764 u109 109) u117 117),Z1718,Z1718⟩,⟨(R u121 Z2548 121),(R (R Z6866 u47 47) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3764⟩,⟨⟨Z615,(R (R (R Z5107 u84 84) u93 93) u109 109),Z615,Z615⟩,⟨Z1862,Z6108,Z1862,Z1862⟩,⟨(R u120 Z2857 120),Z7059,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u1 Z830 1),(R Z5262 u86 86),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u48 Z2032 48),(R Z6437 u47 47),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7303,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4841 u76 76) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z5557 u93 93),Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6769 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3596,(R (R (R Z7751 u28 28) u47 47) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z436,(R Z4994 u109 109),Z436,Z436⟩,⟨Z1750,(R (R Z5828 u109 109) u117 117),Z1750,Z1750⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,Z3823⟩,⟨⟨Z663,(R (R Z5144 u84 84) u117 117),Z663,Z663⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6188 u85 85),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z921,(R (R Z5290 u86 86) u109 109),Z921,Z921⟩,⟨(R u57 Z2102 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,Z7419,Z3341,Z3341⟩,Z4603⟩⟩,⟨⟨⟨Z164,(R (R Z4877 u76 76) u109 109),Z164,Z164⟩,⟨(R Z1473 u61 61),Z5667,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6806 u85 85),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3663,(R (R Z7780 u99 99) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z493,Z5027,Z493,Z493⟩,⟨Z1771,Z5968,Z1771,Z1771⟩,⟨Z2674,(R Z6925 u99 99),Z2674,Z2674⟩,Z3873⟩,⟨⟨(R Z703 u94 94),(R (R Z5179 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1952,Z6264,Z1952,Z1952⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7193,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4235 u86 86)⟩,⟨⟨Z980,Z5444,Z980,Z980⟩,⟨Z2175,(R Z6617 u47 47),Z2175,Z2175⟩,⟨Z3388,(R Z7498 u47 47),Z3388,Z3388⟩,(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4773 u76 76) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,(R Z5482 u109 109),Z1235,Z1235⟩,⟨(R Z2240 u99 99),Z6713,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3458,(R Z7613 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R (R Z4923 u86 86) u93 93),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u1 Z1666 1),(R (R Z5728 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R Z6846 u28 28) u116 116),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3733,(R Z7837 u47 47),Z3733,Z3733⟩⟩,⟨⟨Z553,(R Z5090 u84 84),Z553,Z553⟩,⟨Z1831,(R Z6053 u85 85),Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R (R Z7020 u99 99) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3990 u76 76)⟩,⟨⟨Z758,(R (R Z5230 u86 86) u93 93),Z758,Z758⟩,⟨(R u7 Z1987 7),(R Z6356 u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7273 u99 99),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4814 u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R Z5537 u93 93),Z1341,Z1341⟩,⟨Z2257,(R Z6745 u47 47),Z2257,Z2257⟩,⟨Z3528,(R (R (R Z7685 u47 47) u85 85) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z387,Z4964,Z387,Z387⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2581,Z6874,Z2581,Z2581⟩,Z3780⟩,⟨⟨Z623,(R (R Z5113 u84 84) u93 93),Z623,Z623⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6132 u28 28),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u120 (R u88 Z2920 88) 120),Z7067,(R u120 (R u88 Z2920 88) 120),(R u120 (R u88 Z2920 88) 120)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5268 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 Z2048 48),(R (R Z6453 u28 28) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3317,(R (R Z7341 u85 85) u116 116),Z3317,Z3317⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4849 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1392,(R (R Z5564 u93 93) u109 109),Z1392,Z1392⟩,⟨Z2304,Z6780,Z2304,Z2304⟩,⟨Z3620,(R (R Z7756 u28 28) u47 47),Z3620,Z3620⟩⟩,⟨⟨Z455,Z5002,Z455,Z455⟩,⟨Z1754,Z5855,Z1754,Z1754⟩,⟨Z2632,Z6895,Z2632,Z2632⟩,Z3837⟩,⟨⟨Z678,(R Z5151 u84 84),Z678,Z678⟩,⟨Z1924,(R Z6208 u99 99),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7147,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4155 u84 84)⟩,⟨⟨Z938,(R (R Z5303 u86 86) u117 117),Z938,Z938⟩,⟨(R u121 Z2123 121),Z6572,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R (R Z7450 u28 28) u47 47),Z3355,Z3355⟩,Z4615⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4889 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨(R u62 Z2367 62),Z6813,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3675,Z7804,Z3675,Z3675⟩⟩,⟨⟨Z509,Z5045,Z509,Z509⟩,⟨Z1789,(R Z5984 u85 85),Z1789,Z1789⟩,⟨Z2681,Z6938,Z2681,Z2681⟩,Z3877⟩,⟨⟨(R u7 Z710 7),(R (R Z5188 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1957,Z6280,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z7200 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4322⟩,⟨⟨Z1030,Z5449,Z1030,Z1030⟩,⟨(R Z2185 u122 122),(R (R Z6644 u47 47) u99 99),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3415,(R Z7537 u116 116),Z3415,Z3415⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4778 u76 76) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5497,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2244,Z6723,Z2244,Z2244⟩,⟨Z3472,(R Z7624 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z306 7),(R Z4928 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1692 65),(R Z5743 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z6854 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,(R (R Z7846 u47 47) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z561,(R Z5096 u84 84),Z561,Z561⟩,⟨Z1835,(R Z6076 u99 99),Z1835,Z1835⟩,⟨(R u126 Z2815 126),(R Z7032 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4006 u76 76)⟩,⟨⟨(R Z779 u32 32),(R Z5248 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u71 Z2007 71),Z6384,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3192 62),(R Z7285 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1365 u28 28),(R (R Z5543 u93 93) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2261 48),(R Z6754 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3574,(R (R Z7739 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z415 65),(R Z4970 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1735,(R Z5794 u109 109),Z1735,Z1735⟩,⟨Z2586,Z6880,Z2586,Z2586⟩,Z3787⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z5132 u84 84),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1876,Z6148,Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z7074,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4082⟩,⟨⟨Z868,(R (R Z5273 u86 86) u117 117),Z868,Z868⟩,⟨(R u120 Z2062 120),(R (R Z6468 u85 85) u99 99),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3322,(R Z7370 u99 99),Z3322,Z3322⟩,Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z1427 96),(R (R Z5577 u93 93) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6786 u99 99),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3641,(R Z7762 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u90 Z472 90),(R Z5008 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1758,Z5886,Z1758,Z1758⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6899 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3859⟩,⟨⟨Z683,(R (R Z5157 u84 84) u109 109),Z683,Z683⟩,⟨Z1930,(R Z6228 u116 116),Z1930,Z1930⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7158,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4171 u84 84)⟩,⟨⟨Z958,(R Z5420 u93 93),Z958,Z958⟩,⟨Z2151,Z6588,Z2151,Z2151⟩,⟨Z3373,(R Z7461 u99 99),Z3373,Z3373⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4899 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u63 Z1571 63),Z5696,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2394 126),Z6817,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3696,(R Z7813 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z519,(R (R Z5058 u84 84) u86 86),Z519,Z519⟩,⟨Z1819,(R Z6004 u99 99),Z1819,Z1819⟩,⟨Z2722,Z6955,Z2722,Z2722⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R Z5212 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1965,Z6296,Z1965,Z1965⟩,⟨(R u121 Z3048 121),(R Z7220 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4335⟩,⟨⟨Z1049,Z5458,Z1049,Z1049⟩,⟨Z2189,(R Z6661 u47 47),Z2189,Z2189⟩,⟨Z3424,(R (R Z7564 u47 47) u116 116),Z3424,Z3424⟩,(R (R Z4756 u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27435 ok27435)
