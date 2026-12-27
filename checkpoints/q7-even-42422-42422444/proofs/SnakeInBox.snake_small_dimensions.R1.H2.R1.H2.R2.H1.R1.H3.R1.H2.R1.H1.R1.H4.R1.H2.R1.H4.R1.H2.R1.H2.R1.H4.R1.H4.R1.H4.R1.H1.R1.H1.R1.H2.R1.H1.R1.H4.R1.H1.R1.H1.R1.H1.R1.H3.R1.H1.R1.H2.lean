import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s16506 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119860995244116) (lf 155653) (lf 155653)) (node (lf 1613893) (lf 936856480001851424) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 981870486714056732)) (node (node (lf 1187975) (lf 16844587030) (lf 1187975) (lf 1187975)) (node (lf 132506252353681) (lf 999910174259494982) (lf 132506252353681) (lf 132506252353681)) (lf 3244301) (lf 1080958476085542956)) (node (node (lf 14765236364) (lf 15569436680) (lf 14765236364) (lf 14765236364)) (lf 53332690034775) (lf 3490133) (lf 983094)) (node (node (lf 24741897609229) (lf 4697800724) (lf 24741897609229) (lf 24741897609229)) (lf 132506789404901) (lf 1105974) (lf 1080973869248479296))) (node (node (node (lf 1597579) (lf 126458870415456) (lf 1597579) (lf 1597579)) (node (lf 47834058006599) (lf 999889283538534436) (lf 47834058006599) (lf 47834058006599)) (lf 8121147479) (lf 123155772080156)) (node (node (lf 3288604689) (lf 1130525563401519142) (lf 3288604689) (lf 3288604689)) (lf 14698569923) (lf 3195163) (lf 1035922479140831276)) (node (node (lf 2886000675) (lf 936839987327189000) (lf 2886000675) (lf 2886000675)) (lf 1843297) (lf 3457387) (lf 117653516058682)) (node (node (lf 7449468971) (lf 13959299092) (lf 7449468971) (lf 7449468971)) (lf 7584194605) (lf 14228217940) (lf 116555346772032))) (node (node (node (lf 73735) (lf 117655798104150) (lf 73735) (lf 73735)) (node (lf 99740291233317385788735498) (lf 8191291208715307974694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1711431637323710524) (lf 94566053412904)) (node (node (lf 1243039678521843730) (lf 14899126366) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 135254830145746) (lf 3244331) (lf 981879284820557868)) (node (node (lf 10773348921001831055364) (lf 114354578571272) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 7181492323) (lf 3375485) (lf 15033172026)) (node (node (lf 3959873587) (lf 11811553302) (lf 3959873587) (lf 3959873587)) (lf 16040902862) (lf 9329115242) (lf 123153356161088))) (node (node (node (lf 1155085) (lf 138000520839176) (lf 1155085) (lf 1155085)) (node (lf 7449862223) (lf 114362363281476) (lf 7449862223) (lf 7449862223)) (lf 3219847) (lf 15301640232)) (node (node (lf 8043492070650799079562) (lf 91262015406088) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 9224371956933029675162) (lf 3408193) (lf 123151745286198)) (node (node (lf 22542605918217) (lf 7231871351402665394188) (lf 22542605918217) (lf 22542605918217)) (lf 1062977070778040516) (lf 963856091224653852) (lf 119854821228602)) (node (node (lf 4094124061) (lf 936833390257684506) (lf 4094124061) (lf 4094124061)) (lf 141303419314353) (lf 85765799723036) (lf 963880279473832008)))) (node (node (node (node (lf 548875) (lf 14227947604) (lf 548875) (lf 548875)) (node (lf 55531042021381) (lf 122052099489824) (lf 55531042021381) (lf 55531042021381)) (lf 2056403) (lf 85769021030428)) (node (node (lf 1695883) (lf 16845586458) (lf 1695883) (lf 1695883)) (node (lf 8855446076609906933904) (lf 127558247759942) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260687) (lf 11543199788)) (node (node (lf 6375612447) (lf 96760244731912) (lf 6375612447) (lf 6375612447)) (lf 6510338079) (lf 3490139) (lf 116556286296118)) (node (node (lf 90673421238059478307602444) (lf 114354578259988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 131957033566408) (lf 109955995140103) (lf 14630469696))) (node (node (node (lf 7158066364012550996100) (lf 15301689444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 98531217821735768226848774) (lf 96768163708966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974903) (lf 131951865233436)) (node (node (lf 14026940557) (lf 1130514568553513002) (lf 14026940557) (lf 14026940557)) (lf 12544308438262509879364) (lf 3211553) (lf 109962706092076)) (node (node (lf 11208532131) (lf 936845484885409800) (lf 11208532131) (lf 11208532131)) (lf 1585320401457348640) (lf 3359091) (lf 7114063930)) (node (node (lf 35737416605737) (lf 127556502716436) (lf 35737416605737) (lf 35737416605737)) (lf 15906676909) (lf 15033524320) (lf 1008923970718318656))) (node (node (node (lf 1368199) (lf 1080983764853407834) (lf 1368199) (lf 1368199)) (node (lf 119860392116362) (lf 909820588183830570) (lf 119860392116362) (lf 119860392116362)) (lf 2105581) (lf 119852807700520)) (node (node (lf 10256632915856606773254) (lf 138002265882694) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1843415) (lf 3457325) (lf 1035922480349102124)) (node (node (lf 15369347237) (lf 999913472794427400) (lf 15369347237) (lf 15369347237)) (lf 15504007363) (lf 3506557) (lf 16107044922)) (node (node (lf 1466533) (lf 107756837699606) (lf 1466533) (lf 1466533)) (lf 1657386792527724592) (lf 85769960357916) (lf 131949449314368))) (node (node (node (lf 86321394720901) (lf 138002265882632) (lf 86321394720901) (lf 86321394720901)) (node (lf 14966972619) (lf 15570911306) (lf 14966972619) (lf 14966972619)) (lf 3326211) (lf 116556286296104)) (node (node (lf 1286173) (lf 4697784328) (lf 1286173) (lf 1286173)) (lf 6241869909) (lf 3162439) (lf 13422362678)) (node (node (lf 1400875) (lf 7231916387398939181068) (lf 1400875) (lf 1400875)) (lf 1892455) (lf 109960223064104) (lf 125351439925306)) (node (node (lf 35738221944865) (lf 792724797103849504) (lf 35738221944865) (lf 35738221944865)) (lf 8892402629997261095088) (lf 85769960472604) (lf 8855419050058031251528)))) (node (node (node (node (lf 1106053) (lf 14362165334) (lf 1106053) (lf 1106053)) (node (lf 125907571875973) (lf 747687702794911780) (lf 125907571875973) (lf 125907571875973)) (lf 1728691) (lf 8043681221830785957916)) (node (node (lf 927828394321723526) (lf 1130494776941264932) (lf 927828394321723526) (lf 927828394321723526)) (lf 6107619411) (lf 3195157) (lf 1035922479140782124)) (node (node (lf 14966579355) (lf 111055640723464) (lf 14966579355) (lf 14966579355)) (lf 123710025195735) (lf 3490145) (lf 119854821228598)) (node (node (lf 130303739076749) (lf 91264163037204) (lf 130303739076749) (lf 130303739076749)) (lf 13355938164705535475786) (lf 13422878792) (lf 868416))) (node (node (node (lf 2483101701) (lf 15436021862) (lf 2483101701) (lf 2483101701)) (node (lf 40136939708425) (lf 882796791127900198) (lf 40136939708425) (lf 40136939708425)) (lf 16577773782) (lf 981870487788011548)) (node (node (lf 3422724115) (lf 16845766704) (lf 3422724115) (lf 3422724115)) (lf 14832804037) (lf 3195173) (lf 123156845821996)) (node (node (lf 12013854883) (lf 13959299080) (lf 12013854883) (lf 12013854883)) (lf 15101321425) (lf 3408249) (lf 963880277192015930)) (node (node (lf 62126769446929) (lf 999913472794427412) (lf 62126769446929) (lf 62126769446929)) (lf 7584211047) (lf 1138808) (lf 1080981565829988416))) (node (node (node (lf 106507) (lf 123153356243040) (lf 106507) (lf 106507)) (node (lf 5436465223) (lf 130853695766576) (lf 5436465223) (lf 5436465223)) (lf 210014640652382) (lf 524328)) (node (node (lf 50029725442067) (lf 1130517869235929162) (lf 50029725442067) (lf 50029725442067)) (lf 1843401) (lf 3424567) (lf 475190)) (node (node (lf 30239724216359) (lf 882782497342128140) (lf 30239724216359) (lf 30239724216359)) (lf 13134604257418382426180) (lf 3408255) (lf 1080980466318344250)) (node (node (lf 1396180759362289686) (lf 122052099489814) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 132507192074417) (lf 7379472334386467536924) (lf 13422641224))) (node (node (node (lf 702640716170477700) (lf 1130494775330652172) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1712209) (lf 909834881834991684) (lf 1712209) (lf 1712209)) (lf 3547567) (lf 125351439925288)) (node (node (lf 15944730714125) (lf 2147663880) (lf 15944730714125) (lf 15944730714125)) (lf 6241820701) (lf 3424585) (lf 14227767350)) (node (node (lf 90068884478223274941366282) (lf 7674728317161321299980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13208400238163494748198) (lf 9060679720) (lf 131948912394298)) (node (node (lf 1597507) (lf 11811553312) (lf 1597507) (lf 1597507)) (lf 958547) (lf 954848888547131420) (lf 1008916275747618888)))) (node (node (node (node (lf 1204359) (lf 125358956118106) (lf 1204359) (lf 1204359)) (node (lf 8412670170696942895236) (lf 11006427172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 958549) (lf 900805695434719260)) (node (node (lf 5435957261) (lf 1130496976098770982) (lf 5435957261) (lf 5435957261)) (lf 14295916691) (lf 3162391) (lf 11543248940)) (node (node (lf 53330676293661) (lf 90164651393032) (lf 53330676293661) (lf 53330676293661)) (lf 1008928926708973726) (lf 3506533) (lf 8053932086)) (node (node (lf 3288719403) (lf 11811553300) (lf 3288719403) (lf 3288719403)) (lf 7584194667) (lf 109960223342664) (lf 981901273039798336))) (node (node (node (lf 11074117765) (lf 981901275053113428) (lf 11074117765) (lf 11074117765)) (node (lf 1477220814650114056) (lf 936839987327451174) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 2056411) (lf 8855464061865049227292)) (node (node (lf 12013756563) (lf 16845930564) (lf 12013756563) (lf 12013756563)) (lf 12618104422856248672326) (lf 3227943) (lf 131952938975276)) (node (node (lf 1351717) (lf 909834881834975240) (lf 1351717) (lf 1351717)) (lf 17248821457) (lf 3506553) (lf 109959216431162)) (node (node (lf 16107577516) (lf 90164651393046) (lf 16107577516) (lf 16107577516)) (lf 7449960527) (lf 1035947770123173978) (lf 119854821228608))) (node (node (node (lf 1155211) (lf 16844505096) (lf 1155211) (lf 1155211)) (node (lf 6375989323) (lf 936845484885590064) (lf 6375989323) (lf 6375989323)) (lf 17248944352) (lf 123151745286184)) (node (node (lf 87421711769747) (lf 138004280361054) (lf 87421711769747) (lf 87421711769747)) (lf 52232909840411) (lf 3473723) (lf 109955995140150)) (node (node (lf 11208507526) (lf 9395503116) (lf 11208507526) (lf 11208507526)) (lf 128108474425509) (lf 85770966892555) (lf 1080981565829988410)) (node (node (lf 1414163272302936090) (lf 84667093221402) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132507057856721) (lf 8486276978811053899804) (lf 8412670170690432434248))) (node (node (node (lf 253969) (lf 16845471756) (lf 253969) (lf 253969)) (node (lf 12396644407632502259728) (lf 7674755369545411149892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260681) (lf 94562295398444)) (node (node (lf 10537353356) (lf 180232) (lf 10537353356) (lf 10537353356)) (lf 15101305045) (lf 3211601) (lf 15301640246)) (node (node (lf 11476942986) (lf 127552744636428) (lf 11476942986) (lf 11476942986)) (lf 1071984270166999206) (lf 94567329103916) (lf 963880277192015936)) (node (node (lf 13624713411) (lf 13153894432) (lf 13624713411) (lf 13624713411)) (lf 811091) (lf 900805692213428252) (lf 1080973869248757832))))) (node (node (node (node (node (lf 548869) (lf 123159530176596) (lf 548869) (lf 548869)) (node (lf 46734143692867) (lf 127556502716448) (lf 46734143692867) (lf 46734143692867)) (lf 2023635) (lf 1008892084880932892)) (node (node (lf 1302673) (lf 2056214) (lf 1302673) (lf 1302673)) (node (lf 1080987069898670280) (lf 1071967769371164742) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3162383) (lf 94566053494828)) (node (node (lf 1302559) (lf 882790193923571720) (lf 1302559) (lf 1302559)) (lf 6510338139) (lf 3359063) (lf 963886874261880886)) (node (node (lf 26941055082509) (lf 114354578178068) (lf 26941055082509) (lf 26941055082509)) (lf 132506789404873) (lf 7113981963) (lf 109959216431168))) (node (node (node (lf 1335443) (lf 15033253984) (lf 1335443) (lf 1335443)) (node (lf 56630687899719) (lf 127554355249188) (lf 56630687899719) (lf 56630687899719)) (lf 8121147447) (lf 125354795368476)) (node (node (lf 5436088337) (lf 1130500274902138922) (lf 5436088337) (lf 5436088337)) (lf 14698569875) (lf 3244315) (lf 94565114052652)) (node (node (lf 3422871587) (lf 11811553288) (lf 3422871587) (lf 3422871587)) (lf 53332690051105) (lf 3285391) (lf 119852807749690)) (node (node (lf 7449468967) (lf 107756837699604) (lf 7449468967) (lf 7449468967)) (lf 7315693613) (lf 14362402902) (lf 1080980466318344256))) (node (node (node (lf 188423) (lf 1008926170412744794) (lf 188423) (lf 188423)) (node (lf 120410416439491) (lf 1044949473899970598) (lf 120410416439491) (lf 120410416439491)) (lf 2105595) (lf 3892756520)) (node (node (lf 1243039678052057092) (lf 16846143582) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 15101255893) (lf 3260715) (lf 1008900881645305900)) (node (node (lf 11611185315) (lf 122052099489800) (lf 11611185315) (lf 11611185315)) (lf 15504023779) (lf 3391869) (lf 15301640250)) (node (node (lf 3959840787) (lf 96761721258006) (lf 3959840787) (lf 3959840787)) (lf 1974385) (lf 85766202261532) (lf 126450951569472))) (node (node (node (lf 80999653353768227677749252) (lf 2056200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 14027448523) (lf 122058944790596) (lf 14027448523) (lf 14027448523)) (lf 3252619) (lf 868392)) (node (node (lf 981871590655615114) (lf 96760244633608) (lf 981871590655615114) (lf 981871590655615114)) (lf 9224362949183415074970) (lf 3440961) (lf 126450682822710)) (node (node (lf 26940786663433) (lf 747674508655378444) (lf 26940786663433) (lf 26940786663433)) (lf 1062977070778040484) (lf 1008892087498440732) (lf 1026943867054456890)) (node (node (lf 4362575917) (lf 747687700647411744) (lf 4362575917) (lf 4362575917)) (lf 132506789224625) (lf 85766202376220) (lf 8265123239698251857992)))) (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (node (lf 125907571876035) (lf 15569829920) (lf 125907571876035) (lf 125907571876035)) (lf 2056371) (lf 1080949679992602652)) (node (node (lf 1302663) (lf 138000520839200) (lf 1302663) (lf 1302663)) (node (lf 1080987069898621072) (lf 1071978764487606342) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3293455) (lf 954857684640153644)) (node (node (lf 2080595991) (lf 262152) (lf 2080595991) (lf 2080595991)) (lf 6376087639) (lf 3539291) (lf 1035945568885194806)) (node (node (lf 97318390292645) (lf 90164651393044) (lf 97318390292645) (lf 97318390292645)) (lf 61030211084331) (lf 109955995140107) (lf 15033172032))) (node (node (node (lf 1089541) (lf 131956697071716) (lf 1089541) (lf 1089541)) (node (lf 98531217821735768159698950) (lf 792724798580326438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798647) (lf 10469965852)) (node (node (lf 14027202705) (lf 1130517867088445482) (lf 14027202705) (lf 14027202705)) (lf 12544308438262509879316) (lf 3244321) (lf 116559775957036)) (node (node (lf 11476967587) (lf 13153894408) (lf 11476967587) (lf 11476967587)) (lf 1585320401323032608) (lf 3391859) (lf 8053588026)) (node (node (lf 62125695672361) (lf 114354578571284) (lf 62125695672361) (lf 62125695672361)) (lf 1957999) (lf 15301927012) (lf 1026938369496236096))) (node (node (node (lf 9740061023700435124228) (lf 119854821359706) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 981897982089117834) (lf 1071950177185087530) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105565) (lf 123151745237032)) (node (node (lf 10256777031044682629126) (lf 138002668585030) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1761481) (lf 3178801) (lf 1080958476622889004)) (node (node (lf 15369281669) (lf 127557308121096) (lf 15369281669) (lf 15369281669)) (lf 15504007331) (lf 3539325) (lf 983098)) (node (node (lf 1458340) (lf 936856480001851414) (lf 1458340) (lf 1458340)) (lf 132507192107241) (lf 774704901438930972) (lf 116561655005256))) (node (node (node (lf 95118293082253) (lf 138002668584968) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040714443) (lf 15570960464) (lf 16040714443) (lf 16040714443)) (lf 3350935) (lf 117655797940264)) (node (node (lf 18143888236565) (lf 114354578161672) (lf 18143888236565) (lf 18143888236565)) (lf 6241869853) (lf 3211591) (lf 1026930672914726966)) (node (node (lf 58827831877675) (lf 7674638245168773726220) (lf 58827831877675) (lf 58827831877675)) (lf 65428391780423) (lf 1105960) (lf 126450951569466)) (node (node (lf 175926223011888) (lf 882796790993436704) (lf 175926223011888) (lf 175926223011888)) (lf 9445818464107209818288) (lf 85766202408988) (lf 981894677983346760)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (node (lf 125908377182341) (lf 7674593222366639472676) (lf 125908377182341) (lf 125908377182341)) (lf 1126035161941164210) (lf 8265042150715703230492)) (node (node (lf 1187857) (lf 792723702222815268) (lf 1187857) (lf 1187857)) (lf 102157552558725185994768402) (lf 3227925) (lf 94565114003500)) (node (node (lf 14899470490) (lf 114354578259976) (lf 14899470490) (lf 14899470490)) (lf 123710025162959) (lf 3514795) (lf 123152416636982)) (node (node (lf 1062946280693907620) (lf 936839987327189012) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 13355938164705535475754) (lf 981894678989979720) (lf 16107044928))) (node (node (node (lf 4630585349) (lf 16107044970) (lf 4630585349) (lf 4630585349)) (node (lf 44535120453641) (lf 7674728331454972461094) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161204) (lf 981870488727535644)) (node (node (lf 1812127763) (lf 138000521019440) (lf 1812127763) (lf 1812127763)) (lf 120960574963908) (lf 3309861) (lf 125355869110316)) (node (node (lf 15235080355) (lf 14898937864) (lf 15235080355) (lf 15235080355)) (lf 17248821471) (lf 3424633) (lf 1008916274136809530)) (node (node (lf 91882494582086001678942224) (lf 127557308121108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7584211023) (lf 981902375571374166) (lf 117655797940288))) (node (node (node (lf 221195) (lf 1080987063925211232) (lf 221195) (lf 221195)) (node (lf 6376005711) (lf 882802288686039088) (lf 6376005711) (lf 6376005711)) (lf 25636552814) (lf 116553870213160)) (node (node (lf 50031738724379) (lf 1130525565817438282) (lf 50031738724379) (lf 50031738724379)) (lf 123159665344712) (lf 3522871) (lf 116553870164022)) (node (node (lf 56628540153895) (lf 936825693675896844) (lf 56628540153895) (lf 56628540153895)) (lf 13134604257418382426148) (lf 3441023) (lf 116556286296122)) (node (node (lf 11437512780695877238806) (lf 15569829910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 141303419363537) (lf 94568469331996) (lf 131954818023496))) (node (node (node (lf 774698310208405636) (lf 1130496974353940492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 53331750412361) (lf 999906875724578884) (lf 53331750412361) (lf 53331750412361)) (lf 3178761) (lf 8053932072)) (node (node (lf 18143888187405) (lf 90162369576968) (lf 18143888187405) (lf 18143888187405)) (lf 15101305051) (lf 3457353) (lf 14362001462)) (node (node (lf 90068884532267570048622602) (lf 1044942875085275148) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 128108608643239) (lf 8053391371) (lf 8053932090)) (node (node (lf 4765294659) (lf 882802288551657504) (lf 4765294659) (lf 4765294659)) (lf 958515) (lf 963856087936090140) (lf 1026930673317609544)))) (node (node (node (node (lf 1335431) (lf 14630600794) (lf 1335431) (lf 1335431)) (node (lf 1026937276495052932) (lf 882795691616272420) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023543) (lf 116558702215196)) (node (node (lf 2214731785) (lf 1130500274633703462) (lf 2214731785) (lf 2214731785)) (lf 14698602707) (lf 3211543) (lf 954857684640202796)) (node (node (lf 10625756950164884652048) (lf 11140382728) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1008928926708908190) (lf 3457383) (lf 109955995140154)) (node (node (lf 3288719399) (lf 882802288551657492) (lf 3288719399) (lf 3288719399)) (lf 7315742821) (lf 1080973870792310856) (lf 1008922871206674496))) (node (node (node (lf 13221601413) (lf 1026937271326900308) (lf 13221601413) (lf 13221601413)) (node (lf 14027399365) (lf 999890383050162214) (lf 14027399365) (lf 14027399365)) (lf 893021) (lf 1080949680529866780)) (node (node (lf 14161240211) (lf 2056262) (lf 14161240211) (lf 14161240211)) (lf 12618104419007622332438) (lf 3309863) (lf 11543707692)) (node (node (lf 55528357437477) (lf 999906875724562440) (lf 55528357437477) (lf 55528357437477)) (lf 1153045214564942032) (lf 3539321) (lf 14227767354)) (node (node (lf 131953275011216) (lf 936838887815544854) (lf 131953275011216) (lf 131953275011216)) (lf 131957436235982) (lf 1035947770391609434) (lf 1026943867054456896))) (node (node (node (lf 1269899) (lf 137999044263944) (lf 1269899) (lf 1269899)) (node (lf 7449731147) (lf 999895880608301104) (lf 7449731147) (lf 7449731147)) (lf 3162371) (lf 8053588008)) (node (node (lf 120407194837147) (lf 1130534363252768862) (lf 120407194837147) (lf 120407194837147)) (lf 12765570287955625000986) (lf 3522875) (lf 524342)) (node (node (lf 126455045701766) (lf 76970511826956) (lf 126455045701766) (lf 126455045701766)) (lf 125909316706469) (lf 9060024331) (lf 117655797940282)) (node (node (lf 1414162721943142426) (lf 747682205236772890) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 132507057856689) (lf 774704904928591900) (lf 954873079279550536))) (node (node (node (lf 385055) (lf 137998105100300) (lf 385055) (lf 385055)) (node (lf 12396716465226540187664) (lf 8191291225207982391364) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326217) (lf 11543167020)) (node (node (lf 14765236378) (lf 107756703105032) (lf 14765236378) (lf 14765236378)) (lf 15101304989) (lf 3342673) (lf 15435874358)) (node (node (lf 1417261) (lf 8191291194421656813580) (lf 1417261) (lf 1417261)) (lf 1108013067185963174) (lf 109955995058183) (lf 981894675969933376)) (node (node (lf 14161584323) (lf 573472) (lf 14161584323) (lf 14161584323)) (lf 679987) (lf 10469507100) (lf 109959216709704))))) (node (node (node (node (node (lf 155659) (lf 125358553464916) (lf 155659) (lf 155659)) (node (lf 55531042021443) (lf 111055641034784) (lf 55531042021443) (lf 55531042021443)) (lf 2023603) (lf 1026906483658850332)) (node (node (lf 1695889) (lf 137999044313114) (lf 1695889) (lf 1695889)) (node (lf 1008921229322158224) (lf 999913472794427462) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211535) (lf 94562295431212)) (node (node (lf 2214846491) (lf 90162369658888) (lf 2214846491) (lf 2214846491)) (lf 6510338135) (lf 3490135) (lf 1008922871206674486)) (node (node (lf 90673421238059478307651620) (lf 10334978068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 132506789388489) (lf 109960223064122) (lf 14227767360))) (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (node (lf 98530627489893313900199942) (lf 1071946878650204196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974951) (lf 126454307012636)) (node (node (lf 5436219409) (lf 16845717546) (lf 5436219409) (lf 5436219409)) (lf 1744981) (lf 3277083) (lf 1080958476085624876)) (node (node (lf 6644097059) (lf 882802288551657480) (lf 6644097059) (lf 6644097059)) (lf 53332689952801) (lf 3457393) (lf 123151745286202)) (node (node (lf 1450033) (lf 936856480001851412) (lf 1450033) (lf 1450033)) (lf 16175177957) (lf 14630871130) (lf 116556286296128))) (node (node (node (lf 319495) (lf 1035947768177016922) (lf 319495) (lf 319495)) (node (lf 113263322349706) (lf 96768432144426) (lf 113263322349706) (lf 113263322349706)) (lf 2056429) (lf 8053506088)) (node (node (lf 1243039678521843716) (lf 2056424) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 1761493) (lf 3309867) (lf 1008900882584829996)) (node (node (lf 15369281699) (lf 130849266253832) (lf 15369281699) (lf 15369281699)) (lf 15369789635) (lf 3416479) (lf 15435874362)) (node (node (lf 1466531) (lf 936845484885409814) (lf 1466531) (lf 1466531)) (lf 62129856716849) (lf 10469310492) (lf 126451891093568))) (node (node (node (lf 9887580933094851559428) (lf 138001863180296) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 14966989007) (lf 13959299142) (lf 14966989007) (lf 14966989007)) (lf 3285391) (lf 983080)) (node (node (lf 981870491076804746) (lf 163848) (lf 981870491076804746) (lf 981870491076804746)) (lf 1810525) (lf 3522881) (lf 7114063926)) (node (node (lf 26940786647049) (lf 7674593209172499939340) (lf 26940786647049) (lf 26940786647049)) (lf 1062975421309026468) (lf 85769960259591) (lf 1035951066443415610)) (node (node (lf 4362575901) (lf 792723697592205344) (lf 4362575901) (lf 4362575901)) (lf 141303419117745) (lf 10469425180) (lf 8412697192288196706376)))) (node (node (node (node (lf 548883) (lf 14228062292) (lf 548883) (lf 548883)) (node (lf 125908377182403) (lf 127557308121120) (lf 125908377182403) (lf 125908377182403)) (lf 1859795) (lf 85769960554524)) (node (node (lf 1695879) (lf 2056224) (lf 1695879) (lf 1695879)) (node (lf 5839167571) (lf 8191291228506517274698) (lf 5839167571) (lf 5839167571)) (lf 3326223) (lf 963864884029112364)) (node (node (lf 6375596059) (lf 107756703186952) (lf 6375596059) (lf 6375596059)) (lf 6376087631) (lf 3318163) (lf 117655797940278)) (node (node (lf 97318390292621) (lf 936838887815544852) (lf 97318390292621) (lf 97318390292621)) (lf 59930565173291) (lf 1105984) (lf 15301640256))) (node (node (node (lf 872488965) (lf 15301804132) (lf 872488965) (lf 872488965)) (node (lf 1646665) (lf 7674638259462424887334) (lf 1646665) (lf 1646665)) (lf 7986667575) (lf 954848890963263516)) (node (node (lf 1204243) (lf 1130525563669954602) (lf 1204243) (lf 1204243)) (lf 12544308438262509764628) (lf 3277089) (lf 117659287601196)) (node (node (lf 12013838499) (lf 573448) (lf 12013838499) (lf 12013838499)) (lf 15101321437) (lf 3252619) (lf 13422362682)) (node (node (lf 62126769446957) (lf 122052099489812) (lf 62126769446957) (lf 62126769446957)) (lf 62129856929895) (lf 15301640203) (lf 1035945568885194816))) (node (node (node (lf 9740205138888510980100) (lf 1026943867457142880) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1695823) (lf 111062486171696) (lf 1695823) (lf 1695823)) (lf 1941725) (lf 7114014760)) (node (node (lf 10256777044239291965446) (lf 16846225478) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1843413) (lf 3359031) (lf 4295442486)) (node (node (lf 1026915284114751620) (lf 127558247759880) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1876069) (lf 3359103) (lf 1008922871206674490)) (node (node (lf 30239992635415) (lf 127556502716438) (lf 30239992635415) (lf 30239992635415)) (lf 141303419363561) (lf 774704901707366428) (lf 123158724870216))) (node (node (node (lf 95118293049477) (lf 138003608223752) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040845519) (lf 130855843250256) (lf 16040845519) (lf 16040845519)) (lf 3449251) (lf 119853881704488)) (node (node (lf 18143888236557) (lf 15569420296) (lf 18143888236557) (lf 18143888236557)) (lf 6510321749) (lf 3227975) (lf 1080973869248479286)) (node (node (lf 58827831894059) (lf 9395814412) (lf 58827831894059) (lf 58827831894059)) (lf 61029808136231) (lf 117656804573224) (lf 1080990361923141690)) (node (node (lf 175926223011872) (lf 91264163037216) (lf 175926223011872) (lf 175926223011872)) (lf 9445818464106941382832) (lf 900805692213379100) (lf 8412724213885960978504)))) (node (node (node (node (lf 1335429) (lf 14362280022) (lf 1335429) (lf 1335429)) (node (lf 954873085387358340) (lf 792723699068698660) (lf 954873085387358340) (lf 954873085387358340)) (lf 991349) (lf 8412616103305648078876)) (node (node (lf 1140957193) (lf 16845668388) (lf 1140957193) (lf 1140957193)) (lf 14698586323) (lf 3277077) (lf 94566053527596)) (node (node (lf 53330676293663) (lf 122052099178504) (lf 53330676293663) (lf 53330676293663)) (lf 123710025162911) (lf 3391845) (lf 123153356161078)) (node (node (lf 1062944631225090188) (lf 1071947978161569812) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 13355929156955920744490) (lf 1008916276754251848) (lf 983104))) (node (node (node (lf 4630683653) (lf 983146) (lf 4630683653) (lf 4630683653)) (node (lf 44535120437257) (lf 8191237165519779430438) (lf 44535120437257) (lf 44535120437257)) (lf 206716307161204) (lf 1008892085552283676)) (node (node (lf 5570224147) (lf 1130514568956166192) (lf 5570224147) (lf 5570224147)) (lf 1761367) (lf 3162407) (lf 126455380754476)) (node (node (lf 12013887651) (lf 1900552) (lf 12013887651) (lf 12013887651)) (lf 141302345490641) (lf 3449251) (lf 1026930672914726970)) (node (node (lf 132503030833297) (lf 127558247759892) (lf 132503030833297) (lf 132503030833297)) (lf 7584210991) (lf 1008923973335646294) (lf 1008926169741606976))) (node (node (node (lf 352267) (lf 2056309) (lf 352267) (lf 352267)) (node (lf 7449747535) (lf 7674728336952530599984) (lf 7449747535) (lf 7449747535)) (lf 25636552798) (lf 117653516058664)) (node (node (lf 50031738740763) (lf 1130534361910591562) (lf 50031738740763) (lf 50031738740763)) (lf 1794139) (lf 3359035) (lf 119852807700534)) (node (node (lf 88858040197222780681601030) (lf 84671790792716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13134604257418382180388) (lf 3506559) (lf 1008923970718318650)) (node (node (lf 1414163272303001642) (lf 127557308121110) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 141303419363505) (lf 7822194192156302082076) (lf 13422755912))) (node (node (node (lf 774704907479523466) (lf 792710508083281932) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62128917192777) (lf 127556502732868) (lf 62128917192777) (lf 62128917192777)) (lf 3211529) (lf 131949449314344)) (node (node (lf 33537319477269) (lf 91262015422472) (lf 33537319477269) (lf 33537319477269)) (lf 14832853205) (lf 3195211) (lf 14630469686)) (node (node (lf 11544125578) (lf 936825693676290060) (lf 11544125578) (lf 11544125578)) (lf 131407277777063) (lf 9329115176) (lf 13422362688)) (node (node (lf 5570601027) (lf 96761721258016) (lf 5570601027) (lf 5570601027)) (lf 974931) (lf 85769020981276) (lf 8855464086054305038408)))) (node (node (node (node (lf 1597575) (lf 14630715482) (lf 1597575) (lf 1597575)) (node (lf 47833655337027) (lf 7674728330355460833316) (lf 47833655337027) (lf 47833655337027)) (lf 991351) (lf 117658213859356)) (node (node (lf 3288473609) (lf 16845684774) (lf 3288473609) (lf 3288473609)) (lf 14430134467) (lf 3227927) (lf 963864884029161516)) (node (node (lf 1335331) (lf 882796790993436680) (lf 1335331) (lf 1335331)) (lf 1008928926440472734) (lf 3359083) (lf 524346)) (node (node (lf 7449485359) (lf 96761721258004) (lf 7449485359) (lf 7449485359)) (lf 7315742765) (lf 109960223457352) (lf 1026937269984591936))) (node (node (node (lf 13221798021) (lf 1080980466318524500) (lf 13221798021) (lf 13221798021)) (node (lf 1663051) (lf 127554489466918) (lf 1663051) (lf 1663051)) (lf 892989) (lf 11543085096)) (node (node (lf 1243008891726479364) (lf 16845979722) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 14967038163) (lf 3457321) (lf 954857686116761644)) (node (node (lf 10773096719422698307588) (lf 127556502716424) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6913040483) (lf 3187075) (lf 14362001466)) (node (node (lf 16107577488) (lf 91264163037206) (lf 16107577488) (lf 16107577488)) (lf 16108085478) (lf 119856096428122) (lf 1035951066443415616))) (node (node (node (lf 1400971) (lf 16844587016) (lf 1400971) (lf 1400971)) (node (lf 6375989319) (lf 127555160555568) (lf 6375989319) (lf 6375989319)) (lf 3187075) (lf 14227767336)) (node (node (lf 120407060603027) (lf 1476558856) (lf 120407060603027) (lf 120407060603027)) (lf 122610245001371) (lf 3350935) (lf 116553870213174)) (node (node (lf 15436406918) (lf 936825693675978764) (lf 15436406918) (lf 15436406918)) (lf 128108474179749) (lf 10470121500) (lf 1008926169741606970)) (node (node (lf 4362575931) (lf 882790194058133530) (lf 4362575931) (lf 4362575931)) (lf 132507057660081) (lf 8855211860285916020764) (lf 8855392028460266979400))) (node (node (node (lf 81605370723245044590002182) (lf 2056212) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12396716473473078771728) (lf 1044949475913236548) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3178765) (lf 1008900880973873196)) (node (node (lf 120956816408716) (lf 4697800712) (lf 120956816408716) (lf 120956816408716)) (lf 14832803997) (lf 3342675) (lf 868406)) (node (node (lf 26941055131685) (lf 1044949472155140108) (lf 26941055131685) (lf 26941055131685)) (lf 1108016365787996326) (lf 109960223064118) (lf 1008916274136809536)) (node (node (lf 15235326147) (lf 13959299104) (lf 15235326147) (lf 15235326147)) (lf 13651122103079349665842) (lf 954848888547180572) (lf 1080973869785677896))))) (node (node (node (node (node (lf 286731) (lf 126458065109076) (lf 286731) (lf 286731)) (node (lf 55531042054213) (lf 114354578571296) (lf 55531042054213) (lf 55531042054213)) (lf 2056419) (lf 1035913683047809052)) (node (node (lf 1302667) (lf 1130496975293464602) (lf 1302667) (lf 1302667)) (node (lf 1080978823360086160) (lf 1071971067906097222) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3244303) (lf 900814488306401324)) (node (node (lf 2214846487) (lf 91262015504392) (lf 2214846487) (lf 2214846487)) (lf 6510338127) (lf 3391835) (lf 1080980466318344246)) (node (node (lf 90673421238057828838834188) (lf 262164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 131957033582792) (lf 9329115194) (lf 14362001472))) (node (node (node (lf 1597603) (lf 15033368672) (lf 1597603) (lf 1597603)) (node (lf 98531217785703672605851654) (lf 1044949473765752868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974935) (lf 10469851164)) (node (node (lf 11879456909) (lf 138000118366250) (lf 11879456909) (lf 11879456909)) (lf 51132995625029) (lf 3178785) (lf 94566053576748)) (node (node (lf 3422904355) (lf 96761721257992) (lf 3422904355) (lf 3422904355)) (lf 1585320401457348688) (lf 3482023) (lf 126450682822714)) (node (node (lf 35737416622121) (lf 999906875724562452) (lf 35737416622121) (lf 35737416622121)) (lf 16175177901) (lf 15033491552) (lf 981902372551442496))) (node (node (node (lf 581639) (lf 8855473103149164445786) (lf 581639) (lf 581639)) (node (lf 119860593516682) (lf 15570649130) (lf 119860593516682) (lf 119860593516682)) (lf 2056413) (lf 116553870164008)) (node (node (lf 47832446984211) (lf 16846274670) (lf 47832446984211) (lf 47832446984211)) (lf 15101255881) (lf 3391789) (lf 1026915280154820652)) (node (node (lf 11611185285) (lf 936859778536783880) (lf 11611185285) (lf 11611185285)) (lf 15369789603) (lf 3441021) (lf 868410)) (node (node (lf 1466515) (lf 13959299094) (lf 1466515) (lf 1466515)) (lf 1657386792662171696) (lf 1080949679992406044) (lf 8053932096))) (node (node (node (lf 9887652990688889487364) (lf 16844898312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040730831) (lf 114362765934666) (lf 16040730831) (lf 16040730831)) (lf 3318163) (lf 116555346772008)) (node (node (lf 981871590588432522) (lf 107756703088648) (lf 981871590588432522) (lf 981871590588432522)) (lf 6510321755) (lf 3547567) (lf 8053588022)) (node (node (lf 1333091880732508196) (lf 765688907164893196) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1062977070777794724) (lf 85770967646236) (lf 123152416636986)) (node (node (lf 4094009373) (lf 936838887815544864) (lf 4094009373) (lf 4094009373)) (lf 9445818464107210014928) (lf 954848888547098652) (lf 981894677043822664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125358687682646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125908377215173) (lf 91270471270436) (lf 125908377215173) (lf 125908377215173)) (lf 1859763) (lf 109961632350236)) (node (node (lf 1695903) (lf 138002668584992) (lf 1695903) (lf 1695903)) (lf 6107603027) (lf 3178773) (lf 1008900880973905964)) (node (node (lf 6375596055) (lf 4697882632) (lf 6375596055) (lf 6375596055)) (lf 6376087583) (lf 3440993) (lf 1008926169741606966)) (node (node (lf 97318390243469) (lf 882796790993436692) (lf 97318390243469) (lf 97318390243469)) (lf 61030076604459) (lf 9329115200) (lf 15435874368))) (node (node (node (lf 1409359877) (lf 15435907174) (lf 1409359877) (lf 1409359877)) (node (lf 44535120453701) (lf 114360350015526) (lf 44535120453701) (lf 44535120453701)) (lf 16577781975) (lf 963856090218020892)) (node (node (lf 1543675923) (lf 11812118576) (lf 1543675923) (lf 1543675923)) (lf 14295916741) (lf 3178789) (lf 119858310889516)) (node (node (lf 11476983971) (lf 13556596744) (lf 11476983971) (lf 11476983971)) (lf 123710025212113) (lf 3375481) (lf 954873077803057210)) (node (node (lf 62126769446953) (lf 15569829908) (lf 62126769446953) (lf 62126769446953)) (lf 7584211051) (lf 1106040) (lf 117654858416192))) (node (node (node (lf 79791760605864921497911300) (lf 1035951067651424352) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 5436465227) (lf 114361021104176) (lf 5436465227) (lf 5436465227)) (lf 140754267504860) (lf 8053538856)) (node (node (lf 1269787) (lf 138004682096710) (lf 1269787) (lf 1269787)) (lf 1745097) (lf 3408183) (lf 109955995090998)) (node (node (lf 30239321546787) (lf 9395404812) (lf 30239321546787) (lf 30239321546787)) (lf 59930162520133) (lf 3383707) (lf 1026937269984591930)) (node (node (lf 1396180759362289702) (lf 114354578571286) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 132507192074449) (lf 774704902110019612) (lf 125357748158536))) (node (node (node (lf 6346382602072256233604) (lf 1130493675819008012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071978771065200842) (lf 15973810286) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3482023) (lf 123153356161064)) (node (node (lf 51129505521691) (lf 130849265844232) (lf 51129505521691) (lf 51129505521691)) (lf 6510321693) (lf 3260743) (lf 109959216431158)) (node (node (lf 58827831861283) (lf 882782497476739084) (lf 58827831861283) (lf 58827831861283)) (lf 13208400242012121219110) (lf 123154362794024) (lf 126451891093562)) (node (node (lf 1441187618913386528) (lf 936839987327189024) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 9445818463007429755056) (lf 10469457948) (lf 1008916274808094792)))) (node (node (node (node (lf 1597573) (lf 123159932829786) (lf 1597573) (lf 1597573)) (node (lf 1026930679425286276) (lf 7674638258362913259556) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 958565) (lf 8855337961075482624028)) (node (node (lf 2214731789) (lf 1130514568150859812) (lf 2214731789) (lf 2214731789)) (lf 14295916739) (lf 3293461) (lf 900814488306450476)) (node (node (lf 35736342732817) (lf 15569518600) (lf 35736342732817) (lf 35736342732817)) (lf 1008928926708973774) (lf 3424613) (lf 126451891093558)) (node (node (lf 1062946280693858444) (lf 93463186325524) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1941613) (lf 1026930675263766600) (lf 963886874261880896))) (node (node (node (lf 4630814725) (lf 16107110512) (lf 4630814725) (lf 4630814725)) (node (lf 1477224663142154308) (lf 909818389160575014) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 206716307161204) (lf 1026906484061798428)) (node (node (lf 5570256915) (lf 1130517867491098672) (lf 5570256915) (lf 5570256915)) (lf 52232641372183) (lf 3211559) (lf 11543593004)) (node (node (lf 15235113123) (lf 15972810760) (lf 15235113123) (lf 15235113123)) (lf 15101305041) (lf 3473785) (lf 109958276907066)) (node (node (lf 11879678096) (lf 114354578259990) (lf 11879678096) (lf 11879678096)) (lf 7449960551) (lf 1080981567373705302) (lf 119853881704512))) (node (node (node (lf 614411) (lf 16844488712) (lf 614411) (lf 614411)) (node (lf 5302214727) (lf 909823886718713904) (lf 5302214727) (lf 5302214727)) (lf 17248952545) (lf 119852807749672)) (node (node (lf 85232590831888008332066826) (lf 138004280246352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 51133398278171) (lf 3391803) (lf 8053538870)) (node (node (lf 88859811084653856798556166) (lf 693631313126834188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128108474425541) (lf 3539327) (lf 117654858416186)) (node (node (lf 1414163272303001626) (lf 10335027226) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 132507191877809) (lf 8412490002516081475612) (lf 8265096218100487585864))) (node (node (node (lf 774704907278172292) (lf 1130500272888872972) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 53331750363153) (lf 1071964470836248644) (lf 53331750363153) (lf 53331750363153)) (lf 3227913) (lf 94561892745260)) (node (node (lf 121506572230797) (lf 96760244649992) (lf 121506572230797) (lf 121506572230797)) (lf 14832853149) (lf 3178833) (lf 15033172022)) (node (node (lf 94569476931722) (lf 999876089399001100) (lf 94569476931722) (lf 94569476931722)) (lf 1108016365787996386) (lf 900814492534374444) (lf 954873077803057216)) (node (node (lf 5033746499) (lf 936845484885409824) (lf 5033746499) (lf 5033746499)) (lf 974899) (lf 85769960505372) (lf 1026930674257133640)))) (node (node (node (node (lf 1335435) (lf 125359358771296) (lf 1335435) (lf 1335435)) (node (lf 56629748359235) (lf 909817289648947236) (lf 56629748359235) (lf 56629748359235)) (lf 8121147495) (lf 119857237147676)) (node (node (lf 5435957257) (lf 1130514568285077542) (lf 5435957257) (lf 5435957257)) (lf 14430134419) (lf 3277079) (lf 1008900880973955116)) (node (node (lf 2617548835) (lf 91264163037192) (lf 2617548835) (lf 2617548835)) (lf 1004422578034032798) (lf 3391851) (lf 116553870213178)) (node (node (lf 3154468903) (lf 573460) (lf 3154468903) (lf 3154468903)) (lf 7584194661) (lf 14228185172) (lf 1035944469373550656))) (node (node (node (lf 1105927) (lf 981902373625217110) (lf 1105927) (lf 1105927)) (node (lf 12175256455500754599946) (lf 1071947978161831974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 761917) (lf 94565113888808)) (node (node (lf 10182981046450943836164) (lf 16846028880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16577716439) (lf 3195179) (lf 8855392013067104190508)) (node (node (lf 88255274378863047984037892) (lf 111055641034760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7181475939) (lf 3219847) (lf 14630469690)) (node (node (lf 1466419) (lf 936839987327189014) (lf 1466419) (lf 1466419)) (lf 16108085454) (lf 123154362990688) (lf 123152416636992))) (node (node (node (lf 1663115) (lf 138000118136840) (lf 1663115) (lf 1663115)) (node (lf 7449731143) (lf 1044949474571059248) (lf 7449731143) (lf 7449731143)) (lf 3195139) (lf 15033172008)) (node (node (lf 711654513434574986) (lf 2147647496) (lf 711654513434574986) (lf 711654513434574986)) (lf 9224371956933029675210) (lf 3375425) (lf 119852807749686)) (node (node (lf 26940786663461) (lf 7674584201973245181964) (lf 26940786663461) (lf 26940786663461)) (lf 130307497435301) (lf 954848891969896476) (lf 119853881704506)) (node (node (lf 4094124077) (lf 7674728324857902694426) (lf 4094124077) (lf 4094124077)) (lf 141303419314385) (lf 774704905868115996) (lf 963880278534307912))) (node (node (node (lf 1187979) (lf 137999044263958) (lf 1187979) (lf 1187979)) (node (lf 101553901350691461298454544) (lf 936859778536783942) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195149) (lf 94565113970732)) (node (node (lf 120956816408716) (lf 114354578178056) (lf 120956816408716) (lf 120956816408716)) (lf 1826911) (lf 3391829) (lf 16107044918)) (node (node (lf 59926672416811) (lf 107756703105044) (lf 59926672416811) (lf 59926672416811)) (lf 1108016365720846502) (lf 109955995058187) (lf 1026930672914726976)) (node (node (lf 1017928978064244931) (lf 107756837699616) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 2056439) (lf 963856087936139292) (lf 117661971955796))))))
set_option maxRecDepth 524288 in
private def p16506 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10e4185822503e2092243bc8a515c610e402f8b02891b21dc24688b680cf00b40334b0382f2009c1244b01849e01040fb8233044d2bfe03e84830a7a2bfa43bc09d012a21da027c04f00f92bfe27b827a95f7058c23348cb9196230a572c01d0121232e21c88cb15c70b6445e4ad795d622f246dc267080e0ffc02e8ad7077e0f041e7837a9197017c1358246809f121c578804e91670efc45983d71195234e45281a1118d22e612588d303f222e246cc041019509061c7824091a7121c29684ed03e2009c02082311606089a19ac3250669232657688c888d711ac467825711a9233656188a4914f120c03e4879893e2292295c8c70346227223bc09b1119119e23381568057220c015888c8223151429583fc82070f8c0de408780820584018804a8057044422380fb114e044444480b30226026c0818041087200ac02684730a7a126406582b5062e0c8423b402b8106021c015802d00e221e223bc1111112026c0818041009a11dc29684ab11a6046a453c22d114e22fc08888890166044c04d8103011e020c02088cd0196126429e84a711a6046c190828491a703ac43e48cd88720ad41988316915b0cc445f48a7846622ea450c2b506420c5a24fc1991161044624f811115ca228456188ad019e049c047808b010e10e40ac88d9004e2c0412588db071e234a24fcae5113a023c0438439093e096412e82471191127e44188a709de148c24f8afe914f229c047808b010e10e40ac802715f5229e5618883019e049c0458041119a0e3c0ae836915c6229a466c883011601040ae836915c6233c58088cc96070da40ad4b01811e0dd41e04ae59602220a445c09b15ca222a580cb031602058c4584b0396062c02565c26115952c0e067812702c22254462818b114a023c0418087087206f41e888c7071e091c45e4b0180822204446809b009611cc29e849915ff04444618103008221f405780cb056e22ea569c49d09452b36007807d15a6117a262c50d0989062e095818a831b01640c68174866b01f413f83350905124624880bc9587017456b44bd814e06da0c5c05d031605da0b3c58302ce12f429b4583882a160a0f7c1e3035207ba54bc1dd03d521562228179032921062a884d78a8a135a261c52309851ebe053818f036d138e57e84e288c7118c27d475f8272072a21ac4350eaf110429885450a8512f629384bc8cc701f4566804c8a9b0f5c1df450785160ca2093c439024e1d7c42a87730b0614bc2a7854d15860c2c181875705921d9a093c1270a0e1b922c1c41d0869141e093885508521f1c28382ff0a672b0c57f854c8a0f10e43db88c306160c0c3d782c90f7d13562a881c38a8a141a093c1dd10aa049c0e081d709aa136c2a784e70a5e155c54b81c2886f06bc0f541c3958210e4425830b060621041648850824f160c331888310aa077438c841d1602075c0ec812703862c0c27185350a6610da581c04303d607b40d481a7020e05c406484c1893a1302580c41d10aa135457fc54f0a5e10d257ec5350a65122e245807c89ff151427f4afb849622f257cc427060a1152442caed11792206017887c90b707040eb4491892214fc23a43198632216a43fc88510fe04144404af782e201f456984be95eb14b425c4af389562bc6296847695bf01140b18ade95df153c26a4aed88722bae02f824695cb028404e885c910b041c085888495bf00bc0254add913e0db446444cb8a7e11fa0d9c4cb03652aa61fe8441155214a2455c45508822aa42a644b780aa01140908ae702e212dc29f84be910f0114573485f875e1daa246c26315c911ae12d825f1191118e03e846b09191176243807c80072b740ce843915be221c45388ab10be097c1e288470eda035403e8483090e1174231847309da000c0274ae98a5a13b2573c12102ad2b9602c8439048d2b8e0fb82b704552b86011817888cb119403e449d8a5a1272244c49d0a5a121a232c4650911000e001822695bf014c02a888695bb029404e886a95b714f424c430180860c0256cc04b00fa2b36566847295af04bc0bc446588ca127c06444b58a7a12d256ac53d09d12b4e29f84848943129c08d40e38872016c0714461810606da180c0b300fa120c242848708ba118423184a70942127408d80d70602032a568c0bd09522b3e29f84908a3f154425dc5450a3d119e25d807d08ce122a265c07d09962b3629e8482959709744674ac9809204a40ac4525809204a40ad446f88de1492563c41d153b114c54e8432958b10e454fc05b01cd134e20e8a9e88e311c42694131826204cc2094ac3883a115255ecabd09a911b6299846d09c607aa560c42908a92afe0f681d109be13362a784cc957b153c2974abb88da13440e845038a9e140a1e5c3cb089d143e2198327051714cc29a850e85070a0c042828a957310a40e74ab788320a341544ab58026009410a4ab38a46127a558c089011a00a228bc4410a2e14d42a34aaf84f221a627483358a7a13da197c335065e113a18cc86905b221b218bc319011e0c5a556c44103d6150c2a284e09557052c0a280289553153c2a04aa7882a10d41a98aa58a6214562a2851495470b9c16d4aa1817603ea54fc43508a62a762978a9b8a9e153254cc415152f108c21b4a95852e0a640144a93874206b41e44a91838207740ea4433882a10ca547c275104d) (q (ReplayFast.packedGroup 6 0x234c0b68229116107c6138816d0886111412a83eb0006101c1ff81f081130f140444255809e08cc138816d000610e4221844507560efc1e083ef07060e043f287eb082e134a068c16d1161013e138816d000610e42218445009e2b0c06883eb116209541bb88c7114a09a41e288bd071e212212ac16d009e2b0c06888b111a608a61198053008201f4241853d09ee231c1e2827a81a309b41bb826b04da08cc0b68053008208a424f807d0906034429e836909ee0ef41e1827f1186121c29684ed0466010445e81f7060a0892114c8cd009f09c40b68003080e0ffc2218445009e0fac0f8c37f118e02241e288b0811310e442483b7108d013e1368377011208cc0b68053008207c445281790256227445888950336058c018804e83e309ac119816d00a6010424f807d0906034429e836909ee0ef41e1827a82db000c0158439034a07c4024816d049a05d412a88b3118e096c11480ab01220ee42de425582ea093412b822915ca1534235422995da23420bac24d04a2093c464416d84f222ec0b681f11586000c029802b008205d41eb822882eb05b40f88ac30006014c015804102ea08a6469807d090a14fc27a88a5117e231c5728241117905d613388be82db09e445d822903e22b0c0018053008205b40ba88d300fa121429f84f5114a231c120888482eb230c119802b008210e418f831b056a0c840ba416d845207c456180490006014c020843902da234c03e84850a7e13d445288c7048222f402f88b882db08cc11481f11586000c0298041077e0f0c44682ff02da0cd2120c1f7048108a645d827903e22b0c12a88d30006014c020807d0452121429f84f5118609a445e81f7047d08a611982550006014c020807d090e14b427688c705fe10e41ff84090582220c15b883f076e08a212ac26d06ee095445d4377821a230a0b6c271088e110c192833b02d90956135826d111a09c40f88ac30006014c020844708860cec12a807d02da0c94461416d88721d74421816d114909560f8804901a20da40ae40d1890e14b427680d083e307c445f80ab000600ac12a854d1176231c44e8439080e0ffc1b6837f0b7216ec048425583e222fc44e80030872101c1ff826711760dfc463836d108a0ebc42383e3118907c60f8824d04a2095425788ce83e3227423e8003005610e41bb831f063612bc15a8321118e22ec21c840707fe08cc0f8836d06fe13a4422853d075e13dc13f43778006014c13682691176231c45e836d03ee0ddc58044898a7e13d20f8c041046607c223fc1b5012111f645d800300a6010421c840707fe0944119847d095e14ac1bf88c3113a231c086836d00fa21142418487075e14f429684f709da09fc18281f1844a08a40f881f702e62b7446a447d846609440018053008210e420383ff11862274086847d118e14ac1bf836d00fa21142418487075e14f429684f709da09fc182822888fb0944001805304d622f40fb837716020da41de83d111890dde275853f09ea08fa001c47700050dae03e84890195000e00188ba831b0cc41f74003831a123421c802b000622b418d4279819e21fa0c6c00315da22f40208003091a10e4015831f056a0c6c190823304a207dc557822482eb09441df83c1078603561b480d482e710e409ec05f04950356114886904fd000e45d848d04ca22fc246826d118e09a4132824d00a6010422184450466000c0d0813d07d622f4458838f078a1dc406a8afe827b123413488bd027a123413688c7000606841198265010a0bfc0298443088a0e3c39b81730ed60dac1d8877107ce0e143b48773082e14ca0b9c2330e6e101c1ff836906ee2c041c184eb037614fc0bd84bf02e504f62468269117a0934029848d04da231c00181a10082035403e84870a5a13b4241853d09ee08cc21c81f708f9034658088bc80072334246826d04ca110c22280d107d608cc4638269049a0224067840707fe0dfc001817502f604f406a818d06da21dc44d418d90be1db209ec18d00a6010409e88b5113e058c1e281b2831b06740d1889a80070104451889902c60db400140d1919a123413688c7080e0ffc1bf80d10e8e0edc3a240d1891a093402980d501a611fc13c80d1031a2292068c48d04da231c134824d10e60344438447f891a09b44638269049a22a444f80d18346034213cc02d03ee0194240847f0a5a14fc27684f904f112be20383ff095d0f5e1df83d707a2235a257c3bf07820f441bd4279808210e41198225114209e223ecb01044a0ad418b8321076209fa09ec053008201f423e889b00ba120c29e84af02ea05e40bd811d025622440188165027911f60fb805d008201f4243852d09da00ac21c836d160208ac15a831f04ca05e445b811d15f5034602e8053008201f40c5818d02ea05e40bd811d01a2120c29e847d00a6019c43d40d180a6010403e84850a7e117c241853d08fa21bc0188897113e21c40fb80d0912f01041b6816108cd21be242853f08be120c29e847d00a6010444b886f03ee00b4068c0d100c5232e132831e90ef110c2228271078a0fac1db8770891b123446140d181a2003a246cae3005621dc04d809d013e1234572888e90ef21dc46588c703422b8c565810d00a6010403e84870a5a22ec276805f08722c0c45f824784c6091a572c05f0872098c0558ae504952c0e020823300be) (ReplayFast.packedGroup 6 0x198e04680810cc51f960858abe8ee302141e043ed826205621f4c3e908920fb2256c10b016603ac256476d89c6160a3b5c0cf03ad1d761038351867e0d423abc20707f108460e381ca8417082c10880288e6f0e8c0f1813b03520622336c3b706dd10d620a82ef0869150617684190a81198e1e782888be3108421a45bd888a0aa22ddc3a5089d15060e085408a030cd428045918b220dda1e2c05900ba0ea41e240ff80b2016c17e80fe8b730cfc1a9454780be016c17a829504950f160a4819487270d041ce816b078a0e4a2a0c1df0a8115162a285468a9f108c2a745458a8a261c07889588b572aec2a945478a8e275a2c8c46b10b5153e0e8843308e311c429d454d888a14e454c454b86060b6a07ec05900b60bec07e4549882a10d22a3c98501e625522a2c0eb01da253a097c12f02b5150e01d80728a830e740b582e315de075229fc135026e104a245c0550332122a13cc045023e09e229ec42508a514d61aa8533954a10ca296c591040e16aa295c4151532078c3ab43c7878e14a623785368a4f135416d4523833606744ca436988d20da2290c2f701fd02e605c8a9e8a3b09ec23a436b80860daa28dc03d0051144e053807289d313a454c45118be2079438f450d851a0aaa284ca9b15f10a6e14d82548a0b00ec0fc82148a0314c42c1439587360e521fcc4ff0a2a0d441fc82a889fb05240e544fb870a0d8227bc40d06c60d8401e81fb042913d617f825489e7115c22744f1888a13b629c843289d7107421984e98a5e2a6c22a44e7868e0d1401443c5878a0b8a272c295048d138e27181ec872b015c02a833f0729001e22e800702ad137601d807089b7248c0ce8936844f0bec08040d5806608c411380d50099134e19c844e89a31344129825d14fd13465468251150111ee02c80fe87cb0bf422741038156040a016c02d046a0f921dec47b077a09fa261c3e1089d128656d84a087cb130c02643dd87ca0f7422744c9802201c2240c4830901131e579811a896712cc05e44c388ea132c03244bf8392104a25cc3df07b2113a25bc027042d12ce56d848e896311f425044af95a2046a256c0cb15a6035a252c35d0431127e054807289330ddc23b81ec83fb07f40fd8412832300e40c8807280df05ec037430181d201c2086c10d0601119e02284668193041c0644495820e2362033c05100cd124e0cf84b68633000c18c404b8082012a026c04100990556022815482e301540b840d780a6035a113c047044d018e02880628457011c1154157808a055a065c0430195033602180cc847f015c11f406580a20192156c41905590aae20c82aa855310641544355882e0d521a8c41706a10d4e20b8352891b14d427844878a6a134219ac545066912162a284c6890714b4249447d8a7a229a13cc53d04f111de27384e488d7139c26d44698a26144222fc5130a11116e2898504888b144c28044418a4e14821fec5270a350f5e29384f285bf153c16f43c58a9e1472149c4dd05250ef626e84fa8777143425943b98a4612b213dc53f04f50e0e29f84b086ef152c22043698a92110219ac54308810b8e2a0844085c3151c22042df8a520ff2149c4fd0525003e234800e84f7117c007427988b6003a133c2fd01f501de02c807680e70164039415980920562122c05f0489092602f824882b701240ad415d809205720bbc05d02ed095621c82e0849710e4171424788720b7a038c05900e101be02c806e80eb016403a40e180b6038206fc05b01bd039602d80e482f301740bc4241800621b2114c00310d50896001886683e3000c43241b3800621820bac00310b105b60018856824f1164227411d8a4e1322073c09d15bd02b602c80ac81c70d7410b40d189861292064c0af019102b60bd80728113000c431407d80062174051886a8057148c24a4003800600ac21c888900b6039c012807d049222f203ec003111210e402d802b01ce0064011807d02b2227203ec88300fa041c446407d811222c40018883111210e402d802b01ce21f44458adf08e614f424c84830336015c056804100fa032c1268259056a0c7c46140898006049c0158041087203444448883118e016c0738881004a022402a81a1071e22f412588bb049a098c1348175117e230c119810f0cc50346001802b088e10e40688175111222fc02d80e301ce00640b6888311020104126826b04da22f446188bb03ee04720b6c16d012105d604d809f111d05b60538100823b08cc15b804d044a035656a847281a3099c2a64089800600ac21c8889114a016c57080e6800711dc001404f82d619b2001c8bb0006093421c825715ad000e45d80d501a2013c13c8053008205b40448ac310f201f4242853f09ea000c21c88bf118e090445e805f048d0356466808881a3013c04488bf04ce0f041ba88c4811322ec13c805300820224295807d090e14b425c80d101aa2274463816306da2b9a06ac3ff0112101c1bf852b04f203440018053008210e444e88a5118e058c02e836d108a119c08e83af02ee05ec0d9408984f20354044816d093e0344029804100fa2274243852d0972099c020816315ce0da41dd83cf1189035604488db1149022645f804f82ea22ec138816d0886111412a83eb009e08cc001802b008210e445881f106ee231c18f831b078a022415a832101a907c612a81f11586))) (q (q (ReplayFast.packedGroup 6 0x10cc25584a70a5e2bc424e847d0a06012c15d80c902a208940248a31147a13bc0dd4289820e02bc04d802f08e611d423c8adb159e0ee424a80bf02360ad4152832105a505ce00080e901e605cc4b6427b859a0b242af85610ace0a3421082b908b613b211bc0650ac5002600481070212274419880f0801308b4046808100120a12101c1a3033e292a091c37d10c603360b08a1480130a240048225045a0cdc1ad4009925a000401784a9099609c4024803f044e03342ac82cd0592157c2b0856708320a3421084330a6e14bc1eb8503046e0aec10180af001209ec0918962863302040db4289864224b404d811b019b022c074801900020c6406680e105e603cc11683df12f20cc414443df844a134a18cc0e902e702042644065864a019a004c0f3012e0192002c01d00220be410a4001801200040b9831911d208b447688dd11be0adc002431988c6000418c4173800205cc474435b86720234040835b050d05ce00482ff08c600041ef8173045a0a2447642bd845a02340408287074a0af21efc33706310de647d822f11fd0af611682bc82e7118c000800902e6113c19c831990d623aa0b9c2ff011a022c00e801908120ffc21c817502e62b1416082b7063216ca144c449089a0a2419d425d845a05d447d822f11fe240419b83390512113a000c3df0002097419c833706f109760468001010208b4142400184ba08d400089aa8903131c02543df84ba08d4000822d13560a244d7425d8002118c4d14001845a00242318231046612044bf82b704ba000c0468081009200fc4d2897f131e217414383df021e0cdc1f1835b133625440288000890308c44d48463845a0234040801d0022267c10a846311da08cc4d982cd0509118e116801d0022085410b899f00120234040835d059a0b14142846311ba237c24088ea88c7012411989831326263415b84a4837706ec0dec4c3037909f6231827c89df007400882b1042912fe2108432894b05842b64001813a058c0cd847d06d611cc000804a89030c9415b85b488cf048423343db833e221a1ecc08d010221dc143437d834a058c43143798006113a1adc011093e0d4e1d3844e837b02040de42bd8a5a167a144c08d0102097e1ec8286845727fc1198a00828308b44394009801208b4024801d002205044c888e904be26ac43589af0512085c1ae822b13150a260a0825f135621ac116814c84bf05044d68331001205044d788e900922644116808d01020a241f182bd13390506116808d010223941198141136626d41988284828323941198009045a050442e825f13610af60b1856e84bf08b41188233134a0234045825f131a21e406f425f8092264c115c1610add050611688e5046208cc024801d002208ac1988993134a262404d82cd01be08644c6834d028108ae4d3814d803a0044092c2cd0429048e092812305bd003621982df0a5d0026116808d01020c84033814d050a23aa002c8dd020e0234040828900922384474803f07c6198c47188ef0a46028412f836d000a08ac004800d06d500162778ae91566117400280ca84e70cfc1cd835284830e241c3834306c906ee04083db07120ea40dd414d80ce08b40468081029a0a144d941f786fa10041bc414d80ce08b40468081029a0a144d5414d80ce08b400e8011046221744d282170092264c1ae898d02c215aa0a0c031028103c6116885c81bf007400884a480cf07dc03380df13a1019e03381f7011a022c078831d135903c6033822d04ee07dc43e82d3054a0204008802f015e037c50480f112ee0c040248a3b005e02fc0158479010e039c51087af14b503c6079848081bf019c43740cd819a2764078895a819b03cc075895680cf0ad443e823503ee09cc13b822d00920074008801b058a033410c886b139228c405789ff092a126c55984cb08f2021c0738a1b14a6019c0a640cd8482033415a8235009229cc43589c914ea28c415f82bd015e27fc24a8ab308f2021c50d8359097d019e0bd818f00ce25ba066c2b5048201240668865147a274c4d782bf057a02bc5058495156611e40438a2306b612fa066c2b5009203344de89ed132200bc057849509362b3c02489bd015e022c00c80bd01d203ac06f89da819b0d741a680cd130226e40178141823e0584043847507060502066c34d056a21fc440817b019a021c50c40cd807e11cc23a8adb0706032c06680050002002c057847d1316054409f48818102220423980871316039c0db8a14910300fc00d8adb01960014057847d033e05dc4cb487f820e27ea43ec1f7125921ee15a831c90f30b1418e4877803a00441d2821683ef08cc046808b03ee0c7449941f7845a21dc117823304e624ec16281f690ef0b14439448985fa0aca11fc29505ea0aca0fbc22f046623ec11682d3056a24344358107015e032c24d848910ee0b54256890305ba24e40fb823e90ef0234045831a90e70074008821484830234045843906360902240c065090202fa438c31d122921be046808b063921b6083847c90d721ac1198235134521ae474822f11cd21a617388aa90cf082413d4865951208cc4a641f38752113a06ac1f301a9218e024891f10c328440b28a2a90bf01244908a1302ca28b242ec08d01020a1242ccac110af07ac424c4770aad211e17e8214908b01244a58a4302c2289a41fc34306f5) (ReplayFast.packedGroup 6 0x19614a825480c7104c0fe8049869600a2015c86102c60332008c2fb0017115c1a940098802101c206813102b5000e02980b302162b32000c0030012018c00088f1045a02340408233050a26da000c063000600240008065045a026c119802f02ea02340408049003a0044142802b137e275410a821705620d341ae81bb137627140b0811f010e11d42658383001604fc056895280cb000c0318175001208b4078802b11fe13bc4808065037623dc480804911ea08b400e8011042e0d74479815f0add002e079800a80c7000c004822d00c6019c1188337067205d40468081089e0f6412f89cc80cf018c00181750012048c11683d904b9018e116800900060534015c379046208cc4e54019845e2522002c2e9051e0aa2001c003000a012448d4005845a001400e8011024a001400c82c502810066004800100060014015801904a2022411680af00c6244448b805709de01bc033827504ee043c15b85b706d621dc0cd81bd121101be0018009011a022c2da82b710e1018e004800100060014015801900ca169a01fc369065500661168019011208b448984ef007e24a40dd894a807f08b44a3825700ae012449080af0336001c15a82b712920534437402b803a02341224007820e02841b5400580060014116808d01020a14044833706720b34227822d011a020414382bd097224f2002c003001224c4117892a8007000c0028009046208b40248007003227aa003c003000a002411880070056040c5014007800a001c015c22d00330234040801d00220552003c003001208c400080af13e6039c0b1847315b608dc2b84003800a00241188001045a00fc00c800701e2026c057801d00220c8419882cd0006085408380af00c61274255811b01e625cc081896880070c84083809b0006020400881730056018e0618a628033041c04d8005001208c40008003015e08b4024885d06620b3400c8063018605cc51a40638642026c0408011005712742558301023500661988321020e00040578009009205044b08a3501e612840614005801208cc1188001005e000c057822d011a022c0248005003201ec04d802b00de290c5198071009606ec516885f04f6018c162848f15b6030c18e8a4080e308cc1188049012a28ca037c09b045a08c41198003007e001c0378071016202540dd8a548163000c04380e2812b08b401780af016101c61198231005e02bc1168a7d108a01c4513406f807e001c119806f14be063c18c4007820e026c05780e702c6066c2398af115b612d424a82230442001a037c107013608b41188233000602bc01f806f037629540738163033611cc578855b08ba2b6c110849480df08b406f402b845a08c4119802f000602bc024806f012a25c44b2897d00c600ac23c81bb01ce25aa04ac233046208b402480951486037c519409581e6014404d802f015e00fc04a804b0966041c04d802f015e032424a8151029e08741108acc80df026c119802f015e012401f813d017e290c0378a26827b026c119808d011601244b2895f010e11cc56d80c3092a21ec4bd40bf813608b4119802f000602bc079813d02ae012c239847515b62b3c24a80bf056a0a9416941578376217a09ec09b045a08cc0178003015e00fc037809501ce038e0dd8a16812b03cc01780af092101be028806e80f708b41188233005e02bc024803f045627bc506807b12ba014404a80df13ce01be08f806f010e087428e40df803a0044071407b809227bc0178003010201ec4f38063032200ac0de847901ce27da03dc04913de00bc0b08071823e01c2037c11f02c2014404a808708e62b6c25a82790196087c03d8156803308b42778009046208cc5304005846608c4116808d0116007400c806f05e6001417d832d01c204f45008a7b13be29e415b82d9095901be1668321045a08c4119800304a601bc0a08a7d045a06ea037c02f0102012400e801113ee297c52a8a2d0136041c10c80df069a285c0b08087023e120423a80e901e60e0c4b5806f027d094e1668233046208b4129827b834a01240b18a4310be037c5194253859a08cc118822d04a621cc53e4253813a00bc0258475159e11cc16482cd046608c4057822d009200fc12980630ab615b45198a010442066c4364253813a00bc0258473096a2b6c0578049028208cc1188a33140228740cd8495023e088c0ab4237818613aa0c1cafd0b0505ce1ec808d01020a141438457000a113a038c081003a004410b807300e20d340bd8497077604fa0aac1250509048e19c8337089d030e08782b7019502c623a8acf00e3020400e801100e20854074825280c7037c15280c28017060c031400993f60004496802f045a01240048173046e048c03d8107137a273c4e1823500ca039c0b189c908e611d425a8acf10e60a9405f800b016205542a782cd0b7d048e4968001045a01240918a39139e296414480e6824724b4000809b005e08b4024823500ca046c2558af10906012c091835b01ce26f4518827b14790d6e5298a5d138609ee06f80af04a70a9405f423784a601944968235046e05cc000809b005e08b413d80af020e12ba032c32100c909ee112801d002227244e988470375094e0048a64846f05cc0048a650ab224b4000809b005e08b401f8235046e0c8416682c904f6157c2b085670212094c14684210236)) (q (ReplayFast.packedGroup 6 0x77c22980b10aa205ac26b831c80d7036c1a18381074a053401d805903120bf410682af00d604d42a180810106021405383e907de0eac221837901f6033c046802903f60374209841b153a1a9c34a86c506e61b0415e868303ba0fc2046c023025a2a7c031808d06dd062606d82d3085e0d0c1c083a5029a05140ac837a82ef12f41f740db82ee05ec01d851302ee05ec01d813501b60992095c1e3058207ac27084df090a135c54d818902560e7425a831d90b61c62160c1e304f1099618e83e8826f0f543d240db82ee05ec01d851302ee05ec09a83a501b60bec22b813707d5036e0bb817b06ba036c01d805904c9036e0bb80db05821f043d2872b0f8a1f1c20c82ed03be0edc1c942c18a0a0d740e584eb08220bfc2508ac7098e138c18187990e4615043db40db82ee036c160850502f604d41698543056a024c3b8836b035219a433786450c9e1504339436b948a29344e0899913e2293c52880550342093c057810706d50b061ae81cb09d6104420282ff05820b4a1eac6e70f821cac2a087c686df0a54250404f83b20e440274177807601ac289817700d604d41f4803b063b1dc4039431786c609be20781ca82ef01ac01d805906ba05dc28282658a86020426a417786ba01ac01d8059074a124426a817683f707140e3802882ef04d401d854301061dc41f5844b02ee085455a81fb09422a7c07d417785fe04fe27586ba826f0f34044844e826b00ec24f41138d220edc34940f786de1a8a06dc06b02ee04d41ae81ca801b105400640d98d8a0c0c360408d862e0a54046406b829201aa046c31705ee092c06d831d04da09941f4406b8076016403581f906f20234269406b80760f540358059074a132c0c980f705fa08341628089089e0f741f08363081a0d1c255811305fe09bc25080d90002164c181813e81b303640144113822613ac09b41138052044c18b80dd0495044e13780d98122036407d40f7874a132c0c981a500760f5410a834506c60f8c1f08089089e03dc01d8215003a01ac02c84c905fe09bc08980908993132427587010e96077442c44e38f7e0edc3de44cb803600ec02c84cb09ab083426940b181621292269c2110396071401444cb807608540138178899313ac3ca44c78dca0edc37144c38e520edc39340c381861d9a25ac773076e1dba259c1dd019912be06d80fa87ab0e94257819307a20f541b18407068a211c22744af874a05e40138125011208541e683e489570bec27944a98292065a058c1dd01620762095c12b08a6109438b44a5894a1d82243c4870aa5120620e8480894f0bf408044a588a21d6a250c2f7048d12760e081531571125e3378153109d12560a48364892300042bb448f851e0a343d34481884e10a4386447d9092114a228c42706160a44293845088f7078c1434479882a17c21f8c30308522b042a888ab03860fc455143498e0a0ba43874049885e104c1a4804884a7108c1294063885e018a129c33f0736094a08fc11f15f111ce1cd847288eb121427043b985da0c0c1dc84d5158111ce2198aa50b7111b628a875f0b7110ae10387cc875b109c148830b0a4e11521b7c3b70d410d4628b8350843b0d0421583ad02a60dba10cc2190439118e042831c850b023c1424095835e025222dc3af069911160a581ca84d309a41224409884213c455b43df874a13ea1e3c3a5029908de11b83c687b320241ce86aa87af00540138214878f200c17388008777206c1ce86ae87730a3c2a543b190460e743584391835207aa156c2ed05590e0e040802886ff016c23d437d85ce1bd21bcc1f904890ce619c839d07321ae21b9c835073a1aea1b4c39d07321a021adc85708a50d361e3858286730ce4419434b85de189a19ec1f904910ce61d086b6865729ec542823112910c66173881a86030bbc173863085b318dc1d185da857b20741738826857718041738602856f0e941a1838106c10ac61cd839d0bad0a7e31582ef104d03ce54c80cd0a5e0c8c079428b903e0bbc31142898f160bbc2fd428783522ab210fc3b7043e147c29e427b87362012071c0e302ed09e6236843284ef0e6c299835084d70e8c19a4263840e02642de851884bf05641bf425d840e1f42071c34701c5094e09d8aa6846f0ba41768816845b0cf420f8aa684570eac115410f88d2116c2228427051a0c14087422b834a0fa2110c21f0d9107de1c0814d159207da10cc39b0431087e1a083b7072102ae05581b6843b20a41d186b684330e7435941bd86ca0d8c1c28214837706ec30d82ef100506ee17682f10c41064608c8498831f06940c9418387361e320b9c39b103d055e1cd882c82ab0e6c311414d86860e041b1414184c609ac1f5413f8002165209ec427061622aa09bc0010b3904c64208454825710a4229400d8682107c0064125826e04ac1b1411f8306154a08dc3b1158d043e15482b9045e0c9a081c29f082503ce54d8ac081e30e6c3dd401b803605e2073c32b0516160a071c12b06c9037e08c80cd89c62a6201fc119007d032620e854881870edc3b240bf875e2b1a058c84108a502b621484e880df1084037409987361d72016c099005900261b98008812b0f242948582810f14440ee81e10bf901ee0ee81e10bfd019e174806680e301c403d839f105101ee419807187320e6c415406f851a0aea033c2f10c3d) (ReplayFast.packedGroup 6 0x7260e481fc8097027402541fd83fa146a099c05508cd018e013813300c6086a086c0af021900fe0f2803e855f07940ee85ec8547078c0f285d080b70b941bf82a280b3016402d852085572a6455e8a908547157417885a0854316a417385a4852710e4179844e850b048c1f7427f82d6161a01fc2ef007d04761d7811c84e31e6c17785fc84df0aec17782eb0f6909ae18c882284d30c0431a82eb108509961cc854884ab11f40c3425183ce0bbc19a400f8526003a019c09f0065063e1cd835082d3077454881eb02d2063a125c1dd1559091600a84b6847b0ea41b14229884608a423885828453054c09240e185e60bec07042218a66026210fc1c103a9083620c82f1066905060a083c8809700c402541f18166032a025c165009507660098025042d074e30983030c210026004852506c906f6021804503a506de2248192832f07940f6419585d6078419a4181807a017a032c2f500c905f621385ab15f105d6424818682db07043b540b5816a02bc1554167851a0ae20a0c529086504fe0df82de824b07040e7411d83560e841a641138a7e05e2035c2ff00d502f617980bc821b010c2324105820a1f92026c053021900ce11a80330099040e20b826a81b7033c07d40d587820f9a05dc835073220da016c3031581007604783be803702ec3c44017802e0e9400e8149032a0f1406a802d01b6006c07cc21309a900b617e83a5003a052400b802d01aa0d5c03180c281ef0a5414c8a9e81b70e940ca80d501b6049406140db874a065402e819706ae0f840318855089d03661a3806281ab0e940ca8365068e05e2061c179032902f6188829a81770ba43c240b182fa07aa055c20d052e0aca053c39d0e8d025e1fb845481030e743c8407f885e040a016c02d068a0d8a03ec80d05da209a031c3a50101017e02f80bc803b007400b8100809f01fc0db402d86c60d9c20784450429007617e801d06e6199435d802d05ca11ec3ca402d8832203200ec09702960bec17e8447074a00b415b838106862ad410a84f700420074058806305a500b61d2802d002e2b1c17d82f705ca112c1d583eb04e2029c17d84eb05fa0bdc172804f019e03e2027c5830a7611dc29884d7022601f40f1811d0606013a053c5830a7211a420a80f709c60c9c18183bb01861c8a04bc02d002e0e9417e82e5012e1e541b986650d7606a40f181eb155a138420c83f3112621d426b87530302075204bc2fb08962b1c1d583eb027e020c1424093807a0d82016c46102820bdc17e82fb01560b94223844b002e0e9407481c901f22a7c55a82b701c60f9c1ac8461153e2ad409c80ab034a2b2406780250176092420982d308360afc264806b01b6024c12580a7012e00b2049c82701b20c0c04940a7958e03540168325014d036e3ca824501b6160c0b381530a621c9c35084d70255050600b81b7010604fe17b80f90172072a071c771036d00b64ac89f9121600b44fe40d594c228bc49880d514c9021604281b68187077c28040a78762029c06140bd83f200a2053c4150a02077c35840938ec2212c41c85410e21022e124834503f20d92040c015004e06f2035c25909a1005e02c83a500d6005c17e82b3081a0a5414b829906ca2aac07d808b153d01f62c1853b08ee078c1c8865e806b078c1c8401780d60e941e18141002e12ac2058445093e07c40b6803504520c84074807d044a05d4128822f015e09fc05e8acf09f1005e00b814100d60e9404081890072051402c8135070601ca040c1d9007204e400b814100d60adc02c83a50492127c03980810106021404980a70ee2038c1f5808907d2112c1ac8aab03f62a8407d8413019e04fc3ca84eb04ca1c941818722827f018420d831b0862092c15a836b027e03640d48664827f0dcc11b88c1115604fc0ef874a83b301ac1d2818984de0d920c3c1dd03d904760f185830a7611dc1c886430c9619241dc8646802f050403582b7074a0d141b28361002e10e417b84b9023904de0ee885a823b0a8408e813705ee160c275853105fe135c12a80cf158e03dc26384c30257077c42d411d85420bdc09c806101f6033c095837303b2128411e821f0e9610a40ee885b09b211ac26b811d0882155c270845503da06240c3822083131fec0c48850843f1c6410f871683b30a8416e81fe825710742c184eb0a6214ec26b8477158e04ac21f81ed0646030c42d81d90e2605ac33e418782d6061a09bc1370d4d005e0a083a500d60adc00b42658b0614c426b84eb01f609140678ac710b6077c07b424b8b0613ac56385310a76135c23b812b087e07b419180c310b60d22095c4150226078c095850107220e740bf81d90c99044e20a811303ba216c0ec8501071619fa00bc017004a127c0398083014e1dc454f83eb089603ea122c6df06061b820c4c32514c224c41188a6482ef24a452a823114b105060a0814d881e13f209ac2f7026905061d2806b092904d615180dd026a09a4125413585ee128412a824501ba2ac206ac36d01a904b60a08aea81b71964181865680d70e9406d814d070201ac22b8149026a05da058c405011b0fb41bd406b80d605ec09a80db06860e041d2814d007601640c482fd041a0abc2a180810106021405383e907de0eac221837901f6033c046802903f60374209841b085e2a7415e80b10f6611443dc40b1894a)))) (q (q (ReplayFast.packedGroup 6 0xabc2c184eb158e14c4297853b04c2135c26684770e5a070442d821f0a9e06f40e7810b0242067c05a80bd019a06840f5811701de122c15e8103098a0dba05ec0cf082a17e43bb80d305e21dec1a780bd0ef102d62c1853b08ee13ac56382610a621f6430a877f041a03340f5838b02fe045c18d402d8dd202d4065802d0262070417e8a990a62135c06d821682631df408f82c50ef1032e05a82cd0e66047c1628730816b1ba421180e90e5a00b409880b501961df40568433023e0bfc18185310ef21dec26b82f702da0a6a065c0e9034102d60e08423087a10fc15981dd0b1616243be80ad0866153c08f82ff06060c24298852f0ef21dec26b84ff099a0bdc14d80b5039e033c0ed81210196126c1fc820510cd04c622581a10efd00b6396802d0dd204c417d8457082604ce044835282630bec20d402d84ba00b43fb87fd0dde1ce420b839f026218640f0811b0fd6019417182ef0265019654d8aef15820bfc032885a827b0c0c4344131805a097439c842705fa1fdc3fe839f082e1bbc214813d052a122408080fb0076033c1b3885b05fe04c2032c0cf00c904f63f582c5027a0b9c099c2cd0fe1046e06982eb0b2100b6374842303621cb4016825d086614c429d84d708ee216c067829709d60bfc032811b0c2e034c3f4411b882a0e7c08d8195086e04ca14bc2cd052d06c60d8825d005a1cb421182fd06da10ca0d8c25d005a1cb421786ed073e160c29d8477158e0ed41d984eb0db215fc2bd80e905320c4454b8109036212c2217c2fd0dd6106e2c1836d8a620db407d402d855e097420d872d03ba1e0417e858309d602fc29782ff153600b43f3829506ce122401d8100805b00b418587ef05861f7a20dc6cf03ba1b6212ec7d508a209742c18531085e1f2c3e9839f08360322217c7d90c2a10bc1064133838210745638a99019a14c4297853b015a042426b84cd08ee098410f81cf152e028409944518e5a03a412e84510dda1e040d0c583158e13ac0e080cd0a6214ec130854f09ae11dc42d821f03d60684050804c88a3160c05f811b0a6214bc29d84d7099a11dc20e87750dd2087c0f58125035e06b4249425d84ba1ce4213c1dd0f050976213825d0fba02fc3ed425d8fa610f42c18531087e0fe405f825c884f1fd405f87f2877706b40f542b38e5e07743bb413d8fd604f43f042998dde1db436c400183b2000214bc2af0efe18543f681190775051e159827305320a5c0a3814300510abe15784270e3506562fc871b032a1dea217c42f0f9d112e39a81dd0efd104e209871b03c61a1a1ddc7f70efe0334375400180020eea160c0010581112600084d285a700041694049800201220fec00103f9072600081c8830300040c044478002139a02fc00100bd07ee00081fa81f3000407c420b8002082a221c00108fd11060008aaa812300040484029800200a2218c001152910be1cd839f0ff10a8e15185f903ce1a5a213c1dd03c217e220dc2f10c1d0d3e210828d0a9210cc29884ff06320d3c55b441383be077434b4231846228ca204c28d063109ce13981ca87ef072c208848882a307040a881ce85af115c2dd4279819e04da139c4110565003e16b800e8163078c0588a90800300041fb859d00020fdc2be8273000215a42c684910352078c211827884e700041fb84090afa108c2c683a7086614c429d851509ae11dc13981690b0909ce00081390292165c139859888130fdc000859b0b1a00041fb857d0ad22a640d7853b08ee2a5c2c243fb884615221fbc2d10b0216bc21185a7086614bc54d82cb15f2168a1f9ca990a7611dc0cb42ad8a9a0ab21f8c2f1156d0fb6178840887d30e6c23643e583be07842ef408d881e10142058411011909d639682750e910e3e5378a69071e291a1f1c48715810f7608389fc87ab18cc185862e875b034c1d643c9835206bc36543bf882e106441d43bb952a0aca148c2910f310ebe17d80fa8743186c315861d00ce04d21c9c6750c8206b432d426d84da0c7a1c8c28107d505c6090819f02e10e0e31482ef1049075e40682f10c55015602a819908b9014602a805112cd063e20b818e8387135c0e181d707f62a8a04bc50b08be11ac2aa809683230bbc0c84097812e085a0cbc119032d0dee08c818684e309c417882ed0c050de6404839910150dbe1c5817086db135c0b640f181e21efa1b5c40508161044089431d884a0c72009c02300250d9e17a84e4815302a426e435985ce0fc209ac4190be1010e1d380c28007010c0014013802604d210bc1dd03ad07de17b84ae83e30e940fb41e9821607c201dc03b03f2085a073c1e901cd0d5e1d383e4864b0c14192434782b614941a3836286a30c14455434d8a0e12fa0bec1c102f9043e176810e864b04641924349884e2a5c4248454868b0794170432784020ada192cac11092065a191c39908b50c761a0866c8637015457b431983820442188c0c90b0613ac29d832308ee061a180c3010b9e07742e6430183c6077c2f542e983ce079434f42dd83ce078434a42d389ce052415c42c18292113407c8188857f0afc160890902c227a2160c16502be241a15fc9e5120a058c4f142bd83c21522099c19f02650aee0e384fc85730ea41b240d1843e216c0b880d101ad07560b581c103be0752095c12b019e13d4275421b828e072a0fec03b00bd) (q (ReplayFast.packedGroup 6 0x6c2118415086614c429b852f0a720ff42818099030609c408b821b021e15241ce84530b9e1a6c34b83ed00de080415b829c821f106c174810f0545045e00d8423086602640c182710a6e0ff408b807b029a09943d8414d82920f1c3d6831d0ca9045e04c801b0846060c138814d022e08842a44117829209c4219853109fe13f42078087022e0ae20a6c0990752052400d8423019610cc0c1852f0a0614dc1fe83c703aa084c1f68201029a0d92109c7770f3e0dc432941838512060c0b38548830703c42284167834203c616083c50292084427e80ab042607ea04cc4230196060c21985310a2a03c43bc87ab01321e5a078c01b030609c421180cb086614bc281853109fe098c2a4839b01e21dfc3ce8ab7060a059c117850e8307108c00d826f03c2060a137c26f047e080413b83e68307060c2a440cb8196006c167833304e2108c10582eb04160682199c2710846090422880f484830f141cf40f583421522065c01b084610542198531059e09c407a83350736032c07840f58f0e108c1678271048210cc29884ff06661eec1d980f5060a0d32199c423086614c42978415027e021a120c4330a5e14c420a85ff0c0a04fc2fe41d58bf217fc2fe806f0c0d047e0ea87208037108c22f82a9059a0bec16884330a62135c080801701fa047c110801b05b207e621c82fb002e0ea40a484fd089e01b4224844b0482104419981f90941006e00d85488553108c2318465086614c428a878d01321dd208fc45f05f6108c21f84330a6213fc233846d020206f417d82bb09fa01b408f841108160714100805f03e60aa419984a1091d11b616682d1002e02fc3d1446788be0b34232826384c61e32232c2d108bd118e22f82cd0f09082e1e28149057613f420781c504160ae222fc45f0f15098e3c282630ee9117e21184330a5e14243c3406588e6019413b421d843a1eb2005c43905e6002a22dc0350d7910d631f80b10c990e5608e85ce863b054c18e43718682054c1b5c22306e10af61c2801683eb09ec3a781dd07f502f615e813b0ba602f43554037874e06d41b58192801f108c13b8a990a62105419f811103ea14bc1cd800f054e077c1fd400f953214c425d8395084609dc2398037067e0e6c21a83fb001e05b409d868a88a70e741cc86a4868b0e641a24451873a1a62175c54904ca0e74352422187321e4a0efc1dd03c61a220dec69903be1c720d8c2210ee905be21182eb0361003e54c852f099a14c426b8423082a070409b82ab02de0c640de80b7001d01be146842300dd113654c853109fe108c1328ab71025112e1d4831688830e7433d442f8a5603240ee868c87b707940f185d4839b10bc1ed406f868200341118371039a01ba1c8c1e503ba1782128c1e503c6172a10dc69d0bfe1ea41ce8250814f029c34942118422047c15c840f043504a622b839080c704a403140f981f20a6e07f829a8027009400943bf882a0efa170c41705c10fa60208ad881cf10fc07342d385da1522031c01500c50b061e282c0823f0f14169407b80f6047c1f44263887e08841fa8262886b10c434d81df0e3d10c60f181dd0d15079e2f181e70cf10ba61748602885f1a740f385fe827f0cfc09f43e980f61c8207cc0ff01f104fe146813f07d1109e20f86a303be1ca220fc1e303ba1a4a20dc69b03ce17f216fc2df0d46079c30442df83c607942ed41e185be1c740f085fa88271d440ee87a2877710cc298843f087a09dc3ab820703ba1e1216fc1e503ba17ba11bc237019109761dd825c845708ac16c4207840e1cea16cc2d90d310a9e20a833f04ee0a9c16f43f98f461c1c41e86bf043e1d421dac0bf07690f9e30282ef0f750f6e3cb820d0bfd0eee05f83ac85230a443cb43b58f220eec35b434b8696208a1d9c7ab0a1a1e721d0c78d03ca188a0b6c16d0cb90a6e1fb848902960a6a175c3b7158d019e03383a105d620021d6c62705e220221d0c43f0741097612e880a8237078408d439f8292071c0e5431186222012159c41f0565071e20781c5038e0e2e10583de86df0dbc2ec81e30c0d0dbe0f281e70d410db6009844086cf1bdc17686f0869f0d3c0f181dd0ced0d3e36681df0cf10cde2f282ef0ded03ce21f80f286230bc4311430986121a6a115ca990a7611dc563822b03d50c2638f81d50f410b6638e81d50f210ac615882d886031bc417885e4857b197417885c485671084211870a855f20bc37d86b50f1e087c3a2429d8f860e74350429b828a10c214cc6a9073a1f4214bc21f0e9109761788628843f05ac15541e990160bb441241db875212a20e9c14d06c506c6410843b086a18920d0c301021606560f081e70d0905b6176865e8263020c231411f83ca17ca08bc201156d042e0f283008207115c226833707cd03ae0d48a96819b0bac1d640cb823e1eaa05ec1e50419012614e804880cb080409c83f680a71f5401680530dd20b34157858309d6032c298852f0a76135c032847710b6074c069877b06f61f8a05acaf507b5014e01682af0dd2108c05e84330a6214bc29d84d709fe133423b84eb158e098406581c110b6087c2a781bd039e014c08580b30242067c05a8103019a06840f5837b01d603bc003850d0fad040e21184330a6210542fc82710eee0af4081834f06de036e26081e881970abc38d85ed01be1cca05ec6e90846) (ReplayFast.packedGroup 6 0x6c15783270559006e54c853109ae0e741ec8689026e12cc03d854f051e12b2003c02d153214ec23b853109ae001c00d83a9029205a42f783f30e81006e003802d153214ec23b84230036014c0dd854902e6065c0aa4053953214ec23b811d0c46065c40f401b83c2001e006802d153214ec23b853109fe135c16280070752052402c84fd02d2103c15c82010e76001439f4007805a0034162801b00a62a6429d84770a5e133429884d7056a108c032881f0b5a19843a182d3038204dc25980ad02a201ec0f583070a9e02dc0034065873609dc16982cb0855014e13d880301e60fea00dc00d005a108c00d81dd0e8500b60168451001a108c162806500a61e12032c1bd005b00b40a480650512108c03385490ca208841e3878f04521c72033c1e100cb00340168423058a05240e5840f08660ae4298820100b213fc3c280050f1101660a481cb0816082c1d482f7089e005c22c405385a61e2a016c78d001a0b1421182cb03621e1200dc2c507760b2c016400d801a014c02c806f003601941788423086614ec23b8067017e00d42e34067817e1772032c0590036019405f83f8803701bc04380530036019422b82e50876019c21c85ba80df0164029800d00de0ce404c406f810e0164029801b00ca00341688423086614bc281853707fa14c427f809501320e7414c86ad156e01bc10082b70d690266211810b0a9102561ec83db0a91021e0298065010e10ec02c8423001a10cc2988311017a11ca043c05900a6108c10c80f480b3014c032800d00b2021c12e8423086614c426b83a90a7611dc0a4816909fe2bf404a841500b61d641a285f2812b108c1bc8142810f003402c8149003601941208087078e108c219853109ae0ea429d8477029205a427f810f00b61cf202cc01b00b2021c029806504b9021e172845702650166029801b00ca108c00684330a6214bc02c80710a9207940438095017e18e204ac415027e1872043c42300e215240298065010d016621184330a62135c005805907420fec0aa8095103201b6069813680a7003400d82fb01f6089c07e805305a2005c00e80bf022d007600b8149057613f403681f90896111c20281c501720e1c00e825e80a7003421184330a62135c00d82fb01f6033c09b806500a61d0a04ac39b0e85014e13b820705a2014a02dc14900b501ee21184150131016621184330a5e14c420a839b07f6021c09f807a803701940068423003601640dd80950342039c2a440958376108c219853b08ee14bc281853707fa14c427f84d702920ea40b4809504ca1cf439d874904820f1c396806f0e8902560a4808700f6016e0c18ab680b3006c0328423001a10cc29d847700b20254073801387f608dc0b680130256108c219853109ae016c00b8385038e1114115844704760f7a073c423086614c420a839d07b21ab4344828d01330aac1c68318812b0164006843d087e10bc0f181dd084610cc2978a9b15f21a3a02cc01b00ca108c00684330a7611dc29884d70292082c1d484fd02d2103c1b28201002e016404c843b02da07a404a82750e8102662118549089a0de202cc4330a6213fc21e843f00b209d404c8759156e104a02cc74d156e1d5200dc065001a0164007c2190036108c2198531082a0cfc2398139039606fc0078111051a10c41fd816d04a61aaa02cc065001a108c02c81bb01ce0e841fd874302e6047c0aa40e7873607842a4405980ca108c00684330a62135c20a811300b21d0c09b82ab019e03ec17283fb03ea0e34204880e80b3108c219853b08ee0e6c13b84730a9208dc09c816d03ee01640e580e7025710dc0f440e78402039a089c00d03ba1d0c006806508460774219852f0a62105439d813f0e79039e0e2840f080a10441d3804300da07ec07381930886090c0ff40e78872044a032c2cd001a108c03280e702ce03c40958549073a0ec42e9811f0d1104ae006842308660194073816701e214ec23b812b076a0e0a0a0c547054104ae0b78ac7075607c2073c0f1084610cc29b846f0a62135c17e82cf01f6005c067813701cd047e08c84b280cb01940f08423086614bc54d811d051615240b98af9101d0476211839b04ee11cc1fd820102720b94139406588460034032801b001a108c032880f084610cc29884d7023a04dc0678266823b0bf407f8423086614bc54d8147040209dc57c8762821f108c219853707fa201c3e587ff021e0d041b54117852e1ae2087c80702a61972073c7410e921a2413a8a928133039c0a0401b8e86087c359400d8846006c04c82a9001a0b342198531021e114c08b811d032a083208ec7a30d36047432941178c160e542e1410f85a2108c2198149075217ec087834306ca08043c282f107da1ec403d8264821f14dc1fe81d50f62087432a400d8846043c04c82a905a210cc29884d70036003415b83c7070208040a2814902b220fc2018309022e047c34e411789fe001426b8ab707e20b942e785eb02561802006c423086614dc1fe8531029a003408b869d073a073208bc423086614bc281853707fa084c17881170a920a8c037836e822f0e7414e806f0d2d003621184330016045c0ea87ad001a06fc27e41d5829214dc1fe853109fe108c10983f103070804108414d8b860c743034143810e152208bc48f0521043e16680988197050c22440998196))) (q (q (ReplayFast.packedGroup 6 0x202010c2cd05a20e9401e8361156a00a410a802106c60f5c04481c8807b101c1d2834308ae02ac142844f01c6040a014c09306c5006e196801b08ae02240f9401b80360e9422b806300520e0401e806506620faa01ec26d11960faa014c01b00c60e9422b818c8037024405b805308ae00f418983a50036035415e8005106200a40d280b48123115c01e83a507d6006c189808901aa0cb402e403d874a0224197401b856e0f1c1c08089058e0b0c01e8343042a0f5c00d405386260c541d2845708860244140805307020fba048c313062a024205bc0050b61016e0b5805a816b20d43ca83b7084a0d6a040c3d5010102ce32d82550c9d02c604482d680fb001403e40ad85fa051a055c14903a501be00b838500dd029e214813c81330dd4292401b8042023400d409588520f8c0e7408782ea2be2042c305069102062fb862f06921832033c09f013627f2023c04700ae095c22e405d879a0f2a02dc1a900b5013e27e8149081e0ae201bc04f00ba15d42c7857900ce00dc2e0407f8242067c18d406f841e01bc1b0407b8752030a009c32b002608cc11a8a7280c71184042831e80130e941a3800900c6056a016c02d106d01ce40a82231061019604783c0802b0054065402b8056019448c406f881a1222036c4570525019e0d48a4480b301641c940658056247c0af892680c307940c8405987921f241e4805880b7078c0c28475006900e6039854300720fda02cc1ab0d4d00660a284470715002e0bb80190015014e3b88128809b055c41a4049800a20b2021c1df037900de13f8578805b2a3c3ea402987ca0b742fb401d89fa0524207823c803701fc0248028803308d41198a52802724ec00c8942801f003c490891d045e247a007c00f046a08cc518400f846228e2005c925045e249a003c42d06a1001600280070df9001600282c90016006c0038301001d002e00782e500160014168810101f603f400e8013000e1b6c33d80370dfd004e007801b0016001400382d1002e0c02007c0070016006c021800f005a110437881350de5003e026800f00a61bcc210801280a71c0c0338478809b05241e382b30de210cc29884ff00b61bca021c00b000a001c17d80fb020203f41688017003a0da41a780c8806f06b4191401b859a0012007c3990dfd002e003800500160b3418080070df20014003800b059a1b6c17280fb019e0cfc21d841d08662a9c298852f0272135c0e581bf054e085c3694005800e014c00282e506ce0cdc026814100350016003805300c2003c0648583072e0e6422085310dfe1bc40a484ff03960364002840f006e010c37a82b900b21372007c583000e019400740678dba07942f340658a6213fc0308053000e0d3c1d4814900ca0774369800500b21b52032c0070db501860308053000e03c422080c880c3014c00380f1069d014e003800b06ce0b143798421009a08fc10082770df101361be86f6805b09440f3400f87221b6a005c00f000e002c064400f800e1b6c0ee86d080170e6c37c4007801e002c00384230f2210cc29884d7005a0b341d6402d85ca1d1c006c27901f5002e003800d0696002c003800d05be108c01684330a6214ec26b847707f6029c1d88a9103da07ac08c817f0bb500b6006800700161a8c0408052801b001c006800f05ca0dfc026826b003703e4055836c801f002c0038427001e108c219853b08ee14c426b83fb014e2a440f5817f0d6d003e0058007084e108c35180810a9100360058007005a006c006821900c20b3403282f1001d0186003800b005a014e16f83fa805b006c211800d086614c426b800705f603ec06781370ed2003421184330a62135c00d82fb01f6033c09b822700c21214005800700a5006e211800d086614ec23b800b000e00b400d86370d8e213408c81ef0ce1006e16f8423086614ec23b852f099a14c426b8067003609a416a806d038204dc548812503da074408280ef0166176c06b80b1006a128c11680b480db17d4177876680cf0e8c15880df0d85006e16f8423003500b6211800d086614ec23b853109ae002c003841f005a1da43638137152207ac067817f0a920b9407d402d8016001c016800c80cb108c219853b08ee116c33340538d261cdc326402d883e108c10c802d0a92013640482ed104500b610c841f084610cc29d84770a62135c24283fb04d608fc253820104ce018429a80cf086a04dc39b8692803710cc57e82e0801f108c00384330a7611dc29784cd153614c426b85f5038204dc5488187158e2b0454b81d103320284130804c8017001c211800d086614c429d84d708ee002c1d4814902d21d1a005c007001e003421184330a62135c313802d00e20fcc411800b0036206a016c00d000e003c016862703ca0eb4064402d8c4e0b3421184330a7611dc0cb8822803701b43a3401389e2016a007c007001a108c219853109ae003c1d780cf026e1d1a007c00f056a001c0068423086614c429784cd09ae05ec3a381c1026e2a44092854f01b605c2007c423086614bc54d800710462be4408400d800e1e42002c00504020622003c00d05920034211802d153214ec23b8007001e068416281bb0a920e741d881970ba5003e003802d153214ec23b800d058a003c0ef8013005a001c00682c5001e2a6429784cd056a0e741d883d906721a2431e81c1093a) (ReplayFast.packedGroup 6 0x1ec01f8086800f022c032800303c201c40248417009e0b3400382cf001600b400740058022022c10c804f0092105c23d8003059a0012008c2190092105c001806b00ee0184166806c800f000c162800700dd003601380228007022c0328003009e0032001c0650116024c006807d03ba000c1d780cf026e135c27080b103d50036001804d0101000e03280170036000c00681e1077e0134024817b002201cc08d804480230a3c049804f0382046c2148055013a2aa419f802a801b005c001801b077e01340068011013601d405d80a680230134010807b01f6033c018400d81120042001c01700360efc024804d003201f4001878503ba012c171802115de003403940038832005c00c807d009a009410482050176022c1718aef066a15442678019155a1264050807b00a2024c0d3842903820494560813703a2053c1838002804b010400b801900fa02ec0c74019813e115c0558352802f022c02680170342013c00c83bf00a20a1c04840198132005c028804d0032013c0d0841906ee11ac16c80748033002402781a108320cd4270801900c601b41bd80768033013c19a84e101d607bc02981190e81005e02680210086015c01283a5001200dc00b82bd00fa0c5c00c80fb00fe033c04b8419077216443a04025877e013402b804300a2009419a837709c211ac16c80350121015e02b841900e5015e0218057004b014403e80090122022c0328049004a010202bc05b009a0cd4270805700a203ac03a404d809a028a03fc07f01f50136054801b0099025e1ac88028067242c05b89fa80630b9c18181dd012e070c1fa8030804302f417d803305fa0b9403280bf004202640288091083211ea05fc78501361064053807480430bf417280210103026404080510832002a010c03305f60bf405e807b00420efc0538092817b019405dc1dd011502c6040808b035e0142011c0b1004502e6173807a803b08e400e40b78466007205ac223003902ce16a8a9e80670bdc01940b185ea00ca055c2f30065027e21c8032806f0f1401b4097812e0b6a027c0ab059a027a025c8030f0a018402240078096001c027407f81ba00ca018c55108a900ae0e0842903ba0cd417188ab049600ac2678aef061e0c3405081cf00fe2a42002c005006100fe002803e801f00140074037800a00da056c00510610136002804c805b00140164059800a0162055c00503ad02a600280ba814700141b9409f800a0a7a04ec0050ac9026e00287c0813300144064093800a1c02048c0050d75023e0028814811700143ca4081800a20da03dc005104d01e6002862a80ef00142ef4075800a1b9a039c0050e1101be002866e80db0014362406b800a1a9a032c0050e95018e002869480b7001436b4057800a1a0a02ac0050c19014e00285f680a30014332404f800a19aa025c0050c890116002862c8083001441a4027852a00ca011c2470065005601380148003008c0004033800a2072012c13b0049007600287d4803700740a480f101b2006c1f08179036d006e1c2801701e20364027801b036a137403d401b8752013c1c08005106210941c28017001205740ed80a907d60eac01982bf0036283c0208a28803720c400d81530dce04642f44033806602ca020c165123500fe31587950232209a01ec38914d500e61e982828067196c2e481190cdd00c632d85c900c219ba015c1dd093100a607f80ac804b0e7402d4021857a007200fc03900e9005600f80148033052c00c401b892e1c52009c3a500dd003e3e48853007e18ea005c1af049500261d2806d000a00841c0800905a21f5416480728013008400d8009049a2bac03183cf09a201ac1278a84801300841c08005106200a4168801b00120f441e78065004a015c3ea86650056002c0188013001e014c0b1819b02a623f408688e880630e0404c80d902b500ae1ae83d702b600aa012c02100120f440328457074a04b41e780050702006c1e1832114ae24fc5408a7f00a600cc0258a71146e0d740b1819b143e15cc01883e88013001401480210702006c1d2845707860c8401e833b07d6002402a80450082009403c805315022a1419e803314e5010651c8a37013e00cc19e8a30804b0104012835d067a287c50281610062026c2b983e8804b0c840128a0713fe027c01940418346080c541818b0115009604d8041064201dc0198a7f01160924575818b0f5e0094047897500a2038425880ed13c101de1908a7101160924575818b0f5e0094047896f00a2038425880ed13b9011602a802900420e0422b83a5007a0fac004801b07860c844878943128a24fc4a0891f00a6022c05180450346062c3d7805104f901560148021070200f4004801b07860c8402b8055121e250c4a28941123e014c0518045034609f202ac021000a199416887d500520e0401e8009003601540098a3b06ba05845104055804200f4014838100120b4400287d50cca01dc1648055106101de51f8a8702c208d4512835d14ed015640a830b00ed012e020812f14920154578804b0a4a287a03bc3b710950196032890f0142249a032c09d013627d2031c06304b2098454140639502096c5454053821227ea019c033046a0ef201ec225074a048a014c2f90161008616883a508ae0b24166802107fe10041b08029156a02ac2558005050a01dc0d280e50a8a)) (q (ReplayFast.packedGroup 4 0x40038009000a068402781ed0652026a003c00b06720164003400b837201644574007800a06840278aad01150016001800105fa004c07c829b00b206e4166835f0366049a000c00b0002000c00b80050172022c024800d00520194020820103ba063a002c007000300040024007800e003600b808b00060b14047807900f60c9404940078006009c00b808b000e0124162848904021204032800f08760144008845505fe003401d84a6802315442a985570a2a123423b8355003a059454b400f81160774074817b00060124162818f011e01ec0288093060a2be4043808502fa07040638551022a069c04a84d7029e0342003c007001e000c1678007000600a4008801703b2006400d808906ae00a400a82fd01d20a9402e84b907c2007c05b892311ca136c05284a703fa00cc47c892f020e02bc02384830181007e00a802901d20a9449889a114da293c253802f00ce06740fe89c7018a299c1ee8483008d006e001808906ae00a400a808d126a072c0208179016e06045358039071d0066141802d0079005e1668002802302b40018011059e02d2008c003058a023a007c00b0003000c16282cd01fe0bf407d8101003e020c098806901ee000424480b3048a017c006400b859e000a003c065000e001400182c50116023c03c80cd0032) (ReplayFast.packedGroup 1 0x3000203c40008007001201ec00182c5000a0c1404740058002001c004800500060b1424084550aae155423b8469007e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16506 : (runProg 6 (evenMask 217) (s16506,get4 s16506 0) p16506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h92 h93 h94 h99 h102 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u92 (R u76 Z582 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z588 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z592 76) 92) 108)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u95 := (R (R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96) u127 127)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16506 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5709 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1712,(R Z7463 u80 80),Z1712,Z1712⟩,(R u121 Z2955 121),(R Z4983 u96 96)⟩,⟨⟨(R u71 Z319 71),(R (R Z6176 u75 75) u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z2076,(R Z7820 u99 99),Z2076,Z2076⟩,Z3375,(R Z5219 u91 91)⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z6762 u52 52) u68 68) u75 75),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,Z2402,Z3713,(R (R (R (R Z5462 u38 38) u91 91) u102 102) u124 124)⟩,⟨⟨Z1082,(R (R (R Z7046 u74 74) u75 75) u99 99),Z1082,Z1082⟩,Z2693,(R (R (R Z4326 u38 38) u91 91) u102 102),(R Z5595 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5733 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1770,(R Z7549 u99 99),Z1770,Z1770⟩,(R u57 Z3021 57),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u7 Z342 7),Z6440,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z2126 121),Z3443,(R Z5242 u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z6813 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2454,Z3806,(R (R Z5512 u93 93) u96 96)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z7140 u31 31) u74 74) u95 95),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2787 62),(R (R Z4516 u38 38) u102 102),(R (R Z5613 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5812 u117 117) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1897,Z7624,Z1897,Z1897⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z463 u12 12) u26 26),(R (R Z6589 u31 31) u95 95),(R (R Z463 u12 12) u26 26),(R (R Z463 u12 12) u26 26)⟩,(R (R Z2241 u75 75) u99 99),Z3521,(R Z5290 u124 124)⟩,⟨⟨(R Z888 u26 26),(R (R Z6864 u68 68) u99 99),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u57 Z2518 57),Z3873,(R (R (R Z5535 u38 38) u93 93) u102 102)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z7239 u31 31) u75 75) u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4716 u117 117) u124 124),(R (R Z5636 u96 96) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5988 u68 68),Z247,Z247⟩,⟨(R u7 Z1997 7),(R (R Z7771 u31 31) u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3320,(R (R (R Z5142 u38 38) u84 84) u102 102)⟩,⟨⟨Z647,(R (R Z6735 u68 68) u74 74),Z647,Z647⟩,Z2344,Z3615,(R (R Z5436 u91 91) u96 96)⟩,⟨⟨Z973,Z6963,Z973,Z973⟩,(R Z2607 u122 122),Z4086,(R (R Z5564 u93 93) u124 124)⟩,⟨⟨(R u62 Z1510 62),(R Z7378 u99 99),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2922,(R (R Z4952 u91 91) u93 93),(R Z5678 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1732,(R (R Z7471 u80 80) u99 99),Z1732,Z1732⟩,(R u121 Z2959 121),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u71 Z326 71),(R (R Z6260 u31 31) u95 95),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z2081,(R (R Z7830 u52 52) u99 99),Z2081,Z2081⟩,Z3386,(R (R (R Z5224 u38 38) u93 93) u102 102)⟩,⟨⟨(R u7 Z714 7),(R (R Z6782 u68 68) u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u63 Z2411 63),Z3739,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨Z1102,(R (R Z7077 u74 74) u80 80),Z1102,Z1102⟩,(R (R Z2718 u84 84) u124 124),(R Z4421 u96 96),(R (R (R Z5600 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1790,(R (R Z7579 u31 31) u95 95),Z1790,Z1790⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5009 u38 38) u102 102)⟩,⟨⟨(R u71 Z364 71),Z6472,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z2157 u44 44),Z3470,(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z6834 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2477 u44 44) u64 64),Z3833,(R (R (R Z5517 u93 93) u96 96) u117 117)⟩,⟨⟨Z1193,(R (R Z7150 u52 52) u74 74),Z1193,Z1193⟩,(R u126 Z2816 126),(R (R Z4528 u38 38) u102 102),(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5832 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z7667 u99 99),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R u126 Z3201 126),(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R Z514 u12 12),(R Z6632 u99 99),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u108 (R u76 Z2275 76) 108),Z3531,(R Z5305 u124 124)⟩,⟨⟨(R u90 Z908 90),(R Z6875 u68 68),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u121 Z2547 121),Z3878,(R (R (R Z5539 u38 38) u93 93) u102 102)⟩,⟨⟨(R u92 (R u90 Z1316 90) 92),(R (R Z7265 u75 75) u99 99),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4919 u84 84) u124 124),(R (R Z5650 u96 96) u124 124)⟩⟩,⟨⟨⟨Z284,(R Z6008 u68 68),Z284,Z284⟩,⟨(R u71 Z2018 71),(R (R (R Z7785 u31 31) u52 52) u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3327,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨Z652,(R (R (R Z6741 u68 68) u74 74) u99 99),Z652,Z652⟩,(R u62 Z2354 62),Z3642,(R (R (R Z5443 u38 38) u91 91) u102 102)⟩,⟨⟨Z1023,Z6984,Z1023,Z1023⟩,Z2613,(R Z4142 u84 84),(R (R Z5573 u93 93) u117 117)⟩,⟨⟨Z1620,(R Z7412 u80 80),Z1620,Z1620⟩,Z2927,(R (R Z4964 u91 91) u124 124),Z5684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5721 u38 38) u102 102) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1754,(R Z7494 u99 99),Z1754,Z1754⟩,(R u121 Z2963 121),Z4994⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z6352,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R u57 Z2095 57),Z3413,(R Z5230 u93 93)⟩,⟨⟨(R u71 Z746 71),(R (R Z6787 u68 68) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2428,Z3762,(R (R Z5486 u91 91) u124 124)⟩,⟨⟨Z1121,(R (R Z7100 u74 74) u99 99),Z1121,Z1121⟩,(R Z2740 u61 61),(R (R Z4470 u38 38) u102 102),(R (R (R (R Z5604 u38 38) u96 96) u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5745 u38 38) u102 102) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1822,(R Z7605 u99 99),Z1822,Z1822⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z5032 u117 117)⟩,⟨⟨(R u1 Z395 1),(R (R Z6500 u31 31) u95 95),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u108 Z2173 108),Z3489,(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z6851 u31 31) u68 68) u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u108 Z2485 108),Z3859,(R Z5523 u93 93)⟩,⟨⟨Z1202,(R Z7164 u74 74),Z1202,Z1202⟩,(R u63 Z2830 63),(R (R (R Z4548 u38 38) u102 102) u124 124),(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5848 u117 117) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1984 7),(R (R Z7704 u31 31) u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R (R Z5116 u38 38) u84 84) u96 96) u102 102)⟩,⟨⟨Z606,Z6656,Z606,Z606⟩,(R u108 (R u76 Z2286 76) 108),Z3575,(R (R (R (R Z5420 u38 38) u91 91) u93 93) u102 102)⟩,⟨⟨Z922,(R Z6893 u74 74),Z922,Z922⟩,(R Z2581 u52 52),Z3882,(R Z5548 u93 93)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R (R Z7275 u75 75) u99 99),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2911,Z4925,(R (R (R Z5659 u38 38) u102 102) u117 117)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z6052,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z2030,(R Z7797 u99 99),Z2030,Z2030⟩,Z3339,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨Z657,(R (R (R Z6749 u68 68) u75 75) u80 80),Z657,Z657⟩,(R u62 Z2367 62),Z3654,(R (R (R Z5454 u38 38) u91 91) u102 102)⟩,⟨⟨Z1046,Z7011,Z1046,Z1046⟩,(R Z2637 u52 52),(R (R Z4182 u84 84) u124 124),(R (R Z5581 u93 93) u117 117)⟩,⟨⟨Z1659,(R (R (R Z7435 u31 31) u80 80) u95 95),Z1659,Z1659⟩,(R u57 Z2936 57),(R Z4969 u93 93),(R Z5691 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5726 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1762,(R (R (R Z7532 u31 31) u95 95) u99 99),Z1762,Z1762⟩,(R u62 (R u57 Z2971 57) 62),(R Z5000 u124 124)⟩,⟨⟨(R u7 Z338 7),Z6404,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z2119 121),Z3422,(R (R (R Z5236 u38 38) u96 96) u102 102)⟩,⟨⟨Z774,(R (R Z6799 u68 68) u99 99),Z774,Z774⟩,(R Z2450 u127 127),Z3782,(R (R (R Z5504 u91 91) u117 117) u124 124)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z7119 u31 31) u74 74) u95 95),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2774 62),(R Z4498 u117 117),(R Z5609 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5766 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7613 u99 99),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u126 (R u121 Z3156 121) 126),Z5044⟩,⟨⟨(R u65 Z430 65),(R (R Z6572 u31 31) u95 95),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z2210 u44 44),Z3501,(R (R Z5265 u38 38) u102 102)⟩,⟨⟨Z864,(R Z6857 u68 68),Z864,Z864⟩,(R u108 Z2497 108),Z3863,(R (R Z5530 u93 93) u124 124)⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z7208 u75 75) u99 99),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,(R u63 Z2839 63),Z4630,(R (R Z5630 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5964 u68 68) u75 75),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1992 7),(R Z7713 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z626,(R Z6704 u52 52),Z626,Z626⟩,Z2310,Z3594,(R (R Z5431 u91 91) u96 96)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z6937 u31 31) u80 80) u95 95),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,Z2590,Z3899,(R Z5556 u93 93)⟩,⟨⟨(R (R Z1471 u31 31) u61 61),(R (R Z7300 u80 80) u99 99),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2916,Z4932,Z5666⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6068 u31 31) u95 95),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z2052 u38 38),Z7803,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3355,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R (R Z6755 u31 31) u68 68) u75 75) u95 95),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,(R u126 Z2386 126),Z3690,(R (R (R Z5458 u38 38) u91 91) u102 102)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z7020 u52 52) u99 99),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R Z2662 u99 99),(R Z4248 u124 124),(R Z5589 u96 96)⟩,⟨⟨(R u65 Z1692 65),(R (R (R Z7453 u31 31) u80 80) u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2945 57),(R Z4979 u96 96),(R Z5702 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5710 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1714,(R (R Z7466 u52 52) u80 80),Z1714,Z1714⟩,(R u121 Z2956 121),(R Z4984 u96 96)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z6200 u31 31) u75 75) u95 95),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z2077 u102 102),(R Z7822 u99 99),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3382,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨Z705,(R Z6771 u68 68),Z705,Z705⟩,(R u63 Z2404 63),Z3716,(R Z5464 u91 91)⟩,⟨⟨Z1088,(R (R Z7048 u74 74) u75 75),Z1088,Z1088⟩,Z2698,(R (R Z4355 u91 91) u117 117),(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1773,(R (R Z7550 u52 52) u99 99),Z1773,Z1773⟩,(R u57 Z3022 57),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u7 Z343 7),Z6452,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z2128 121),Z3445,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z6830 u31 31) u68 68) u95 95),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2458,Z3823,(R (R Z5513 u93 93) u96 96)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7145 u74 74) u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2790 62),(R (R Z4518 u38 38) u102 102),(R Z5614 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5819 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1908,(R Z7625 u52 52),Z1908,Z1908⟩,(R u126 Z3195 126),(R (R (R Z5088 u84 84) u91 91) u93 93)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z6592 u31 31) u95 95),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,(R u108 Z2269 108),Z3522,(R Z5294 u117 117)⟩,⟨⟨(R u90 Z895 90),(R (R Z6866 u68 68) u99 99),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u121 Z2535 121),Z3874,(R (R (R Z5536 u38 38) u93 93) u102 102)⟩,⟨⟨(R u57 Z1254 57),(R (R Z7241 u75 75) u99 99),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2878,(R (R Z4908 u84 84) u96 96),(R (R Z5643 u96 96) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5996 u31 31) u68 68) u95 95),Z268,Z268⟩,⟨(R u71 Z2007 71),(R (R Z7773 u31 31) u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3322,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117)⟩,⟨⟨(R Z649 u93 93),(R (R Z6737 u68 68) u74 74),(R Z649 u93 93),(R Z649 u93 93)⟩,Z2346,Z3616,(R (R Z5438 u91 91) u96 96)⟩,⟨⟨Z976,(R Z6964 u99 99),Z976,Z976⟩,(R Z2608 u122 122),Z4094,(R Z5566 u93 93)⟩,⟨⟨(R u62 Z1515 62),(R Z7398 u80 80),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2923,(R (R Z4953 u91 91) u96 96),Z5680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5714 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1741,(R (R (R Z7472 u52 52) u80 80) u99 99),Z1741,Z1741⟩,(R u121 Z2960 121),(R Z4988 u96 96)⟩,⟨⟨(R u71 Z327 71),(R Z6308 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z2082 u102 102),(R Z7831 u99 99),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3388,(R Z5225 u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z6784 u31 31) u68 68) u80 80) u95 95),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u63 Z2413 63),Z3741,(R Z5476 u91 91)⟩,⟨⟨Z1103,(R (R Z7088 u74 74) u99 99),Z1103,Z1103⟩,Z2723,(R Z4423 u96 96),(R (R (R Z5601 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5740 u38 38) u102 102),Z35,Z35⟩,⟨Z1791,(R Z7581 u99 99),Z1791,Z1791⟩,(R u57 Z3033 57),(R (R (R Z5010 u38 38) u102 102) u124 124)⟩,⟨⟨(R u71 Z370 71),Z6476,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z2159 u44 44),Z3471,(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z6848 u31 31) u68 68) u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2480 u44 44) u64 64),Z3835,(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨⟨Z1195,(R (R Z7153 u74 74) u99 99),Z1195,Z1195⟩,Z2825,(R (R Z4530 u38 38) u102 102),(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5833 u117 117) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1923 u117 117),(R Z7672 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3202 126),(R (R Z5108 u84 84) u93 93)⟩,⟨⟨(R Z515 u12 12),(R Z6636 u99 99),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u108 (R u76 Z2277 76) 108),Z3545,(R Z5310 u124 124)⟩,⟨⟨(R u90 Z910 90),(R (R Z6876 u52 52) u68 68),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u121 Z2548 121),Z3879,(R (R (R (R Z5540 u38 38) u93 93) u102 102) u124 124)⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7267 u75 75),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,Z2905,(R Z4922 u91 91),(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,(R Z6012 u68 68),Z287,Z287⟩,⟨(R u71 Z2019 71),(R (R (R Z7789 u31 31) u52 52) u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3328,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨Z653,(R (R Z6743 u68 68) u74 74),Z653,Z653⟩,(R u62 Z2358 62),Z3644,(R Z5448 u91 91)⟩,⟨⟨Z1032,Z6987,Z1032,Z1032⟩,Z2630,(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z7415 u80 80),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,Z2928,(R (R Z4966 u93 93) u96 96),(R Z5685 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5722 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1758,Z7496,Z1758,Z1758⟩,(R (R u121 Z2964 121) u122 122),Z4995⟩,⟨⟨Z334,Z6357,Z334,Z334⟩,Z2105,Z3415,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u95 95),(R (R Z6788 u68 68) u80 80),(R (R (R Z754 u75 75) u80 80) u95 95),(R (R (R Z754 u75 75) u80 80) u95 95)⟩,Z2432,Z3763,(R (R Z5490 u91 91) u117 117)⟩,⟨⟨(R Z1124 u94 94),(R Z7102 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2741 u61 61),Z4482,(R (R (R Z5605 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5747 u38 38) u102 102) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1825,Z7607,Z1825,Z1825⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5034 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z6508 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z2187 u74 74) u122 122),Z3495,(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z6853 u31 31) u68 68) u95 95),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u108 Z2486 108),Z3860,(R Z5525 u93 93)⟩,⟨⟨Z1205,(R (R Z7165 u52 52) u74 74),Z1205,Z1205⟩,(R u63 Z2833 63),Z4590,(R (R Z5623 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5850 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1986 7),(R Z7705 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z609,Z6664,Z609,Z609⟩,(R (R u108 Z2289 108) u124 124),Z3579,(R (R Z5421 u91 91) u93 93)⟩,⟨⟨Z926,(R Z6912 u75 75),Z926,Z926⟩,(R Z2582 u52 52),Z3883,(R (R Z5549 u93 93) u124 124)⟩,⟨⟨(R Z1365 u28 28),(R (R (R Z7276 u52 52) u75 75) u99 99),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2912,(R (R Z4926 u38 38) u102 102),(R (R Z5660 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z6056,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z2035,(R Z7800 u99 99),Z2035,Z2035⟩,Z3351,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩,⟨⟨Z663,(R (R Z6750 u68 68) u75 75),Z663,Z663⟩,(R u126 Z2377 126),Z3656,(R (R (R Z5455 u38 38) u91 91) u102 102)⟩,⟨⟨Z1047,(R Z7014 u52 52),Z1047,Z1047⟩,Z2643,(R (R Z4183 u84 84) u124 124),(R (R (R Z5582 u93 93) u117 117) u124 124)⟩,⟨⟨(R u1 Z1663 1),(R Z7436 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2937 57),(R Z4970 u93 93),(R Z5694 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1763 u102 102),(R Z7539 u99 99),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3018,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u7 Z339 7),Z6408,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z2121 121),Z3424,(R Z5237 u96 96)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z6809 u31 31) u68 68) u95 95),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2451 u127 127),Z3789,(R (R Z5509 u93 93) u96 96)⟩,⟨⟨(R u7 Z1135 7),(R Z7120 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2777 62),Z4502,(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5777 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u108 Z1855 108),(R Z7615 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u62 Z3191 62),(R Z5054 u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z6576 u31 31) u95 95) u99 99),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z2213 u44 44),Z3505,(R (R (R Z5266 u38 38) u102 102) u124 124)⟩,⟨⟨Z877,(R Z6860 u68 68),Z877,Z877⟩,(R Z2504 u80 80),Z3864,(R (R (R Z5532 u38 38) u93 93) u102 102)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),(R Z7210 u75 75),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R (R Z2872 u117 117) u127 127),Z4632,(R Z5632 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5968 u68 68),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1993 7),(R Z7715 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨Z629,Z6708,Z629,Z629⟩,(R Z2318 u61 61),Z3596,(R (R (R (R Z5432 u38 38) u91 91) u96 96) u102 102)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z6939 u80 80) u99 99),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2596,(R Z3903 u84 84),(R (R Z5557 u93 93) u124 124)⟩,⟨⟨(R (R Z1473 u31 31) u61 61),(R Z7325 u99 99),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2917,(R Z4933 u117 117),(R Z5668 u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6076 u99 99),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z2053 u38 38),Z7809,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3359,(R (R (R Z5211 u38 38) u91 91) u102 102)⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z6756 u68 68) u75 75),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,(R u126 Z2390 126),Z3696,(R (R (R Z5459 u38 38) u91 91) u102 102)⟩,⟨⟨Z1076,Z7028,Z1076,Z1076⟩,(R Z2663 u99 99),(R Z4321 u91 91),(R Z5590 u96 96)⟩,⟨⟨(R u65 Z1694 65),(R (R (R (R Z7454 u31 31) u80 80) u95 95) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2947 57),(R (R (R Z4980 u38 38) u96 96) u102 102),(R (R Z5703 u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5711 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1720,(R (R Z7468 u80 80) u99 99),Z1720,Z1720⟩,(R u121 Z2957 121),(R Z4985 u96 96)⟩,⟨⟨(R u71 Z322 71),(R Z6236 u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z2078 u102 102),(R Z7824 u99 99),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3384,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z6779 u68 68) u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u63 Z2407 63),Z3722,(R Z5466 u91 91)⟩,⟨⟨Z1098,(R (R (R Z7059 u31 31) u74 74) u95 95),Z1098,Z1098⟩,Z2704,(R Z4374 u93 93),(R (R (R Z5598 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5735 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1787,(R Z7551 u99 99),Z1787,Z1787⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u7 Z344 7),(R (R Z6460 u31 31) u95 95),(R u7 Z344 7),(R u7 Z344 7)⟩,Z2136,Z3446,(R Z5244 u96 96)⟩,⟨⟨(R u1 Z827 1),(R Z6831 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2463,Z3829,(R (R Z5514 u93 93) u96 96)⟩,⟨⟨Z1182,(R Z7147 u74 74),Z1182,Z1182⟩,(R u126 Z2809 126),(R (R Z4524 u38 38) u102 102),(R (R Z5615 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5828 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7634 u31 31) u95 95),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u126 Z3197 126),(R (R (R Z5100 u84 84) u91 91) u124 124)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R (R Z6596 u31 31) u52 52) u95 95),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,(R u108 (R u76 Z2272 76) 108),Z3524,(R Z5296 u124 124)⟩,⟨⟨(R u90 Z899 90),(R (R Z6868 u68 68) u99 99),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u121 Z2541 121),Z3875,(R (R (R Z5537 u38 38) u93 93) u102 102)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z7243 u75 75),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2888,(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z5645 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6000 u68 68),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z2012 71),(R (R (R Z7777 u31 31) u95 95) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3324,(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124)⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z6739 u31 31) u68 68) u74 74) u95 95),(R Z650 u93 93),(R Z650 u93 93)⟩,Z2348,Z3619,(R (R (R Z5439 u91 91) u96 96) u117 117)⟩,⟨⟨Z982,Z6966,Z982,Z982⟩,(R Z2611 u122 122),(R Z4113 u124 124),(R Z5567 u93 93)⟩,⟨⟨(R u62 Z1516 62),(R Z7400 u80 80),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2924,(R (R (R Z4955 u38 38) u91 91) u102 102),Z5681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5715 u38 38) u102 102) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1746,(R (R Z7481 u52 52) u80 80),Z1746,Z1746⟩,(R u121 Z2961 121),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z6316 u31 31) u80 80) u95 95),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z2086 57),Z7834,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390,(R Z5226 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z6785 u68 68) u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u63 Z2415 63),Z3756,(R (R Z5479 u91 91) u124 124)⟩,⟨⟨Z1105,(R Z7090 u74 74),Z1105,Z1105⟩,Z2726,(R (R (R Z4426 u38 38) u96 96) u102 102),(R (R (R Z5602 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5741 u38 38) u102 102) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1818,Z7583,Z1818,Z1818⟩,(R u57 Z3034 57),(R Z5019 u124 124)⟩,⟨⟨Z387,Z6484,Z387,Z387⟩,(R Z2162 u44 44),Z3472,(R (R Z5259 u38 38) u102 102)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z6849 u31 31) u68 68) u95 95) u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u108 Z2481 108),Z3854,(R (R (R Z5521 u38 38) u93 93) u102 102)⟩,⟨⟨Z1197,(R (R Z7155 u74 74) u99 99),Z1197,Z1197⟩,Z2826,(R (R Z4531 u38 38) u102 102),(R Z5620 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5839 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1977,(R (R Z7699 u31 31) u95 95),Z1977,Z1977⟩,(R u126 Z3207 126),(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨(R Z518 u12 12),(R (R Z6648 u52 52) u99 99),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u108 (R u76 Z2281 76) 108),Z3572,(R (R (R Z5418 u91 91) u93 93) u96 96)⟩,⟨⟨(R Z913 u84 84),(R (R Z6881 u52 52) u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2560,Z3880,(R Z5544 u93 93)⟩,⟨⟨Z1355,(R (R Z7270 u52 52) u75 75),Z1355,Z1355⟩,Z2909,(R Z4923 u93 93),(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨Z290,(R Z6020 u68 68),Z290,Z290⟩,⟨(R u71 Z2023 71),(R (R Z7790 u31 31) u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨Z654,(R (R (R Z6746 u52 52) u68 68) u74 74),Z654,Z654⟩,(R u62 Z2360 62),Z3645,(R Z5451 u91 91)⟩,⟨⟨Z1038,(R (R (R Z7002 u31 31) u95 95) u99 99),Z1038,Z1038⟩,Z2632,(R Z4154 u84 84),(R Z5578 u93 93)⟩,⟨⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z7416 u80 80) u99 99),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,Z2929,(R Z4967 u93 93),Z5687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1760 u102 102),(R Z7515 u99 99),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u62 (R u57 Z2966 57) 62),Z4996⟩,⟨⟨(R u7 Z335 7),(R (R Z6368 u31 31) u95 95),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z2115 121),Z3417,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z768,(R (R Z6790 u68 68) u80 80),Z768,Z768⟩,Z2434,Z3776,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨(R Z1127 u94 94),(R Z7106 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2744 u61 61),Z4486,(R (R (R (R Z5606 u38 38) u96 96) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5748 u38 38) u102 102) u117 117) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1831,Z7609,Z1831,Z1831⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5038 u117 117)⟩,⟨⟨(R u1 Z402 1),Z6512,(R u1 Z402 1),(R u1 Z402 1)⟩,Z2189,Z3498,(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z6854 u31 31) u52 52) u68 68) u95 95),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2488,Z3861,(R Z5526 u93 93)⟩,⟨⟨Z1224,(R (R Z7170 u52 52) u74 74),Z1224,Z1224⟩,(R u63 Z2834 63),Z4594,(R Z5625 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5918 u31 31) u95 95),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1987 7),Z7707,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z615,Z6672,Z615,Z615⟩,Z2295,Z3589,(R (R Z5423 u91 91) u93 93)⟩,⟨⟨Z938,(R (R Z6923 u31 31) u95 95),Z938,Z938⟩,(R Z2586 u52 52),Z3885,(R Z5552 u93 93)⟩,⟨⟨(R (R Z1469 u31 31) u61 61),(R (R Z7285 u52 52) u75 75),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2913,Z4927,(R (R (R Z5661 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z6057,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z2047,(R (R Z7801 u52 52) u99 99),Z2047,Z2047⟩,Z3352,(R (R Z5190 u84 84) u124 124)⟩,⟨⟨Z664,(R (R Z6751 u68 68) u75 75),Z664,Z664⟩,(R u126 Z2380 126),Z3663,(R (R (R Z5456 u38 38) u91 91) u102 102)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z7017 u99 99),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,Z2646,(R (R Z4184 u84 84) u124 124),(R (R (R Z5587 u38 38) u96 96) u102 102)⟩,⟨⟨(R u1 Z1668 1),(R (R Z7437 u80 80) u99 99),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2940 57),(R (R Z4975 u93 93) u117 117),Z5695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5730 u38 38) u102 102) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1767,Z7541,Z1767,Z1767⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5003 u38 38) u102 102)⟩,⟨⟨(R u7 Z340 7),(R (R Z6416 u31 31) u95 95),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z2123 121),Z3425,(R Z5238 u96 96)⟩,⟨⟨Z811,(R Z6810 u68 68),Z811,Z811⟩,(R Z2452 u127 127),Z3801,(R (R (R (R Z5510 u38 38) u93 93) u96 96) u102 102)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7121 u74 74) u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2781 62),(R Z4506 u124 124),(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5783 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1871,(R (R Z7616 u52 52) u99 99),Z1871,Z1871⟩,(R u62 Z3192 62),(R (R (R Z5062 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z6580 u31 31) u95 95),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u108 Z2216 108),Z3512,(R Z5273 u117 117)⟩,⟨⟨(R Z885 u26 26),(R (R Z6861 u52 52) u68 68),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u57 Z2509 57),Z3866,(R (R (R Z5533 u38 38) u93 93) u102 102)⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z7220 u75 75) u99 99),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4636 u117 117),(R Z5633 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5972 u68 68) u80 80),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1995 7),(R (R Z7716 u52 52) u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318,(R (R (R Z5138 u38 38) u84 84) u102 102)⟩,⟨⟨Z632,(R (R (R Z6731 u68 68) u74 74) u75 75),Z632,Z632⟩,Z2336,Z3613,(R (R Z5433 u91 91) u96 96)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z6941 u80 80),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,Z2602,(R (R Z4080 u38 38) u102 102),(R Z5559 u93 93)⟩,⟨⟨(R u62 Z1504 62),(R Z7370 u99 99),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2920,Z4934,Z5669⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z6136 u31 31) u74 74) u95 95),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z2054 u38 38),(R Z7810 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3372,(R Z5215 u91 91)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z6757 u68 68) u75 75) u99 99),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u126 Z2393 126),Z3706,(R (R (R (R Z5460 u38 38) u91 91) u102 102) u117 117)⟩,⟨⟨Z1077,(R Z7029 u52 52),Z1077,Z1077⟩,(R Z2664 u99 99),(R Z4322 u91 91),(R Z5591 u96 96)⟩,⟨⟨(R u65 Z1695 65),(R (R (R Z7456 u31 31) u80 80) u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u57 Z2948 57) u61 61),(R Z4981 u96 96),(R Z5705 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5712 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1726,(R (R Z7469 u80 80) u99 99),Z1726,Z1726⟩,(R u121 Z2958 121),(R Z4986 u96 96)⟩,⟨⟨(R u71 Z324 71),Z6248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z2079 u102 102),(R Z7826 u99 99),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3385,(R Z5223 u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z6780 u68 68) u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 Z2409 63),Z3735,(R Z5470 u91 91)⟩,⟨⟨Z1101,(R (R (R (R Z7073 u31 31) u74 74) u80 80) u95 95),Z1101,Z1101⟩,(R (R Z2717 u84 84) u124 124),(R (R Z4416 u93 93) u124 124),(R (R (R Z5599 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5736 u38 38) u102 102) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1788,(R Z7559 u52 52),Z1788,Z1788⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z5008 u38 38) u102 102) u117 117)⟩,⟨⟨(R u71 Z363 71),(R Z6468 u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,Z2141,Z3469,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u1 Z828 1),(R (R Z6832 u68 68) u99 99),(R u1 Z828 1),(R u1 Z828 1)⟩,(R (R Z2475 u44 44) u64 64),Z3830,(R (R Z5516 u93 93) u96 96)⟩,⟨⟨Z1187,(R Z7149 u74 74),Z1187,Z1187⟩,(R u126 Z2813 126),(R (R Z4526 u38 38) u102 102),(R Z5617 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z7658 u31 31) u52 52) u95 95),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R u126 Z3198 126),(R (R Z5105 u84 84) u93 93)⟩,⟨⟨Z509,(R (R Z6600 u31 31) u95 95),Z509,Z509⟩,(R u108 Z2273 108),Z3528,(R Z5299 u117 117)⟩,⟨⟨(R u90 Z907 90),(R Z6869 u68 68),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u121 Z2542 121),Z3876,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z7260 u31 31) u75 75) u95 95),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2900 u52 52) u64 64),(R Z4918 u84 84),(R (R (R Z5648 u96 96) u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z6004 u68 68) u99 99),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z2013 71),(R (R Z7782 u31 31) u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3326,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R Z651 u93 93),(R (R Z6740 u68 68) u74 74),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u62 Z2351 62),Z3620,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6975 u99 99),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R Z2612 u122 122),(R Z4114 u124 124),(R (R Z5568 u93 93) u117 117)⟩,⟨⟨(R u62 Z1520 62),(R Z7406 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2925,(R Z4956 u91 91),(R Z5683 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5719 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1752,(R (R Z7492 u31 31) u95 95),Z1752,Z1752⟩,(R u121 Z2962 121),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u71 Z331 71),(R Z6332 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z2089 57),Z3412,(R Z5228 u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z6786 u68 68) u80 80) u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u63 Z2417 63),Z3760,(R Z5481 u91 91)⟩,⟨⟨Z1114,(R Z7099 u74 74),Z1114,Z1114⟩,Z2735,(R (R Z4464 u96 96) u124 124),(R (R (R Z5603 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1819,(R (R Z7600 u31 31) u95 95),Z1819,Z1819⟩,(R u121 Z3058 121),(R Z5027 u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z6497 u31 31) u95 95),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u108 Z2164 108),Z3488,(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z6850 u31 31) u68 68) u95 95),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2482,Z3858,(R Z5522 u93 93)⟩,⟨⟨Z1200,(R (R (R Z7156 u52 52) u74 74) u99 99),Z1200,Z1200⟩,(R u63 Z2827 63),(R (R (R Z4546 u38 38) u102 102) u124 124),(R (R Z5621 u96 96) u117 117)⟩⟩,⟨⟨⟨Z164,(R Z5845 u124 124),Z164,Z164⟩,⟨(R u7 Z1981 7),(R (R Z7700 u31 31) u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z5113 u84 84) u93 93) u124 124)⟩,⟨⟨Z599,(R Z6652 u99 99),Z599,Z599⟩,(R u108 (R u76 Z2283 76) 108),Z3574,(R (R Z5419 u91 91) u93 93)⟩,⟨⟨Z919,(R (R (R Z6892 u31 31) u74 74) u95 95),Z919,Z919⟩,Z2566,Z3881,(R Z5545 u93 93)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R (R Z7273 u75 75) u99 99),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2910,(R Z4924 u96 96),(R (R Z5657 u38 38) u102 102)⟩⟩,⟨⟨⟨Z294,Z6048,Z294,Z294⟩,⟨(R Z2024 u99 99),(R (R (R Z7796 u31 31) u52 52) u95 95),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3335,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨Z656,(R (R Z6747 u68 68) u74 74),Z656,Z656⟩,(R u62 Z2364 62),Z3647,(R (R Z5452 u91 91) u124 124)⟩,⟨⟨Z1041,(R Z7009 u99 99),Z1041,Z1041⟩,(R Z2635 u52 52),(R Z4162 u84 84),(R (R Z5579 u93 93) u124 124)⟩,⟨⟨(R (R Z1632 u28 28) u64 64),(R Z7418 u80 80),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2930,(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z5689 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5725 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1761 u102 102),Z7517,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u62 (R u57 Z2970 57) 62),Z4999⟩,⟨⟨(R u7 Z336 7),Z6380,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 Z2117 121),Z3418,(R Z5235 u96 96)⟩,⟨⟨Z772,(R (R (R Z6791 u52 52) u68 68) u80 80),Z772,Z772⟩,(R Z2448 u127 127),Z3778,(R (R Z5501 u91 91) u124 124)⟩,⟨⟨(R Z1128 u94 94),(R (R Z7111 u74 74) u99 99),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2772,Z4490,(R Z5608 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5750 u38 38) u102 102) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7612 u99 99),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5043 u117 117)⟩,⟨⟨(R u1 Z405 1),Z6516,(R u1 Z405 1),(R u1 Z405 1)⟩,Z2207,Z3500,(R (R (R Z5264 u38 38) u102 102) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z6855 u31 31) u68 68) u95 95),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 Z2491 108),Z3862,(R (R Z5528 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z7197 u75 75) u80 80),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,(R u63 Z2836 63),Z4610,(R (R Z5628 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5960 u68 68) u74 74),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1990 7),(R Z7712 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3304 126),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z621,(R Z6684 u52 52),Z621,Z621⟩,Z2302,Z3591,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩,⟨⟨Z940,(R Z6925 u99 99),Z940,Z940⟩,Z2589,Z3886,(R (R Z5555 u93 93) u117 117)⟩,⟨⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z7298 u31 31) u80 80) u95 95),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2914,Z4931,Z5665⟩⟩,⟨⟨⟨(R Z298 u102 102),Z6060,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z2048,(R Z7802 u99 99),Z2048,Z2048⟩,Z3353,(R (R Z5208 u91 91) u93 93)⟩,⟨⟨Z687,(R (R Z6753 u68 68) u75 75),Z687,Z687⟩,(R u126 Z2384 126),Z3689,(R (R (R Z5457 u38 38) u91 91) u102 102)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z7019 u99 99),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R Z2660 u99 99),Z4206,(R Z5588 u96 96)⟩,⟨⟨(R u1 Z1672 1),(R Z7439 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2941 57),(R (R Z4977 u93 93) u124 124),(R Z5696 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5732 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1768,(R Z7546 u99 99),Z1768,Z1768⟩,(R u57 Z3020 57),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u7 Z341 7),Z6428,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z2125 121),Z3427,(R Z5240 u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z6811 u68 68) u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2453 u127 127),Z3803,(R (R Z5511 u93 93) u96 96)⟩,⟨⟨(R u7 Z1141 7),(R (R (R (R Z7138 u31 31) u74 74) u95 95) u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2783 62),(R (R Z4514 u38 38) u102 102),(R Z5612 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5792 u117 117),Z88,Z88⟩,⟨(R Z1893 u38 38),(R Z7617 u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u62 Z3193 62),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R Z462 u12 12),(R (R Z6584 u31 31) u95 95),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u108 Z2221 108),Z3519,Z5274⟩,⟨⟨Z887,(R (R Z6863 u68 68) u99 99),Z887,Z887⟩,(R u57 Z2512 57),Z3868,(R (R (R Z5534 u38 38) u93 93) u102 102)⟩,⟨⟨Z1235,(R Z7222 u75 75),Z1235,Z1235⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4666 u124 124),(R (R Z5634 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5984 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1996 7),(R Z7725 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319,(R (R (R Z5141 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z6733 u68 68) u74 74) u80 80),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2342,Z3614,(R (R Z5435 u91 91) u96 96)⟩,⟨⟨Z971,Z6954,Z971,Z971⟩,Z2605,Z4082,(R (R Z5562 u93 93) u117 117)⟩,⟨⟨(R u62 Z1509 62),Z7372,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2921,(R Z4935 u124 124),(R Z5676 u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z6172 u75 75),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z2055,(R Z7818 u99 99),Z2055,Z2055⟩,Z3373,(R (R Z5218 u91 91) u117 117)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z6759 u68 68) u75 75),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z2401,Z3708,(R (R (R Z5461 u38 38) u91 91) u102 102)⟩,⟨⟨Z1080,(R (R Z7045 u74 74) u75 75),Z1080,Z1080⟩,(R Z2665 u99 99),(R Z4323 u91 91),(R Z5592 u96 96)⟩,⟨⟨(R Z1706 u99 99),(R (R Z7461 u80 80) u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2954 121),(R Z4982 u96 96),(R (R Z5708 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16506 ok16506)
