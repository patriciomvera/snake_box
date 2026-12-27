import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s11112 : Store4 := (node (node (node (node (node (lf 286725) (lf 40136939708425) (lf 3506553) (lf 286725)) (node (lf 810733704834072708) (lf 12544308436063486623764) (lf 139651399532616) (lf 810733704834072708)) (node (lf 15235113123) (lf 125909249589412) (lf 666607518621007880) (lf 15235113123)) (node (lf 828761849185206420) (lf 140204243271902) (lf 8191210142822503530532) (lf 828761849185206420))) (node (node (lf 11074117765) (lf 972888033719779464) (lf 8412616103305648078876) (lf 11074117765)) (node (lf 50031738724379) (lf 8120901705) (lf 8855464092651374805076) (lf 50031738724379)) (node (lf 12416589961) (lf 1071985919098699946) (lf 891787499989942280) (lf 12416589961)) (node (lf 1564735) (lf 3326223) (lf 972885278631592004) (lf 1564735))) (node (node (lf 1695889) (lf 7449862223) (lf 9371900847131911159852) (lf 1695889)) (node (lf 1302559) (lf 1826911) (lf 2031736) (lf 1302559)) (node (lf 3288719399) (lf 811091) (lf 666609717644263436) (lf 3288719399)) (node (lf 13356277955) (lf 3391803) (lf 13356277955) (lf 13356277955))) (node (node (lf 1450129) (lf 16175079625) (lf 9150611983537613340730) (lf 1450129)) (node (lf 270365) (lf 15101272225) (lf 136355146301546) (lf 270365)) (node (lf 1450033) (lf 17114800375) (lf 7010483405318030360596) (lf 1450033)) (node (lf 8412670172896167502018) (lf 3539285) (lf 8412670172896167502018) (lf 8412670172896167502018)))) (node (node (node (lf 1335429) (lf 57730333745221) (lf 3375485) (lf 1335429)) (node (lf 954862087519248516) (lf 119311307415701) (lf 116561923440716) (lf 954862087519248516)) (node (lf 12148056227) (lf 66527500738633) (lf 828750301493461000) (lf 12148056227)) (node (lf 16644513972) (lf 3252619) (lf 1071961177267748926) (lf 16644513972))) (node (node (lf 13221798021) (lf 129207314784459) (lf 8412724189696705167388) (lf 13221798021)) (node (lf 120407060603027) (lf 136904298930377) (lf 8855491114249139077204) (lf 120407060603027)) (node (lf 101166211170440) (lf 140203907735759) (lf 5903624713299868942348) (lf 101166211170440)) (node (lf 140200551866527) (lf 3326247) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 113261375897744) (lf 1958095) (lf 9150611975841031946284) (lf 113261375897744)) (node (lf 6375596059) (lf 140202833862875) (lf 139654620758136) (lf 6375596059)) (node (lf 4228243495) (lf 1859795) (lf 7305604284502109274124) (lf 4228243495)) (node (lf 13624729795) (lf 3408193) (lf 13624729795) (lf 13624729795))) (node (node (lf 14161191059) (lf 1008919579920498832) (lf 9150666026733141884986) (lf 14161191059)) (node (lf 1008894837821505680) (lf 15369789635) (lf 9150666053121420951658) (lf 1008894837821505680)) (node (lf 1080961229026328720) (lf 1693419988264583272) (lf 855785094202769428) (lf 1080961229026328720)) (node (lf 8412670172895966150788) (lf 3408225) (lf 8412670172895966150788) (lf 8412670172895966150788)))) (node (node (node (lf 1597603) (lf 13490512069) (lf 3473789) (lf 1597603)) (node (lf 2214780949) (lf 1777753) (lf 136353133035596) (lf 2214780949)) (node (lf 15369281669) (lf 1925227) (lf 7231979435594699227144) (lf 15369281669)) (node (lf 12819325083) (lf 3383707) (lf 8781532989073698357310) (lf 12819325083))) (node (node (lf 109960827576452) (lf 13758980293) (lf 125354795368476) (lf 109960827576452)) (node (lf 981886983952629915) (lf 136354476007624) (lf 9372026969911710318676) (lf 981886983952629915)) (node (lf 10994736874783114616866) (lf 1080995317913600174) (lf 6493920523659648335884) (lf 10994736874783114616866)) (node (lf 139650795946142) (lf 3244337) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 3288604689) (lf 14966972615) (lf 1474612) (lf 3288604689)) (node (lf 14966595743) (lf 1144037465621479582) (lf 131956697071716) (lf 14966595743)) (node (lf 11879702695) (lf 991349) (lf 7010528436916257636364) (lf 11879702695)) (node (lf 55531042054213) (lf 3211591) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 12013756563) (lf 1080987069563076752) (lf 1638472) (lf 12013756563)) (node (lf 2617548835) (lf 57731139018789) (lf 855777395541000234) (lf 2617548835)) (node (lf 12148170915) (lf 136905708208312) (lf 855785094336987158) (lf 12148170915)) (node (lf 113263121064130) (lf 3457381) (lf 113263121064130) (lf 113263121064130)))) (node (node (node (lf 9463472261) (lf 14564270277) (lf 3408255) (lf 9463472261)) (node (lf 5972877321) (lf 66526426865737) (lf 136353669906516) (lf 5972877321)) (node (lf 12416508069) (lf 130857656139978) (lf 7305793433487435923464) (lf 12416508069)) (node (lf 1532061) (lf 3211535) (lf 8781623061066245931070) (lf 1532061))) (node (node (lf 647199) (lf 6375989323) (lf 9372062967922403770396) (lf 647199)) (node (lf 18143888187405) (lf 122610245001371) (lf 136354475212896) (lf 18143888187405)) (node (lf 1053944578930204834) (lf 62129856913457) (lf 7305577262904345001996) (lf 1053944578930204834)) (node (lf 21475344416) (lf 3506485) (lf 21475344416) (lf 21475344416))) (node (node (lf 11879456905) (lf 15101173961) (lf 9371900854828492554298) (lf 11879456905)) (node (lf 12819095703) (lf 193520556769312) (lf 9150639028225121796196) (lf 12819095703)) (node (lf 12819226795) (lf 2023543) (lf 7010456383720266088468) (lf 12819226795)) (node (lf 125908377215173) (lf 3195211) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 3557007381) (lf 14295916691) (lf 8634103157169387765832) (lf 3557007381)) (node (lf 11476983971) (lf 13134604255219358924836) (lf 5903588682303826657288) (lf 11476983971)) (node (lf 12148170917) (lf 1720444884563640382) (lf 7305631313796454940698) (lf 12148170917)) (node (lf 13826056386) (lf 3482023) (lf 13826056386) (lf 13826056386))))) (node (node (node (node (lf 548869) (lf 57730333745223) (lf 3539321) (lf 548869)) (node (lf 954848892909928580) (lf 12544308436063486509076) (lf 8855491107652069310536) (lf 954848892909928580)) (node (lf 8338730055520019054755) (lf 15369535652) (lf 828744803935240200) (lf 8338730055520019054755)) (node (lf 4228177943) (lf 140204243140798) (lf 882809992917844030) (lf 4228177943))) (node (node (lf 13221601413) (lf 12175328519692063694914) (lf 109961632350236) (lf 13221601413)) (node (lf 10404369013426501148690) (lf 123709622493385) (lf 9150611997831264501844) (lf 10404369013426501148690)) (node (lf 828759099600830600) (lf 1957999) (lf 972852293282758664) (lf 828759099600830600)) (node (lf 516155) (lf 3195163) (lf 972886378143219782) (lf 516155))) (node (node (lf 1433759) (lf 1695947) (lf 1409068) (lf 1433759)) (node (lf 2214846487) (lf 69825498701915) (lf 2080894) (lf 2214846487)) (node (lf 4228259887) (lf 2023651) (lf 8781316788803793485836) (lf 4228259887)) (node (lf 13624713411) (lf 3522875) (lf 13624713411) (lf 13624713411))) (node (node (lf 1204243) (lf 15101141137) (lf 9371972912422530613306) (lf 1204243)) (node (lf 6509830173) (lf 123709958062240) (lf 136355548954736) (lf 6509830173)) (node (lf 7583703085) (lf 17047683319) (lf 7231844334202947633172) (lf 7583703085)) (node (lf 7822338331541218279556) (lf 3277151) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 1597573) (lf 48933166948361) (lf 3391869) (lf 1597573)) (node (lf 10604437650) (lf 118761551708356) (lf 9150539935839179931724) (lf 10604437650)) (node (lf 15369281699) (lf 66528037642313) (lf 720650714149552136) (lf 15369281699)) (node (lf 1531963) (lf 3318163) (lf 7305793463174249873470) (lf 1531963))) (node (node (lf 1188989885118226436) (lf 981897982156300482) (lf 123155772080156) (lf 1188989885118226436)) (node (lf 120409073885339) (lf 123159866671304) (lf 9150639019429028773972) (lf 120409073885339)) (node (lf 101166882275464) (lf 140203773485231) (lf 6051198665889813790732) (lf 101166882275464)) (node (lf 105015844126878) (lf 3195179) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 1187857) (lf 13893198023) (lf 136350985551916) (lf 1187857)) (node (lf 6375596055) (lf 140202699612319) (lf 9150612001129799385178) (lf 6375596055)) (node (lf 7449468967) (lf 1859763) (lf 7010483400919983849484) (lf 7449468967)) (node (lf 1613893) (lf 3522881) (lf 1613893) (lf 1613893))) (node (node (lf 10403111059) (lf 1080977173958426768) (lf 9372062984415078187066) (lf 10403111059)) (node (lf 123156108132508) (lf 15369789603) (lf 9372063010803357253738) (lf 123156108132508)) (node (lf 434227) (lf 1693419988264583256) (lf 7969849205141493235732) (lf 434227)) (node (lf 8412670172896167501956) (lf 3490145) (lf 8412670172896167501956) (lf 8412670172896167501956)))) (node (node (node (lf 106663500726404) (lf 119310502125765) (lf 3539325) (lf 106663500726404)) (node (lf 1543675913) (lf 53332287332425) (lf 9372062994310682837068) (lf 1543675913)) (node (lf 161631296610338) (lf 61030076604459) (lf 7305766411889671651336) (lf 161631296610338)) (node (lf 105015911276699) (lf 3178761) (lf 891817186803892286) (lf 105015911276699))) (node (node (lf 42334217805837) (lf 112713499443340) (lf 9150611967044938924060) (lf 42334217805837)) (node (lf 18143888236565) (lf 1117015867454554312) (lf 1785946) (lf 18143888236565)) (node (lf 10994736881380318601250) (lf 9372026984762365821102) (lf 828743704692031500) (lf 10994736881380318601250)) (node (lf 1144019321196232862) (lf 3375413) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 9731940489) (lf 16040714439) (lf 8412670162993851039802) (lf 9731940489)) (node (lf 10671579287) (lf 9371954918371161129118) (lf 136354743648356) (lf 10671579287)) (node (lf 12819243183) (lf 958565) (lf 7969849200743446724620) (lf 12819243183)) (node (lf 55531042086981) (lf 3227975) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 14161240211) (lf 6107603027) (lf 131954818023496) (lf 14161240211)) (node (lf 2885984291) (lf 13134604255219359170628) (lf 999903578733396030) (lf 2885984291)) (node (lf 12148170899) (lf 16711876792) (lf 972878684648833046) (lf 12148170899)) (node (lf 113263121064130) (lf 3309929) (lf 113263121064130) (lf 113263121064130)))) (node (node (node (lf 10000343173) (lf 13490495625) (lf 3539327) (lf 10000343173)) (node (lf 2214764553) (lf 8120901717) (lf 139652204838996) (lf 2214764553)) (node (lf 12416589991) (lf 130857656139946) (lf 7969876220142187741192) (lf 12416589991)) (node (lf 1482925) (lf 3244303) (lf 1071961172301643838) (lf 1482925))) (node (node (lf 1216014783430770704) (lf 7449731147) (lf 8412670155297269645356) (lf 1216014783430770704)) (node (lf 10805813403) (lf 122060489244874) (lf 1867876) (lf 10805813403)) (node (lf 26941055131685) (lf 16175194289) (lf 7453151215494289850380) (lf 26941055131685)) (node (lf 175926021586976) (lf 3522869) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 1187977) (lf 16174915785) (lf 1523770) (lf 1187977)) (node (lf 14966579351) (lf 15101321433) (lf 9150666049822886068324) (lf 14966579351)) (node (lf 16040452267) (lf 8523817079) (lf 7231817312605183361044) (lf 16040452267)) (node (lf 117111478853765) (lf 3424597) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 5704687637) (lf 14698569923) (lf 128656283091016) (lf 5704687637)) (node (lf 12013854883) (lf 15369781444) (lf 5682263782215928414216) (lf 12013854883)) (node (lf 12148170901) (lf 1720444884563509310) (lf 7969849208440028119066) (lf 12148170901)) (node (lf 1646665) (lf 3252619) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 548899) (lf 48933166964745) (lf 3187075) (lf 548899)) (node (lf 954862087519248530) (lf 119311307530389) (lf 9150639012831959007304) (lf 954862087519248530)) (node (lf 1351717) (lf 66528037642341) (lf 675614717875765256) (lf 1351717)) (node (lf 1396180759832051734) (lf 140203706269886) (lf 972881985465417790) (lf 1396180759832051734))) (node (node (lf 11074183301) (lf 129206509478091) (lf 116558702215196) (lf 11074183301)) (node (lf 120407194837147) (lf 136904298930389) (lf 128657088397396) (lf 120407194837147)) (node (lf 101166882275492) (lf 69826572574827) (lf 5534689831825006821388) (lf 101166882275492)) (node (lf 1040447) (lf 3162407) (lf 1040447) (lf 1040447))) (node (node (lf 1695903) (lf 1695943) (lf 125355869110316) (lf 1695903)) (node (lf 6375612447) (lf 12913153249393756454942) (lf 136355548954736) (lf 6375612447)) (node (lf 7449485359) (lf 2023635) (lf 7010456379322219577356) (lf 7449485359)) (node (lf 14161584323) (lf 3350935) (lf 14161584323) (lf 14161584323))) (node (node (lf 10134659219) (lf 16175079569) (lf 131953878499386) (lf 10134659219)) (node (lf 794657) (lf 7181475939) (lf 139654083887216) (lf 794657)) (node (lf 11216124826914795126800) (lf 2039929) (lf 7305631310497920057364) (lf 11216124826914795126800)) (node (lf 8412634141899923931268) (lf 3318163) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 1335443) (lf 57729259970569) (lf 3416479) (lf 1335443)) (node (lf 1237138) (lf 118761551708308) (lf 125358016593996) (lf 1237138)) (node (lf 12148056197) (lf 1621361844068098148) (lf 855785093397463048) (lf 12148056197)) (node (lf 1414164371814629418) (lf 3416479) (lf 8191237178713918963774) (lf 1414164371814629418))) (node (node (lf 9731907717) (lf 1053955576194228418) (lf 8634085118581622439964) (lf 9731907717)) (node (lf 120409073901723) (lf 136354476007636) (lf 9371999948313946046548) (lf 120409073901723)) (node (lf 101166882259080) (lf 1144046262788374734) (lf 6124985642184786214924) (lf 101166882259080)) (node (lf 139650796044462) (lf 3178801) (lf 139650796044462) (lf 139650796044462))) (node (node (lf 2214731785) (lf 14966972619) (lf 9150666019036560490540) (lf 2214731785)) (node (lf 10805829783) (lf 1144037465621479630) (lf 128657893703776) (lf 10805829783)) (node (lf 7449600047) (lf 1728691) (lf 7231844329804901122060) (lf 7449600047)) (node (lf 46734412161093) (lf 3547567) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 12013723795) (lf 1080987069697327248) (lf 112163608428616) (lf 12013723795)) (node (lf 123156108132496) (lf 15772442819) (lf 9372063014101892137072) (lf 123156108132496)) (node (lf 483379) (lf 16712122584) (lf 828750302432985110) (lf 483379)) (node (lf 1468216364308684866) (lf 3514795) (lf 1468216364308684866) (lf 1468216364308684866)))) (node (node (node (lf 2483101701) (lf 14564270279) (lf 3359103) (lf 2483101701)) (node (lf 2214780937) (lf 66526963769429) (lf 123159530176596) (lf 2214780937)) (node (lf 11745419427) (lf 131407411962059) (lf 855758702970912776) (lf 11745419427)) (node (lf 105015911211163) (lf 3227913) (lf 8781541996272953114686) (lf 105015911211163))) (node (node (lf 774704907479523460) (lf 1695823) (lf 131951865233436) (lf 774704907479523460)) (node (lf 18143888236557) (lf 1794139) (lf 136354072559706) (lf 18143888236557)) (node (lf 837765199746654370) (lf 1144046262788145326) (lf 7010429357724455305228) (lf 837765199746654370)) (node (lf 4228259873) (lf 3391797) (lf 4228259873) (lf 4228259873))) (node (node (lf 1187981) (lf 15101190349) (lf 8855392020763685584954) (lf 1187981)) (node (lf 12819095707) (lf 1843297) (lf 139653278580836) (lf 12819095707)) (node (lf 16040468655) (lf 958549) (lf 828744804740546580) (lf 16040468655)) (node (lf 117111478853827) (lf 3293511) (lf 117111478853827) (lf 117111478853827))) (node (node (lf 7748434236364146507923) (lf 14698586323) (lf 136352864600136) (lf 7748434236364146507923)) (node (lf 2886000675) (lf 13134604255219359170596) (lf 5460866824533992112136) (lf 2886000675)) (node (lf 1387172460461703204) (lf 3113076) (lf 7010483408616565243930) (lf 1387172460461703204)) (node (lf 13423403202) (lf 3342697) (lf 13423403202) (lf 13423403202)))) (node (node (node (lf 11074084997) (lf 119310502109321) (lf 7527172387765978988572) (lf 11074084997)) (node (lf 5972959241) (lf 6510288969) (lf 125358553464916) (lf 5972959241)) (node (lf 12416508041) (lf 130857655943338) (lf 882780300735184904) (lf 12416508041)) (node (lf 1482909) (lf 3260687) (lf 7969885260326791331908) (lf 1482909))) (node (node (lf 1302673) (lf 6375989319) (lf 8855392013067104190508) (lf 1302673)) (node (lf 10537361557) (lf 122060489244826) (lf 136354743648356) (lf 10537361557)) (node (lf 1433647) (lf 16175186096) (lf 7969660049559096819724) (lf 1433647)) (node (lf 4765294659) (lf 3408183) (lf 4765294659) (lf 4765294659))) (node (node (lf 11879587985) (lf 16175079629) (lf 139650460008506) (lf 11879587985)) (node (lf 14966841503) (lf 123710025179297) (lf 9372026978707803340900) (lf 14966841503)) (node (lf 16040452263) (lf 991351) (lf 7305604288900155785236) (lf 16040452263)) (node (lf 125907840311429) (lf 3473749) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 117110136283283) (lf 46734814781461) (lf 131954818023496) (lf 117110136283283)) (node (lf 15235080355) (lf 15369781412) (lf 5903624711100845686792) (lf 15235080355)) (node (lf 12416622741) (lf 140204310388959) (lf 855785095008075808) (lf 12416622741)) (node (lf 48933166964805) (lf 3408249) (lf 48933166964805) (lf 48933166964805))))) (node (node (node (node (lf 1204357) (lf 57729259986953) (lf 3219847) (lf 1204357)) (node (lf 954862087049461892) (lf 117112149942421) (lf 9150666034429723279432) (lf 954862087049461892)) (node (lf 55528894341157) (lf 62129454227529) (lf 5903651732698609958920) (lf 55528894341157)) (node (lf 16711622837) (lf 3187075) (lf 104465953521726) (lf 16711622837))) (node (node (lf 13221666949) (lf 129206375243971) (lf 1277980) (lf 13221666949)) (node (lf 102814874558611) (lf 136903762026697) (lf 136353669906516) (lf 102814874558611)) (node (lf 96768164659336) (lf 140203907735787) (lf 5682263784414951669772) (lf 96768164659336)) (node (lf 8523341883) (lf 3309863) (lf 8523341883) (lf 8523341883))) (node (node (lf 1695919) (lf 1827023) (lf 8855464070661142249516) (lf 1695919)) (node (lf 2080595991) (lf 12913288357382577569822) (lf 139654083887216) (lf 2080595991)) (node (lf 3154468903) (lf 2023603) (lf 7231817308207136849932) (lf 3154468903)) (node (lf 15235326147) (lf 3375425) (lf 15235326147) (lf 15235326147))) (node (node (lf 10403094675) (lf 1080987069697327304) (lf 136351925076026) (lf 10403094675)) (node (lf 88521290514576) (lf 15772459235) (lf 139654620758136) (lf 88521290514576)) (node (lf 16174686353) (lf 13872496543863466164312) (lf 720657311219318804) (lf 16174686353)) (node (lf 8412670170696942895236) (lf 3342687) (lf 8412670170696942895236) (lf 8412670170696942895236)))) (node (node (node (lf 1597587) (lf 57730333745161) (lf 3441021) (lf 1597587)) (node (lf 1294487) (lf 117112082825364) (lf 9150611993433217990732) (lf 1294487)) (node (lf 15369412773) (lf 1621357445551784008) (lf 972878683709308936) (lf 15369412773)) (node (lf 1414164371814629402) (lf 3449251) (lf 882809987549134910) (lf 1414164371814629402))) (node (node (lf 13490069641) (lf 1053962173398212802) (lf 9150593952646429409308) (lf 13490069641)) (node (lf 837756402579759250) (lf 136354006204616) (lf 9150666041026793046100) (lf 837756402579759250)) (node (lf 58827831877675) (lf 1144046262788374702) (lf 6272559594774731063308) (lf 58827831877675)) (node (lf 139650796044446) (lf 3211569) (lf 139650796044446) (lf 139650796044446))) (node (node (lf 3288473609) (lf 16040714443) (lf 9372062976718496792620) (lf 3288473609)) (node (lf 12819112095) (lf 1008928926708908190) (lf 128658162139236) (lf 12819112095)) (node (lf 11879702699) (lf 135255098540210) (lf 7305631306099873546252) (lf 11879702699)) (node (lf 55530505183301) (lf 3162439) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 14161207443) (lf 1080987069697294480) (lf 123158724870216) (lf 14161207443)) (node (lf 123156108116112) (lf 15772442787) (lf 855771897982861344) (lf 123156108116112)) (node (lf 12550840499) (lf 16712122552) (lf 720658410730946582) (lf 12550840499)) (node (lf 179225630400578) (lf 3424613) (lf 179225630400578) (lf 179225630400578)))) (node (node (node (lf 4630585349) (lf 13490512009) (lf 3383707) (lf 4630585349)) (node (lf 5972959255) (lf 6510288981) (lf 1736788) (lf 5972959255)) (node (lf 11678310562) (lf 131407411765419) (lf 8781505937789120135176) (lf 11678310562)) (node (lf 1532085) (lf 3162383) (lf 972881980096708670) (lf 1532085))) (node (node (lf 918828892453707908) (lf 5302214727) (lf 136349911810076) (lf 918828892453707908)) (node (lf 15944730714125) (lf 52232909840411) (lf 1835104) (lf 15944730714125)) (node (lf 1053944579064430763) (lf 1144045712696787118) (lf 7231790286609372577804) (lf 1053944579064430763)) (node (lf 21475344432) (lf 3424565) (lf 21475344432) (lf 21475344432))) (node (node (lf 10805715081) (lf 15101190345) (lf 9150539925943575281722) (lf 10805715081)) (node (lf 14966579355) (lf 1585320401457315872) (lf 8855491123045232099428) (lf 14966579355)) (node (lf 11745452199) (lf 958517) (lf 675621314945531924) (lf 11745452199)) (node (lf 125907840311491) (lf 3342663) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 1220629) (lf 14295916739) (lf 125357748158536) (lf 1220629)) (node (lf 11208532131) (lf 13134604253569890156580) (lf 5682227753418909384712) (lf 11208532131)) (node (lf 1387172460461703188) (lf 2089087) (lf 7231844337501482516506) (lf 1387172460461703188)) (node (lf 13826064583) (lf 3285391) (lf 13826064583) (lf 13826064583)))) (node (node (node (lf 13221568645) (lf 14564270217) (lf 7822320292945868685340) (lf 13221568645)) (node (lf 1269787) (lf 8120967257) (lf 8634103163766457532500) (lf 1269787)) (node (lf 12416491657) (lf 129207784521898) (lf 7969885227341442498568) (lf 12416491657)) (node (lf 1417373) (lf 3293455) (lf 891820485338775620) (lf 1417373))) (node (node (lf 1433745) (lf 7449731143) (lf 9150539918246993887276) (lf 1433745)) (node (lf 720662262378037388) (lf 122060489179290) (lf 1966192) (lf 720662262378037388)) (node (lf 3288719403) (lf 974947) (lf 8191020978444014092300) (lf 3288719403)) (node (lf 5033746499) (lf 3359035) (lf 5033746499) (lf 5033746499))) (node (node (lf 1319057) (lf 15101173905) (lf 8855464078357723643962) (lf 1319057)) (node (lf 1318945) (lf 15101321377) (lf 9372063007504822370404) (lf 1318945)) (node (lf 16040583343) (lf 1040503) (lf 828750302298767380) (lf 16040583343)) (node (lf 125908377182341) (lf 3490133) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 117110136283269) (lf 12544308436063486623812) (lf 136352864600136) (lf 117110136283269)) (node (lf 12013887651) (lf 125909249589412) (lf 828743704423596040) (lf 12013887651)) (node (lf 12148056213) (lf 140203773386943) (lf 972878685319921696) (lf 12148056213)) (node (lf 57729259987013) (lf 3449251) (lf 57729259987013) (lf 57729259987013))))))
set_option maxRecDepth 524288 in
private def p11112 : Prog := (q (q (ReplayFast.packedGroup 6 0xbae0e184a685870d5c1db410b858612e2014c2eb02160bf2012c2750052009414743d586aa17020d4c3e507a902b605681a90ba60af2290c0e505b109fe14c846e82eb0d5413f403786c20e02010c021006d041e083816b02e90cf6148837286470c8c0b0833c8a3f090c117448585620a321fec305060e12121dfc06701010d7e1af81a506f10cce15583728377170c0dd42958b820ff41df429386c20e0a126c293052a11d2105c15b06650816102820a8147032405140d781ae093228ec15d022d0dee0d2837a87e703741f9451b86a216c207cc15701f1146605582be894f090c1164003868a0dc2000c00100050f661ec857a89230c1c18584d288f71204192847a88ff129c0e9849087d30c1c182847e85a709d415e424d849a0ae4169432f85da089c18c40f781ee045a196c32d008e0cba16cc3e905b113e61a2828c841f04bc2d342038406082428c420b84161674107859e8417082c27c42058402081c10285a08a1f03d40d74507828e172a27ec52103fa147227dc51f0a3607fc29144f9841a168a27bc4f70af202dc2a744f7817202cc2a443cf879e13f427a80b509f50f3e1e784f9016e141a1e7c0b9016613da000c00500020f3a281c50f012e140a2aac0910a05106e20d80950136155220dc55f012615b21e5c1b702270f2c20d40038006044a1c6c0f106db052c089434184a607c2051c2b701450bde1b0836c84fb0d0413e82f685f70bf417d80290719156600385d08aa706940dc4023804600da2a5c35502da069c111454586c20dba1f0c3510bbd0b960b5817685030b9417a427384e60a021d2c3bb07c10e3e1d2838e87b315ac05b8552874b0e942b080b70a950e3e1ec857484ff0e3c13f440986a217821ecc559017215121d2c0b3016a14d2111c12f08120e940c640ff81fe04041a741bf846e06fc0f783d90445172611d85c88c03033c02445ff84a607da2fec01d006111f6184830508f917ee17282f6878f0d441e385aa8bf3058c2d945f78a7a026429245f58052004a069c23f03d901ae069806b011517ce06a819502b206aa044c067015d02160448007010917c613a828a83d70e3c14141e183c2002c0f5438d8386078a1b5c38d07fa0daa2f7c275051d07161a482fd05f600a40e281e28bdb08a415d436b86b60daa179c33f05e517ae17582e9002517a613a82ba8bcf0d1415d45e583b20a2a2f1c2e705f917861e383668bbf0f1c1b545cd84ca01221cdc5cd07350f3e0f683cf00551776068805f0819176e00b804f041a00aa19dc155067617661248330826302bc0588073057503ce09d80f30261175e17785d686530ca41c0441386860dba208c33b02d10ffe0e381e684a309440fb43f9807e00f40d543f7874a10221fac01103c90eb60a08339075a044a1c5c38b035504ce1f781328717057c1c04131827e0e2c09843f386fe057c0d843ef831606aa01ac0550069071e0e381c5069d0f6e0a083da87db08e42e442f786a60bda0bbc35702ed0a0e1aa828285030d54140427f86aa09fa179c35305e50bd61a982f4879b0ffc1f743cb879a0f2a1e1c3cd07850eee1e683ba87d70fb41f543df87da0f7a1f8c3f907e10f161e283f487cf0f141f343e587ca0fca1f1c3f707c50dd62098374849710441ba41c98392092a2ebc2ed00250196032808c81d3034416e80e88bab0c9c1c245d3868a0e0a2e8c00f03d1086e00780070436079a2dbc0cd00910e7600f85b680770e7401d45cf80c2105e1228048881b091c02443cf879e0e4a1e8c3a307a1102e0308048880f018420243d987a2101c1ec4405829e01221cbc03b072e10141c9802b000206ba1fdc04f046e0e221edc04f047a0e221d0c3a100750f5e01d8397080a0e4c0154389840e0e220d7c1af02250f4e1e283d687330e6401d43bf86a20efa1e0c40d07810da61b483c786ea0ff4206840a877f0d6c1b443af87b60efa1cfc39f00750eae0db83c7077d05d61ab8174874f05b40d3818e80a70924024401980a600621cac3fb07290e9620b83be81db017c17080ec87170eac1d78164870f101c1d54019803200d2001c3a5074e0e1c1c5839307aa000a1cdc39b00750e2601d839707360e1c1c4839307a6000e001802a8b9b0fec1e945cb81ea044a2e4c1bf03dd0ebe20383ae8b8f090c0244003800607b22d7c40507490e8e20383a2879f10141e7439187160e9a0d7c3a700760e2c1cf41ad87220de207ec1af008606b207dc0fb01fa0d3a20ac2a706d90e361c6840b0b5d0ed620683b4872310541c8840988120dd21f4c5c107d10f1e1c883c686f70d7c1bd45bd81ca06e21edc391078e06e21c7c3db071e103e2078374876f05dc1ba85bd076d17160dc85c3879217061c6840b06e90dae1a8836a830b025c0c24271854a0db2133c267008209c21d6c165074a10141d642f986a60be42dfc37507de16f61ff840e8497092c0f840ef80be087c01840eb81de00f407545b585520dca168c10f060508460e185b483e7091410881c103e50b361688045059916ee06882df048e0b4a2dcc245042e07ca2dbc05b043600c22dac2310457090c11545b386ea06dc205840d079116c61ae829f06d516be1a8837481f303e409a426384ae098c02445ad882e10522d5c35106ba0daa2d4c27704f2004a2d3c16d034606322d2c0f902ae045a1b3c35106cd) (q (ReplayFast.packedGroup 6 0xf9c1cc8387028e14b40c18535029a00142a1804f07e614fc031852f0362051c29680f501b21494063809d001e013c1bb82c7056a0adc29d822f062204ca031c0d90a4a013c00285430a6205340a3852d030614d41f9853f009207cc063809d02a20e841f383990746018c00780a306ee0b1c15a82b70a760c5c11740a3809e0cdc0d983170316028a0a8c0d90a4a051c29681830a6a05340028543023614e4027823d06fe14fa0a6c0050a86051c0a4c2090a59050e0af8406800b051c29680d90a4a031c08d8539013a08fc0028183028614d2002c11b0a72051c29680d90a4a018c0278005009601240c18247048614d429f853b07de0f42002c11b0a7208fc0a3852d01b21494063809d073e0e841c883d306da00140f74147801a051c0f98531022f054408b4147828e036429280c7023614e404e8533023a15041c484f4828f046c29c800d047e14742a140c180b603020a1c15302b214c429781f30a1d015e02b852c827b02741eb411b848a046a06ec0d901b9046e06c800f03e2037610a82170bee13d206dc30d0a590366027808e813b003409e81170139034602f805b019b14a4060c09509e9028e051853a813b14b40a58543009e09240a3405382aa014a04bc0970a79013e0278531013a06a427a404f813a13d400e8529009e14b4060814100a203340fd82170a7203640f640cd813a13d400e8541023e03341ce83ed060614a40da853501c2035405f8420819b027427a839d013a13d42a0803d0a6e07fc29c8031001616e204ec541009e14b404e804d0a5203341298524813b0344027852d0182027429c820703da05240fc8534813b02740a685ff0a85027610a809c81a3034429f823d0a7208e429d841301390366027852d047a14fc06d80dd080e1492068c0db01a206f2027c0c101b214a400e80cd01a2033c27a85f70a7e14d4299811b02321504298852b009e050a06cc38d0182025404e804d0a4a14cc06c80db0232046c29a853f0a8214ac29881438286005411d8539040e08f41eb423b842a044a0f9c051009e14a400e84f4813b14f42fb809d019a14a20a6c1f3029a15020f9c241047614fc06d85f6829b053429681f30a4a02542948253819e101a0f9c0c1019a14a402681f3072d05360a681f90a4a14d4066852904a614ca11dc23f047614e429d8413842a07220a6c14d019e0f162948095071b015c27a414d80ae13d429a814d0182025429985290236046406885310a8214ac29f804f002a09041eb81f3840e083429c81f30a6d0c3608d853284a7046c0da853083f3033c06c81bd8a52025429240ef84a607e2069c537037a034a00ec01d00af0474299401d8a5a007402b80ef0413010c0af8535030615fa077c24909f616dc067857a803b0e742a0852d0a8614dc2ce801d0a7a082408f8412803b150c2ce85410a5a007429583ed08260e340fd83a9078a0b8418683650561007600e80ee8b3b150419c830e882714ac1f6841289d707ec10681f1038214da203c1830a6901b6045806d09d5051e0a081470a62101c2974573838e17d2064c0cb019215cc292430f8a6206a6090853282cb04ec0b240d38a6e0fb40ff80d303520c3a175c23105d5047e08f85328aff023c2924577823214ca2b9c06b0a4d15b60de823f03dd0ca602482470651059e0b3805b025911760d2845c88c7068c231455f81ee04b2284c57f0a1202642b644d3834a157a23fc47f09a50e5e0a583968ad701c4057455d80b615aa2a6c1a308b111760d1845c85f70bec0f0416386a216ca05cc1630171151e151828c816f02dc1bd45038afa02542b84093812615a227bc4f70a05049e08b812687eb087c1b943ed8a560bc429b43d187da0f44051437f86fe06c20d3c1170245063600483f480d3069c0b6818c80cf019c03482bc8757056c27d4113848a07da05cc5a703460eaa05bc1130aa502ce05c80b70166153205cc547017215da281c5390aca02d42ae41958a06027404a857281ff03fc09a413181aa06540984557812a155a022c03d008a09aa003c0070b39063e0b6818e8b3f036c047459d801e07922bdc5350a4a060c2964435812214ca215c0e50855108e21183070869104e1c683a9078a0c3a0f6c39b03da06be00281ae858b0b2415e426f830e043c20982fc844b0c141a982c4826f09bc1128232820304dc09a81010631082e18b820a8af30c9c18d450b8126024428541eb86aa07aa2bac3610702057c149456b803600c227dc05f00a509fe10284fa83bf077c13f455585820b8a27fc05b0255021e01380868837106c284855509fd053e0a781550635070e0e180128ac3011c09a410b821612d2263c4c7089d157e0d1846a87cb0a7c1f244eb80de0d3a263c4eb025e11aa207c17102e6004a1f1c35108de177a19bc03f00820cda1e6c363069d08b613d822c858b103c20483cd05890d6e1ad84c6867f06942fc425f84be095402442f58212043400942c5867e0bd201dc03b07c60b121e5c1630795153e1a985f88a9305ac03d81768a470d4c2e045218b7e17ea28fc06f01190a561a8829489070c941af4479868e0dba0f1c0090022078a13fc1110605093613f824d053e126213fc49504fe12e2237c35b09850f96150846e858705ac16143b78a3e08ca185c29d0a410b5e16b8305061611e216bc4d70612120a071c0e305ad) (ReplayFast.packedGroup 6 0x6cc26b40b58866132c07a8460813703c404d8556816709fc102820303b9000627b83cf040202cc0008211016a156a108c56304021592107c50b0a09082e1b18572841307242ff832083f7001418d415b82b604d20fcc5d7063507ce01381e68017003c005808283bb081427e41d988f611ca0ebc2510bfe00da097c453025e10ea0b9c12f087d034e16c84cc802705cc0b8830103ae0774009409d81a602720e0c0e1038104861a3812080c7018c26041c181ca10a20dec5930a2a08042c74121869a048416241b5869a09e413b82f5030106be0d2854c822316a42a340d381a606bc08881b4835f06bc0e0411183b206f408841ef895a11641078440835f06d40d78063078d014e25484b1087a014c22a41ed864a1352069c0d3097e0c1425d40998ae2026428641d5843e04aa0e9c50d0afa026c2b440d3836a098425b835d01a507061ae836500ba0f82060c1c101820f8a0e0c06306d506fe0ed81d5081d06f614883c6836b11c415083c6823f073408f4121859204841c141b38a96117a0d8c04102d106be0ec82a3022306bc145827704f200a40888012835f0bfc1a4828a83530384215410185de0c6a05bc1010639027e05b80f30582027c1694195802e161a065c361019600da02cc129024a016401840c982aa03220c9c18901b1063e16485ec831709740c1c2c9058a08b415f417d83a610720b2c3270baa0e041a28343057a17cc2bc41598bce05320abc327059205340a985d5068a15e42f982c4826308a415f404b8452012c09882be82a70b241a4834305760c540a6415186c20a9416480cb029b0b241c0414b85920b8a0a4c271054a13e20a3c34d051d050e08785e28283031c2cd40ff86320c7c0ad80fe827f0d1415385e4827b0b5c26c83fd09d104ee2d4828e81970e0c06582e28267169418d409381261432090c0d5032615aa08fc46d0912074424640c7818e139a08ec3e508ea0a7425c411b874a09ca079c1a3075e03ca07ac0a101e9037e06f8554823313bc2e240f587ee0e9a079c1a3031d03c62b3850b0add02462b4857d012215c2076c0e501c210b2074c1a508c5032e02f80ca803b018400e40dd849e082a06dc21f0ab902b616580ac81b3157c095402b848600aa06bc0fd0b0d034e14f83e081a30a9414640cd860a0a52065c249007103260ae812a818f138c19284e08187140c28640c18536126a054c31f0632056c19a40a7868a05f41b840a3854a0dca03cc079058502761ae809786a20da2006c009001a020a04ac38b0705005e00b8491012a0c2426840958922138a045c011026a04e40ad832e80e717ac17f4071801e002c040405d80ba0a6c14f849480c70a6c24b405d89720a5c24c4057832a1422029c12f00d1013e1468219051d012e114831e8073057c300401d82aa104200bc47708fa0fa42434005865a0cd4127831e8003036429280d1000214e4089800101ba14e2000c005009e000401c808b00a5000600e84f5002e07cc025852d028200042a04053802e012c296814103e6014c2a1823f00c5014e2928017009614b40a0801d09ea013c2a0824907f60f6c29d853f019a0b7c1d5852f0a0e16bc1c985db0bee14dc10c823104d1012e02981570a5e05742a1801703e6007427a8541067215dc29580f300960c4418983b10a760e5417585db0a6d014e02785c70a76015c029853880af013c20b4053809e014c206853e80a7150400b801d09ea013c02482490a86051406483fa809704fc0b24017802e14c2015c23104d5005e2a080db00a6150c00e84f5009e052c02b84050a5e012c28385af0726005c29c823f0001005e00e84f509d6007427a802b002e036429b85f70382084c0f840578296007427a804f008e08d402b80010b9e14e2000c2070001015e00e804a80a7013c00a401d861e047c02e854300b6013c0298245009214ac02b854103e6007429480f1075a04ec29781b502b214d202ec05b009e014c1228049003a0174294405380b60074294804f00a6150c124804900bb057c0da853480a714e42a08339023e0e74069404d85ce0c02025c4f501b20134294804f01da17da00ac06100a5001600780d90a4a046c29c80050a4e01c40398015046a08fc11e82370a8614fc29d82b9045e0c541a7837d0b76035c29482db012d005608d853900ba14b400a853f012a012c06c8525013a018c06185dd0a51025602e852d023614e406c8525012a028c2a181830a6a0564297850707520f4c2e4856d0a76084429b40a380ba052204ac05d0a5a036429280950286150a04ac0050a4e005429f82b90a760ad402e852d023614e406c8525030606fc29a831302b214ba02ec0d90a4a0f1400e84f500ba0364023803f002a14fc0028527009e17dc07482dd01520b3a02ec0150a7e0364292804f0bba091c29480c10091012e027804b0819005602e852d01b21494065811b0a720c34298853303e6047408c809509ea14ac00a813c812b04742a0820709e9017602e80950a5101760518531014e0364292804f00ba060c0d58534814f03642928153080d01760028527014e028c298805d009e039a04ac0a30a6203642928095086a048427a40a383e6036429280cb023614e404e8063873606bc0f7400580c600142a1804f02aa102c00282490a85018e0028543049214c40f980d90a4a031c04e81510742))) (q (ReplayFast.packedGroup 6 0x4e00180190b6a065c07e8203000a000c0ed8019002605fc08481108027001400181db003216d400980168017009c005825903d1006600280030336067400f8373043a0064016c373054e06740bf800d0059007e00f819701fa117402e801f055900b610e8116803f065c07e845d0392065c0ce819b000a000c22e80eb01fa007c048808f037e06d4021820903020a3407b812a803f001400181db002705ec03e828704250016001819b033a00142da8373002605fc10f801981d60844047841a8027000c0028373054e0dbc1a3819d0302003410f8116800b0014196819703e1003e0bf845d001d0016002800304b2004c03184c080270a8c14585f1069209dc12b822b015100160cb80fd040600640028061032e03f40094019800a01841564017807e0602002c19701fa005c002801388ba0172002c01702fe05ec00181970336067403f828b01d601941a482770b52015c00c802f002603bc00282330361005e00b82ac8027004c18d80f90249005e0bd807f00fa0a141094013829e05a2007c0fd01260844047400388e2065c020817f021e0434001801303ce003c22e80fd011a0e740494013832e0104087801700e60dcc020801f032e010400b8013033a066c22e810d01fa00d416d809900d60234037808f057a003c1db8044802f000c0208179021a043c0848197033600b4045801706e6010400f819701fa01040cd8109021e04340bc800301160674009817f08ba0a4401a809908ba00b407e806b00a6029c2184017820a03f4023801700e9022e1ff808b03c101d60de801f80b617f2001c041021e05fc0098197003e01cc152800301a101ce196809d01fa08ba00fc013008205fc0cb819b0212043409d8179021e067400f85a901a20a341b180c90bae0e74108808f00ea02c416d85ec8083010403981ec819308c407f407380260104039826f033a028c063c00b03e501ce02081ed008201cc0098041033a013405bc00d022d029e2c181d1084901ce06d8372809b0a94053828a8083065c07e80410406178c026400581ba001408a8102809b01340cd819703c200fc0c081dd03e501360cd803f030201fc2ae8059022e03242d281008083065c07e8041013a0cb406384d30b220504180834b05d2060402681f50b29013610081fd0a2e036c2cc40418082066c0cb804d002e00fc0c08073016e0044016403f8336065c1a58171026a00fc0a7815502660492039c0fd00ee06bc2c78593037a07f406d85968083065c07e80d300fe01f4020809d065a134c03981408083034c03e807f033601642d281f9008200c406440d3828e0602030c1b5051d014e00082e107b1011e07484d3045a0c241114013832e03f40cd819d002604140bf8109021e0434023813900c2034c22e812f01da0364029833d02e903b607e832d01e1036622e85c100a610640e8836f03b20d641bc848081a704ec2d481cb051a0a4422e80fd01d6085407e81c104960fc42fd80ed01a501860cd8013021e011c0cb81090272027408280fd08e2134c06c812f036607ac125830700c20fc414081ee81b3066c009810f008e065c084810d02fe041409d81cb013a12f4030c35305f204f42908216808f099c0098179021a043c0cd819d032e011c03083ff0117079c1a1808a80c300d409b803f00c2016c06c4047832e066c009810904ce0434087817f027611740ca836f068608c40ad402d816e0bb40fb401f83ca001c0e182ed008d004e133823503020d2c009801f046a06041968347032e027407e845d06de050200fc235030205c41a58267033606740cb816f003e069c09a831b029e081200fc019003e00b409b42198566086211ac19701fa067407580650aba030e22e80c2845f134c0a04219849a16120f6c479030104760cb82b1023a07b20cac0fd032907c604e80fd03e105560aa851d0249018e03183c6834f01040aa81a702ba048a0f6c0fd08ba1612078c0f103da16220b9c4ab02e6115a0f6c1ed099d07be0e884aa80a712942e0837508320f0c029848303dd0136087804c83d7118426f84490432128a0bac24b03d605d41f8827c83bb0bb4045c08b03b90886156805c808f02a40238134808300fc020833482ab05540b441b184920882064c0c9066a06c406c412f86a604ba110c26d005e08820e7c3090939050600b8140835f03a426981af045a0c240e8828307ba0f7c1f8840105e60d9a0e6c1cf039a128a10bc09d09a6085a116c4d3053206ba097c35509e204bc24f422782e2045e09681170251089604e80c706be139a10bc46109b205b410b415b863e056c18c4223844a0d6c20441cd839a074424741cf839e074424542198a96136210bc4610446112204cc09905c2030a0e4c09d065a07220fdc1fb09cd026604c8584838303ac1a981c109dd017602e8584842b07042be42138bae0f32085c0fd01d6027426980c2816b0b3407e809d09a6042c2c384f30b1a160417880b48423010c10480d884070cb404e81f189a60726063858882df05bc207808b040502de0f883410392011c05b4209808600f40b441a782d2069a102c0f9024507de0fb85610411080e1a581dd081d07ee272830509a904d609a81fa83bb089c18f412b843a04aa05ac0b509bd042e08584c8836711342748469095e152c27640f58a4612f2049c0930ae103c622384dd0942) (q (ReplayFast.packedGroup 6 0x6dc02880c5028a00ea006c2f709860dec06f85528013001c25b816b02ee152403b8497013a0524260400786ae001c08385490976125c04e84c100260c2c238400781ca0ee41dd83b507d6100c1e4851b0b7a154c26081a10346130c149845b05ee0b04148819901c6109a002c11b05c900061648009001e0d8414985750002099419480d5002d0006164800f052600c40a582a906c2002400680150002064404a4001801e0b240188009001a0afc003857502960aa4149801500920154162805b04be00441b0806d03ae054405f802705f611c40008005084610c200ac0d502620112008c0090686054c00e400f8006003c003803102960b240c480110036057415780190bde00541ce855e8023000c0c48031000e052c16480110032006e10f80210835006601e82af05a617a42f780d505d617540154011800606240078009002a004427f80488023000c0c4800f000e00c40a582c900460cac1a282bb05d60a3c0ea82ae801f0b2401740098592090c1248158800f0b24018814b00ce004400d8165000e002400f82a3001e0b4a004c011001209d400f40098036054c008812100120d841a74009805a006c1648197002200c405680150656098c0a580db00ce00640148081004a0024093402d8592006c0a9814d070a0d1416285f30635006e00882c90036097412a801d068a0b14016838501aa0644044402d8062006c164825d04aa00741a282bb05d6096400680030296004406d833b005a05741578189004a048a00ec0230662053200dc011003a0534124801b0305007616483450576000c03884a680370b241c18023029a03542e68330802300441a2801a8023004400dc0bd05890046164838300220354055809480230b241c1819907f20674008401782ae062a008c02300620b2415f85c704f6052c06d819f0022055c12e84a68023053400e824900460b24008801704d6006c0c94031859200c4149800a8063017c06782c9006600e40af824f006206aa019c0cf01ce05341a280bb058900c628c80e6805f00dc005402d800e0974198402584ea0af42f78025077d00a6157814a804f09d40e2402180d6167c0104023859205340af83828043147c15e401f8006021200dc2a9019500661448086801b003401b40178452029415f4013827e1052008c5d90701003e02280ae8007002c0c38545000500362ba83308017027426040078592054c0c7804b0ba5000e0cd8003030e065c003800d021e178c04e84d300520c0c07e8139033a002c12e8023001e113c21c84c7092600cc2a8400f88ce004421b400b8006061c0cb809d09a603f4075800b023100360cb845d033a000c006800e802303840dc80f3079202841e083d500d205cc04f84b4801f061c21b80e1037203d41e4400d8986001c237835102c60c8c0d640078006061c04e84c50006061c00381970336003404e8225089606941e540078286000c0c38197001e066c00384db09da0d4c009400789a6001c26f854f089d001e0038012801f066c0018187032e11742378351001e004400b84650a4617141b5816d077a0612007c46f001d005e1a880cd0021004e271833f08950046222833f09a1003e0fd8096801b0274227846b09da131c05c400b81c20394217400786a612f2002c09b041e1402001c0030016003c003825b001a002c001800500220ccc1ce801300310046001800b001e001c12e811c800b002c006819701fa067400280a3073a0042002c0030016003c003825d00160012007c10f05fa0d2c0c04007800e0674006800b001e156400b85b506e603ac046821d0835005e007800d0ab20e74006800b0032042400b4019844e0602007c007001606d40274007801a0e7400381e103c6043c08b4007800600341ce819d0016003c003801901460234075841a80330034001800f073a063408b8007002f05e4105400f821e077c00c400d8006003c12d800d06e6087c0ce819701fa002c001800f04b600342da801188ba03ac0e9400d801a0b440cb80fd08ba160c060847e801f000c168800b033606740cb800f06e60dbc1a28347051e0604199811308ba005c12e80fd0042004200bc2650bf900462c380110b06005c049806b05c20e3a00bc41f02fa1082008c0110a22081c2c54011841a07fc289400f801a000c0cb800f04ba11c422e80fd01ae160c0e6811f039d0036030800b82fe00440068029001500360ce8011004e05fc00b800d0106086c08b401780220e740088017005a0a1c0bf8129022e0d8c07d40178022009c0bf8003033a0064063828906e6000c0bf8011004e006400b817b004e0d8c0e3825d03c9006601481670062045a00bc011073a065c0bf80fd033a04b40b0809d09a607040d481ba8023000c00b826102fe000c008801b02ce00c2008c17f033a004405b4017833a0044006817f032e005c08b83f501fa1174110401785560dcc007401182fe000c03f801704c20134238836302ce01640188117002203ec0fa82850165005e03e817f060606740cb801f011a006400b810a803f000c0bf8167033a03ac03f807d032e03f4018808d018500661538372802f02d410f85f08027043c12e81e0801f027426980fd043100160da84848007000c0cb80fd003216d4002820280170e7408b4005800a0e740cd8197001e000c0a18013033a001400c800b002d) (ReplayFast.packedGroup 2 0x2109c001807908a100060cf800b0886000c228800705aa00241d983b50b5a0f240068001054a001403d8496800f000c2288007096d001614882e5000a0eec24b8403054a16ac2604001896e12cc00084c306f606942a9835f0482))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11112 : (runProg 5 (evenMask 217) (s11112,get4 s11112 0) p11112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h51 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u3 := (R (R (R (R Z4601 u43 43) u51 51) u107 107) u115 115)
  have u67 := (R (R (R (R Z4602 u43 43) u51 51) u107 107) u115 115)
  have u5 := (R (R (R (R Z4603 u43 43) u51 51) u107 107) u115 115)
  have u69 := (R (R (R (R Z4604 u43 43) u51 51) u107 107) u115 115)
  have u27 := (R (R (R (R (R Z5476 u43 43) u51 51) u91 91) u107 107) u115 115)
  have u32 := (R (R (R (R (R Z5620 u43 43) u51 51) u96 96) u107 107) u115 115)
  have good : Claims4 f s11112 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1822,Z3863,(R u1 Z6 1)⟩,⟨(R Z487 u76 76),(R Z2159 u46 46),(R (R Z5701 u51 51) u115 115),(R Z487 u76 76)⟩,⟨(R u65 Z856 65),(R (R Z2611 u118 118) u122 122),(R Z6746 u116 116),(R u65 Z856 65)⟩,⟨(R Z1338 u122 122),(R (R Z3258 u125 125) u128 128),Z7536,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1868 u116 116),Z4996,(R u65 Z67 65)⟩,⟨Z609,(R u12 Z2262 12),Z5776,Z609⟩,⟨(R u84 Z1013 84),(R Z2771 u125 125),(R Z6867 u116 116),(R u84 Z1013 84)⟩,⟨Z1553,Z3390,(R Z7813 u116 116),Z1553⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1997 7),Z5276,(R u71 Z322 71)⟩,⟨Z705,Z2401,(R (R (R (R Z5809 u43 43) u51 51) u107 107) u115 115),Z705⟩,⟨(R u7 Z1135 7),(R u57 Z2945 57),(R Z6899 u116 116),(R u7 Z1135 7)⟩,⟨(R u65 Z1689 65),Z3591,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R u104 Z2073 104),Z5575,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u32 (R u12 Z770 12) 32),(R u104 Z2498 104),(R (R Z5864 u51 51) u115 115),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1182,(R u121 Z3045 121),Z7073,Z1182⟩,⟨Z1759,Z3715,Z1759,Z1759⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1832,Z3873,(R u65 Z22 65)⟩,⟨(R Z492 u76 76),Z2177,(R (R Z5712 u51 51) u115 115),(R Z492 u76 76)⟩,⟨(R u84 Z892 84),Z2680,(R Z6783 u28 28),(R u84 Z892 84)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z3322,(R Z7740 u28 28),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1905,Z5036,(R u65 Z71 65)⟩,⟨Z632,Z2285,Z5783,Z632⟩,⟨(R (R u84 Z1020 84) u116 116),Z2859,Z6886,(R (R u84 Z1020 84) u116 116)⟩,⟨Z1595,Z3506,Z1595,Z1595⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u104 (R u71 Z2013 71) 104),Z5301,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z720 7),Z2430,(R (R Z5816 u43 43) u107 107),(R u7 Z720 7)⟩,⟨(R u7 Z1146 7),(R u121 Z2961 121),Z6925,(R u7 Z1146 7)⟩,⟨(R u65 Z1698 65),Z3615,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z422 65),(R u104 Z2078 104),Z5584,(R u65 Z422 65)⟩,⟨(R Z806 u76 76),(R u121 Z2541 121),Z5869,(R Z806 u76 76)⟩,⟨(R Z1232 u96 96),(R (R Z3093 u28 28) u64 64),(R Z7128 u28 28),(R Z1232 u96 96)⟩,⟨Z1763,Z3759,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u104 Z1845 104),Z3877,(R u65 Z33 65)⟩,⟨(R u12 Z547 12),Z2242,(R (R Z5745 u51 51) u115 115),(R u12 Z547 12)⟩,⟨(R u84 Z906 84),Z2719,Z6848,(R u84 Z906 84)⟩,⟨(R u94 Z1476 94),Z3341,Z7775,(R u94 Z1476 94)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u104 Z1951 104),(R (R Z5042 u51 51) u115 115),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z649 u69 69),(R (R Z2293 u76 76) u107 107),Z5787,(R Z649 u69 69)⟩,⟨(R Z1046 u5 5),(R Z2874 u115 115),Z6890,(R Z1046 u5 5)⟩,⟨(R (R Z1604 u91 91) u96 96),Z3547,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z2021 71),(R (R (R (R Z5385 u43 43) u51 51) u107 107) u115 115),(R u7 Z342 7)⟩,⟨(R u71 Z740 71),(R Z2450 u107 107),(R (R Z5854 u51 51) u115 115),(R u71 Z740 71)⟩,⟨(R u71 Z1161 71),(R u62 (R u57 Z2966 57) 62),Z6973,(R u71 Z1161 71)⟩,⟨Z1726,Z3644,Z1726,Z1726⟩⟩,⟨⟨(R u65 Z430 65),(R u104 Z2082 104),(R (R (R (R Z5675 u43 43) u51 51) u107 107) u115 115),(R u65 Z430 65)⟩,⟨(R u1 Z814 1),Z2576,Z6457,(R u1 Z814 1)⟩,⟨(R u121 Z1270 121),(R (R Z3120 u122 122) u128 128),(R Z7248 u28 28),(R u121 Z1270 121)⟩,⟨(R (R Z1813 u67 67) u107 107),Z3780,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u104 Z1855 104),Z3882,(R u65 Z62 65)⟩,⟨(R u12 Z555 12),Z2256,(R (R Z5759 u43 43) u107 107),(R u12 Z555 12)⟩,⟨(R u84 Z998 84),(R (R Z2766 u118 118) u125 125),Z6856,(R u84 Z998 84)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3384,Z7793,(R u126 (R u94 Z1536 94) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1992 7),Z5056,(R u7 Z315 7)⟩,⟨Z663,Z2336,(R (R Z5800 u43 43) u107 107),Z663⟩,⟨(R Z1074 u69 69),Z2885,Z6894,(R Z1074 u69 69)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z3569,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R u104 Z2067 104),Z5550,(R u71 Z366 71)⟩,⟨(R u71 Z748 71),(R (R (R Z2480 u40 40) u46 46) u64 64),Z5858,(R u71 Z748 71)⟩,⟨(R u71 Z1169 71),Z3018,Z7059,(R u71 Z1169 71)⟩,⟨Z1752,Z3663,Z1752,Z1752⟩⟩,⟨⟨(R u12 Z452 12),(R u121 Z2119 121),Z5694,(R u12 Z452 12)⟩,⟨(R u65 Z849 65),(R Z2586 u54 54),Z6716,(R u65 Z849 65)⟩,⟨(R u94 Z1319 94),(R (R Z3233 u61 61) u64 64),Z7300,(R u94 Z1319 94)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),Z3830,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1826,Z3864,(R u1 Z7 1)⟩,⟨(R Z488 u76 76),(R Z2162 u46 46),Z5702,(R Z488 u76 76)⟩,⟨Z859,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6754 u28 28),Z859⟩,⟨(R u27 Z1358 27),(R (R Z3260 u125 125) u128 128),(R Z7733 u28 28),(R u27 Z1358 27)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1897 u5 5),(R (R Z4997 u51 51) u115 115),(R u65 Z68 65)⟩,⟨(R Z625 u5 5),Z2279,Z5777,(R Z625 u5 5)⟩,⟨(R u84 Z1017 84),Z2825,(R Z6879 u116 116),(R u84 Z1017 84)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z3443,(R Z7828 u116 116),(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨(R u71 Z330 71),(R u104 (R u71 Z2007 71) 104),(R (R (R (R Z5280 u43 43) u51 51) u107 107) u115 115),(R u71 Z330 71)⟩,⟨(R u7 Z710 7),Z2404,(R (R (R (R Z5810 u43 43) u51 51) u107 107) u115 115),(R u7 Z710 7)⟩,⟨(R u7 Z1137 7),(R u121 Z2955 121),Z6900,(R u7 Z1137 7)⟩,⟨(R u65 Z1692 65),Z3596,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨Z387,(R u104 Z2074 104),Z5576,Z387⟩,⟨(R u32 Z774 32),(R (R Z2503 u110 110) u128 128),(R (R Z5866 u51 51) u115 115),(R u32 Z774 32)⟩,⟨(R u32 Z1197 32),(R (R (R Z3069 u91 91) u107 107) u115 115),Z7074,(R u32 Z1197 32)⟩,⟨Z1760,Z3754,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1833,Z3874,(R u65 Z23 65)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z2183 u110 110) u122 122),Z5715,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u84 Z894 84),Z2683,(R Z6791 u116 116),(R u84 Z894 84)⟩,⟨Z1447,Z3326,Z7769,Z1447⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1919 u69 69),(R (R Z5037 u51 51) u115 115),(R (R Z164 u3 3) u20 20)⟩,⟨Z635,(R (R Z2290 u76 76) u107 107),Z5784,Z635⟩,⟨(R (R u84 Z1021 84) u116 116),Z2866,Z6887,(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1600 u91 91) u96 96),Z3519,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨Z334,(R u71 Z2016 71),(R (R Z5305 u51 51) u115 115),Z334⟩,⟨(R u7 Z723 7),Z2443,Z5826,(R u7 Z723 7)⟩,⟨(R u7 Z1148 7),(R u121 Z2962 121),Z6937,(R u7 Z1148 7)⟩,⟨Z1712,Z3619,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z424 65),(R u104 Z2079 104),Z5586,(R u65 Z424 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 Z2542 121),Z5871,(R (R Z807 u76 76) u96 96)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z3094 u28 28) u64 64),Z7141,(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1764,Z3762,Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1846,Z3879,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u12 Z548 12),Z2253,Z5752,(R u12 Z548 12)⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),Z2735,Z6849,(R (R (R Z940 u3 3) u20 20) u51 51)⟩,⟨Z1485,Z3351,(R Z7780 u116 116),Z1485⟩⟩,⟨⟨Z267,(R (R Z1975 u110 110) u118 118),Z5045,Z267⟩,⟨Z653,(R Z2294 u76 76),(R (R (R (R Z5791 u43 43) u51 51) u107 107) u115 115),Z653⟩,⟨(R Z1049 u5 5),Z2875,(R Z6891 u28 28),(R Z1049 u5 5)⟩,⟨(R Z1605 u91 91),Z3563,(R Z1605 u91 91),(R Z1605 u91 91)⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z2022 71),Z5545,(R u71 Z361 71)⟩,⟨(R u71 Z742 71),Z2451,(R (R Z5855 u51 51) u115 115),(R u71 Z742 71)⟩,⟨(R u71 Z1163 71),(R u62 (R u57 Z2970 57) 62),Z7005,(R u71 Z1163 71)⟩,⟨Z1729,Z3645,Z1729,Z1729⟩⟩,⟨⟨(R u65 Z431 65),(R u57 Z2089 57),(R (R Z5677 u43 43) u107 107),(R u65 Z431 65)⟩,⟨(R u1 Z817 1),(R Z2581 u54 54),Z6589,(R u1 Z817 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7253 u28 28),(R u121 Z1271 121)⟩,⟨(R (R Z1814 u67 67) u115 115),Z3799,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u104 Z1857 104),Z3886,(R u65 Z63 65)⟩,⟨(R u12 Z557 12),(R u12 Z2258 12),(R (R Z5760 u43 43) u107 107),(R u12 Z557 12)⟩,⟨(R u84 Z1001 84),(R (R Z2767 u118 118) u125 125),Z6859,(R u84 Z1001 84)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3385,(R Z7796 u116 116),(R u126 (R u94 Z1544 94) 126)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1993 7),Z5271,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u94 Z681 94),(R (R Z2342 u110 110) u125 125),(R (R (R (R Z5802 u43 43) u51 51) u107 107) u115 115),(R u94 Z681 94)⟩,⟨Z1077,(R u104 Z2914 104),Z6895,Z1077⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3570,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R u104 Z2068 104),(R (R (R (R Z5554 u43 43) u51 51) u107 107) u115 115),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z749 71),(R u104 Z2485 104),Z5860,(R u71 Z749 71)⟩,⟨(R u71 Z1171 71),(R u57 Z3019 57),Z7060,(R u71 Z1171 71)⟩,⟨Z1753,Z3710,Z1753,Z1753⟩⟩,⟨⟨(R u12 Z456 12),(R u121 Z2126 121),(R (R Z5698 u51 51) u115 115),(R u12 Z456 12)⟩,⟨(R u65 Z851 65),(R (R (R Z2607 u116 116) u118 118) u122 122),Z6732,(R u65 Z851 65)⟩,⟨(R u94 Z1320 94),(R (R Z3234 u61 61) u64 64),Z7366,(R u94 Z1320 94)⟩,⟨Z1818,Z3854,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1827,Z3866,(R u1 Z17 1)⟩,⟨(R Z489 u76 76),Z2166,Z5703,(R Z489 u76 76)⟩,⟨Z864,Z2677,(R Z6762 u116 116),Z864⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z3261 u125 125) u128 128),(R Z7737 u28 28),(R (R u27 Z1364 27) u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1900,(R (R Z5012 u43 43) u107 107),(R u65 Z69 65)⟩,⟨Z629,Z2280,(R (R Z5779 u51 51) u115 115),Z629⟩,⟨(R (R u84 Z1018 84) u116 116),Z2827,Z6884,(R (R u84 Z1018 84) u116 116)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z3498,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨(R u71 Z331 71),(R u104 (R u71 Z2010 71) 104),(R (R Z5298 u51 51) u115 115),(R u71 Z331 71)⟩,⟨(R u7 Z714 7),(R Z2423 u43 43),(R (R Z5814 u43 43) u107 107),(R u7 Z714 7)⟩,⟨(R u7 Z1139 7),(R u121 Z2956 121),Z6923,(R u7 Z1139 7)⟩,⟨(R u65 Z1694 65),Z3613,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u65 Z415 65),(R u104 Z2076 104),(R (R Z5578 u51 51) u115 115),(R u65 Z415 65)⟩,⟨(R u32 (R u12 Z777 12) 32),(R u57 Z2512 57),(R (R Z5867 u51 51) u115 115),(R u32 (R u12 Z777 12) 32)⟩,⟨(R Z1205 u20 20),Z3071,Z7075,(R Z1205 u20 20)⟩,⟨Z1761,Z3756,Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1834,Z3875,(R u65 Z31 65)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z5738 u51 51) u115 115),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u84 Z904 84),(R (R Z2688 u20 20) u51 51),(R Z6839 u28 28),(R u84 Z904 84)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3331,Z7773,(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1920 u69 69),Z5038,(R u84 Z179 84)⟩,⟨Z641,(R (R Z2291 u76 76) u107 107),Z5785,Z641⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2872 u115 115),Z6888,(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1601 u91 91) u96 96),Z3545,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2018 71),Z5310,(R u7 Z339 7)⟩,⟨(R u71 Z736 71),(R Z2448 u107 107),(R (R Z5843 u51 51) u115 115),(R u71 Z736 71)⟩,⟨(R u7 Z1149 7),(R u121 Z2963 121),Z6938,(R u7 Z1149 7)⟩,⟨Z1723,Z3620,Z1723,Z1723⟩⟩,⟨⟨(R u65 Z427 65),(R u104 Z2080 104),(R (R Z5658 u51 51) u115 115),(R u65 Z427 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 Z2550 121),Z5872,(R (R Z809 u76 76) u96 96)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7192 u28 28),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1788 u3 3) u51 51),Z3763,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u104 Z1849 104),Z3880,(R u1 Z38 1)⟩,⟨(R u12 Z551 12),Z2254,(R (R Z5754 u43 43) u107 107),(R u12 Z551 12)⟩,⟨(R u84 Z944 84),Z2757,(R Z6854 u116 116),(R u84 Z944 84)⟩,⟨Z1487,Z3353,Z7781,Z1487⟩⟩,⟨⟨(R Z294 u69 69),Z1977,(R (R Z5048 u51 51) u115 115),(R Z294 u69 69)⟩,⟨Z654,Z2295,(R (R Z5794 u43 43) u107 107),Z654⟩,⟨(R Z1070 u69 69),(R Z2876 u115 115),Z6892,(R Z1070 u69 69)⟩,⟨(R u32 Z1614 32),Z3564,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R u104 Z2058 104),Z5548,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z745 71),Z2454,(R (R Z5856 u51 51) u115 115),(R u71 Z745 71)⟩,⟨(R u71 Z1165 71),(R u62 (R u57 Z2971 57) 62),(R Z7043 u28 28),(R u71 Z1165 71)⟩,⟨Z1740,Z3649,Z1740,Z1740⟩⟩,⟨⟨Z436,(R u121 Z2115 121),(R (R Z5678 u43 43) u107 107),Z436⟩,⟨(R u1 Z823 1),(R Z2582 u54 54),Z6713,(R u1 Z823 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7298,(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z3800,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1859,Z4991,(R u65 Z64 65)⟩,⟨(R u12 Z564 12),(R u12 Z2260 12),(R (R Z5774 u51 51) u115 115),(R u12 Z564 12)⟩,⟨(R u84 Z1004 84),(R (R Z2769 u118 118) u125 125),(R Z6861 u116 116),(R u84 Z1004 84)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3386,Z7799,(R u126 (R u94 Z1545 94) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1995 7),Z5274,(R u71 Z320 71)⟩,⟨(R u94 Z684 94),(R (R Z2344 u110 110) u125 125),(R (R Z5805 u43 43) u107 107),(R u94 Z684 94)⟩,⟨Z1129,(R (R (R Z2926 u116 116) u118 118) u128 128),Z6897,Z1129⟩,⟨(R u1 Z1663 1),Z3574,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u71 Z368 71),(R u104 Z2070 104),(R (R Z5558 u43 43) u107 107),(R u71 Z368 71)⟩,⟨(R u71 Z751 71),Z2487,Z5861,(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),(R u57 (R u27 Z3022 27) 57),Z7061,(R u71 Z1174 71)⟩,⟨Z1757,Z3712,Z1757,Z1757⟩⟩,⟨⟨Z476,Z2145,(R (R Z5699 u51 51) u115 115),Z476⟩,⟨(R u65 Z853 65),(R (R (R Z2608 u116 116) u118 118) u122 122),Z6733,(R u65 Z853 65)⟩,⟨(R u94 Z1326 94),Z3254,(R Z7444 u28 28),(R u94 Z1326 94)⟩,⟨Z1820,Z3859,Z1820,Z1820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1828,Z3868,(R u65 Z21 65)⟩,⟨(R Z490 u76 76),Z2171,Z5705,(R Z490 u76 76)⟩,⟨Z882,Z2678,Z6764,Z882⟩,⟨(R u84 Z1435 84),Z3318,(R (R Z7739 u28 28) u116 116),(R u84 Z1435 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1903,(R (R (R (R Z5024 u43 43) u51 51) u107 107) u115 115),(R u65 Z70 65)⟩,⟨Z631,Z2282,(R (R Z5781 u51 51) u115 115),Z631⟩,⟨(R (R u84 Z1019 84) u116 116),Z2853,Z6885,(R (R u84 Z1019 84) u116 116)⟩,⟨(R u27 Z1566 27),Z3505,(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨(R u71 Z332 71),(R u104 (R u71 Z2012 71) 104),Z5300,(R u71 Z332 71)⟩,⟨(R u7 Z716 7),(R Z2427 u43 43),(R (R Z5815 u43 43) u107 107),(R u7 Z716 7)⟩,⟨(R u7 Z1141 7),(R u121 Z2957 121),Z6924,(R u7 Z1141 7)⟩,⟨(R u65 Z1695 65),Z3614,(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u65 Z418 65),(R u104 Z2077 104),(R (R Z5579 u51 51) u115 115),(R u65 Z418 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2538 121),(R (R Z5868 u51 51) u115 115),(R (R Z805 u76 76) u96 96)⟩,⟨(R u84 Z1227 84),(R Z3092 u64 64),(R Z7080 u116 116),(R u84 Z1227 84)⟩,⟨Z1762,Z3757,Z1762,Z1762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1838,Z3876,(R u65 Z32 65)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z2187 u110 110) u122 122),Z5741,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u84 Z905 84),(R (R Z2689 u20 20) u51 51),(R Z6844 u28 28),(R u84 Z905 84)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3333,(R Z7774 u116 116),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1923 u69 69),Z5040,(R u84 Z186 84)⟩,⟨(R Z646 u69 69),(R (R Z2292 u76 76) u107 107),Z5786,(R Z646 u69 69)⟩,⟨Z1032,(R Z2873 u115 115),Z6889,Z1032⟩,⟨(R (R Z1602 u91 91) u96 96),Z3546,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2019 71),Z5312,(R u7 Z340 7)⟩,⟨(R u71 Z739 71),(R Z2449 u107 107),(R (R Z5853 u51 51) u115 115),(R u71 Z739 71)⟩,⟨(R u71 Z1158 71),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6939,(R u71 Z1158 71)⟩,⟨Z1724,Z3642,Z1724,Z1724⟩⟩,⟨⟨(R u65 Z428 65),(R u104 Z2081 104),(R (R Z5673 u43 43) u107 107),(R u65 Z428 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R u121 Z2551 121),Z6313,(R (R Z810 u76 76) u96 96)⟩,⟨(R u121 Z1268 121),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7200 u116 116),(R u121 Z1268 121)⟩,⟨(R (R (R Z1791 u3 3) u43 43) u51 51),Z3778,(R (R (R Z1791 u3 3) u43 43) u51 51),(R (R (R Z1791 u3 3) u43 43) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u104 Z1851 104),Z3881,(R u1 Z39 1)⟩,⟨(R u12 Z553 12),(R u12 Z2255 12),(R (R (R (R Z5756 u43 43) u51 51) u107 107) u115 115),(R u12 Z553 12)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z2761,Z6855,(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3382,(R Z7792 u116 116),(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1990 7),(R (R Z5049 u51 51) u115 115),(R Z298 u69 69)⟩,⟨Z657,Z2310,(R (R (R (R Z5797 u43 43) u51 51) u107 107) u115 115),Z657⟩,⟨(R Z1073 u69 69),(R Z2877 u115 115),Z6893,(R Z1073 u69 69)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3566,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R u104 Z2061 104),Z5549,(R u71 Z365 71)⟩,⟨(R u71 Z746 71),(R (R Z2477 u46 46) u64 64),Z5857,(R u71 Z746 71)⟩,⟨(R u71 Z1167 71),(R u62 (R u57 Z2972 57) 62),(R Z7051 u116 116),(R u71 Z1167 71)⟩,⟨Z1744,Z3651,Z1744,Z1744⟩⟩,⟨⟨Z440,(R u121 Z2117 121),(R (R Z5693 u51 51) u115 115),Z440⟩,⟨(R u65 Z840 65),(R Z2585 u54 54),Z6715,(R u65 Z840 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3211,Z7299,(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z1816 u67 67) u107 107) u115 115),Z3823,(R (R (R Z1816 u67 67) u107 107) u115 115),(R (R (R Z1816 u67 67) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u104 Z1862 104),Z4992,(R u65 Z65 65)⟩,⟨Z599,(R u12 Z2261 12),Z5775,Z599⟩,⟨(R u84 Z1010 84),(R (R Z2770 u118 118) u125 125),Z6865,(R u84 Z1010 84)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3388,(R Z7801 u116 116),(R u126 (R u94 Z1546 94) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1996 7),Z5275,(R u71 Z321 71)⟩,⟨(R Z700 u110 110),(R (R Z2345 u110 110) u125 125),(R (R (R (R Z5808 u43 43) u51 51) u107 107) u115 115),(R Z700 u110 110)⟩,⟨(R u7 Z1132 7),(R u57 Z2939 57),Z6898,(R u7 Z1132 7)⟩,⟨(R u1 Z1672 1),Z3589,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R u104 Z2071 104),Z5574,(R u104 (R u71 Z369 71) 104)⟩,⟨Z758,(R u104 Z2489 104),Z5862,Z758⟩,⟨(R u71 Z1175 71),(R u57 (R u27 Z3031 27) 57),(R Z7072 u28 28),(R u71 Z1175 71)⟩,⟨Z1758,Z3713,Z1758,Z1758⟩⟩,⟨⟨Z486,(R Z2157 u46 46),(R (R Z5700 u51 51) u115 115),Z486⟩,⟨(R u65 Z854 65),(R (R Z2610 u116 116) u122 122),(R Z6738 u28 28),(R u65 Z854 65)⟩,⟨(R u94 Z1331 94),Z3257,(R Z7449 u28 28),(R u94 Z1331 94)⟩,⟨Z1821,Z3861,Z1821,Z1821⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11112 ok11112)
