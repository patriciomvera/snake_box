import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 1071939182069088278) (lf 57349)) (node (lf 10847144912193109417990) (lf 1008926169741606956) (lf 909831585313407038) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 1144030862041055296) (lf 5302214727) (lf 5302214727)) (node (lf 132507124760752) (lf 909828288926007304) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 106507) (lf 139646432870411) (lf 936849888300892192) (lf 106507)) (node (lf 62126769446957) (lf 954875276826345524) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 9372026963314640552008) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293443) (lf 6125039685380314759180) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 7114063883) (lf 7674755351953225105444) (lf 1543675923)) (node (lf 5570601027) (lf 136347495432246) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926708908190) (lf 1117024657037197418) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 5903633724897170210836) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 109955995041836) (lf 8191264189316566958122) (lf 6375612447)) (node (lf 44535120453701) (lf 1008916274136809530) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 7231799291609604079624) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539287) (lf 8191048005539336503318) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1335431) (lf 9328558124) (lf 7010528444612839030810) (lf 1335431)) (node (lf 828759099600830600) (lf 1117024657037197356) (lf 909835983359918150) (lf 828759099600830600)) (node (lf 1712209) (lf 1117018059967332416) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 882780300735184904) (lf 1728691) (lf 1728691))) (node (node (lf 13758472325) (lf 125351036895243) (lf 8191246169420499304480) (lf 13758472325)) (node (lf 1387137825643986964) (lf 1026940568519524404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1540295950055653398) (lf 8855419056655101018196) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3195149) (lf 6494001588452941152268) (lf 3195149) (lf 3195149))) (node (node (lf 3556941843) (lf 1117002668079775816) (lf 909828290939273254) (lf 3556941843)) (node (lf 55530505183301) (lf 1117004865827602486) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709957996704) (lf 765696606900404250) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244351) (lf 828750302298767380) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 119852807667756) (lf 7674737344151785357360) (lf 14966841503)) (node (lf 110514274869385) (lf 1144030862041055290) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801067) (lf 8191047997842755108872) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375461) (lf 7453223278585886048278) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 139647305891884) (lf 8191210137324945391642) (lf 4630618117)) (node (lf 11476942986) (lf 109955995090996) (lf 11476942986) (lf 11476942986)) (node (lf 132505178595533) (lf 8043735289215570313288) (lf 132505178595533) (lf 132505178595533)) (node (lf 974903) (lf 5903624713299868942348) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 116557561364538) (lf 7674593222366639472676) (lf 1433739)) (node (lf 1414164371814629418) (lf 1144039658134208564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 7010555458514021908492) (lf 3195163) (lf 3195163))) (node (node (lf 1543675913) (lf 1035951068658057312) (lf 7674755353052736733222) (lf 1543675913)) (node (lf 117111478853765) (lf 1144034160575987766) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604255219359170628) (lf 5682227753418909384712) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3211591) (lf 7674611227969055965204) (lf 3211591) (lf 3211591))) (node (node (lf 3422855203) (lf 139646432919596) (lf 891820490707484740) (lf 3422855203)) (node (lf 113813212455107) (lf 1117018059967332410) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 6272631650169745866760) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359083) (lf 855785094336987158) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 123154631229492) (lf 7010510433512864399392) (lf 73735)) (node (lf 7449468971) (lf 125351036977204) (lf 7449468971) (lf 7449468971)) (node (lf 8855378520966094717072) (lf 1008916274808094792) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1720444884563640382) (lf 6272568601973985820684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5435957257) (lf 139647305891898) (lf 8191147092427720228900) (lf 5435957257)) (node (lf 96114251527134608588390430) (lf 123151745237046) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8523620447) (lf 9371981940512506298464) (lf 8523620447) (lf 8523620447)) (node (lf 3244331) (lf 8191210129628363997196) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 1117019160754192486) (lf 891813892698193962) (lf 981871590588432522)) (node (lf 56630151028807) (lf 136347495776310) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365607) (lf 828743704423596040) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211601) (lf 7674728321559367811092) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 109958276907052) (lf 1071971072872398928) (lf 1351717)) (node (lf 1495237412451287052) (lf 1080973869248479296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144046262788145326) (lf 8191102041038283653128) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391859) (lf 7674728322658879438870) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548869) (lf 3539325) (lf 720660609754202138) (lf 548869)) (node (lf 15503581351) (lf 1117012562409111596) (lf 1071961172301643838) (lf 15503581351)) (node (lf 7449731143) (lf 119853881704512) (lf 7449731143) (lf 7449731143)) (node (lf 958515) (lf 1071957875511640072) (lf 958515) (lf 958515))) (node (node (lf 1155211) (lf 9060220982) (lf 7305766425083811184672) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 1080976068271767604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308434414017740820) (lf 9371900864724097204300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 7453205258689818394636) (lf 3416479) (lf 3416479))) (node (node (lf 5570256915) (lf 136348502523968) (lf 999889284209819684) (lf 5570256915)) (node (lf 13624713411) (lf 981894675969933366) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530023070) (lf 747672312786239496) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408183) (lf 7010438369321756573716) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 123151745187884) (lf 891813893100847152) (lf 4228112407)) (node (lf 44535120453641) (lf 1117002666804314170) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 8191029983444245594120) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 6493974572352735019030) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 9328607276) (lf 8191120065332397817882) (lf 1597579)) (node (lf 101166882275464) (lf 109955995058228) (lf 8781587036667273412678) (lf 101166882275464)) (node (lf 62128917192783) (lf 1117019159478976576) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 891787499989942280) (lf 958549) (lf 958549))) (node (node (lf 385041) (lf 9329000502) (lf 909815092638990368) (lf 385041)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101239497) (lf 8486511196778003169364) (lf 15101239497) (lf 15101239497)) (node (lf 3326221) (lf 7453232280287582666764) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 1071957877524906022) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1026937269984591926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 909818392046288934) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7674566191972782178324) (lf 3375425) (lf 3375425))) (node (node (lf 6509830175) (lf 7113981996) (lf 8191264192615101841456) (lf 6509830175)) (node (lf 14027399365) (lf 119853881704506) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098538) (lf 6272613635771236352008) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 7453232285785140805654) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9463472261) (lf 3892740107) (lf 8191246166121964421146) (lf 9463472261)) (node (lf 26941055082509) (lf 123151745237044) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 954873079279550536) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654621749478) (lf 6493920523659648335884) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1695879) (lf 123154631229498) (lf 7010528450110397169700) (lf 1695879)) (node (lf 1564735) (lf 1144040757645852724) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 9371954915616207143002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 792710507210866700) (lf 3326235) (lf 3326235))) (node (node (lf 153933104447496) (lf 1117015860944044039) (lf 936839988938145830) (lf 153933104447496)) (node (lf 125907840311429) (lf 1080987063388209206) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604255219358924836) (lf 6272523563778688778248) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3457353) (lf 882806691967041556) (lf 3457353) (lf 3457353))) (node (node (lf 6644097059) (lf 119852807749676) (lf 107764488405060) (lf 6644097059)) (node (lf 927853687049044106) (lf 1144040757645852730) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332567638062) (lf 7305649318299359805448) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3162479) (lf 936849887629803542) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 126450682724363) (lf 7010528447911373914144) (lf 1122439)) (node (lf 11879702699) (lf 136347495432244) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 7453160222693544607756) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9731940489) (lf 112159246352448) (lf 909828290805055524) (lf 9731940489)) (node (lf 17047216286) (lf 131948912001078) (lf 17047216286) (lf 17047216286)) (node (lf 8523604059) (lf 9372026976508780085344) (lf 8523604059) (lf 8523604059)) (node (lf 3440941) (lf 7674728317161321299980) (lf 3440941) (lf 3440941))) (node (node (lf 10403094669) (lf 131948912394251) (lf 7231979454286396899370) (lf 10403094669)) (node (lf 6912794691) (lf 109955995140154) (lf 6912794691) (lf 6912794691)) (node (lf 108203214755541699262988326) (lf 7453151213295266594824) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 891794097059708948) (lf 3342673) (lf 3342673))) (node (node (lf 55528894275589) (lf 954875276826345516) (lf 7305793463174249873470) (lf 55528894275589)) (node (lf 112713566560397) (lf 981896874993221696) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 7231889363602151653384) (lf 62129856913489) (lf 62129856913489)) (node (lf 3252619) (lf 7674737329858134196246) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 6494001596149522546714) (lf 548899)) (node (lf 11208532105) (lf 1080987063388209196) (lf 891820485338775620) (lf 11208532105)) (node (lf 14966989007) (lf 1026943867054456896) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7674701293364533772296) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 109960491499574) (lf 8781505950983259668512) (lf 1155085)) (node (lf 131953275027600) (lf 1008922871206674484) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295802005) (lf 9150566957436944203852) (lf 14295802005) (lf 14295802005)) (node (lf 3547567) (lf 6493992581253686394892) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 139647305891904) (lf 828759099599880230) (lf 14161191059)) (node (lf 14161600707) (lf 109958276907062) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818464) (lf 909804098395127820) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522871) (lf 7674521155976508391444) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 131948911951916) (lf 7231979457584931782704) (lf 10805829783)) (node (lf 57729259970569) (lf 1080976068271767610) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 6272586614173472079880) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277151) (lf 7453205264187376533526) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 119856096297004) (lf 7453277323980437848090) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 123151745204276) (lf 8191291228506517274698) (lf 58827831894059)) (node (lf 62128917192777) (lf 1117024657037197376) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 909801898499457032) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 136348770959414) (lf 8781587015776552484896) (lf 647215)) (node (lf 11437260579116744491030) (lf 123152416636980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15034122440) (lf 9150611997831264501844) (lf 15034122440) (lf 15034122440)) (node (lf 3260687) (lf 828755799320117260) (lf 3260687) (lf 3260687))) (node (node (lf 253975) (lf 1080980466318344199) (lf 855775195645329446) (lf 253975)) (node (lf 125907571876035) (lf 1117009263874179126) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 111063023394890) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 6493992585651732906004) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293649) (lf 4295442476) (lf 936845486496284720) (lf 53330676293649)) (node (lf 936859236700815496) (lf 1026943867054456890) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856929895) (lf 7231844327605877866504) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424615) (lf 7453250300183650320406) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 109960223064116) (lf 936833391868379162) (lf 10000375941)) (node (lf 1351106279510409228) (lf 131948912001076) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 8265123239698251857992) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 7305577262904345001996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 126453166161978) (lf 7674611236765148987428) (lf 7600842271574581133446)) (node (lf 69823350956091) (lf 1117024657037197364) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244826) (lf 1035947768177016922) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227941) (lf 909828289194442764) (lf 3227941) (lf 3227941))) (node (node (lf 10404224882845061103626) (lf 1144037459110920203) (lf 828759099868315690) (lf 10404224882845061103626)) (node (lf 8412634141899923931268) (lf 125351439925302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909249589412) (lf 7305541231908302716936) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195211) (lf 999900282278887444) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 136347495432236) (lf 999907981276201030) (lf 12013838499)) (node (lf 1679437) (lf 1144050653250650170) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 738665112659066888) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342703) (lf 7231979443291280621590) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122313) (lf 7113965579) (lf 7453277327278972731424) (lf 1122313)) (node (lf 11745452199) (lf 981894675969933364) (lf 11745452199) (lf 11745452199)) (node (lf 680003) (lf 9371972920119112007752) (lf 680003) (lf 680003)) (node (lf 140204243140798) (lf 6125012663782550487052) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805715081) (lf 119855827861568) (lf 855774096133701668) (lf 10805715081)) (node (lf 35738356162593) (lf 112155286831158) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 9371981942711529554020) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211569) (lf 8191246158425383026700) (lf 3211569) (lf 3211569))) (node (node (lf 1319061) (lf 1117024658312331376) (lf 855777394668585002) (lf 1319061)) (node (lf 127007486189767) (lf 123151745286202) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 5682272789415183171592) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 8781559987581718446100) (lf 3473749) (lf 3473749))) (node (node (lf 15369281699) (lf 1080976068271767596) (lf 882809987549134910) (lf 15369281699)) (node (lf 114362968260748) (lf 1144026463994478656) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792662138960) (lf 8191120055436793167880) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 116557292929035) (lf 7453232287984164061210) (lf 1204357)) (node (lf 12416589989) (lf 1117018059967332396) (lf 936856481612562500) (lf 12416589989)) (node (lf 16040714443) (lf 1144037459110920256) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7305793433487435923464) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270329483274) (lf 119852807667719) (lf 8191237162221244547104) (lf 9887797121270329483274)) (node (lf 3959873587) (lf 1080980466318344244) (lf 3959873587) (lf 3959873587)) (node (lf 5570617367) (lf 9372062994310682837068) (lf 5570617367) (lf 5570617367)) (node (lf 3227913) (lf 7453223273088327909388) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 792724800862027814) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 954875276826345526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 891795197443751958) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 7674539170375017906196) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 4295409708) (lf 7305793455477668479024) (lf 12819095707)) (node (lf 12101532530700077023240) (lf 1008922871206674490) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13282160193960349040712) (lf 7231817306008113594376) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440993) (lf 8781370837496880168982) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 126453166161964) (lf 936849887898239002) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 131948911968308) (lf 999913473465630800) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 8265060189303468556360) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1040503) (lf 999873891047030792) (lf 1040503) (lf 1040503))) (node (node (lf 1302673) (lf 4295442443) (lf 6494001601647080685604) (lf 1302673)) (node (lf 11437512784544503480342) (lf 1035953265466703924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354475966664) (lf 9150666041026793046100) (lf 136354475966664) (lf 136354475966664)) (node (lf 3424537) (lf 7674611223571009454092) (lf 3424537) (lf 3424537))) (node (node (lf 86871553228934) (lf 1008926172358901850) (lf 7453376409769309945894) (lf 86871553228934)) (node (lf 117111747322053) (lf 1035947767908483126) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 999910175803162698) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7453232284685629177876) (lf 3195205) (lf 3195205))) (node (node (lf 123156108132496) (lf 123151745237036) (lf 909831590682116158) (lf 123156108132496)) (node (lf 99739700883462732043010058) (lf 1117015860944044090) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897103) (lf 8191075019440519381000) (lf 62129856897103) (lf 62129856897103)) (node (lf 3211625) (lf 7305703369191469744150) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221666949) (lf 116553870114827) (lf 7453223284083444187168) (lf 13221666949)) (node (lf 4228259887) (lf 112155286831156) (lf 4228259887) (lf 4228259887)) (node (lf 132505178546321) (lf 9150566955237920948296) (lf 132505178546321) (lf 132505178546321)) (node (lf 3113076) (lf 666609717644263436) (lf 3113076) (lf 3113076))) (node (node (lf 3288473613) (lf 136348502523962) (lf 7231916400593078714404) (lf 3288473613)) (node (lf 34638576148527) (lf 109955995090998) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7231979437793722482700) (lf 3309863) (lf 3309863))) (node (node (lf 10671579283) (lf 1144039658134208523) (lf 7453277332776530870314) (lf 10671579283)) (node (lf 1630279) (lf 1080990361923141686) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 5534689829625983565832) (lf 57731273482279) (lf 57731273482279)) (node (lf 3440973) (lf 7674701299961603538964) (lf 3440973) (lf 3440973))) (node (node (lf 15235080355) (lf 981894675969933356) (lf 999910180299456586) (lf 15235080355)) (node (lf 44535388872717) (lf 1008916274136809536) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 7010510420318724866056) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457393) (lf 8191210135125922136086) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490004101) (lf 136348502523956) (lf 855785095008075808) (lf 13490004101)) (node (lf 16040452263) (lf 109958276907060) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9371981927318366765128) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 14027071633) (lf 125353386082368) (lf 7453376408669798318116) (lf 14027071633)) (node (lf 175926222913568) (lf 125351036977206) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 9372026978707803340900) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326257) (lf 8191264172823892541452) (lf 3326257) (lf 3326257))) (node (node (lf 1302559) (lf 1144050654123114616) (lf 7674728333653995716650) (lf 1302559)) (node (lf 1035937878814244998) (lf 139646432968762) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720846534) (lf 6272568599774962565128) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408215) (lf 999880488116797460) (lf 3408215) (lf 3408215))) (node (node (lf 56628540137507) (lf 1008922871206674476) (lf 891817186803892286) (lf 56628540137507)) (node (lf 5436465227) (lf 1035944469373550656) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 7674638242969750470664) (lf 132507191877809) (lf 132507191877809)) (node (lf 3187075) (lf 8191291199919214952470) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 6272613645666841002010) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1026940568519524396) (lf 8191291221909447508030) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1008926169741606976) (lf 6375989323) (lf 6375989323)) (node (lf 16174940336) (lf 936849886690279432) (lf 16174940336) (lf 16174940336))) (node (node (lf 221195) (lf 139647305891892) (lf 101165808025632) (lf 221195)) (node (lf 62126769446929) (lf 981896874993221684) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 9329000512) (lf 8191264186018032074788) (lf 1812111379)) (node (lf 5033746499) (lf 139646432968758) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 1144050653250650218) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3506485) (lf 6124994653782087483412) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 112155286732844) (lf 909820590197129258) (lf 2080595991)) (node (lf 57729259987013) (lf 1026930672914726970) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 7305586267904576503816) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 6051252714582900473878) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 3624239115) (lf 7305676349792728727578) (lf 1597575)) (node (lf 101166882275492) (lf 1144050653250650156) (lf 8781560015069509140550) (lf 101166882275492)) (node (lf 44535523156041) (lf 1144039658134208576) (lf 44535523156041) (lf 44535523156041)) (node (lf 135255098540210) (lf 7453376393276635529224) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 918813498284261508) (lf 125353654517814) (lf 891800694129475616) (lf 918813498284261508)) (node (lf 1387172460461703204) (lf 1035947767908483124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1540295949250248726) (lf 9150566961834990714964) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3244301) (lf 828753600296828940) (lf 3244301) (lf 3244301))) (node (node (lf 3556941829) (lf 1144024265575612488) (lf 936849888703545382) (lf 3556941829)) (node (lf 55531042054213) (lf 1144026463994478646) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 909815093511405600) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 7010483405318030360596) (lf 3277119) (lf 3277119))) (node (node (lf 8191210140627843104918) (lf 123151745204268) (lf 8191246178216592326704) (lf 8191210140627843104918)) (node (lf 14027399367) (lf 1008926169741606970) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 693629116385280008) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 738672809240461334) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483200005) (lf 9060139060) (lf 855768598575562778) (lf 2483200005)) (node (lf 26941055131685) (lf 112155286782004) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 8265096218100487585864) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 6051198665889813790732) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 119852807700491) (lf 747687705076613156) (lf 1695883)) (node (lf 1414164371814629402) (lf 126450951569460) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 1008926170412744794) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 7231916387398939181068) (lf 3244315) (lf 3244315))) (node (node (lf 2214780937) (lf 123154362876000) (lf 8191264187117543702566) (lf 2214780937)) (node (lf 125907571875973) (lf 1026943867054456886) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604255219359170596) (lf 5903588682303826657288) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227975) (lf 7453277320681902964756) (lf 3227975) (lf 3227975))) (node (node (lf 6644080675) (lf 109955995140140) (lf 909834889216999492) (lf 6644080675)) (node (lf 120410416455883) (lf 1144039658134208570) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 6493992579054663139336) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391851) (lf 882806692101259286) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 125351036878859) (lf 7305658338692754096160) (lf 188423)) (node (lf 4228243495) (lf 126450682822708) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 8855446071655795523656) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1720444884563509310) (lf 6493929530858903093260) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288604689) (lf 109960223064128) (lf 792723701350400036) (lf 3288604689)) (node (lf 96114251522628260181950494) (lf 125351036928054) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338079) (lf 1117015860944126048) (lf 6510338079) (lf 6510338079)) (node (lf 3260715) (lf 855760901994168332) (lf 3260715) (lf 3260715))) (node (node (lf 10805797013) (lf 1144040758250029158) (lf 909828291207708714) (lf 10805797013)) (node (lf 6912811079) (lf 1117024657037197366) (lf 6912811079) (lf 6912811079)) (node (lf 56631493189671) (lf 7010429355525432049672) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 7453376399873705295892) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275619) (lf 1080973869248479276) (lf 122058139566174) (lf 55528894275619)) (node (lf 1495239061920055308) (lf 1117002666804314176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762097385646) (lf 8781397851398063046664) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424627) (lf 8191237156723686408214) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 7010501423015074758682) (lf 286731)) (node (lf 1035923583015338118) (lf 1026943867054456876) (lf 7453376426261984362564) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1080983764853276736) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7231979435594699227144) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 4295409675) (lf 7453340377673756033056) (lf 1269899)) (node (lf 11216124835161333678096) (lf 1117004865827602484) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531287650685190164) (lf 8265123241897275113548) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3449251) (lf 7674566187574735667212) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 136348770959424) (lf 6494019617145101828134) (lf 10134659219)) (node (lf 14161584323) (lf 1008916274136809526) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 891787500862357512) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7231799298206673846292) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 125351036878892) (lf 909828291610361904) (lf 6375596055)) (node (lf 57729259986953) (lf 1144024264971190330) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 675614717875765256) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490139) (lf 828750302432985110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 9328656428) (lf 8781415875692177211418) (lf 1335443)) (node (lf 101166882259080) (lf 112155286749236) (lf 999907975907491910) (lf 101166882259080)) (node (lf 53331750395977) (lf 1144040757645852736) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 8781541966586139164680) (lf 958517) (lf 958517))) (node (node (lf 647185) (lf 131948911968267) (lf 8781559994178788212768) (lf 647185)) (node (lf 34638307680295) (lf 1144034160575987764) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950549) (lf 1008922871877861460) (lf 16711950549) (lf 16711950549)) (node (lf 3162383) (lf 8191102043237306908684) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 1008922873824018516) (lf 7231979452087373643814) (lf 116558232961156)) (node (lf 97926681115943860034904068) (lf 1035944469373550646) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913024067) (lf 855777395541000234) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 8191075026037589147668) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 131948911968300) (lf 909823888732012592) (lf 4362346513)) (node (lf 114912455598217) (lf 1080983764853276730) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545428901930) (lf 6493974564656153624584) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 6494019608349008805910) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000343173) (lf 9060220980) (lf 891797395594592282) (lf 10000343173)) (node (lf 1351106279510458404) (lf 125351036928052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132505178579145) (lf 8855392028460266979400) (lf 132505178579145) (lf 132505178579145)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 125351036928011) (lf 7231889378995314442276) (lf 1433759)) (node (lf 35738356244535) (lf 131948912394292) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1026940568922259546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 855785093665898508) (lf 3211553) (lf 3211553))) (node (node (lf 153933775552520) (lf 1117015861950873696) (lf 8781587019075087368230) (lf 153933775552520)) (node (lf 125908377182341) (lf 1117015860944044086) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 6493884492663606050824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 891813891221798932) (lf 3490121) (lf 3490121))) (node (node (lf 6644129827) (lf 125351036977196) (lf 1071964475802632260) (lf 6644129827)) (node (lf 981897982156300426) (lf 136347495776314) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 110621361578709332299202606) (lf 7453223270889304653832) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3244399) (lf 999900282413105174) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 126453166161972) (lf 7453250305681208459296) (lf 1237127)) (node (lf 11879702695) (lf 139646432968756) (lf 11879702695) (lf 11879702695)) (node (lf 696403) (lf 1026930673317609544) (lf 696403) (lf 696403)) (node (lf 140203773386943) (lf 675616916899020812) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805715085) (lf 116557292929088) (lf 936849888569327652) (lf 10805715085)) (node (lf 139650795946142) (lf 136347495383094) (lf 139650795946142) (lf 139650795946142)) (node (lf 8523604047) (lf 9372063005305799114848) (lf 8523604047) (lf 8523604047)) (node (lf 3457325) (lf 882782499758440460) (lf 3457325) (lf 3457325))) (node (node (lf 1269909) (lf 136348770959466) (lf 7305766430581369323562) (lf 1269909)) (node (lf 6912860231) (lf 112155286831162) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526599) (lf 7674512142180183867400) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 7674755343157132083220) (lf 3375445) (lf 3375445))) (node (node (lf 10773132750418740527108) (lf 1008918473160097836) (lf 7453367415764194721854) (lf 10773132750418740527108)) (node (lf 114912724033677) (lf 1008918473160097856) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 7305676339897124077576) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375481) (lf 8191246163922941165590) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 1117015860944044076) (lf 7674755369545411149892) (lf 12416589991)) (node (lf 16040730831) (lf 1035951066443415616) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 8191210127429340741640) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 112159514787894) (lf 7305793446681575456800) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1026937269984591924) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 1117004865827848268) (lf 117112082825364) (lf 117112082825364)) (node (lf 3383707) (lf 828752500785184780) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 918844284475113544) (lf 7010555472807673069606) (lf 10403111059)) (node (lf 15235342531) (lf 1080973869248479286) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 720658411603361814) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359035) (lf 8191029990041315360788) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 136347495333932) (lf 7453340386469849055280) (lf 12819112095)) (node (lf 57729796874249) (lf 1117004865827602490) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 6493947543058389352456) (lf 66527500738633) (lf 66527500738633)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 123151745122315) (lf 792718203792261146) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 125351036895284) (lf 936859780147445834) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487368) (lf 1144050653250650176) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 991351) (lf 8781559980984648679432) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 139647037456438) (lf 999887085186564128) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1080987063388209204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833492) (lf 9371972926716181774420) (lf 16644833492) (lf 16644833492)) (node (lf 3293455) (lf 7010528436916257636364) (lf 3293455) (lf 3293455))) (node (node (lf 450583) (lf 1117009264881107028) (lf 8781505954281794551846) (lf 450583)) (node (lf 117111747289283) (lf 1144030862041055286) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 114361558278224) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 7453223277486374420500) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 109955995090988) (lf 999895881279586352) (lf 10625756967207516225552)) (node (lf 1663051) (lf 1035951066443415610) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 7305631303900850290696) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457383) (lf 7674611229068567592982) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 109955995041803) (lf 8781650062872800903194) (lf 11074117765)) (node (lf 1433647) (lf 136347495383092) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 8412697192288196706376) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307144808) (lf 7453151215494289850380) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1187857) (lf 7114014731) (lf 765702103586127908) (lf 1187857)) (node (lf 35738356211743) (lf 1144046255204073524) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489179290) (lf 9371981937213971415130) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 936849886958714892) (lf 3162407) (lf 3162407))) (node (node (lf 10404368998033136959498) (lf 1035953265466703883) (lf 7010555475006696325162) (lf 10404368998033136959498)) (node (lf 8412670170696942895236) (lf 1080989262411497526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 7453115184498247565320) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260747) (lf 101165002719252) (lf 3260747) (lf 3260747))) (node (node (lf 15235063971) (lf 139646432968748) (lf 108864000032838) (lf 15235063971)) (node (lf 44535388921925) (lf 918844280247222336) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 6272640657369000624136) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375473) (lf 7305766419586253045782) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899020805) (lf 9329000500) (lf 7674638256163890004000) (lf 4899020805)) (node (lf 12819226795) (lf 1008916274136809524) (lf 12819226795) (lf 12819226795)) (node (lf 679955) (lf 1035937872572366920) (lf 679955) (lf 679955)) (node (lf 140203706269886) (lf 6272586616372495335436) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 11879456905) (lf 119856096297024) (lf 7305793448880598712356) (lf 11879456905)) (node (lf 175926223028272) (lf 116553870213174) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 1080989262411546724) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244337) (lf 891789699013197836) (lf 3244337) (lf 3244337))) (node (node (lf 1319053) (lf 1144046255204073483) (lf 8781505956480817807402) (lf 1319053)) (node (lf 127007486173379) (lf 125351036977210) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 5903633718300100444168) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 8191291198819703324692) (lf 3490133) (lf 3490133))) (node (node (lf 15369281669) (lf 1117004865827602476) (lf 7453376422963449479230) (lf 15369281669)) (node (lf 112713499443340) (lf 981901273039798336) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792662138928) (lf 7010555456314998652936) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3473785) (lf 8191264178321450680342) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 123154362793995) (lf 7674593216869081333786) (lf 1335429)) (node (lf 11879620745) (lf 126450951569452) (lf 999906876395864132) (lf 11879620745)) (node (lf 14966972615) (lf 1035953265466703936) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 9887797121270128132100) (lf 119856096297014) (lf 882793494874718240) (lf 9887797121270128132100)) (node (lf 3691405347) (lf 1117009263874179124) (lf 3691405347) (lf 3691405347)) (node (lf 7986733127) (lf 8265123246295321624660) (lf 7986733127) (lf 7986733127)) (node (lf 3293449) (lf 7674584201973245181964) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 855785095410728998) (lf 14161240211)) (node (lf 1613893) (lf 981896874993221686) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 909809595953266710) (lf 15101321377) (lf 15101321377)) (node (lf 3522875) (lf 693635713455046676) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 109955995058220) (lf 7674728336952530599984) (lf 14966579355)) (node (lf 12101532530700077006856) (lf 1035944469373550650) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282196222757368004680) (lf 7305604282303086018568) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490145) (lf 6272631657866327261206) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 131948911886347) (lf 101165405372442) (lf 4630585349)) (node (lf 95668988559498) (lf 136347495350324) (lf 1071971067906293840) (lf 95668988559498)) (node (lf 101553901350691461164236816) (lf 8412634141893413404744) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800631) (lf 8781650052977196253192) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 9328656442) (lf 828753601907441700) (lf 1433745)) (node (lf 2031801) (lf 125351439925300) (lf 2031801) (lf 2031801)) (node (lf 1794139) (lf 9372026969911710318676) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 8191120057635816423436) (lf 3490073) (lf 3490073))) (node (node (lf 10134634630) (lf 1117012563684425818) (lf 7674737338654227218470) (lf 10134634630)) (node (lf 125907840344261) (lf 119853881704502) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264581) (lf 111058526994506) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227973) (lf 7674593213570546450452) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 125351036928044) (lf 936853188446388286) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1144037459110920250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 720650714149552136) (lf 69826572574799) (lf 69826572574799)) (node (lf 3228009) (lf 7453277321781414592534) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221798021) (lf 119852807651339) (lf 738678306798600224) (lf 13221798021)) (node (lf 7449485359) (lf 116553870213172) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 9371927884122838220872) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089087) (lf 8781316788803793485836) (lf 2089087) (lf 2089087))) (node (node (lf 5435957261) (lf 136347495383051) (lf 7305703376888051138596) (lf 5435957261)) (node (lf 69823216705591) (lf 112155286782006) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338139) (lf 8486529217773582450784) (lf 6510338139) (lf 6510338139)) (node (lf 3326247) (lf 7305766414088694906892) (lf 3326247) (lf 3326247))) (node (node (lf 14698143899) (lf 126450951569419) (lf 7674638261661448142890) (lf 14698143899)) (node (lf 43435608825923) (lf 1117019159478976566) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616135) (lf 6124985639985762959368) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 8191210134026410508308) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 1008916274136809516) (lf 111063023288394) (lf 12013887651)) (node (lf 1495239061920104516) (lf 1026930672914726976) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1144046262788341966) (lf 7305658325498614562824) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3482023) (lf 855766399552307222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490069641) (lf 136347495333899) (lf 882806692772347936) (lf 13490069641)) (node (lf 16040583343) (lf 1080973869248479284) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1080973869248757832) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7674539165976971395084) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 126452897726528) (lf 7674737337554715590692) (lf 14027202705)) (node (lf 1597507) (lf 126450682822710) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 9372063007504822370404) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 909804097522712588) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 3624304684) (lf 7453376411968333201450) (lf 2214846491)) (node (lf 1035941177416278150) (lf 918844280247222330) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846502) (lf 6493929528659879837704) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 8781650059574266019860) (lf 3424599) (lf 3424599))) (node (node (lf 10846928735012479320070) (lf 1080980466318344236) (lf 8781541996272953114686) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 116555346772032) (lf 5436465223) (lf 5436465223)) (node (lf 16175186128) (lf 855785093397463048) (lf 16175186128) (lf 16175186128)) (node (lf 3219847) (lf 936831192845123606) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 7010483408616565243930) (lf 155653)) (node (lf 11745419427) (lf 1035947767908483116) (lf 936853183077679166) (lf 11745419427)) (node (lf 7449731147) (lf 1026940568519524416) (lf 7449731147) (lf 7449731147)) (node (lf 974965) (lf 999900281473581064) (lf 974965) (lf 974965))) (node (node (lf 352267) (lf 3892756491) (lf 1071957877122252832) (lf 352267)) (node (lf 11215908654132681342992) (lf 1026932871938015284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531287650685304900) (lf 8265096220299510841420) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3326211) (lf 6493974566855176880140) (lf 3326211) (lf 3326211))) (node (node (lf 1812127763) (lf 131950455947328) (lf 909817291662245924) (lf 1812127763)) (node (lf 6644359235) (lf 918844280247222326) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918371161129118) (lf 9372063014101892137072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522869) (lf 6493929535256949604372) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 116553870114860) (lf 8781559999676346351658) (lf 4228112411)) (node (lf 40136939708425) (lf 1035937872303685690) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 7453160220494521352200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 6125039690877872898070) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 9328574508) (lf 7453250302382673575962) (lf 1204363)) (node (lf 96768164659336) (lf 3892756532) (lf 8191291226307494019142) (lf 96768164659336)) (node (lf 62127843434573) (lf 126450951569472) (lf 62127843434573) (lf 62127843434573)) (node (lf 991349) (lf 7674737322161552801800) (lf 991349) (lf 991349))) (node (node (lf 139275) (lf 126452897726518) (lf 7674755349754201849888) (lf 139275)) (node (lf 1387172460461703188) (lf 119853881704500) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1540295950055555094) (lf 9371927890719907987540) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 3260685) (lf 7010510422517748121612) (lf 3260685) (lf 3260685))) (node (node (lf 5704687637) (lf 981896878281670732) (lf 999900283486847014) (lf 5704687637)) (node (lf 55531042086981) (lf 981901273039798326) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 909817292534661156) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7305631310497920057364) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 125351036895276) (lf 891809490222497840) (lf 1318945)) (node (lf 114912455614601) (lf 1026940568519524410) (lf 114912455614601) (lf 114912455614601)) (node (lf 58830516477995) (lf 6051252706886319079432) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 828753600967917590) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 3624304651) (lf 7674728324857902694426) (lf 4630683653)) (node (lf 26941055131661) (lf 116553870164020) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595529) (lf 8412670170690432434248) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 119856096297018) (lf 6494019616045590200356) (lf 1302663)) (node (lf 1414164371814563866) (lf 1080990361923141684) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 8855446081551400173658) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 7305703363693911605260) (lf 3277083) (lf 3277083))) (node (node (lf 2214764553) (lf 123152416636939) (lf 909818391173873702) (lf 2214764553)) (node (lf 125908377247941) (lf 1035951066443415606) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678058756990325784612) (lf 6051162634893771505672) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293511) (lf 7674638249566820237332) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 112155286831148) (lf 936856486981271620) (lf 2886000675)) (node (lf 120410282221763) (lf 1080990361923141690) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332567834670) (lf 7010501413119470108680) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3441003) (lf 891813891356016662) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 125353654517812) (lf 7453232291282698944544) (lf 319495)) (node (lf 7449468967) (lf 7114063924) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906933904) (lf 9150593976835685220424) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1720444884026638398) (lf 828744804203675660) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5436088337) (lf 109955995140107) (lf 855785095276511268) (lf 5436088337)) (node (lf 12819218590) (lf 126450682773558) (lf 12819218590) (lf 12819218590)) (node (lf 69825498701855) (lf 1144037459111002208) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867))) (node (node (lf 10805797005) (lf 1144040758518464614) (lf 936849888971980842) (lf 10805797005)) (node (lf 5302181955) (lf 1144046255204073526) (lf 5302181955) (lf 5302181955)) (node (lf 61029808136231) (lf 7231790284410349322248) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 7674737328758622568468) (lf 3260753) (lf 3260753))) (node (node (lf 29140078338053) (lf 1117002666804314156) (lf 1071978769453793374) (lf 29140078338053)) (node (lf 114912724082885) (lf 1144024264971190336) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712428351662) (lf 6494019600652427411464) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3506547) (lf 882787997316579350) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 7453223280784909303834) (lf 548875)) (node (lf 11879637157) (lf 1035951066443415596) (lf 7674737355146901635140) (lf 11879637157)) (node (lf 14027448523) (lf 1117012562409111616) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7305766411889671651336) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 9328656438) (lf 8191210140623480274976) (lf 1400971)) (node (lf 16174686383) (lf 1144026463994478644) (lf 16174686383) (lf 16174686383)) (node (lf 14295916741) (lf 8486484170782192386124) (lf 14295916741) (lf 14295916741)) (node (lf 3482023) (lf 720652913172807692) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 139647037456448) (lf 828755801064947750) (lf 10403094675)) (node (lf 15235326147) (lf 1026930672914726966) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 909801899371872264) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473719) (lf 7305586274501646270484) (lf 3473719) (lf 3473719))) (node (node (lf 6375858207) (lf 126450682724396) (lf 936849889374634032) (lf 6375858207)) (node (lf 57729796874309) (lf 954875276826345530) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 8781325793804024987656) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162463) (lf 7010483406417541988374) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597587) (lf 109960491499564) (lf 7010555466210603302938) (lf 1597587)) (node (lf 58827831877675) (lf 116553870131252) (lf 8781650087062056714310) (lf 58827831877675)) (node (lf 62127843418185) (lf 131948912394304) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 7674755336560062316552) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 131950724382774) (lf 8191291205416773091360) (lf 385035)) (node (lf 30239992635415) (lf 1026943867054456884) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711852233) (lf 8855446078252865290324) (lf 16711852233) (lf 16711852233)) (node (lf 3211535) (lf 747674510937079820) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 7305766428382346068006) (lf 1237015)) (node (lf 112713432342723) (lf 116555346772022) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 909820591069544490) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 720657311219318804) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 136347495350316) (lf 8781560002974881234992) (lf 6509830161)) (node (lf 13490495625) (lf 1117012562409111610) (lf 13490495625) (lf 13490495625)) (node (lf 1630361895557480490) (lf 828750301493461000) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359079) (lf 7010528442413815775254) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074084997) (lf 4295393291) (lf 7674755346455666966554) (lf 11074084997)) (node (lf 1351106279510458380) (lf 126450682773556) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724066449) (lf 9150539933640156676168) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 7010429357724455305228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695903) (lf 125353654517818) (lf 7305676355290286866468) (lf 1695903)) (node (lf 35738356244527) (lf 136347495776308) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410684874907) (lf 8855464095949909688410) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 882806691430170636) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 1117015862219309152) (lf 999890383721447462) (lf 1269787)) (node (lf 8412670172896167502018) (lf 1144037459110920246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369781444) (lf 7010393326728413020168) (lf 15369781444) (lf 15369781444)) (node (lf 3539273) (lf 909828289731313684) (lf 3539273) (lf 3539273))) (node (node (lf 11208532131) (lf 126450682822700) (lf 909835988728627270) (lf 11208532131)) (node (lf 981896882577490058) (lf 139646433312826) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203907735783) (lf 7674584199774221926408) (lf 140203907735783) (lf 140203907735783)) (node (lf 3285391) (lf 101165136936982) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 7113965575) (lf 765699904562872352) (lf 1368199)) (node (lf 12819243183) (lf 918844280247222324) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8855464086054305038408) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271902) (lf 8781325796003048243212) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11879456909) (lf 116553870213131) (lf 7231979450987862016036) (lf 11879456909)) (node (lf 139650795946142) (lf 139646432919606) (lf 139650795946142) (lf 139650795946142)) (node (lf 8523603999) (lf 8855473108646722584676) (lf 8523603999) (lf 8523603999)) (node (lf 3522861) (lf 7453376395475658784780) (lf 3522861) (lf 3522861))) (node (node (lf 1269901) (lf 139646433312779) (lf 7453340383171314171946) (lf 1269901)) (node (lf 98531217785703672605851654) (lf 116553870213178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 8191020976244990836744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 8191264177221939052564) (lf 3391829) (lf 3391829))) (node (node (lf 10773348923200854310916) (lf 1026932871938015276) (lf 7674728344649111994430) (lf 10773348923200854310916)) (node (lf 114362968260804) (lf 1080976068271767616) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856716849) (lf 7453250292487068925960) (lf 62129856716849) (lf 62129856716849)) (node (lf 3408249) (lf 891795196571336726) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 7010510430214329516058) (lf 1106053)) (node (lf 11879637129) (lf 1144037459110920236) (lf 909834883848290372) (lf 11879637129)) (node (lf 13893198023) (lf 1080987063388209216) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 855758702970912776) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9887797105876965343236) (lf 116557292929078) (lf 7453367399271520305184) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 1035944469373550644) (lf 3691421747) (lf 3691421747)) (node (lf 6376022087) (lf 9150666036628746534988) (lf 6376022087) (lf 6376022087)) (node (lf 3178761) (lf 7010501415318493364236) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 954873081225707592) (lf 7231916401692590342182) (lf 12013723795)) (node (lf 14161633475) (lf 1117002666804314166) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 747680009367633942) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 675621314945531924) (lf 3391803) (lf 3391803))) (node (node (lf 14966595743) (lf 139646432870444) (lf 8191210149419573297200) (lf 14966595743)) (node (lf 12101532530700077023300) (lf 1144026463994478650) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66528037642313) (lf 828747002958528520) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375457) (lf 8191075027137100775446) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 125351036813319) (lf 855785094605422618) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 126450682740788) (lf 999910174930747466) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 7822338331533634011208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 8191291192222633558024) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 139646432886795) (lf 1071944679627227168) (lf 1187979)) (node (lf 11437512784544503578646) (lf 1117015860944044084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644735176) (lf 1117009263874359380) (lf 16644735176) (lf 16644735176)) (node (lf 3326223) (lf 7305676342096147333132) (lf 3326223) (lf 3326223))) (node (node (lf 3691175955) (lf 1117009265149542484) (lf 7453367402570055188518) (lf 3691175955)) (node (lf 125907840311491) (lf 1008926169741606966) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 909831586185822270) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 112155286781996) (lf 882809992917844030) (lf 15100813471)) (node (lf 58829979623499) (lf 123152416636986) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 7453205256490795139080) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539303) (lf 765694407004733462) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 109960491499572) (lf 6272631663363885400096) (lf 13221601413)) (node (lf 3288719403) (lf 139646432919604) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353737) (lf 8486484168583169130568) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130745) (lf 7674512144379207122956) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 131948912001035) (lf 828759099465662500) (lf 1140957193)) (node (lf 69823350956087) (lf 1144050653250650164) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410617757850) (lf 1117012562409242714) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 999900281742016524) (lf 3211559) (lf 3211559))) (node (node (lf 10404369013426501148682) (lf 1035953267949748324) (lf 7231916403891613597738) (lf 10404369013426501148682)) (node (lf 8412670172895966150788) (lf 1117018059967332406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369535652) (lf 7674476113383164837896) (lf 15369535652) (lf 15369535652)) (node (lf 3342667) (lf 7305766418486741418004) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 918844280247222316) (lf 1071965575314260038) (lf 11476983971)) (node (lf 44535388921869) (lf 954873077803057216) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735727) (lf 6494001586253917896712) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408241) (lf 7453340372176197894166) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 131948911951883) (lf 792721502327144480) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 1026930672914726964) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 8855473093253559795784) (lf 6107586627) (lf 6107586627)) (node (lf 1148553160883421374) (lf 7010456379322219577356) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14026940553) (lf 123154362794048) (lf 7674728330355460833316) (lf 14026940553)) (node (lf 175926223028256) (lf 119852807749686) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195679) (lf 1117018059967381604) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 8781541968785162420236) (lf 3260721) (lf 3260721))) (node (node (lf 1220749) (lf 1144050653250650119) (lf 7305793452179133595690) (lf 1220749)) (node (lf 927851487757353094) (lf 126450682822714) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 6051207670890045292552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 936830093333495828) (lf 3539285) (lf 3539285))) (node (node (lf 125355399856260) (lf 1144026463994478636) (lf 7674737351848366751806) (lf 125355399856260)) (node (lf 114362968211596) (lf 1008922871206674496) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792661942320) (lf 7305703361494888349704) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3506553) (lf 909809595080851478) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 136348770959367) (lf 8191102050933888303130) (lf 1597573)) (node (lf 12416491657) (lf 1117019159478976556) (lf 7674755370644922777670) (lf 12416491657)) (node (lf 16040714439) (lf 125351439925312) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 7674728314962298044424) (lf 1859795) (lf 1859795))) (node (node (lf 9731940485) (lf 123154362794038) (lf 7453376406470775062560) (lf 9731940485)) (node (lf 12013813906) (lf 1144030862041055284) (lf 12013813906) (lf 12013813906)) (node (lf 6375923735) (lf 8412697198885266473044) (lf 6375923735) (lf 6375923735)) (node (lf 3326217) (lf 738667311682322444) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1080973871060746312) (lf 882806693175001126) (lf 7748434236364146507923)) (node (lf 42336097181763) (lf 1008918473160097846) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 936831193717538838) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162431) (lf 6125039689778361270292) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 112155286749228) (lf 882802290967740464) (lf 12819095703)) (node (lf 114912455614661) (lf 1080980466318344250) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044872) (lf 7453178234893030866952) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 136347495268359) (lf 7305766421785276301338) (lf 1409392645)) (node (lf 95668988559498) (lf 139646432886836) (lf 1071978764487688286) (lf 95668988559498)) (node (lf 114912858317001) (lf 8855355999663247949896) (lf 114912858317001) (lf 114912858317001)) (node (lf 974951) (lf 5534689831825006821388) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 109960491499578) (lf 7305658340891777351716) (lf 1695889)) (node (lf 34638576050203) (lf 1080989262411497524) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 9372062998708729348180) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 765688909446594572) (lf 3522841) (lf 3522841))) (node (node (lf 10604437638) (lf 1026943869403299936) (lf 8191246172719034187814) (lf 10604437638)) (node (lf 112713432342661) (lf 1080983764853276726) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139264549) (lf 5460866824533992112136) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342661) (lf 6494019607249497178132) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 131948912001068) (lf 999903583229689918) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 1035953265466703930) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574767) (lf 8781370829800298774536) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309929) (lf 7674638250666331865110) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7231862348606289805445) (lf 119856096297012) (lf 6272640670563140157472) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 119852807749684) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966728) (lf 8412724213885960978504) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826438225983) (lf 5903633720499123699724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731785) (lf 136348770959418) (lf 7453277329477995986980) (lf 2214731785)) (node (lf 96111964126363120197550110) (lf 116553870164022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 9150612004428334268512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 7453340366678639755276) (lf 3162411) (lf 3162411))) (node (node (lf 14698111123) (lf 126453166194790) (lf 792726999885283370) (lf 14698111123)) (node (lf 4899528771) (lf 1144040757645852726) (lf 4899528771) (lf 4899528771)) (node (lf 61029942616103) (lf 6272559592575707807752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 7305793440084505690132) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 1026930672914726956) (lf 999913478834339920) (lf 15235113123)) (node (lf 12248998395249496195084) (lf 1035937872303685696) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144046262788341934) (lf 7453232278088559411208) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539313) (lf 7305793441184017317910) (lf 3539313) (lf 3539313)))) (node (node (node (lf 900799099506311300) (lf 136348770959412) (lf 891813892027105312) (lf 900799099506311300)) (node (lf 1450033) (lf 1117002666804314164) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1117002666804592712) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 693631315408535564) (lf 3227907) (lf 3227907))) (node (node (lf 7674638256168252833928) (lf 126453166161984) (lf 8191246171619522560036) (lf 7674638256168252833928)) (node (lf 4765294659) (lf 7114063926) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 9150666050922397696102) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 936825695286984716) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 3892740140) (lf 891806191687614506) (lf 2214846487)) (node (lf 1035941177349128326) (lf 954873077803057210) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 828744803935240200) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473751) (lf 7010456384819777716246) (lf 3473751) (lf 3473751))) (node (node (lf 10847144907794593103878) (lf 1117009263874179116) (lf 7674755366246876266558) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 1080980466318344256) (lf 6376005711) (lf 6376005711)) (node (lf 16175186096) (lf 882806691161735176) (lf 16175186096) (lf 16175186096)) (node (lf 3375485) (lf 999881587628425238) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 7453205266386399789082) (lf 286725)) (node (lf 15503515811) (lf 119853881704492) (lf 999903577860980798) (lf 15503515811)) (node (lf 6375989319) (lf 1035947767908483136) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 101164197412872) (lf 958563) (lf 958563))) (node (node (lf 614411) (lf 9328607286) (lf 7231979448788838760480) (lf 614411)) (node (lf 11216124826914795126800) (lf 112157300195380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531287650685304852) (lf 9150539935839179931724) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3350935) (lf 7305631306099873546252) (lf 3350935) (lf 3350935))) (node (node (lf 5570224147) (lf 136347495432199) (lf 936838889426518052) (lf 5570224147)) (node (lf 13356277955) (lf 954873077803057206) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621381278) (lf 675614718748180488) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 119852807651372) (lf 855785096081817648) (lf 6375596059)) (node (lf 57729796874311) (lf 1080973869248479290) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 7674521149379438624776) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 6272613643467817746454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 3892674571) (lf 7674611231267590848538) (lf 1335435)) (node (lf 101166211170440) (lf 4295409716) (lf 936857581124190278) (lf 101166211170440)) (node (lf 62127843434569) (lf 1080990361923141696) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 8191246156226359771144) (lf 958565) (lf 958565))) (node (node (lf 253969) (lf 126453166161974) (lf 8191264183819008819232) (lf 253969)) (node (lf 11363716796102272647188) (lf 1080983764853276724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104422855913029654) (lf 8412724220483030745172) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3293453) (lf 7231871351402665394188) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 1117004865827602439) (lf 101166210678822) (lf 14295408787)) (node (lf 97926090784102505085681668) (lf 1008922871206674486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 101166210785318) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7453205263087864905748) (lf 3350935) (lf 3350935))) (node (node (lf 4362346527) (lf 126450682740780) (lf 7674755358550294872112) (lf 4362346527)) (node (lf 13490512009) (lf 1035947767908483130) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098570) (lf 6125039683181291503624) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 7305658333195195957270) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 9328574516) (lf 882790196339834906) (lf 4630814725)) (node (lf 24741897609229) (lf 119852807700532) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 8486457146985404858440) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783975) (lf 6272559594774731063308) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 123154362794042) (lf 828755800930730020) (lf 1433735)) (node (lf 1414162721943142426) (lf 1117019159478976564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 9150593986731289870426) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7453277316283856453644) (lf 3293467) (lf 3293467))) (node (node (lf 153933775552532) (lf 1080987064931844192) (lf 8781559997477323096102) (lf 153933775552532)) (node (lf 117111747289221) (lf 123152416636982) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 6124949611188743929864) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 855785094202769428) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 116553870213164) (lf 999906881764573252) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 1117019159478976570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 7231862342004387381256) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3457387) (lf 909828289865531414) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 126452897726516) (lf 747685506053357600) (lf 581639)) (node (lf 7449600047) (lf 131948912050228) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609772716176) (lf 9371954905720602493000) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140204310388959) (lf 7305586270103599759372) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5436219409) (lf 109960491499584) (lf 891813892295540772) (lf 5436219409)) (node (lf 17047216302) (lf 7114014774) (lf 17047216302) (lf 17047216302)) (node (lf 6376087631) (lf 9150666047623862812768) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 7453367388276404027404) (lf 3375405) (lf 3375405))) (node (node (lf 1319067) (lf 131948912394247) (lf 101166479114282) (lf 1319067)) (node (lf 56630151012419) (lf 1144050653250650166) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798918) (lf 7305577260705321746440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 8191246162823429537812) (lf 3293521) (lf 3293521))) (node (node (lf 55528894341157) (lf 1144024264971190316) (lf 130854232637544) (lf 55528894341157)) (node (lf 114912724082829) (lf 954875276826345536) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 7010528434717234380808) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 7453376400973216923670) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 6272640667264605274138) (lf 286739)) (node (lf 12416508069) (lf 123152416636972) (lf 8191246189211708604484) (lf 12416508069)) (node (lf 14027448519) (lf 1144034160575987776) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7453340364479616499720) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 109960223064118) (lf 855771897110446112) (lf 1663115)) (node (lf 16174686353) (lf 981901273039798324) (lf 16174686353) (lf 16174686353)) (node (lf 14295916693) (lf 8855419052257054507084) (lf 14295916693) (lf 14295916693)) (node (lf 3514795) (lf 6125057699778824273932) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 139646432968715) (lf 7453250308979743342630) (lf 12013707411)) (node (lf 13624729795) (lf 1035937872303685686) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 666609718516678668) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506487) (lf 7453160227091591118868) (lf 3506487) (lf 3506487))) (node (node (lf 10805829787) (lf 7113965612) (lf 101166881767472) (lf 10805829787)) (node (lf 44535120437257) (lf 1008918473160097850) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 6125012661583527231496) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211615) (lf 7305631311597431685142) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 116557561364524) (lf 7231916395095520575514) (lf 1597603)) (node (lf 58827026554915) (lf 119852807667764) (lf 1071965570348154950) (lf 58827026554915)) (node (lf 62128917192781) (lf 136347495776320) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 8191264170624869285896) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 136348502523958) (lf 936836690403262496) (lf 647199)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950537) (lf 9371954912317672259668) (lf 16711950537) (lf 16711950537)) (node (lf 3244303) (lf 6494019602851450667020) (lf 3244303) (lf 3244303))) (node (node (lf 3691175955) (lf 1035944471588290644) (lf 7453340380972290916390) (lf 3691175955)) (node (lf 117111478853827) (lf 1080980466318344246) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 855780694075883568) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 6272631656766815633428) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 139646432886828) (lf 8191291214212866113584) (lf 6510092321)) (node (lf 14027399305) (lf 1144034160575987770) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 7010483398720960593928) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 7305676347593705472022) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 9328656436) (lf 909811794104107034) (lf 13221568645)) (node (lf 1351104630041640972) (lf 7114014772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353741) (lf 9371900862525073948744) (lf 132506252353741) (lf 132506252353741)) (node (lf 1693419988264583272) (lf 7231790286609372577804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 126450682773515) (lf 7453250307880231714852) (lf 1695919)) (node (lf 35738356244511) (lf 139646433312820) (lf 35738356244511) (lf 35738356244511)) (node (lf 122060489244874) (lf 9150612001129799385178) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 891813890684928012) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 1144037459715145824) (lf 8781650069469870669862) (lf 50031738740763)) (node (lf 7822338331541218279556) (lf 1035953265466703926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369781412) (lf 7231754255613330292744) (lf 15369781412) (lf 15369781412)) (node (lf 3162443) (lf 936849887495585812) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 131948912050220) (lf 936857586492899398) (lf 11476967587)) (node (lf 981897982089117834) (lf 1117024657037197370) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058063) (lf 8191093033839028895752) (lf 132507192058063) (lf 132507192058063)) (node (lf 3309935) (lf 1071957876451164182) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 9060565044) (lf 7010555469509138186272) (lf 1630343)) (node (lf 16040468655) (lf 954873077803057204) (lf 16040468655) (lf 16040468655)) (node (lf 745555) (lf 9150611991234194735176) (lf 745555) (lf 745555)) (node (lf 140204243271870) (lf 5903651734897633214476) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14026940557) (lf 116557561364544) (lf 7453340379872779288612) (lf 14026940557)) (node (lf 139650795946142) (lf 109955995140150) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658228184424664121374) (lf 9150621013826612281444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 7674737324360576057356) (lf 3178801) (lf 3178801))) (node (node (lf 10805747853) (lf 139647305891946) (lf 7674701312056231444522) (lf 10805747853)) (node (lf 127007083520195) (lf 119852807749690) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 666607518621007880) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 909808495569223700) (lf 3424597) (lf 3424597))) (node (node (lf 10773348927598900822020) (lf 1035940071326973996) (lf 8191237178713918963774) (lf 10773348927598900822020)) (node (lf 936861435992506508) (lf 1117004865827602496) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 7674611221371986198536) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424633) (lf 8781541974282720559126) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 7231871359099246788634) (lf 1138821)) (node (lf 12416508041) (lf 125351439925292) (lf 8191291225207982391364) (lf 12416508041)) (node (lf 14966972619) (lf 1117015860944044096) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 8781505937789120135176) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 116553870131211) (lf 7674728328156437577760) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 116555346772020) (lf 3959857203) (lf 3959857203)) (node (lf 6376022039) (lf 9372026965513663807564) (lf 6376022039) (lf 6376022039)) (node (lf 3211529) (lf 7305649320498383061004) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 954873081494143048) (lf 7453277330577507614758) (lf 14161207443)) (node (lf 15235375299) (lf 1144024264971190326) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 101165137043478) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440955) (lf 7453178241490100633620) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 3892756524) (lf 855780693203468336) (lf 10671579287)) (node (lf 12101424440460528091144) (lf 981901273039798330) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282196226605860044900) (lf 7010456377123196321800) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408225) (lf 720658410730946582) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 126450682658827) (lf 909828290133966874) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 7113982004) (lf 1071967769371410506) (lf 90068884532267570048622602)) (node (lf 101553901283135817486237712) (lf 8043699260418551283784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 936823496263729160) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 139647305891894) (lf 6272640672762163413028) (lf 1187975)) (node (lf 11437512780695877238806) (lf 1144037459110920244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644833480) (lf 1144030862041235540) (lf 16644833480) (lf 16644833480)) (node (lf 3408153) (lf 7453250294686092181516) (lf 3408153) (lf 3408153))) (node (node (lf 86871553228934) (lf 1144030862645379156) (lf 882796793409601574) (lf 86871553228934)) (node (lf 125908377182403) (lf 1026940568519524406) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 1071961172771455038) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178821) (lf 828753600833699860) (lf 3178821) (lf 3178821))) (node (node (lf 15100813457) (lf 119852807700524) (lf 891817192172601406) (lf 15100813457)) (node (lf 58829979639883) (lf 1080987063388209210) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 7674566185375712411656) (lf 69826572574823) (lf 69826572574823)) (node (lf 3178857) (lf 7010555464011580047382) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074183301) (lf 116557292929076) (lf 7231862355198526914592) (lf 11074183301)) (node (lf 3288719399) (lf 109955995140148) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 8855419050058031251528) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712122552) (lf 8191020978444014092300) (lf 16712122552) (lf 16712122552))) (node (node (lf 2214731789) (lf 131950724382778) (lf 7010555471708161441828) (lf 2214731789)) (node (lf 69823350956063) (lf 4295442486) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 9150666044325327929434) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 101164465848332) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 7305703380186586021930) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 1144039658134208566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 8190984947447971807240) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7453340371076686266388) (lf 3375437) (lf 3375437))) (node (node (lf 12013854883) (lf 954873077803057196) (lf 936859785516154954) (lf 12013854883)) (node (lf 42336231399437) (lf 981894675969933376) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 828753600028393480) (lf 140203773452495) (lf 140203773452495)) (node (lf 3441009) (lf 7674701301061115166742) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9731907717) (lf 131950724382772) (lf 8781442900588476366880) (lf 9731907717)) (node (lf 12819226791) (lf 1035937872303685684) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371))) (node (node (lf 11879587985) (lf 123151745286155) (lf 882795693897973796) (lf 11879587985)) (node (lf 1441187619047604256) (lf 123151745286198) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 9150666049822886068324) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 7674755338759085572108) (lf 3309873) (lf 3309873))) (node (node (lf 87971266199692) (lf 1144050653854679160) (lf 7453367404769078444074) (lf 87971266199692)) (node (lf 8486430125394151096454) (lf 136347495432250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 6124994647185017716744) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 8781587009179482718228) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 981901273039798316) (lf 8191246185913173721150) (lf 1368103)) (node (lf 1695823) (lf 1026937269984591936) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 7453277314084833198088) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3539321) (lf 8781559988681230073878) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 3490021387) (lf 6494019610548032061466) (lf 1204359)) (node (lf 12416589961) (lf 136347495776300) (lf 8191264204709729747014) (lf 12416589961)) (node (lf 16040845519) (lf 1080989262411497536) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 8191237149027105013768) (lf 1859763) (lf 1859763))) (node (node (lf 13758505101) (lf 123151745204235) (lf 7674737335355692335136) (lf 13758505101)) (node (lf 29140480991253) (lf 1008926169741606964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1540295950055653446) (lf 981901274113589332) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3178765) (lf 6272640659568023879692) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1117002667811340360) (lf 891813892429758502) (lf 1220629)) (node (lf 46734412161093) (lf 1080976068271767606) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 82471224672278) (lf 15101206689) (lf 15101206689)) (node (lf 3211583) (lf 6493974571253223391252) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 116553870131244) (lf 7453376415266868084784) (lf 14966579351)) (node (lf 13490512069) (lf 1117009263874179130) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860028488) (lf 7674539163777948139528) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3539297) (lf 7231862349700968775702) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 136348770959404) (lf 7453340374375221149722) (lf 2483134469)) (node (lf 11678343306) (lf 4295442484) (lf 11678343306) (lf 11678343306)) (node (lf 123709085573325) (lf 9150503904843137646664) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 116553870163979) (lf 7453232293481722200100) (lf 1302667)) (node (lf 32439015923739) (lf 1117018059967332404) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 8412724223781565628506) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 828759097855049740) (lf 3162395) (lf 3162395))) (node (node (lf 2214780949) (lf 1026943867054456843) (lf 891803992664358950) (lf 2214780949)) (node (lf 125908377215173) (lf 1117012562409111606) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 5534653800828964536328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 7453250299084138692628) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 136347495383084) (lf 104465953521726) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1080989262411497530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 6125057697579801018376) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342697) (lf 792716004769005590) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 123154362794036) (lf 828753601639006240) (lf 1105927)) (node (lf 4228243499) (lf 123151745286196) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 8486511190180933402696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640414) (lf 6051207673089068548108) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3288473609) (lf 139646432919563) (lf 7674638258362913259556) (lf 3288473609)) (node (lf 96114251527134608856825886) (lf 119852807700534) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 7674701295563557027852) (lf 3195179) (lf 3195179))) (node (node (lf 120407194820755) (lf 1080990363735162982) (lf 855785095679164458) (lf 120407194820755)) (node (lf 5302198343) (lf 131948912394294) (lf 5302198343) (lf 5302198343)) (node (lf 57731273252903) (lf 6493920521460625080328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 7453367392674450538516) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 1035937872303685676) (lf 114361558171728) (lf 8338730055520019054755)) (node (lf 1495239061920104460) (lf 109958276907072) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317645164718) (lf 7674593206973476683784) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3359091) (lf 7453367393773962166294) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1138699) (lf 139647037456436) (lf 909828290536620064) (lf 1138699)) (node (lf 35737416622125) (lf 1144024264971190324) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 9150666034429723279432) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 8781343810401557757964) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 9060565056) (lf 891802893152731172) (lf 1204243)) (node (lf 5033730115) (lf 131948912050230) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621479630) (lf 9372026979807314968678) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424565) (lf 8781650055176219508748) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 4295393324) (lf 7674755355251759988778) (lf 4228128799)) (node (lf 1646665) (lf 981894675969933370) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 7010438362724686807048) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490135) (lf 7453178242589612261398) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912192639614982) (lf 1144030862041055276) (lf 8191264200311683235902) (lf 10847144912192639614982)) (node (lf 7449747535) (lf 1117009263874179136) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 891813890416492552) (lf 132507124760752) (lf 132507124760752)) (node (lf 3391869) (lf 8781650060673777647638) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p38137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bf29e6c73f0d290efe18183bea6374c6c05953cb84ba4bf23a8c7fb0ea14f26046826901a10f2e04783caa78f018405986ab0ff21a5403a800726010f3e04783cea78b01b413580d0a787104428453b5a76a0f3a9e0c035012d4efe06f840127594eee1fc806106064eea9dec06127770e241b653b981be101c2af93aca76f1d7c21b53b5804603429aac25d26a91ad635a80b2a76702cc35587f90d2a01d21dfc5a3077d4ec62869276a75f4d443b153ad871619fe030867ea747090c14249d38d5602ca4d8c9b113a60b6c4cc52f7a5ee0a2a980d30103f920069d180b28fc320043f08614a757136c5a653a9857a0b729d3c2f105154e962868438a6374c6c10053a38d621c8e3e68722a61b004c059930d0cf54e863c986e4a73f042c9cc539d84de17929cdc0cf08c94e66035819f02711cee3f4873aa72f042c9af53958f261b1a3a1c74301654e4e35680b2a61f0af4059930f02a149de059843924ee1aaa9c8c26f0bf54e3e3f782f8a71b4d443514233857a08ca9c5c46f09b6130a9c4c19904da0baa9c3c08504654dce3129372a70b0b441795383816613740d95381901e1c564008714a6ff1f34371537d8ed21c9c354537b81264de637287930d4d1fbe3f7872ca6ef1e4c340464f8c9e1ffe32c87ed10021ffa9bac7cd0d614d2e315934aa6e718bc3275371901e1e1640087848fdf1fc43f7536f8d6602ca9b6c77f0f3a20523b6c8010ed94dae315813f05494a6614b82a48dbb1b7494c8284a6d3071499bd33725f94b6e1798713a5b61c4a9b3c297054718ac15153658c721384331536385320b6c1615361882603429afc06b033a04da9a5c29726954d7611a935b81664c3436f53598ff21b729abc1c50aca080a9aac0b326364bf29a9c7e90dad4d463f48698a69f142c0d9534d8dde0a2a9a5c2a325960b0a9a4c80d0e254d1e07c93458a3e06e29a1c6df263e0a1a9a0c04b25291a863fd86a0a5f34be414352638c2a196493187dea67f202c331533d8c4a4ba299dd2910a854ce60428065038a4ca499bc235266b1b54999c7fb0dbd4c6e98d86d6a6630194994531982f61d1e05980950e871aac3fc869e8d0f036412482868d071d1c05986870d6919e636986d90cf21a0c34a874526311abe35780b28cff02cc35586af0cf219fc34a874326334c6403a532f81660db4357932d8fd21d0a995c6d90f261d12994c1c503f94c9e0ce932580d604f2991c093050a4c86350931f8ff61bc298ec08f081a034298dc7e90d5d1bde34186f6a63300241b653178f9a1b1294dd29b05094c1e98386d2a62b1fe436953138ff61b02988c4170a111cfe3fc873ea61f1b04986c7fb0d594c2e36287cd0ea54c260858136a60f1fe434a52ff811a4bfa946c08f25194c1634186d8a607149c2d386938d261f023e1c8010f854c0636c80b30d061aca97fc273047d05860458160a5fb07140fd41618226058297dc28525f302cc97bc6ef0ff21aaa97ac49102551f662f9868d8d1a1f62979c63725e3202c330525781160582174c62f24ad0b9e17480cb05cd1c462e6866e8d231a4438852cba5961c4a977c1d703b2188a976d2e10a1d3e9e7f78fa70aba3fb2975c4310a1d0a8608f81e105414ba6405926aa5cf027c1fa526b8c5e198a344c6890ffe49aa972c7ed0dfb200437e52e38c5211ac24352cf8c7a0d8c24f45138cb2144c96787fe9017202c349c6930ffb1ff432c52e1a5861e5a96fd2d10a214b760e88030a5b71a4c39452d98a2218a42358799257a121a347c79b0d1e1cc417a52d78c76198a96ac1af05e94b4e15a876f8e521c1e40687068d171dbc345880390061962968c76d259f20043cb46ff8dfe0bd4345872ca59b202c965c80d0df54b2615281d38cb2074c37f52c785ea4b1639592c38d121ffc32c52c1884217ea328c6250ca14afe09982b48fc71f8c30a52bd8fe21dba95dc6430cdd1aee34786baa5731dac3c1c80d0f054ade345870b05694ad63b58777901a1dda959c7f10dfd4ac6015802d0a6d4abe32092ad8266128211dc27304754aae14181ab05f14aa6138823c88cf202c40687d288bb117405e8466a54f18ec16a82b2a54b18a42358484a5470064016834ea543073c11d529f811e105418783cea53b0a1c94dc6d325331fe43775297817202f4280471d8ff21c721bac06f06e94a5603480f100f94a4e06180c900614a4632c87a503a71fc440141d183a2074c311528f80de10541ba528d882e0f3a945c06901f20ebc03e52898bf6180c1379287883e0342942c11109014a0e0ca8500a50303c493fc069075a01f23c6c7f90f1949f628e927b8822119293cc0f7052149de3fc875ea4eb09bc2f15271811e0c249384503881e01bc1ce830706ed13fe28180cd09fd49ce034840f074a0dda1d5c06901ea0eac03e527187ca10341e3526f881e0e941ba526d8cb20bcc3ff88010e5549ae3128658a4d30ed4933c4c124cb19643c19263901a1ff2930c275047d497e1da85aaa4bb189432785430fda1e8e40087a2a4b7196437587db100949661da84c488af15d492244438886115c06852578c9e495633092538fd64946406880aa49f18943198650a49b189431a8650a49711e423d8030a4930a042fb524785320b2c160524583aa09c4105524389b6490623784c0a47f10ac1ca464d8c4a19321cac3630729) (ReplayFast.packedGroup 6 0x4484042821d217e06fc12186dd04711aae98f86de863b02140358191026e042c79c81731d520364122803d0d5508de18e8237225e464c8b68fd5237240fc359908b0306020c36980e30d7d1b4e121821d21dd1afe0e2825700ca01a411a93390dbe155c3fd86ad0de202cc143836b07ee47cc1bd83a5240217bc8fe46b381061acc76e86bf0d8b43bc10e91b88d7f095c04181c5048a08d436f87fb0de21b843f486d101b200fc99c828703da160c90046b381e2095c03480492372087435990ef00fa4804073824323fa4ce41d2855f23e51ace02480f1038a095c034821d21de01f490082432672157c11a91f30dbe0e943fd91fd0de217bc1434237846e40c488b91591f761a060418185057a041413181c506cb4e5411c423784b21b1411b86bf204a3ec475b8083030a04141578365219e08748b1436581b2019403481bd049200fc0fd86d90da61e4c3fc86b30d021a9c37780b30026025c14382fb06ca10948bd926f22fd1afe12c8085038a1afc7bf8e69057a08e437086df0fd21fec36886d70de23f1c12280d9038a019410e8fa1007e4ca414381ed0b063fd235fc2af038a021403282590d7e39e412293368d7f0abc0e2808500ca096415e86be846f096488790191f523aa40428185057a04141228237272b1b943c986c702a14bf68a083a522711b1612c806901d20124362806525fa40947d88083030a0abc03e939520d6038c8b1821d075e0e9c8c190cf22fe45ec0de83fb27d54e560249163272a039c945917ea72b04140418065272a1b643c986b30d8e02cc1fb81530976139c8c0851b25054e56032821d27aa433a97ec259272a3dfc15781c5010a019497e86d70fd21b8411a8243201a087481b5395838a02140328259057a08e437086df0dca1fa43fd87930dae1bc4363939501ce4f3c0e28065009203a412c80691fe201f47fa83a503fa157c7f35395857a0614032825925fa4fd415793a9043a3e447d082f127451b1680c8fa9020a061488782bd010a09640a886c50f9a1b8c11c81bf26ff42fc1b3c21d22410c7618e83671c1e3f540a18141211605bc7ab5265a4ca490a34cc08326fd0d9e18e83671bba1a647d4534f8cb613fa400c4e909ce200417146998286050483285bb82de3ce21b3c31d00ca098c1b382af1efe3eec6c28fb10106061406f82bd038a08e437086df0dca1fa43fd87930d321b5c35686cb0de21c7c36381fd0166155c1fb842309764e547f993ab1f220bc49d382df0bce16ec32d8ff70bc6032c9a78504a75706149d4c08302de05440818f0ea72b037c05993dd080e3fc47f385031fbe00ec03a83911fe94da628f84648847020c0aa436786ce36747bf8143200e05040b78f1686cf098c0328083272a3ec46f6814320d605040b78f3e863b0c741b38423222e443c6ee90191d52096404293a888470abc9fc8f7e86cf0c749b4831d0846020c1b39117221e3774754825927530af406f8035048a1aae9bd823686cf0614041806504c61aac6fb91591f763b1c15e81c5020a035401a82390dc21b7c3f487fb0cfa1b5c3568013040602cc17d83670aae0fdc8cf837d80de0df2355c26300ca020c3559395857a071435fc2390dc21fa436b92fc8d57098c0c2808309763ec46f68eb70286037c83586bf22c600d48c086ab0ce2190c15d517787461192355c0df09d20614131814320d60194041835b1166147c8bf93dd07fa1aac98d87f9093a155c34a917b00ea0dfc1c78379060e45da35fc1950a361afc280435b89d24eaa18ed12f232640fc8b68e0f1faa3b7403282570106071406f8183020a00d4122823526721b8436f86e50aae1fa43fd87930cfa1a6435686f10d4e004c03a80b3050e025c18e835b084e47ac8f9850323f9108e9ff842326d340648188e79204a01941318081048a4da2211d3ff010606149fe81850106098c21191591f760af40e2810526ff055c9bf8238a66b146c360c1950a0d1afe03283f70836107c98d917b0aca4612211c263030a020c9fb84230d7e4ea499a8105028641ac0ca851b037202f40a985070d82196c3fd871f05c11afe6f682bd15ad108e1318065030a020c1789335020a4e546f68eb720d6037c01a81950a3606e407c815322fe1b0c36086bf0fd21fec3fc86990d5a1a7c03a80b3084602529cac26300ca061404182bd27294cd6131806501063ec473482bd25fa091499a8236a7ff4ffc80c82af1efd4ffe041818527f24ff688b910f1f523aa412c82bd020a09140ab823726ff4dfc36253f98106098c1578fbb1b0a3ec473480df057a071401a824526f608e2392c7930e494ea61318065030a4ea49fc92fca72b4bf40ab93950db14fee1318185057a4bf417193f98dae1fa439053f5a7ea44829fbc4d316754fd61578fc68eab1c9c3aa53f38ff21afa94dd2fd045a4a6a9f8c08101b2092401f8092a7df1fa43fd86d10dae1bc40f681fd0b060a1a9bbc01326ee1b629f6c02d06a94fae2af9300a7d30a5c93153e7832204da9f2c19101a14f8e1c3932ea6b74d6c11c5261811a49821d5c04f07554f8631d9262a5ef02cc2f692f6897f12fc93152fb8492036497d53df80ca07f29bac4ef01664dd43c853dd81ce0ff405946b18d6202ca9edc0fb081e03429ecc0fb27af104406847438e86025a9eac1bd03f54f4e14680d0a7a317b421b53cf855e)) (q (ReplayFast.packedGroup 6 0x4c8e0a093251f514c6e38386fa8d8b02cc0b78f390d8a448298cc6d10dc11b1603480eb0112064c12a821d217e451412181bf00861b1411a86e126661b4437881ed050e14fc0739135a26a0eac8a053098f36143a922c0d9007e0924922530181f2117a97ec3db25f71d743f352a986fe0dea950c37f096d4a6e28d851f23020ff48bf529982060d92947c20125034cac1b64801831a200293ec06525351ab612a86aca48b0204991474381021d0a4e9c06526012036032931a9013035c98c4807810e4efa402c257277119e6033867886cb097c1b247fb80ca4fea119c08504651fe61fe93a48fe309649d343bf810e0efa3f4c06726ad1f8e03793da8fb70fec9de47d181024f023e7c25d267101d603080748a8b189c2a245478c4e151a0a8c08302a107ee03281fa812f020404b409b8102026a11ac0850469054e041815282af020c0ab436d80ce0db2049c08101250eee04383ba83ff01940ff420380ca080a100c06504010ee604383b8877b021c1de40958102025204cc08101311f3621783da854f18ac15342a58c560a92154c62b0551122e314848a891318a424444878c52121a11cc0850471194e3128652890b18a424245498c4e15222a0c6270a81150e31385428f931fc43f147b18fe21ec23bdc7f10ef51c2e3f8870a8d731fc435c47a58fe21e9233ec7e90cf91eee3f487ba8da31fa4368479d8ff2274a33bc7f90ced1d3e3fc87c88e6b1fe43a747338e6a1cca38dc7350e351c1639a87048ddb1cd437646bd8e6a1af23cdc79d0f351e2e3ce878a8eff1e743bf47738f3a1dca3aec79d0eb91d2e3ce874a8f8f1f6c3e347b38fb61eca3adc7db0eb51d263ed87488f4f1f6c3d34685901a1a123e0c80d0f811eb640687ac8e4f1c9c3e847bf8e4e1efa3b4c7270ed11cf6393873c8f271e4c3e747bd8f261ef23c8c7cd0f211b363e686cc8cf71fec33d47398ff61ce2367c7fb0d9d196640486588fcf201c32c47e5900a196230ac7e70c291f7e3f286148d0b1f7c30a40138d0a004a33ec67d002519ee33d80128cef19dc00942dd857a061412f82dca3ff01949e5413d82f604f27b8c62b25311c7e04692a88477023411d46eb811a4a82372c0f924f90f1e04783c681470224051445780da115a1e4c08f07910f3604783cc841701b4105423d811a08f211fc08d047d0906046824086ef01bc1bb407d80d201f209cc06b02710de6037837886f701bc1bd46df861e4a3a36ec04f25011b4e03692448d8b17ac2f79147228208de13d9360826f01a41fb80d104f6451c1ff840925f902ce11b8137225e464c81f916d04ae020c0e286b32116038c0598edd048a08d437287930d4e024c01a803f0d8a383a059c6b3211602cc707814509ba3d5a356c6dd046902ce02480e923261acc84580e3207e05ec8b681c50106095c032806b00fa4c940cf91ff01661ab43fd86df046a1b4c8dc40b381664f7420391fd074a47ca36bc1910b7301ac9844137846e04dc818911722b2020c0c282bd04c6071411c86e50f261b1c09e84dd1e8504f6041810302a104de09e8237026e37b4359906b028a3cfc26ec10b027701ac09d41558fb61baa09bc13d046e13740359395026e3674803814525f63c5a09bc06b02aa4bec09b415584b207140818364826f096404281c5057a08e436f87fb0e3e1bc435686e10fd21b5c0c2806500d635a479380df05e202cc99493a705be0fdc2ab85e70b72196c7b885e30196055409b539580d6377483281451e724bee085813a89bb1acc11b415581fe09641b2413d846e0554818911722b2020c0c282bd04c6071411c86e50f261b1c09e8ec725f64e0c83880d709ba091c86e821d23154e0e03593e6a5f7020c07f8150827b45641318083038a0af411c86df0ff61ab437087e90dae061418e9071009203a4032806b00fa4ca48d5855f233e0e948d380e501660ff48d4819f02790c760358191266e04da0aac23704b20c740aa902501060614359906b01c60bc49c18eb7272a4bec8b1539580660134867824926454bee75b9025010601940359395021604dc05c819f00fa08748c090cf22f64bea9caceb71e7e00f4835902501c6020c9918249043a433a9c1d06b05e24e0a8bdc3fd080e45fc1d2917aa707012403580e900fa04f40cf83af2302460c835917f0c0614842f7850d18291b2e03286e127de1b7a0aac259010a071435981550d9639e48038245046a1b7c3fd86f103f91b2e0e282590d963b4406c824509b94dee1228ed0a66f03fc1b246cb838a1b2c122824324df087474c46cb84b2021415e82390dbe1fec37881fd1d12036426ec085057a08e437287930d4e0d94002809283fb0964937415582aa40dc0e2808504b20874806824303fa08d20aac1c5010a019412c8185057a08e436f86e50ff61e4c35686cb0d8e0d940aa80ff266e0964035907f01c60bc40d981370166067c26e91d8a66f1b7c3fd86cb0d5a0714042806504b201ac0fe8137048608740cf90592206038c1789382a4df038c178828483fb1b7c3fd86f10dc21fa436b804901d2019412c806b00fa07f493780e701c6429498fd0a9074a157c84e526f84b20a1414382f12152157c2f7909d074a429236cd37b04691afe12282431d311ace035819102790d960428185057a0d9218ec259221e406415e831d20ca0bc407182bd04b2) (q (ReplayFast.packedGroup 6 0x440693780e303c23bec88051839aa6361401e93971ad1433e0718d2d848a109a36cc13704ae04f469690251cf2071412280d9219e1b646ce50cf843a1bc48064d2d826e095c032813d016607ac75b906b01b2064c6968ded219e064c0418183268e3adc01a917f230645ee3ce869522f601d28c1c19307ee4a6c1ff83fd230a4ea48c050cfa64a3ec2696c0d9057f095c10e90cf037a092401f80930d461a9c36893530dee07b49ef82870b06460a09bd019026e443a09ec0b3057e04f46fb8d2d235a41c29bdc40f06e94d5e15186fd253b1cac17951ad828a050c7a193971f7534b623a816f1f7605047a1413d857e02cc09e8ded1a5a3cfc9cb8fb102de050c835517b8726460a696cd2d028a41aa696c47502823ec223ac193264904f615f80b308ea45ec23a80b3027a05d469651ab860e0dd28d4c02f06a145ee6ce81451e2e4e5c0a18f7e9c67050c7fa4d2d828a050c9938f0e88eb0afc05981eb1b3a401c0c9816f1e2e4c940a08f7e857f0afc02480e908e9156612b855d0bd64a749ef4475875e01f2219c55f0f9d0afe05982bf222e469c044806901d21564818808322b209740e28065009201f41bf91ab086641c40bd80e501460f444e9879d08ea1d7c0d084350a1a46a22acc3fd0ab206848d4443381d201248d5807d06fe456412e80690112064c0dc850b08ea4cc436d80a30ed20f442ac84330bd244148d6455987ee0ffc068827b235911d62ae855f235a4ee48cf42bf81660afc887917f01ce4094041825700ca01240748069011201f410e837f2306433c2f780a307a211d4835817b0ece45ec2ac81a123011d9e3ce93b68ab30fdc1ff80d104f6461223ac1bd0bde039c812808304ae01946968193037205bc28593251e7e10ec7d8810300861d8c3b08767030619f49a993130dee05440fd93df02a60a2c14c863f0ab211d4923871b0c290afe7199019209a0714073821d209e40342f782be9c6701c409e4d3b809201f41d7804900fa07ac071817b026e071412a80851a76274c05183ed074214aa69dc04900fa475c1fd83a7239904f6059813703d605d409e430187ee0ff41fd83ff1c5e388c71981a100de4e9215fc243268504f609e80b901d235a409f8300827b071412a813d046a090c15f8d3aa63f4f9c17242bf843a0afa09ec13d1a7735a409f93271b0904f6164804900fa087409e82bf9e6604fc9938fa0827b09543709353266207140fd863f0dc64c5c36880e302f60194042824326864e8c081813f027a010c0a982bf0d9607b433e82b51a76149423a937ea12b074c1514e99860e0df20f5c137038a021405982c903d6037c74c93c10166425405d928183260b9284ac137038a07ac05986d91d32425476846d981be09540428245006a1b6284ac19303720b9c17282bb04f6190c28d866c9df702ec05c82e49dcf19ac1774e9982e602cc0f58e9902ea3c9a74cc141264e3e42691c55706f934460e881f49a1b4d4403a46bf860e0dda356c6850df507ae09b81c5010a02cc164909503d6348c744824501b24d5a0f5c1eb01ce03646a98ef707563b9c76881c504aa087435f8e99046a011c37086d103da14fc77d41eb838a021416481eb1aa634349df41eb859203c40f586ad009a01f468891d7074a4dec29587ce9a234dec0e293430bde476a0f5c0f1038a0954164821d0d7e08d49d086a7220200cc02580931ca6344474c810303d54406880807ca12b04dc12a81731b6a03a4024807d06fe4c7c05580e7214a0eac1d290952152427417e855f25024cc298fd07f01d2071410e90592152090c3e79343263e17bc85253eb83264d129f3c27b0cd914ae8ed855f23990c069928d8483d707140328255010a090c36280430f9e08d436586e10da24d4c33e81ed03d607ec29582950c7e0bd439587a30fc20c042a053dd838a02148eb91db1f8e060c1d391cd0abe4f6e1fd89d2a7ab157c9e7c2fd06d94c7e024931f00f94f2e06782e4a783348c74493bf848a4d5a880c1c50d7e4d0c12a82350f9e44043788efb0d9617bc0238ef707563b9a9dec4550c054ee613d9395883a0342356c1c5272a021436286ad048a3a629d5c44b0c054d0e12a934304694ea63358506a74f19ac13d82eca5234a442a353a584f60342882c27b05c9440688285ef0abe44041d290f8a7473dbc2f7855f1ed60e947b1539585ea34c496243678f06130209bc36720ca02cc09b8ddd028a3ce49cb81431f514dfe3488614a64703bc1f580a2a2870e4c8a25135856634a69618708826f0d9c83280e304aa02cc09b8ea9048a4dfc378c03f037e109e0499379046904de832804901d2038c0bd807d084e3ce409b91208d8b021412181bf0d5904de074808904aa021410e9397217e45147d48243037e018c11a93330de24e4c14381370bde06848a09143074a101c89c442781c6448412a821d217e451412181bf008608d437093330da21bc40f682870a7e44d21b3c0b30d8a3aa40c982c91a5242fc2138f3906ce4c8c6ee4427884e448289ac5ef2269109e1648ea91a5242fc0c99397043a3ea46ee8183084e02ec1724427806a018c06c824504aa02140dc80930d461a7c35393510f3a1bdc03a8287084e147c8a04d2981b209140d28d29010a06fc9abd2c70d594ce639982f4861b0c341858622a653061c3ce46c58d8a377405985bb0326) (ReplayFast.packedGroup 6 0x97415e82390dc61c8c1fb8f91020a0abc34c82e30976196c2844f39a116050c7ea4f338db23ce499386d904ba07140328f331eda067c94c81c504ba3ccc15e82390dc24d4c86e806526b60fdc7b193310746155c1bd4f6d9e664a6486e8f3326b60fdc15e86d91eda3d8c1d18f429edb14649cc850101fe12ec34c4f3980ca071412e86d9264e43747998f3926b53d5e85283fd214d3ce694c86d91e724cdc9cc4f39a6323daa799cf57028a422a36cc6d91f22051478746d98282050c7934681857e04f412e80b30d023ccc78b903702de086473c86d920193cce0a093a88d0302cc07b8fa127d602cc09e8f331f421a047b68179032206548dc825d038a019404282bd27ea47648ac8fc68d0303dc12e8f6d019605e40c881950d0205bc79c4681838a01949ad86811fe6102c8778ff69f4302cc09e8f3321d23e849d181790322065483891b8a74746e40e2836501fe041409c8fc6a0e309740e28065057a4d6c11c86e126a641c48f54fa184ba05bc79c825d038a0d9408286d71cd21b6410c8fa0a2b304148ac4f6d81ee4d127b1cf571eda3d8c0c2840726b53cce8748f4d21d23cca98cc3fd1ed93cce12e81c502e63ccc79cc2191e713cce10c8f32a3d73fc41fe8ff2a0e30abc8ff4d31820a05041b28f56857f04f40e280b31a620afc6ce90711b95462e13680fb21df17e414850719c0209740ba93191aa5372e6da8d69027e4e8c9f344339d124164854909d048e10ca295c25d038a14ac8dc9331057a502436a42bf816604f48c5821b01e6097410f907104ba012403e907f02f60afa698c13d04ba02cc69890ef2282372a8c2c105055e45664008698a28304f4059821b26820eac0b791411f523eec8ac900d048e39e28a0c0f704da064c0dc8455052143be07b81c521de36749f593e6a1df462c10f8f4d21d309b49404d31816604f412e8d3121d2372e0b78d530db2372c10c8e00a1d302cc10f821b027a09740b790719da21b648744fbb84ba46127d4c25d1dba43bc900803f048e3eec3e7853f0abe47ac1d091f29a6302cc09e8fa91c0202cc09e8fa9206e02cc10d8069027a3ea407b825d038a09f48388f4d1e6609b40c982ed24f217ec2e980d11a62240a838c0b3027a3ea407b825d009201f49ee819124de3d3409e4fa99f52419610f8d9c9f5316ec0e28065043e3ea493793e69f5305e40c981951c1e503c7174f399dba1b648774f3386ca3ccc08186d91ca516ee716821f23ad04f609e8ddd0b7641940a281431e7213747d4431186260c4431145bb827a3774059907101c203548a08ea90b7603dc0a08fa9228706449a25071a24202cc09e8ddd281a3ce407b816f1d5241c48a0941127d644ba838c13d1bba02cca068f3902de3aa48388035048e024c3519351228601d2a08d07104be1b62a07c3fd26b550360a086b31f51502e042825f261d4d6e042825f057a4d6aa04d3330471501e98393dea80b1b5c7345403a7ea46e2a00c30d069d0c760e2831ca7ff103c1bb53fd87460dea9fdc0d71da14fe676880d720fd4fde83f80e523ad46160e282bd04721b849a986d723094fbe10f93e79c1e4a646b453e58ba619b29edd30703f54f6630b8656a7830e9c03e5163843e458a9dfc3fd0f3934c6698926ca76f14740dc53a98d663dfa9d2d38d01293cce94c8f32a7474a1c6c253198db208646e55287833a49be13682e4a39b05ec0c18f90a35b36748c5c21f206d461610f93f523fd3d368dc81c506ca040c7a6515984ba087c87491db238614fc0238fbaa20301ac9f250dd830a05ec84550cf819e117a85fc1a105c941c610c90be827b04f4890504f84da06849ec41eb834207aa7ddc1bf046a4c640f6413d843e02ce09e80b3231508de0ce806b046d3d0e09c802d06e902ce09e80b322c51bc618683528d974f7c008836c884f106c1be442584ae15742f585c683d709ec943413788360dea059c13d206e04dc0e282570166091411a93a10d4e03640428065027a07ac0bd90cf26de109c04c80411c02470c1d591d7084a4d0a059c13d206e04f476881eb027a02cc3788e01028a050c3658f4c9a770c1c696c41b06e91bc609e80e91a751b2e9cb8fc6857f071404283a7075e14ac8e693db23ad04f6059813d057e445c8ac86cb20e21bc48d68df68de33b1c88b825d20e2035c36c821d21b91b6612386f08d971b2c6fb86d902e23d0a36cc19302824c947dd4427806a035421346cb8326456412e8ec701e208740dc90dd048e1bc406d851f234d0afe09e80b3026e095c36c82bf204a39e40e28d2d1e2e4e5c7bf86cb02863672365c0e3204a071412b8e79048a08d410e900d007e1b2c8274d2d81c600f469642bf857e44040a281431e7e4e5c7d85183852e0b02880c257038a440401a90cea20305147299397028639a2180c40f23550afe07183011d6e0afc6f64d2587b20252180c17b0106038c12b8065038a461401983011a4a460a180d185006607140bd808301c6069412b8065027e44046a98d69048a010411a8e1b26664e8424893930d4e04ac04c8025005a0f441a783a901fa0c047165101806607140bd808301c6095c0328d25a2020914020823526664e4c0718245038a095c11a93a10d4e02643789343084a0f6c3ad87e5043a34928c2c1c504ae433c6a99185264e39a28c2c257038a433c09f8e530096)))) (q (q (ReplayFast.packedGroup 6 0x342080c101020a38fa9a1c67b0d2d4cde6c685a31b094c6602d80308d57095414286ab270d08d612a81bf048608d2954c4090ab60db294dd321050d4a662f6828aa50f065c933c1130271460620a91808f171e2c40a87890f8e16cc2d3860b0cbd48c607680a2a43f4acc39651eb845a16cc8b951d9a4a2197a8e6c5250a851eb63d687a0a35b13849b2851123171e6c40a51858b6619824adc33b0a99254e31587fc919f18742a6486985a2196438d82c4906f020c0438081010a20dc43488cf052e0b1c38c81550f8e093c0f081e712a6153c4ad85230b5946061878376a2ff18a43458486a2f715043d287c4a2c70a9c308854686af18ac3f2434d869a00741ab45f78fca1a342fb515981de028a8a1c29522831c14151510f88d61db424250ab88ee124a853c2d10589422e0408085049941fe1a28492a0e31ff43e085aaa0d70a5416a82b4a0cb1f943e385aca0b318742a7854d00b60c2c1a7504d868a154a820c71725663dc281bc5b30b5540363cb850ea00f14c40184ff78106021c262846d1fe31e1c95e84869fbf18bc3284fd586760fd27e3c1af0a2d3eee09484929f6314c429780309f5311dc2674fa18c32133a7c8c5d50ba603447be8f8188b614827bfc5d501a11fbe3f782f49efb06dc0da80d0849b0a041264f6d86360fb27b1c2c905e93d5e3158f4d8ffa0a5c9a482c69e7f18cc2c7864e9e731d6c3c44f33852e0b1a793c2750dd53c5e04380851b953bde3168e898ffe194273cc42f07bd372e29385ac898b11b42624d6980ca1d1499693050d5e002c9ef4d31810e10143ce4781811203ac0684723860e0e7c1ba46e387960f3c18483f48dc31b8c0c186e08dc71b8c7be818b20811b8e0c48185031a3e02370c187030a3f6236cc30307161b5e1b693cd00e91a6620d818f099206dc2804681832a03e49eb452b9f7e0e2c7dc44758076037c219c39100e90e961d28db501aa3a221d2c0dd01ae354a1b2c26f0bf20c7620985de857f02f405d85e0827b17a42ad85c68213090c0df9342816702cc084910f22c637b409e906b028a050c79f84dd1f61068e34a8074827b05c48b18ded1e7e05047d8902501ee06440dc851b2302061c28f917f01c24a6c79f803701060194943916d04c645ea084c0b3027a042406981a301ba038406a82bf1d1207140ba90070db23c9c94c928721150b8e00c813a857f0afc1718e7902de3c5c0a091431efd0b8e0e282e302de5014082851f0372064c1b28edc85c707148a1851f0372064c6988f0f25323f5215fcef7057e3fc40a0816f1ed50afe826825d08ea0c748fe41a3816646b40d18109027a02cc15f82e30a56380408480d3027a02cc10d804b00fa0e940ba93fb086514ae10f8db501ae05d46a942e3838a372c10f83af01a601f402493f8857f068c08480b327ee0afc10f80e51c59068e084852b034636740ba91411cf2036c82641a38a56068c17191411c010b8e059813d0a56068c3c081930b720b8a295c1a3206e068c08480d3027a14ac28f8f4d0b77064c0dc452b834604240b98d68834702cc832852b0dae02cc09e852b264e068a295c2e30212034c09e81c5016614ac8a08d8521d204140e283651c1d14ae28f81b903264fba171c10901660b8c07285ba85c702cc79c82e3021202cc799821f1c5a036c0b78d5285c702cc79c8109027a02cc17190e91c02034c6b4804900fa0e9c29542e3814e1a0437081031eae064c0ca821f04ba07147078e2f057a0abc11c86990dc61c8c27482e29eaf49bc0d14f39857e41fa799c16f1ad3475c06d8ed08f03380410d934102de3eec7d446e1843e3612340c21f1ad10afe10f8db4834707149f74109857e1a040849007028a3c5c0a184dd1efd042634082bf027a02cc799810903461b849cb825d038a02148e6878102863fcc7fa8f5713a6157479c4f5788163ce68c58ff68f03473412e81c5010a429c854918b2156102c2ae89d28dc3068493741a3816604f415f868102123ccc370878109ba068a734c03900e91e062dc90dd01f609740e280651e720af49ad823907ee4e84353878102863fcc20584071fee3f9c13785f90fc60e8c04484611cd20f4401a80948f030af412e81c500ca02147c89185214d1b8634090dd016604f415f81091e663d5c0cf8f390f02050c0cf81c504ba0af411c86e126a610447fa93310aae157c9fe8fe69eaf16e420890dd04ba071479c82bd04721b8c98b85190846346e25d8500900310442834781838a097415e82390dc61c8c7c88105055e1a6417184bb0a324d3a084c25d00ca0214084826d0f0202e40bc819d034220040a18ff123d63fcc3ce875f0522179c7fa83930ff1200604290a51eae41fc3579351043241648548039072601d23c0d26f02133ccc26e810885bb0b741fe840724390b7691883fb243d04267998109019a437412e81c500ca09f479c81a3057a4d6c26c82390dc24d449a982dd02863fc41fd8fe726621e042ab803b06fa0c1c7ef478184ba4cc403a8557255115ae2b585710c450b760e2825d057a08e43718723214a3e441fd8105055e1a6416e82e30c7211bc24f82f90e661e02084c5b921ba09740e28065010a3ce415e935b021247ac0828143055e1a6440090a68213071412e8f39057a08e4371931721ba01949ad84d91ec6050c68d8365084604249334f63838a) (q (ReplayFast.packedGroup 6 0x32405b806f00d601a425689190266361c6c1846506c653ec4a054f580da01ac03481331aed53cea72950b0a5601b4034801f002a212ca8688fb29ea04aca77950f29e553d6037806b00d212b4471813329e9543e0378069003e005409594ef024a359c2af8d6eaa1b190c42594e52a1614ac037806d00d2007c00a858129d253ec47c950d025653bc0928d6d1ab619ac6b1550d920a032405b806b095a238c23281330b223fea6b1c06b00d2007c00a812b29de04946ac82af1ac5542e44e9507835e2222a72c52b018a02dc32181b9019201bc03680691b4e36ec6db8db30abe541c45294fb08ca12b4a725507818a02dc0dc852b00d201ac785c1331ae514ae321852b1e165396a729506aa131bf4152550780da01a442b892b112a23ac28a82950f2e1e7c37e873305460be4a80c1e104fa0892a72c01f002a04ac06280b7037201bc03694e5024a3c947968f1d0abe1e647878580a9cb217c421846b0a2a3c8ea7292ae9e1f18a4036806b1e563c0478e866b1e460abca47889c9e17540400f80150a5604ac05b8643019201bc03580dd2a0654143cc94fb02860514a7c8f0d1e2a0ea42318f0b07a200ec36c80751e1e1a5c1f386a1012a38f2a82c06f00da01ac0a181451e063c342af8f14aa0724640d788e2aa0314aca7ec37f096153e60a181451e211e664a088fb10ce229449781af052a049428a82a525661e62295c0c5016e190c0dc80c900de01ac25694f908ca53eca7e852b128223ec45281af02663e5c1c58f8e8a5753f406480b708be1194037806b0a5654041b18fecaa0353f406280b70372050c0378363214514ae06280b7037201bc1c583910a56050c849849129ff0504792452b87220e2c2c3806f00da01ac7f58f8f1f4e3f742fc866b068a14ac7e982f111f153f606280b7037201bc036806b1232238c447891b035e04cc7c28f970abe3e3aa7dc06f00da17342c054f9818a02dc0dc806b29f653e448c88e3111e06bc0998f92a9f701ac7fd8143215d53e606280b7037201bc035838b1fd253de0a1909ea9eb0d8c6c154f3824a356aa78d4571ee153be49581af11d553b625092b5090953ae037806b00d23f146ff814320f953a6037806d29cf14b42bf54e58eee1e52a71c46b29c24ad495754e1824a4b8aa6fc25713a5537633c93de8edf1dbc17a41df8c3a18840ef54db837a536613293dea9af10d4a6acd0d0ec5534e02480e900f9534620e8376a6f3033405e81b88d8f0c241e341518992495a007c2bd048a1b1c0a88005001e4de2363c6c7262e4e843528233000e024a9bcc25526f1533e031818b26dd533618b86228407097410154cb80b212441aa54c9822e04e2a37d46f0b8d1fbe3f78652a98f106418b83c8a98b3df429047898f8e1e22a61c6e307e153063e086faa97f1fb43d18540a97b1734a5dc6470cd952e6318864ca2c70c8c8b184890c1e184c2a394750549458e3b887750f4e1c148b154b7864652d62938540a967064c9a754b18a5a153297dc5870a4a15041ed875d0f5145ee293917b0b4d1f3697d87cca95f16c429485a6a95b114404f83f0a9570cc41a18030a7db00649f654a985aa0bd286bc62b21ad1f5e3d287d6a94f149c2a19141a2821eaaa03d40700e952963b587770941528e047808907e1528631f852924c51c463238710a93f0b243374eb184923ac2a4ec63f293714943139262a933023c04584d2a92f190c32b54958c8a195aa49c3032619524621792eca91f4b84288468b8d164b8aa46d2510cc1522e26c85af0ce552263ef87730909521e0f39366a90b16bc33054838c4a520696187ed249d51fe328942f0fd951f63128e88a8f70a94a3cc7050fee1942a3bc54328eb1e9c3805473852a0a92a38c5cb28df1e4c9b7534d9a624d32a36d2b326cd0ba631282db05d151ae12382431d81435e0e993669d2b3a5412290d6a8d3023c044844f07e1519e2938542a8cb023c04584f309a5518e1da85a6a8c343247cd82af216d517e1da84c0a8bb11b42435455811e022ca2a545b8c824afaa2cc2a528af1c143ba545588ee1352a29c7e50d1a17c2a28c7c70e311f663ec87e4a89f1f943d38540a89b1f1c2d4544ba89622dc168888ca8970b2c16d89108db3100436c54498d2616a2a23c7e50d1a17d2a21c6352885511638a8708a56f4adc4085443856a510632886910fed50fe14b92c8a87b4c6c15a543b85964b1aa1cc025017e04e2a1bc7c9102150d634584848c9f1894327543380aa028aa18c60b0c1e127aa17c62b25854bce2df92f2a85b08b43fe93490581076e0ed81dd0c4550ae26d87850f2e1442a14c08504aa4dbaa13c065037a19da80cc08708061e7280bd01907ae405aa12c263031a1abaa11c0d901c6350aa10c3d307b23b72a0fc6370cc1507607b941b83260342a0cc0f7282f06540685415883a0deaa09c2690dd55046026807c98eb164c2c78c74a81f16242c6858518d9130e23684c2a81b149c2a3540987aa0f4c72754058c4a4ff63ff924ca7f70a0493653f98be64fde34687f2a7eb1fbc92653ef8a4a14a45a85371a6e2130a15cc0f901d63952158c2b10c1a0ae29f5c243270d4f9e2d18108a7bb12f41dc5379848a4de29ebc05702554de60499379270d4f362ba820aa75f4c5c3528094a753060c0828150a7474ebc21b535b8b4617229a7c08d04e6) (ReplayFast.packedGroup 6 0x54fe7f483931fd95446037806b1fd94d5606380c505c94a8609881450b013d9e04281c50cf519e606b8094826301a403786791c4a3d9c2c0806b1b0604cc09f81311b66146c71383fd00da01bc0348ddb018e017c01081731aa208f404080db26aa37aa33ccf6700d201bc0358d830b02147c33c520f8c3a124a467c345119e124a7b3c58100d201bc0358d83018a02dc09f81b91b6519e609f8db28b030dfc06480c7016e01bc036806b00d2017c01085811ece483c33c92a108be0f44a888e191b06376c6b3818b2a1e36cc0ba8d5102d6020406b8041012a08f46cd869f1bd604149f9825d02a6139c40452a19ece483c03780692a364a8470c551baa5e38841c08e36a54338941c68e288cf3483c7b3806f00d24a8433c8dfea543483c03780692a364a846b3552f870e54baa8dc5811ece483ca88c49d00d601a46c094f78706362a950d51109560aea907d51b0722483ca9f92a10a3e53daaa0c1431f894a86a8d8391241e01bc950950f21454a86a8d8391241e4a82a9fd51b07220e3c907806f244d549e1248096aa37483c7b3806f2a365416a82920caa3701bc7b3920f00d63f74a8d81432a4d546e0378f67241e01ac7ee851f2a3554f63f98652a41f0e2c1c285811ece01ac24e8fe49ecf483c7b3553b80d601a40c0818b1ae554c63b684889ecf01a47b3858100d612746ac838b1e293d9e03780692a62483c7b28f671acd54e61169246aa6f16dc16a941eaa6354c4907806f00d2147c03595359ace54947865533818a007c92b5531a41e01bc0358f0d00d2359ca87952582863c92972c64d25ca0a92a85c1c513a51526a3a8548a663097499854f780de428c950c06b00de42660a18fec86c3095c0de82490e86025c1b086a326a64f7a70ec2e51c191606950858100de01a484c8e1d0a32389c71c8383241e387a70ec581213253dc70e950b070201a49078e20aa17160484c94f71c3a01a471b4e1d80d20e1c1c1920f1c3953de84c858100de01a471294f7071a483c70c54f7a13201a40378e28a1334a8484c838507220e3c03794f70a3248aaa7bc06f00d648947f4851b29ed42662c09099254151e6a3c8f70aa0b0e4c908520f8922544284cc01f002a4bd4037806b21320e249078fdd0a36546a84cd099242e3f8428d8143212d426628c851f1fc6050c84c46799c0e0e0c6fe458180de01a433c8d670b023d947b3c3931ed1160633c953100de3d9c1bf80c9018a02dc7b485190a56252c232858d0b02250233cd53106fe032405b867907120e2c7ba8f790a321194a929505128119e60348d6d06fe542c0348678838f07240e386848cf3146433c8d6aaa63142c950552f87063872a96c52d0a9d54ae0418808aa531d4436a5527aa1e424aa82d5052a1e3cb2a92c0c9018a1606a7d85068afb160430b857caa473f0c0a1907aa2c345841229188aa3f184c306849eaa37050c84954ff80de01aca7f8f8eaa1714ac25b5503837a537a950c52b254153ee32394fa9d1318bc74454ef8fda529637e82a2a5bf079c2a44f99827e1442789c0c5016e06e4a894f0f80de01a46ff83871c0d19e603780691ade0e1c6b3452baa3e19e4099852b095a223a295c67902663c3c0a081430a561084037806909620ec418d889d112a11ac96f84888cf33c3ca8f80c5016e06e4295842100de01a47cc86792a06051425683b129de0c6c320846b294a122233cc0e101920314037806d00d63e547cb8f8f1f0a141c1fd855f0cf21b5c78993de8daf004400386d69f3314ac78780e12a3e031405b81b9019201bc036806b2a163e547cb8f8f1f0a141c1fd855f0cf20804789c26504c63e643358f8c9e1f547c06280b7037214ac210806f00d601a47878d891ae63c4ca8184ad076253bc18d846b2a1601ac0348d8b00de360c0368d770abe03140648d890a0e341c320951b094215fc2c0877f0a4619ac3ef82ab1afd3c3e099951f018a02dc0dc80c900de01b4034801f002a542c6dc8dbb1b4e36cc78985070abe210c44788a5095a160444a812b024a3c3aa8fc0c5016e06e4295951f2a3a5484099950aaa4301bc03580691b160e1c6c1551f80de01ac1c983891fda050c851551d80de01a46dd83871b65544e03580692a25546e452892f08d604cca76551987120e1c71c5517824a122a9abc29526ad3c4e06480c50c86141a295c0c9018a14ac2838f12aa273c84a898d6100d601a4a8ac13f1af9544e0358f2100d236b2a88c01f002a04aa790cf21028605147834f219e4205047c5550d9b0e04fc6b54ffd82823f22789cf132a1a01bc034950f1ffa389c71c8db9247a124470f83832a053ff67fe806f028642cc850838b0266223aa87c0c5016e06e2a86cf1309613ff6037806b1ffa3fac7ca838b2a0548f60358069229b36248a68db89e2714ac06480c5016e12b42838f13037248f2789c0c50192141c00f8015025601ac0348f131b12453609f8d6c9e2701ac8a681451e2548f603580691b7245347ca514f9c0a3f2c0a08f50a29b031405b801f002a05040a181b902563caa89ed23d229a44f42ad914ea47b48f4915855d245948f62af8565247953d68ec8794a9e74c2440a54e585aa4b5c6b1c2f30f331ccc40b452ba9ca14ac321806f00da01a400f80152a1653cc0d7885f29ea543409594ef2a1e358c09287991ada19ac2c0550d8c86))) (q (ReplayFast.packedGroup 6 0x79c15455ef88aa17ea8a1d1430cb157b620c80d0aac7558c11e55e5852a5792af5c5af04fa17f20e9c7e703a60a943b9861309113a267448aceabd316bc96055e7862e14daaf2c1e105455616ac283c8abc7565c1e45585881a5612af0c40d07914b6627092d88d1718ac34555df88564b82aeec3252549576e235832528695766ad08aceabaf1384a4755d5861e10541e455d38832179299cd339102d574659282d51949573e0988918ab9b149c99d54ef852a53ba838c62b20e1572e0938030ab93163c2c98a7aab8f18e4274933eab8b0f3c20683f4ab87033417655c18b1e164463e4fbb868e3eeaadfc6250c4e2afa1b0c0d906c14fd60988922923f04c448f48e38262238a67fc2d527e933e66408cff0b0e33e2adec02b005a08f406783ceab53032c06695a8ab7709cc0cc82eaab7318f493155b79ffa0be2806c785201956d614a82a6889b1134068538fa71e1942ad9c63b05aa1982ad8c02d003a04aaad7c44f0bf556b621085f0ab574b2c8c1543f8c5650faacbc3172b2d558e1349562aaeb0774aba55a9847a00bc1e754b98b1252e2ad3d2cd0cc156962ca864cab470ceca5855a185aa28daacfc31b2961555637e876d2aa95676a2b8486ab3703e4232559989b6523aacbc3090a995656296958eab271f542f855918c6e16dc32f558f8c8a15e2ac6d2b30551562e52b82d514514ae62d985bf1589131632193e4890b11b426292b90909562690f82f8ab0f039c3b35585883217fa17bd2c505ed560e06581b89e673ccc9659366ab030d8c2b3557f86464a92abec6290fce1dcca70557b818e00c2abcc6290d1555de2278602aaeb073c2a75573867a0fd2409c7c710261982ab8c44b06760ec2ab7c6250c522a6aab6c5b7283d55ae0c780d0aad30b449a55373a5861fb49b9485182622142ab3c6292acb074c15446938d2652ba48ac131122952de2c894b6aac709d42fe5561874615f2aafc6430ce15576314831b2ab711aca1a5559a7021982aabc62720c955562438613054941962939064a9af09d42f0546b81c2535a007c259001d502e0c2940a8537161414d4e95a8d63a5297dc32125f54a660739298a84b0194a12413d881204f2787c6331e1d341e2108d06aa4f00fca934f6780ca3d9aa97c38b2a5d31d62c28c749a4b036c692541d84da5072119c25f04651fe607287f88fe3038c3f843bf88020efa3f4c2610fd114160cd85048cf300f433c542381be508aaa8c58323994f3613c93ccaa970b5496b53a783424e9a3e8c0d50fa105460cd8150aa9309cc37555458aca1b5aa9fc083010a3ccaa9dc41b0e45496e217850ea117496c8455521805e082aa8dc1e7049d543e319864ea9ef195c2bd857908361c8c1078550a9bb3c5c43854d986360ec2a5fc61f0afd503e12181fca617106413a85de8daf1b5ca6e4203838a080a5dec58f0b122ef293bc32528193c3e23584a29aeb16442c5859519dd341e1c4950498ef160c2c8858f18ed31a6637940f18d1054608d815090cf06f413181fa901311dc26847358a6a00c238fc1d50e3d0ca6023838d0a7e0ca2282c41709961412089c11326bd17760e6820a8bb7176c06785dc8c63096407385ef24ed0a6e31885250535160614a9262853752fc32641c98aca5362098c867026201ac03481c9070a53da0e4c1c92a1e01ac0348867026216041bf80c9018e02dc036805f00420a6c6bb8d732aa236046838d8708be54fc1e883e51a7e361401e8401060619e434f8735077212eca998d7110120974aa44d0790ce548214dc06b07120e2c7fd838b00d6551414d41c990ce04c42c0951b03920e2c28f806b053705147cb41c9aa36146428f806b00d2219c09885811b1254ec14d954b039234fa14dc40700d601a400a953f22b205b46c083d107ce35c417e8d85020612f41dc930b02a50726035806910ce546c28f85191b1254ec6b9850b01ae362c034886700d601b46bb81310abe101c06380b7039235d40de950313a635ec13282910bf236320e4c06910ce01ac0368d770262157c2038d071e1e017c10c8d7b04ae537c24d84950d62203414d81c90c2a1b3434881b305e20ad2a8dc06b00d2219ca8d95211b0d554e35186d103d95546063806b00d200840429549847a35e2a8dc13110ce01ac1c4838b1ff5219e098951b070a0e241c58867243204c41bf95512a3604c41c5838510ce1464aa4551b82620dfca8d9551aaa612daa8dc867026201a4a8d8519093a387c1c18e38aa3b11b42424867aa3a3c3c09885812aa20dfc0a088672aaa0aea497c4d1079d219e011801506a6219ca7486550969219e03680692aae219c2af8ddf2a8a369a433c92f024a219aaabc0691c6e55146dd55558956554e24e852aaaa304fc2c052538cbe494c328551d8b0204fca8e554f8daa4f7aa8ed54f02620e24a87951caa9f04c41c480692a3a146c24e9518a5c34b8428b554d8a32346aaa5c081010a031c03480212a9608f46a4554b8106021c034801502da45641f38d9caa93127490d4ffd8f361cc2787c581023e544c034813100d63c3c6be83892a8a3ff2787c0690b02050408f95132a8a3c3c701553f802a4c8a950c1411f8904c62c08131254255140a0806f00d654faaa3c28105f1551628f950eaa0b54141c78391244d550e10c854ea9ff05047f452a18b024a8408f94ff0261) (q (ReplayFast.packedGroup 6 0x5d2631d82d52e915d3622484b4ae9718e49b6865eae9316cc1408d62a6730b5499c95b2a6e318e4274846f26e2197aba3c0bd0a1155b616a880b2ad95d1616a93faae87202cad9525989b21482356c6270d5910fe228843f01a11e263c49258a12b189c84a57218c82136c23787e12e4159263139648acb7596c2a157418c3a11e4b3947358a661cd2b5ac5352d695cfe925973d8666124ab9dc6390266552c9b6d36d094154f6a9e8542a2834504a0657398c4e079c2a38802ae6f1364a4745478f4a4acc15482a3023e18442a384928d5b079c14a86aca55f28ec3f384db08de4abab9ac1af02663e2ab99c2950c761f22243c13f090d5cc6b118b30ae5f4df421a572d8b9a52f42fe904f0bf554f63d3953cae5710bcb0457298c4e5202a46d45709111f7e32082950fbd4abe3bf92ae9e734c6c15243db9e720f6a1b3c3670f411f4ea4687d2ac170b542d9960aacc70a94b3184a0a2c704948b145f38f561e8c39987d505e65b7c2f95727854a04fc15a46ad8c821ab493b5725aabe5c1428053b5811e4ed2b91c295024a0a92b90c779255d58de0f39636ae3f0a54b8ec6410f911d2e3a587a8ae370ed48325719885e4b82b8bd2c30e56551a2a3c31b0a8d53d6a7a8510ae2b4ce49b25713aa964b3493b5711901e5c3e31392c29027204cb86c5270b5156360f3958d049d310658496c518815c2e93b947528cd5aee21892c30f2e1f542f885af2d7657e2b7cc295294f079ca535249a586523c39596f88e5f0a04924872f05e559a614093fb25860b243ea9669257551363f2852728995c2696a9707a43e0a92b82d2bb083e557ab81c4fb0786134ab80c4170a01113620c94cd079d10f621e844cadff1e242d3539580de4e52b6bc02f090142560f3909489875b5c26156fd8c565bee961872b2df547362c391cca5fb0ed497e56fb835e523cb7cc4d91ec6557ab7bd6c515e95bd63bf87e6ab9b189cae6566188de136cb30938aade7180c10d83b0ade30c441be56ef82662c72a2cc12528b10146028812a8917049424556ed8a9a153c1d49616ad3b5a7426a46bd82664b8c0d786bca4ab4954328472f8d1a1cbab75c0cd08bd53de29694f6add30a04b73d2c32c031cacb0056e5822e04eab71c6470cdd5b860668462adbf16bc16492baabd34b0c3cb880f2bd15b7620b83caa6e718949b94f6d87663db23ecc2810fb1511e1409446adb706bca4755d7835e575ab6cc01b005604aab6bc787257a5472af4c63909c257a2b65d52d2d96195ab6ac4d90592557ab69c46f09b64abab68d6c519495b3e18f9434ad9b16ccad956cb80b614b41a78307041e15fab64c2810be55b1614a96c4ad8f078484a56c5824a4b22b61c0bd0a0d5b062d99674ad7f565cb5ec41707915aee26c850ead7316bc33653fda7fa28dab5bc5d3088a17eab5ac2070afd1d5e26c867087c318ac34287c90df61d5c3e282a307c2091c2d656b3863e4a92b58c5b30be15abe00d802f069d5ab60278224ad5707cc2aa56a988d650d2b53c4e129c54b9e07c92e6ad4b10bc2188a6ca01b4e2c26d900cad470f2cb50c417083257e2b4fc5290b6216a2b4ec4170a0d5a6e2ca858b158d5a662bf857904121782b4bc4e109b62aaa3c5c3b50f155a56565859514f15a4e20f9282ad2318ac963568f852a4b22b46c62b2d174b0c39592d4ad130b2433855c5ab8a0fcab43c2c928b55a1614082f2ad070c640185681883e19bab3fc0cf0a0159f61a2967b86120f22b3cc20f0cad4c263f384e1261159de27086392ceb202c32f4d639ac61982b39c57f0af659c620e83748f1711bc274878b098159be1a294b0ab1b5634374566d8b66169c3058660acd718742bd56698b5e17cab33c52d0aa11f5e96f87d724914b1696282f8accb092415456638dfa1de2b30c7870ef64abab2fc309079933ce3bd878698f731ec2c7859518d531ee679859318f5597614081e726ad529692e87ed0c225292b2dc60d2281596626f933eacaf079c8a14e898c4a3a22b2ac40d2bc5594e1a2854caca31794300564983ce5922964c62b2591593e2e8857d04d617f2677c52919dd59360f39622ac9714c42a655c3819e570ab24c8032c834acc3d282a72c82151a3d8c7c50f62159ab23c05906a1591629881f10a9d590eb06940cac830c6c08f8492ac7f038ca81563d80b6015c249563b84fa58e616a926cac6f4acc93b56358c524b0ab19c125090d57a632f95e90a1d58c62df86370cbd58be2369434ac5b49dc59f547f8c6651fab15c60d054557360f395ccac534e44ae956278c36187c2bc5625893a395ab11c2952c4318ac84a561f88aa1802245d459091558763de874483a718a40e9561b89c2197ab09c3630b1a584ab0cc6190ce1585e10c8602ac2b0d8cb09c6510fe61ecc2b35611852a18fc342560f957e161c56350078aaa153c1a49006ac1b51d41545391a722180ab05cd632b654e762fd939d0c0558260d792e0ac0f18ec16a84e1267d5676235959d28e550d63149434ac0b079cb01c6290cb21c1409282a8ac0306bc17c55ff85aa4d92a77d4ef249957f622785208d7b1dd435e8146a7a70a3c9e955fb889617eaafcc6430cd957de0f38525052a45042a353e1852a4f82afac1e724ef0a541515065864a18a43f3880320ca1d743d283e1048e49daa66c315299957ce0f0952cabe3) (ReplayFast.packedGroup 6 0x5fce321866d04f6557abf3c04b00f95f962558b2d2afa28dabefc6470bb219babead72d0e215f062a6964529555ece02c834eaf3713e4290578b81f24d82bc4c2810be64b7abc3d48316c11ffe31287ff29713dfe2e98f7eaf0b09bca0c570789e61482ae9d7072f7112e602a805902ed0f861f084b92ba60d1425a577d85a2358aae9c44f272217eca5895d307d912e61f095152c8a12e41a293b50aaa15340f0861d0926049cbb997f300615dce044808f07e55d86045808f09a9569e0458089016a02fcbb9557b852e0b4437f55338c32186c08e551586925aaaa3ec0e901454ed629783370a994dc606c800ea0e30b4499f46498aaa153c297834e87c3591425a864919e60f84a58833726e217f430185cf0ba2116cbe095e3091a124428c851f2f6a05dc838808b2a665e2a9b8c4b507c252c419b8cf30c92591424693710b9e578c9da979b2f694ed61f093710b9e16bca5884b509221234324952d03c20cdc2968cf32c8a180cbc695a722b24c0405a803102ee04640a686230c5a51f4bc397e72f1254529b8c6490bf90f8625a8cf30c9259149da85fd0c06111c1f0854d0c3a14bc24985e5024e0304abd43e18c924ed430184b5066e0c6c22d8cf32f8201f422385fd0b5e591424684910a32147c0bb814d0bca578cbda827920e2089408c81e10a96188c316947d07c25e1cbf393712f0a55a4bd553f5828a04fc6bd53b58c925f52679c34b2d551926324952d0432083410d81f103c20a3ca589433096a0d2c19b852d051a09f42468491096e59cc30d862d05ce5ff40d281b502ce147c28d9325023a17ecbda92930b5e4ed467997b3271e4fd44888f7c99e70694bb0891f19e63df2bb0d38f24a6600cbef82972edd0f866178c290a5230bc6068a6913a22ddc5f7846f052e0ed41f050718a3e14640bb8fa9011654cc0184649896a0b9cbff81f303e2083410c86490a9a18742978493024e04ec94995e32fca520c48f97b3006233ce494893b116233cc4b54649affe152c25a833704360864bfa828f03e608340f881e1051a09f424880a305ce5ff432481a5036a4c94246851f0a36188c2fd97b5052616bc9da980130065d8415186fb24a25f9cbbe9070b0073f7c92987ed0fee1bf439982a305f25dbabfad7ff03e207cc146828f096a600c2a6861d0a5e124c09392932fe9600ebff8219043607cc146828f096a124405197fd26f25fd62f297f4b003520cbd957ff851a0a3c25a85550a9e0d2c298820b057601f41135515aa2a305abfec177250e36b2bfdc0bf0a0d5e1ebd49786aff315cc31157f785a249b2bfac45f0bf55fce428891f026253bc44757f188ee11ec92b57ef8176560abf6c05902555eeebdd8c32afd7064c0bb57e98a62153aad3c0b70192117aa8aca6917c62fbc315930988564c227a6c22d1e993c8616895a726cd092e116824a9b5b3c846d695151ac141c66178a6916ee2fbc606822d076a41c2bf3c99321ae26fabf2c47709aa05ac24954c1a98216a28e5c34507e9454612182f2a18f090c8c14eb1a2a23ac486351c7a36a471c32e91caafc73a548a98eb304924322be5c08f2f955f8616a82d1132d5f7e51f94ef15ad5f761658a3caee30574bb857db84d208fabecc26904795f5e11682c0add702e4b7557d5af1a5e8ebd185fcafa7461c765824921c95f4602d854c9a4b010469257cf839e0902be6c19924ad5f2e1848030af930f3429783090aa55f1e20182dcaf8b5eac4c957c389d2138466346ff8dfe0a8aba3c0b92e8d55be315956eaf83113c8ac57bf84f61792bd4d7a914455ef631d906aaf772f441658b66af730b4417a47fb855e1feabdbc47f02ba5ed4b5e84d4af6b133c26883c902ba4a4abd7c46f08d6328abd0d277263641aabcac15b09a15e3630197a10bf95dde1169776af134dc4bc4978d101e08b438a97aeaeff5dfcbca57b396ce340c64c8cd9076a500abd8c2d115b15ebe9b18b60af5b0a5ca164117822e188abd5ca53045a2b32bd4cd03045a2f42bd3d22b2a3248e2bd2c387072637fa991c05526455e8e05d80bd0bc95e6e27f84772f355e86209845eaf3f104422f579d9b16127471452558c5e4952bcdc4ff09aa056c283841f2f33104430052538c5e494abcbc27904155e565bb82db16015e4e2158516af23057426a578f85a2198c9c082c4af1b5e149b85575aaea08f2bc5c15901a15e26330865f2b660b4457084df15bd5e1e5e88f3315a95e16168955905895df6ad9977d0c6e2d6abbed5b32efa1982bc1c2d105815e065b682db15e55dfe16a977d85a22baa64bc15b09a9199616882c127021992640cc810856325a9b8d37117595dee08781110c454b6609292d8aef319142bf5777a6ce0b44ad55775852e0a545705773837205dabb8c47f09a15dbe2748a5caedb289c16d8a3e95132a242158a7aaed7014c051576988fa0f22371c421288d0f061f886e307824a322a4c549054533ce320846f076a13a49568cf309815d9e0998aeeaecb0e140a457638b0a163c562576194d228ec554975115a95d7e05d80b905d908860f08220aebb02ec13682772ea55d6e1e9946aaeb30c1c1bc575795a2164453e57558a4e169a9dac41927695d4e1149411044533f62c38cfca55b13a423792ac85370c6c14d575189d211bcb9d55818b625602ba7ca2103ce2b42ac9c7a32b25))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7a6afc19f26490a7e14f93f51abd39ce04280831ce5418e12d92f68d5706fc12186aa9fdf097433e46c59c92390c3628e469fbf00b41a84f95805e00b414e830c9f07447c15791b69ecf013c93f4f398e7a1aa2795c0f1032206e2782c04b02553c0607881b89ae74c9409d80b9003201f26b4c415061e0df2686c55d29b61b6c3df859893db35a41b6800d0022274a4e2c3092d7919f67b3954e88e311c433e49b589e613424bbc1252a11182e4bb860b2cb525dea52864c927b260c49e947f13e5258e1fc84369297016c0fa493d930624f44f4846b133a049409982950c82252c15289f50df6253e32187070eee0ad40e384a0927b24f425589ea92970a544e281331e7241aa49ec99d127a19544c1862b052a190409989c5035e252c4fa894f05925cdc338494f852a4b4c96a494b85aa251a49ec983292e27d44ce8295127a27a425589eb0266251c16d89b4927b195c32289ef133a18b430b898308d624f44f584af13aa04cc092858706c627b4251854d0ef20c6ca98493d93062674a4b96a713e924de30e84d109aa0c5cb5e48f5a86e198a46cc62b2d8d22ce0f29366915f016cbe5487f8c4e513242fd8011fbd210e31d97a08eaf15942ae91d28e5318ec95b92d68e431004033808703064e4c35080988d73039c9e8467b80c24eca24dc3d306510da6046827101a10a7e0a281431e0908860f0914283ff24e439540ad84fa088202fc85f1166031c062805f0a561364172867080bf12cc02f885f0cb602b20e3c2c90ead06a606f8074815b04cc09881a3018a02dc036806b00d206e415d9513127a3e2c6be8fa5023e124414a81af035206b47e189090076510c463826305be343439040a5a906242202fc05f09b222ba02fc1a32a0e222445780b7018a06e4098806f00d2017c24e8db329d6050479282bb10fe223a02fc8af016e03140dc806f00d63e3c24a849b00d235cc7c581a310862364315813100be23d496a872d0e521ae40e381470246048405280750d2a4c540fd81ff015a0da49a140a58c5601ac0e380691ae601bc7c7805f0152029406f81fb1f121b5410c867b1f060c1414f868491eb217c459968891b301bc036806b1f0a127483148c78c6651e2457c52b290622ba42fd48310bd21fe00f8015095a04aa42fc1a310be21e443f84e10a55217e46c88b3034601bc036806b0c5623d43208295026604c442f852b09c2231c256893708d60494a708f0d1e061dac34285230ac615fc4b1485f91b2032406285070346217c4a548f591ea22ba4a5c1a3018a02dc03581b9121248f40d78f2b02823e5247ac1a3103614aa46cc1a3003e005409588d910be12b447a48d9834614ac4bb88af10f20a54099894705b623624a3c639256e4d924a1c7992f7122cea418943116614ac45781a3018a02dc03589469167520c4a181a3018a02dc03588b3115e251e0dc82bb2e6922cea4189430346138432188b3018a02dc03581b9035e04cc32a8f8a9287068c484852b0c861384486494183c2089249ec06b10965cd442149398e2a24ae14b82c292330e1490c48f58262231e2708922913b0cfc2a6485f89c225da40dc4e1116515169fb864c88e704fc17a41a39e02068a174c141027e36ea155c2970d09068e44e81a3055625020d1c8f5129618cc32887eb0eee1fb43b681a302622464495806f00d601a42c285890aba157c49e89471fde128c2529571300611a423784d9298e0ba2155c8f5129601bc036857d0b5e0aac323894f24aa0b6c46342ab80da068c037857d0b5e23d44a586330ca21fb43e187eb125653a42bf893d0c3a163c4a189472eaa494c15583b309b211bc174c4cf12710aae036806f0afa16bc92888f512961894a74857f127a148c2c78685128e0aaca7d8661129d068e44e81a3052a217a0d1c2e9128254441b4892b0ac622740fc88f50966252c319864d0fea1aec3f686fd0f4604c448c862500d61f8423484732a7a15140d180dd028e047c24983a91ff5068e098881b00be068c9a18037054e217a2a2c1311232206c037806900be1084a2081a3268600ec2a2893d067e0ec20d1c039284e068aa9ec06b00d2362aa20c0e101ca052a174c8f5129618cc32687f30d1a1fb43e187a30192031c037806d00d601a4174857d1fda362ca2086470bc1510647a894b05d2251c036813100de15f42d794e90afe24f429189432a7a15042f8975500720fecbad492b91ea252c319885f11ea252c495889ca6874d0c03a492b852a510415b48f580da01ac00f801511ea573c78084ad1256217c09581251e053c06099889c91eb227409988f5026212b448c48f590be007c00a892b02560494315852b1036031405b806f00da01ac0348f151ab23c341c5855f080e250432297790afe5ffc49e85230b5e23d40dc89431e0212540c081ab113a4f1cb8f825d0f8a5c32159c29905960acac01c54d06360cfc952892ab003443c3f642e980de01b42be94fb0b5e253c44e82e9118d5de6296806f00da5de2bffc06f00da15f2929c06f00da15f4a7d85af24a6253abe3c33f29614dde0de937710cd4a6612d9298accb1364be3552781b2549aadfc62b2b7d1606315858086c3019c1b0527d846249f2a7bc64529ed5626ac48f7085f34b0c401872b2566599417c57e5afca5e1aa2cd4e1052e5162bfec09f07815fd62bd853306e9) (ReplayFast.packedGroup 6 0x9405f80c1004e082c3a981391aed1d4e06080270416023c6ee84010112351c0458d8f011a374c03380c3017e01fc0828183093a37843358dd904be0af43a985010976055c98b86b101b2036c6ea83651bbd1d4e28c8ddf01b6502a3a0d4390182009c10580c3011a17943a0875310c2157c453896505b62342430cdd30b46378a3a9cde70b46385a3a0c0c1004e082c0478e0f1b0a37748a382af114d108e4308423018202fc177442390c2155c119808f011201fc0148017011a022c4489439118222b437087411ae234fc6bc8d891b0a12f412f8407060623346c3842307720f441eb8d8107520d42211c4bd057a1d4c98b8422919b019c06d93e2915b50e446080c3017e3b9ca2a88cd11ae141c046808f1bda02246a48029002e12bc1a98519115a37a246bcee728aa023c0448029002e022c15e8d411b3a228c25783530a323664456c3ef2a5e22b2466cee7018602fc28394550052005c25783530a3254bc45e4741a87223042ab808d011612746d08df1057a097c466874126264ea2466c08f1c5e0c0c200808b1b4202246ab8067017e02d4014801706da0dfc1c18e1f06a20d4c1e884ab092235b401e81b92a5636e2460c8c11afe127470948c1811e383c0448d4d0052005c45184af09560d4c28c952f1c160fbc456c3d71225228e06197fa912321844bc88b112160b544589439026635fa432c9791162242c16a8dfa90c308cc6fa871110c221944858971018202d400b8027052220fc0fa944d0502370a432d55f292e1c4405f8025027213642ab808f00fe023404588650426086444888a31b2237b46f392f51ba637040c28401037a098c4e948a3811e022404588a31a9a383c6cb8d7f1bb2371418181050cfb09740e2803f0cf9228e047808b057a363c6ce8d7108020c0c15788a3115a16449474891919a221c46b8591117a12b4a7188c090cb02fc01281390aae022c6fc8865112237cc6c98d7b057a04cc44348918aae37e443280bf004a02d404480170116379444884af095a06e4473c12b02ed224648e88bd1122239c2f782cb1aaa14647084de58052005c1bf83871aaa12ac28c83532a5d355606180b50112022c2328e111aaa367c43bc185001d219603380b5011e01fc046808b1b2237b46f38de508020c0c0c282590d5e4cb41b6837f070e37bc28c927a90c31c4443e80bf016a00944328877109e164442a84af0372218409c8847035e3c2a6fcc0bf011237e46a5942301ce4d1c6aa4df981b2036c06b8df9268e36aa97ac0bf016a02240468d4901b6035c6f793451b5137d606080bf05c9224e6a48dc104923792119c893046637d497a4ee7818602fc2844e1d857a38326fac0c1017e37d4773808b1b3602346f58e1d1c194bd60458d9b011e4eca70ec2bd11b937d60468deb011e388c71585a312d508ce32286571bea155c0468deb002e009c6ed93310daa4ccc11981f51b9108ce0468deb038a022c6cd80891aa2030405f8247046638726fac0bf004a04e46c1808d1bd6084c1078df51b92090c0998824912702fc05a8029004a005cc178893306a04e46c192f51b6606e4a34983306a14bd60128017027e4bd46b35835817e0094c1b80bf004a160c09c98351159224e0448d51011e388c70c83d707e6224ac1bc139306a228a449c0bf004a04e444998358266360ac19c029002e1154a34980107614ece26993b3127560c6715855d1bb560be05f80250272360c09988a6ab2b02346f5808f1c4638ac2d1896b2b2a2572b9ac52d0a5e4eac1be9734b05b00bc016829cae3f18ac23783b52e3e1f142d3520f868a483c826582b8c7204cc16a82f328f21cb2c13d827153560a60789410aec75d8c55c85891579609e1928a8ab04b132c94158238c220a8ac10c3e701de1034230581f837a607612b93deb03700a41be581987aa51aac0bc5d50bf96056bc285fab0271164301506381ce418ac08c22d058d603e2fd97370bf96036b5095e2b017449c7e682af237d60262938580b00f0e9c1ba5805859649b218ac315098e0f3aa4fc5af293d182e0f3860aa353006c8d45803a566521a1f1d66706360f8aa7bd4f72bf15e1620f9784ab03162cac04c25939a30941168b74b0030d542548350aef3018403180671b055d6e28681b2a48b0bc412c9244ae6f57e482792baae6b0cecab8821b0aa94db631c936d0cc551f6235863926ca13849b64049809251f2b63c05322b10d9e2368527064a15041da8366ad130b6c14c82c0a8bf11bca2f565b821a044426855cf811a09d4bc55553a36e157c88d554f84c6080218cc3c5063155162af89eca51f157c131928ea6574cac998553d98562dd416d8afaaa631024aa25511845a2dec1da8b7eaa13091c1eb893caa0f035403a54eb8bb6177c20f8670a9d309d411e54a5881e0dea96dd24705964b6aa3fc3210a8151e6385877b246f0ad430984a2a4471e64a545145a28e45149108565246d451e91191390ab6451a911c55f0aba488aa26c957107e079c43e5441807e0924aa995268deb06cc36686f4a86f00a41a8523d87ca48f29fbc10502a54fd60ed823ca7a3105c26586c6a767389c25e8e22a6873c547bc849d1ed135666ac849d1ad94bde0a18f14a5a7157c36b52b784c61e721cec39d060149fe181840106d9494e05c80cd08c148f6206967a9e1b050c7864fdf8032)) (q (ReplayFast.packedGroup 6 0x21f43158297110e05dc08f883f121606bcb8482f910c1221e05f80b5055a06e2441c4db25d921ae1da96ff098104be09780c300520dd425682ad017e02d40dc8865802e0094095880b8112022c0bb44bf848e091479842ad825e030c01482ad095e0dd2156c12f018600a415684bf055a21942e685af28d224a44b58979018602fc0478639101624ec28483b508de13a469c92689017023c045945509a624d426c86292ce9169606180290b9a12fe2fd845506e9108e3139302855b219409780bf004a04e44b589710186030415689790bc216cc40542ad921622c432089710c8e519449d84230cde15d448e89711216030405a808f011a022c41f829105023edc8a9902d2326444c69782ad0b4a12fa211c90b0592108c43e4865825e030cc0d480b92f222c406080bf12160bb416a95b31a6e202a430c089011a022c73782bd1d05211e01a859f2a0e20ae3df869c904308b496d412f825e208445880bf004a04e4060890b057620ac46e82e5059620e683c81431f8120ae15d890b116202fc01281391bea05c446e82cb1f8220960a08f469043030405f8089004a005c045882102ee047c09582e528aa20ac7738839104a22dc44188e105320b2c7b888418c8204cca1e4825904a02fc0128139110e231416a8902904b02fc012813905a22104423889b104a13a40a18fd890830b44420890310b9210631d8f71104a1bec0a1870720d520e606080bf05ca20ac427888d1176244414b8f71263620a2415c7212abd20a631d82db257d209614b95d2904300a400b80bf016a06e42559347095e528c1a78741117a2154a2c89168e830e2ca824721818602fca2a84ab0a01199620094928463157c715412f825e08c43328721043654b2390c0c1017e0b9406080b5052254b438882190cfa2192332c231025e0304044808d004e082c4208df50e82218410c88210e4220e44358247104a20a4332882a90d737242af8dbe907337ac2af8dd2904337d404688d1114e23f44ae8839045a0b2c6f347419bea04bc1188841018603042f288210e825652430c12f0462210406080270416525c4b08dd70abe37fa420c21b043e153c30b8657018202fc1728027041622c448588dd12c20b2caa9482f8c5649b240ed1611d9d1c866a8855f1a8d08c66fa8230884720fc31593fa8467224c1198d450486352a119c245048e370a118c12f011e022403f808d011608cc211881d116225ac485943911ba20bc1658d971bce35347078df31afe08c411680d90802060c08287210d620ed498b81528ccb20bc165855f1bb1108e09782330182009c332867d041623f445d882f0abe108c6ec4665825e08cc33288410cfa557c26c92bb01860304013820b0bbe180c210851911a223249768d0b0abe3422420c12f0466030c060867d0bca20842fe88409043030406185e5004e082c41098309083030406185e512be2594453895d0b660b5470b4665825e08cc332882f0cfa1d063a0882112b920be046808b1bd638746cd48218abe218233ec52d0c8a15fcb3c952c8ccb4aecaaf94970c86030c06080bf016a02240128017004e022c14e8665041e539c2ef8603276e146433e854b2ee6117c25688e68cfb188cb76854d091a12c2332c0c1004e0894a96820a846708cc332867d292d199633288ad2872023c046808b10820b44410882f053218ec489821d042222a432b940310e61914460822d10ba21ac8108d2b0a5212fa489c089011a5f8a454c63b05a2078410e97132f4220c624e91b6905f022404688a9045a3acc8a98249219208748af48218cca22b4412884105a250e4410883128aa55f441748319dce20c4481c13309d23f62420c8b710820b2c4b78089011a08b49238eb322a61c5c12492b324ee220a456c665110e0304013867d292e195c470864505aa082caa988d08cfb02d400b867c8ccb199445d4753843a153a332c88d120620ac11680b5002e199433ec21d00fa0eb42aa46659206030c060808d292e195c488864505b61d4c47e42338182009c119820b042254b2119c83f121625ac458808d12262584296857d0afe50e446e85af0c8e0a64165822d12f245ac7d6849d0cc904be0608027046622b4458812f12c2082c33e8df51227242c489891d85962372489c089011a554c10e891c8cfb22b409789610182009c105821b043e5134873855f217504be05f8025027222b4458808f0112155c6fa891304fa086c10a821f2806242c46e82cb25b646dc7e08ecb22364394181812f0cf9244e45689571bea244c4b888b10112023441f88dd12160b2c1409153230e087474a4913811a22c40448711121625e416a8913042a084448ed7e3107d244e313857d0b5e5d0a46bc61b297d2336721853f1c9d2306047808b0c321352456c0bf016a02240128017011601f425784ad1e023c140bb47538bca16fc8b94423811a022c6e982bd1b1d08ce21182330ea621842af895d018202fc17787409123030406185e490c3030406185e50182009c105808f1bba023443047538182009c105808f011a1d4c4488ddd10c321846f1855b12b9224605f80250abe229c09c808f011a257409993371af11d4e3a9855f12aa157c45380c1004e082c05f808f004a023409c8891026635e46c2840106064cac1b6489187060e1c2c8895f10d6257409982951b0e45042fc89408ea7) (q (ReplayFast.packedGroup 6 0x17ac1454dc5832637127f8c0cd0172031469e826104ce391c72694b31b8b06746dcd2671c8110963918e4e822701bc09780d1269e094c13b826d1c8e39147248085038a3fc49ef80df29be1b6c08987270726109472a85a31b8a394a272c26507ee106c20784150b96395c72a8e53072603846dc84e508714afe070867aa53310741be528f81ee4402945c279083a177a70ece4f05fa3872934c2151cbe3922835c5971a1b085c72545978b2e34349348e509a1b41ac72b86dd1c9e165c7228e59025e03c4034855f07060bf4203836d0e8a4cb498287632662391c13a8d0d1c7a0644880978b083239547298eb31c92039c773c5ef12ad343683596248b2f1b7472d928f1c9e3964722855d1dce390c4668d0d29b60dfc1c686db1caa1efc28f85970c9612da773ce5901e20134a08928b074e39547738e50a51f39642f58ec09a1b390c4668d0ca4d70dfc1c88377060e393a934c3a7252a0074b384ff1825e157c2ae8e512772396a080c2711c8e02141358e4904f2396c0318253019e032c07383ff0bda1ad49c987272626171c2e585a30cb619747298e570a1212ec2658e3f02020af40ab4d578bda561a143c0850aea39440338e5901a602f405c80bb016a0a1c69e80f501e2444c72a8e411c920fec2f7825504863fc497c4287837e07842ba8e511cb2155c06980bd00720e2c03a86d90d2a1a5c34d8e531aae1b3c37b8e4904aa090c0f68287119a17bc1848e5507ca0f226abc0fb1caa355c1fd83ff1ca215d472d4d5781ee390406980b9010a355c1308e5b0ada15cc08b9267828638f208bc139022a045a6abc06102861e7471e817b1aad488e9838074a30f050c37c5173893a1be28b0c3fd2761454e725820f1c85451e6e18e42a22701a407980d0a1cf05fc12c879ca1cb02ac05783fb07f20ff41ff8e511ca6395c72d808f1ad25e1421d8e48861b0c3498c506b832a146c7804ff182f205f40bd8e3d24ce38fa7d6c55f1cb13e760c581871aae38f2798c0391e17038403a4df99bf20db2773c6dd1c9e0bf472d813d0bd2392410d8e1c9d833924759c21f1c953a0e07385ef087139be2af93de9cbf04f472c4e2b84860a1a70ec55b1c9e23341c192a91bf358742cc4315882e0c526f8c0a9086d37a636f8e509bcb0214a854de181ce09941c495309a1f04bc72c45c589964a7a089c0a70aba4cc436d87270b8a168c7298113253d171616485eb0aba095c21285c50816196c72b81a11a1e0714723827305d9343e2f5855d04ae343c9ef86db0f7e4ba42ce4dd58aba374c04292ff1c8d374e12b89d32a0607147218dc1aa92391a4aac55d1b422552089c179022610846e282b91c8205ec0c08dc09b8b1054037855d269e391c0e293310ab24c5412186951c8657541f28e4f08ea34f46e1c21d1c95044e72a813d1ca24a7c6e181131c99370e0c681851b83395c2658e3e822705e40898e3f03064c9471e41138996395c0c581131c791f2e72a855704ae36849e383fb07fe0ff47288e5b1cae10ec72081431c7a067c3e54da18006002ca03443b832a106c0378e59025e10ec6d080d09b73021c1fc93c69b4339640788d3d0aea39142ab81951b4239343e58e3d2a760abc727954f260e11d26d0c41b1b3b19ac99a443b9cb215d472282570aae09d42ec85d11c8e02140e2933113a61b6c3b4843b0dca39546cbc3f91b271b7c729443b832a106c1bf85070a16147472a85ef07f210ec72983d12ba91f2e09c94c9022a15aa37cc1391c79138e32d8506827b1be494c855b070e096c2f680e707f6019c68784e306da1d1499687bd0f261d8c2cc859d027a172c21c970f0ffa203c3e08f170d5e0b5c272926a89c700342f6825b01ce156c1c383fb00ce343c6c987630f961abc21c85cb09c618e416b933e9b27004400485ed04b6039c37c82870ab60e1c9a8935300ea4f7c69e8e450422390c121871f1c8d1be62ad838704b617b407383fb0de61bbc37c932d0e9e1da495485cb0d7210e417d830309c20f4472996bd1cad35ee724825b01ce0e24a988e451af636461078e4a9af7392472c855b071217b40738e43007201d434d87bd1ae3520c2ce4d6d82f24c926abd2871c7d3556820892a9a9707f437ac2f102fe1bd26a4c0d11efe5e649f24b73aa7a2f241658b5c95c72d5c61182cb178527064e08af905b62dca4e0c2d505a22b8a4d8d53d05aa0b4457249af93625f844d782cb1381351e2ee822a9a8b5dfcbdd4d4195ee0b6c5b84d399a72091c1218e629a73397c1228f9c9a5715d420e82792a420df2685d5231bf93426a048f6092f325e47b583d71ca925e61ec83d31ca525c6757825f1d8125be07094d512ad259601781d90a9e0d524b1c2fd2551257e27b93e492bb016c1aa495787a6258a4aac265278d24ee1f395d4926b09849ad49298716211a48ec46d1fe2130248bd70f0f2d244e16882d515c124461c2909a9207146407c8195037123f607a97e691cf11acb9d48e185aa5ec2468cb3317420b2c60048c5835e56dc28848b781e622c6027807c915b0e241c08e209153006c0178352914f38d41c59224912714a4a3145a58a5a173432385a50af1223614c82cb2859221e217851690c30a0496d4689868a5dca097c6890fda493c09746898d1204ba17cd2232a950ab6a2a8025002e04aa097c12f055a23744a680890116) (ReplayFast.packedGroup 6 0x46c69e86991c8a0df4271856b0572044e0898e5a89c7348c7248287005a10941be85570ad6080472d86db0bda1da439384390b96142c271469984ee1a629c9d3b11c9a0dfc80c8e3d050e00b400f8025074e0df469e855702861c8c1d18e411c9e395472c941d007625548729392a7630dfc80c8e3d050e00b400f818906fa155c1d38d3d02861c8c1d18e411c9e395472c90e5007625546919393a68a392472285ef0aea19ec30088aaa68b36844064d23a03238f40318287005a4d14135826d04d239147268e470312021469186af12aa39541d18374a68b406471e801f004a109446652e98726396234cc025003e109406890191c7a00b40c5817d0306395c7208e3f0d320464974531ba5ea3912981c0cf04154ba6759837c9a474d4c69182028d871b0c9a981c525b70abc0fd411382263962939ce530aae35a28b0c01f004a1094069895501a2104c72a51538aba396280cc42526493ace2b785770c4536e672a82b901ea1e4672081431a790a1e3c882871cb6096c98142878f22094c015820b050e175c129802b084a08f4723825f05de3932143c79104a6007c012802b084a034411e8e4704aa39246dc828722a536e614785de9b27082c4e9c56d2ff11e46722825d1c8e094c015823c8e7306048b044e58aba09949ef86db0ed21c9c27240218056109437c85570042081c72240218e72009c01084250f2202140438e471ca609a420a88cda226034469e87db81ee4c623c8c26507fe25540dd89d28e73009c010818b02fa062472b8e411c9a106ca0e46b18aae15d43ed8e508937095c8358e4101c610740be8065074e126c2ab8377230204dc17d83071ca6395c727901928121cdc1948e588937095c07181bd27be1b5498287390936395c1fe94cf010e364a24dc41d0dbe54ec1ba8e531c9e0bec24d8e588b2f09bc9b044258f22165c4668e550d623944066838f0849165e4668e550b2e0ff472b8eb31b7234f2759c8cd1caa165c1fc8e530d6239446e2c3a70dbd165e2cb87919a7a1ac472880cd01720e9c1ba867f803a01f22cbc5971c8219fc0418e3f032e499a33fc8cd1caa25543c8867f1c8a05e46e293c68b2f233472a89550f2219fc72281790b2e063c0c98d3d1c7e39340418263278d255607080e525d11e462ab86b11ca21e4469e83a70d623944066837a8f23155c3588e5102f20334759895506ee46041838e531c9e021c3c84eb38cfe39146e2c2631b8a39324aac5570d6239440bc839f1c9e00ec33d808726351e4601d867a8d6319fc72289551c7a06747268263119a39540c88e4101ca3acc69e838907f61b5c2b28e5b119a39544aa8e3d0322390407283fb032e38fc04181790cfe3914032819d1c9a098c3ce875f033e395c2868eb31a7a0e2421a83d122c2179c3588791019a032c2ab85e30cb613bc25d84bd1ca619ec363803b1c9d3ace4aa8e3d1ae6233472a83fb12aa38f40cb8e3f010605e433f8e4500ca064472080e5033a393413186af265a49ca4aac8cd1caa0fec33f8e4500ca05e44aa8e4101ca127472b81a10336393471f8263055e020c357932d26a6050c69e8eb324e70dfc1d68e5927aa393a759c67f1c8a02e4a0892da92ab0654b1248cd919a39244aa8eb31a7923364aa8d3d075e2332433c2af10cd233605c867f1c8a095c72c89551a7a032c1d5807d2822233400d801d0066390c0de927327be1b5436781ed04864cde11e8e46a4e7155c2af92731ca14b6e4338e4292ab396496d80dd1c82064471e81951cae127472880df1c92033405c89551cb60e8c28f85f908c94b6e9a2867f1c8a05e499b8e510abe0e2c4f6826325b6393299bc67f1c8a4d140bc93371ca6021c1d189551cb6371472693931c7a59c4016813aa727098c157880d0aae50529a2cdb91cae101c7288403268936e60cf81951b714c6e6b48e528cff05e433f8e4120d6063c0ca81931a7a38fc72b8e4d12aa020c72d8e4b0426083c72c8e491c86037c12c803927623fc61c98ff08cff4c6c0bc814312aa037471e8e5b1c9606740cb819f041e084c7268e3f1cae39647218e4904b2020c01c867f27264ec672a93b11ca20e2c203867aa76315d49d4c3a329494e4e030839307fa18c233fc1431c7a392c1078e430072065c71f8083042639240ce8e4d04b239640cf8e5712aa396c06e8179019a02e4285850d1caa4e4ca0787f11c8e179c369845708ca155c728837f080e19fa9c9c06102f21bcc3779351203211d403a8e531c9e0dfc995c3e52dd54c1e07180df25d339048358d3ca5b706740d096251c7945de12d92da9fe30ff433d4955a6b639640bc80cd01723fc472282650aba255471e81431c82063c0ca81931c7e395c72680830cba0abc100880d0db603843938e55093a172c28f8e510bce45da4aac26502f2064472080dd265625527f8c06100e205e49838ff11b8a38f47268197032238fc720808301ba1e7472586ef25d14d6e20483ff080a394472a93459ca64cde1d186dea6570dfc1c583910726394472783011ca94c1e98381931c82050c98dcd0d1a794c1e6868d3d260e020c71f818f2633050c72053079a7a393413381790286392c7208213041e06547248e591c86395c06f85eb0072102c32e94cf0cf61e4c1c583910726172c7288e4f1caa155c28153039c924bd61098e4aa5d3084c72482f125b7)))) (q (q (ReplayFast.packedGroup 6 0x12da392c72526351fa624d8d3d0072029c21286d91ca6105c8b98e568e4b1b2c72d849b1a7a109413284e52792391c1439331262a1a543928e5108121f2a392c49b1a7a49ac24d8d3d00ea00ec74c8e4e89cb0994097849b1a7a109406783f70e4a1f2c72887e31caa17a427281c51c8e504c0de8e428f970e2c36b472589360a1a365c12f093634f4212815704de3954068895507ee107420c841f1ca2394c72b93bb010e1d1499693050db200e4721820d1c8a50949988dc11c991b160188307061e393c729838d12ad1a6612d86ae89373b046e18e590d8a396c09780690936395407a84250d96103c0688e430d3239642f58253260e41ac720855d037a4f7c2ac935304861bcc72387f104e63932362ce59025e01a424d8e5501ea1094365840f01a24c1c13e906b1c82029c13c827504f639147238e4d05e2370c72186c50d5649f437cc2af0df11b2e24d8e5501ea3964097906b1c8201a42128e510d961c9472d841301a209e413a827b1c8a391c726933126a61bcca0791468e4b394424d8e551cb217ac6e183ab1c391b2e07a8e59025e01a4212855f0ab6391472d827926c1126e34c80a7084a126c37c46c384ae0fec1c3855f1d061d8c99693530d95126e12b93071cb241ac720817d093639441fd83872a89126e8358e4102fa095c0328e590bde4c1c36183a71b2e4dbc37b87f11c9a392c6ea821d1cb6126c72146c3810e371472946b587f60e049e745979cb6107c6868e5683ab39242f79307083a105472d8e53041607340ea8e4327ce391a1dfc39300c2021c12d83f71aae19eca048033060e4a4a1b4d53b25d2393c6b4803b1ca6396497a8e490bde25ba0e4d3150e7e072400892a885af108498387ca850f34f4134c0dd1c82255472a8425268d08ee92b8e3e8407109403683691c8e1a6c37b86950e9e018409780d1278a09e413b8e491cb6393498385eb080a34c48bb82d7126907ee0c48d6d1c79055e07d8596814f00b40538e5102ae38fc0fd83f7080e10044668e5683f71ad47228d231cae029c72884250476255498387e91caa3924067851903f609bc13485011cb6391c2b282032a520efa11dc0a71ca2406471e86b51c8a348c72b81571c7e007c012823b02fa06247208e4d20d6146c6ce8d3d1cb60a1c3408e551bc239249bc9418850f146c067815d250508ee35a8e450d8639340538e511f5a1ad472282870056379411d8e468d87029c72890191c7a1ad472282af0e4a1b0c7d682870d6a203472247259a46395c0ab8e3f005a033c3928087119b394c26583ce8e4b1ad472290191c7a018c14386af26a61c9472d827523fe391a392c0a71ca20a1c2b282008d6b348c72b88cd04e2391c13c8e5b010a0a1c1358e49260e406471e806304ee39340c486b50eaa0efc9b78725019e10946c98e4105e20624284865b02660b821dfc1571c7e029c72884bb09960efc7294d93919a09c47238085050e09ac7249307203238f403182771c9a062435a875504f2396c0678d231cae055c71f80a71ca2146c82792831ca612ec1df48cd82ae38fc08d81190056364c46691611a7a029c72892f51af5364e6c98e5aa2c3029c9348e509b3b107c6ce504f882e6092466cd231cae406471e801f004a109472a841122c11fa600f8025084a034c4aa80d108223952361c02b010a4cda0abc0a71ca2406471e96250fd2396c3618e4d0cd623347248157084a0bba361c8cd0d863922466c7e91cb6406471e801f004a109413788cd0fd2396c80c8e3d014e394420f96249a47029c7288d0da032127471e46c382ae4c1c01586c3209e4cda361c0a71ca2406471e801f004a10949c94157a60e1fa472d8d231c8a406471e8183014e394414380ff005a033c13d82751c9a391c15e86c3209e055c20084bb079e394a3f4cd231c8a406471e8183014e3944143856508124c3c3f48e49260e4ec41578d0d1c991fa698780cf014e39446918e45203238f40c180ff084a09a41368e471c9a0af4157849d0fd24ec472b86d512aa4c4c72a954d02ad4c3e98790191c7a04cc9d8c0a71ca2102480c8e3d03060a1c0418d231c8a1594406530f814e394480c8e3d003e009421280d312aa034472a84112c49348e0158d23261e4c1c72493ad84d6082a987cd23261e406471e81830106029c72882872762396c72582171cb234f42ad93aca767104428c8500a763348c0159796a61f029c728802b08125e5c72d4d239a463962827d0191c7a020c0c180ff050e018c9874d23829a029c72890191c7a007c01284251a4609e4827939387ee0fec8b0cdb901a1413e80c80a7029a348c13c91610aae406471e81830106029c72882871c96085c9d68d3c9a4754ccb1385790c3a0472686c26d04e6392472393071bc91a666868e4489c739349a78e4683f7406471e801f004a109482780fb1c9a4f141578e44814f406471e8133203238f40318287005a029c1fb841b082a103c20e8e571ca6395472d818b010e255435a876903f60de41bf839f1c9e39642f4895683f7029c20d8e57203238f41fb818b081e39544aa8287082a394c04380630d6a1da49b78793083a396c05e80190aae0dc403e8d3d1cb20e4c2f4843909c2172a053c02d014e0dd20d4c1a9000e07ea053c37f203238f40168425276239349c980a7015e062c0be81831cae390471f906b0232) (q (ReplayFast.packedGroup 6 0x73401080bb016e02d424d8d3d014e082c2ab80312f960c1c7298e51100e3962005d0191c7a39340c4849b1a7a018401080d300061e7434a80a7084a461c72080c10571000e72690191c7a008405b80a7010a021c0058e471ca6000c72181cf115e393c0068695262a4b6c6c88e44801b008424d8d3d014e109409e82b90391000e13e849b03c2089401081011c820ae407c849b1a7a0214723800d000609f406986d30aae39642f7839300ea1a5434d873f0e9e1bdc3de86b10516167472d86010b9633fc4554101893634f480c92668183126c69e802101a64ba403a4023a03238f46dc80218046394401080c108363e7472b40c18046394424d8d3d0042406471e81891c9a040421281831c7e022c037818b1cae07ac08940218212395408080231ca200840608e4504ae126c69e930703aa393c01d838f0cf63684043927283ab07ec723808d0202008c728806f004203047228257093634f49838061084a0c1c0ea86af010e394c20a80d104ea396c10185571b420dfc36f4203818239148a9883683ab008c72881d506ea075408080231ca200840608e45260e1054729808706f2155c1018dd31c9907ee0848e550202008c72880210182391412b849b1a7a4c1c0308425010a07146f294290d5e155c9d0879326a204f4727830703aa4604a6883771ca6396c06785a30bda418c11c85c905a20b9472641d5893634f40848e5526a204f47278023073e394209ec03b071e3c2a084c1010046394403780210182391412b849b1a7a4c1c0308425081e042472c812f01a209d47238085027a1abc6f293510aae11d42818e4e827b04240118e5100de103c2128e59025e034413d81fb1c99042609e80231ca209c40848e531cb6008c728840f084a01bc09e828503aa4d3c72385a3018239140e281010042095c05393310daa1b6c99987510e4e08e42e385e708c20f441de84bb029e08ea142c1091ca6021c0118e51081e040403780210182391412b9307084a0a146f2820309c50a160118e51027a09c62ab94a48407040401080c11c8a095c98380a7084a1be440641d59c9a103c212818d02fe395c72081370dca14743888506827b008c1d18e508213008c7288d69018255840118de88203406471e83f700463944037849b1a7a10949ad8e5b0202395c1fe84031caa394c1d1931d2302050c2e893691c8104069ad8e5b203238f405780231ca20084983849b2a76393c0808e5507461e4421d94148203126c69e80af0046394401080c11c8a0fe41c78e5305ae35a2011c0a7084a040405781390045040624d8d3d00424c1c0608e4504ae3eb43e58e58804700840608e4504ae126c69e93071c7a008c2ab8e590f96101c72b87910202240c72a40239c7a00840608e4504ae4c1c0118e5b0aca102441b81331019008e71e81011caa00840608e4504ae126c69e827d084a3964209855f071620dc40388051ca6395c3c8851d0046391c99893150d2a11d472783a907ca117a011d5cf2616008c48d93ab2d79040601080c11c8a095c24d8d3d260e0e241fd8fad0dad0306010827d093634f409e82791cb6042472a80c11af63942060c0c1027a09e472d80210212395413b8e4d04e2391c1299307093634f472c839304060824721918103a9030609e82791cb600840848e550bda0ffc1388e47010a09dc7268253018201b4983849b1a7a029c212837f0406390c0e68e5f1ca239641428e5706d2155c09c8e3d03120402142c49b1a7a0184053818d1fe21e74019875f0d89080e04280610072090c0df80750d2a1a6c9ac86f7046a4e1c1b98285059e16d43ce4109827a09c472382791cb60084983849b1a7a39642f58d911c8604241b985a30de6394c9a8923d08ea393a0eac1cd0042126c69e813d04e2391c13c8e5b04a6033c060806d014e394c2d1820308ea393c02d8031060e39441c5855b041231ca09ec06d084a04f472a931d1ca60dc40ea8e5086e304f472a806d084a103c1b841d5827a3954036842503aa395c20883719a1e03420eac13d1caa01b472c8021093634f4212812f01a2104c72d855b04b63e74403413d80da008413e84251cb204bc068837103aa394409e859686e3126c69e8e5900424c1c053842509ca39442ba841b082a396c72b8e53040e04e41b883be89cb155c1fb849b1a7a0e4c01085ef084a04f472d841f0832395c72993bb265a1d8c74187f90a1606e4720437384aa38aa1b8c18b1c790a1e01d838f12dd00860108e4884d30f94230426587123c2a010c0211cb107268c38e4080434c6c010812f084a15742af8e5b1ca209bc9ca4021893634f4010806b00da01bc71e82691c8a39441c58265114a0abc7268e4b0432390c01c80750d2a07241438e5a84cb0084132806f00da15f4728806b1c7a0a1e9d3962484cb126c69e806d1c8a01bc7288269014e109472682630f960fec8c38e55268e3902010c6cb1cb604bc24d8d3d084a1c940108e450afa099427293c901a2391c143826d010a4cc4726935306e2406471e8189055e4d6c9a24371893634f41c88e4f2a764d6ca128e5680431c943658e5b025e126c69e8425278a0084728820d1c8609a43f4402187ee09ac09780a7084a1f8c1b983711caa233401980212525233624d8d3d04d604bc21287e31caa0e4c2f489551e161a6c34e87bd0ed2167421c864b0a16) (ReplayFast.packedGroup 6 0x11acb59863d06c61dac3bb8d0f0945164e5278a65159e0b442c98ac3159e18dc6ab8a7906c628dc099982b28f209f440894850bf9164e2ab8d6d150e355c53c8593159a12ac54b846b2d9d164e56782d114f2179c43688710c9618bc99e925507c219442058abb0fee164c39987ef270a06ac0d3825b28dd35b66b68d749af73a245664d759aea2b347448d232bfa113c4378873036e06d47bf867324de17fa6bacd232bfa35d4aaf97f3250135d66918ac32bfa06946ab8a7914ca0d8c31e8a372bb204cca3c872d05e935b6691844f10de21cc2fd93910b9e53126abc4af159a3a24691845510de21cc9c896b72989352e13c822885ef0b4417b4d239a4634f6566862527f934e69c78a649a47136443788730a3212ac2578a9714f2348cbea85fb159e16bc69c876b2afe4a94acf8aba9a7318e48ec4d2389562a5c23584af14f2146426c8ac3259e1de43b696b3150e17ec28c886f10e6348c30184f309f23dfc698c0ed0781348e2fd841f2739343e0998a368deb038c37a4d0d8c4e4b1a67fc4f32bf133f61a6835300aa0fc24aac54328ea255241cc8391bf533b68428fcf02863822675c6d50d424fc2660c6270c52311263bc535047931d62d9959329691f4e3e985f098e760543014c6989221c924f6c08526b9274e28f93008de31bc469c8e6092e303dc0dc496fb05a0c424b1c133056d016602c8491254604aa4aac297054d24d6b069550919b417c7d281431bad22be13b820a91570b2cb4541c5838a3fba3c4c3b50f11229610685fc8f131e242d34877859219d242fc2990fc115162a285f0901b0fec21b480780820c9c79c80948fd318ac3f286590f4e1c143f447fb83ce1e8c37e87e9b046150a2cec0670b391f8e5328a4f0fb70b449b247cbafe205da2b9c57313a64bbc14e46f58dea1fc23c9c12909225a0a3c8c5d10af91d56292863d0c29152614b85488e9f191c27b85d70cd91c9e19d8554882b105c20a472580b256c41a946f1812234e47cd82491f551aae04882451d61199618883748ba309dc85f43bd805600bcb57900706a50bfe53a81fd94da0c9453740ff80b21bc2007c4af0c8a155c28588fd29a64d04025807d0cae12ac05d80bd01a603cc26e821d042e56c478285212ce60dd401580ff021e0434296857d0de20fd4a6393a70c0608f415f865b0cca003c35582ff03fa1c941de893d1a960f642e843bd877a0924122905528c20bc457847258d8624f4124824521911b0e1ec83d723f907f6392824526621b549a986a10de61b0c9f881fd21d91b0e84b86c321251c968bc86c322e90bfe03282ff233646648c89155205e0feca0542ff85fe464c81891a721ba467c131838d07f627b217fc04101020bfc1eb80950d461a7c9a9942726624312355c6ab222e42e488a950922151aae392893d0d5644ac1eb912e8e4b092412290b68d5724f46a5901710ee4172007c0c1001e44648338d4b2261003e392800f209643fc85191f90d5645f2392d0331f7e465c3fd915c801f019412b8725211e3e5c83690090312003a392cd4b21e247c49029043008e0f641fd952a8ccb1c94393874f0cca3b8c76480c11a963a323a7ce811ce23a3c7528ea10d563a7a393ce971d8a39dc76d8e870d563ad2332c0650e4e3abc4b88e851d22398c76381bf008e05f433247278d863a6c7458e7b1dbe1aac75c47259dd23a9c7728eeb0d863b0a37cc0550de11b9632386708daf4c7c33846cb84be098c82e46c9970206bc5b446c585960b6c5f246ab81c60bc415e86aa8d63098c95f46af88064f72332c0870cc91a66116969e8d0716a4a2882c08ba342941eb8e8a8b970c441bc45c989be53d22dad7c319d500360068d750b6a164c2c68cec8b6b35d42da8cf68b8f13d4bca45b58a7235d467e459d92c6102434145978082035c9d781528a3b068438844e5862e0f32271c28d302d126ebe096451f6252acb554457a4ee4b34ad9443b868e124a212d1bf22ce0af481d441586120f3a1edc08f00da09e4af643bf811e105ca0b43bd877a091412390d907b2437a1dec3bd049245541ec915a877b432c1ec90d0818303047648e9d04863af21b8cfc91e9e0504701436986d248e42f591ae86d317a42f691b285af138466042cf83365c0215cc62b1e990a867ff8e3b02823dea145c08104aa091497c4285876a0f6ca2f427195861624565426584ba379211dc6110a460d1482682a1092508e609982b0840708b4b4441fb8636217a0f5c3a9092507560d0850683935cfc01841a984f6506a089c0e30d31042602593c082030ff406d83d5097a054c36493170eaa1a941dc800901290306060915d048e438a060c249048a434a053c1992fd501ce13790ee80470f9c8ac801d2bc1008607293be801b31a463a8c7718fd002e1f494328007406471e849b1a7a4c64001802101ee392412c8e4d04b6396c80c8e3d0016394424e8d9d1cad002e00182551c8e096c72d825708ae3912001c021016e000c00590e50571002e80c8e3d09361e42001c003004202ec21282e48007406471e8021093634f400187db1c91000e01080d3093634f403090191c7a39340c480030d5e4d4c3ce8695017a0034727800b1c8a0abc40681a90046155c03982651d323942005d0191c7a39340c4849b1a7a018401080d300061e7434a800d1c9e002c01980391c86))) (q (ReplayFast.packedGroup 6 0x168e90492010b4645c2787cf0f23c53cb6910849d1fe93c3e8e9849d1f9931ee5e7859117112ade63d8cf52b823402542c08b2ad50bfe17f8a93063e2a1254fd697156e2a7a785cf0b1da6039c75f4f0b81b2036c8c64e9384863a4a773c66d05dd0e8618383a1017a0dd2764ceef243a0f5c906409787f20f5421a937d012d3b0e0428081010e3ada760d24b09253ae617e8eb89d7b3e5c7ed82f11f7d3ae60338409265d3ace7598fe708063faa759c40708023fca757c46f17e53a9e23f847d00613a865b18c3105962f3a6e1c61d1b853a7e33785089d3b0c2419d83c888730ffc2f684389d3710bc2fa85af2bf23a4626c925a8c9f58ac3274e8faf3a38e2412c8251bf53a3603a8abb006e000a744c41907913a1e073838d1dcd3a1604193289d0306f47374e7b817203342324ab789d22ada739c18103163e5a731c1e721ad12fe25f80029cbf19bcbc286709cb703ec2324e59810a020475a4e5781ba03547434e558c4e1962729c61b0c3e15ea725ce4b2a5939462c3852528fd393e384945a9c9b18f4a4d4e4b83c2435a724d45728b9391e16597089bab04946ea4e45aa4e4c843434e4391c22e2a720c41308c938fe00b94369c7b4b0c71dc7970e5606bc96a81c70a2107fe0ff82f49c57064c36b4e1d85a24b1a6f4c63325c93796977829d1d6537861bf80749bab53c4a2e4dd385aa0b445124dc5afba29526e1c11d0e693706ae497569b733cb41748f969b43368483985eb216136862f785e920ed3676314862b14b5365e7a39079027e3f0212fc26304be4432571d77505490a9ea2b82a6938327045714d9385a224aa6c8c61b0c424fd26bdc11526bd35d623784e9093d35b616d93649aaf0b6c96b4d3d8c7219045b34d3989b610ac1424d23af8633622c9c0f90b25343e13192da959f18e4b0d48ad870e22b235cc3ff0d7129e60158a78946f28dc3884acd830a4dc2565c3931e612b0e2ba928a80e703ec0394abb806a541a558c41929ad2a961d788fc832f02047394161832e058254bc62929112a1e322857a94f30064bdb4a658c724ab2527c62b2e6528dea7d972c93db037c36c498f98b6138462843018dbe0c041f848e79a8e08a2312c6250c562aa2167c4cb059d21ce02b92dc90e3095c737418980c606249b74269881a09a2437c0d92536024a436c18d0cba51c23f9c6170c3e172a3f7c129024e1cd23f1c44906760fb23a5d4bd0ba21c42387c14b1a7916563a5923e82971654543814b15621fbc2178acb08421f8c54b862914ca180c13e88c509c21c3c56747ef8fc62a5c314814b1562582453247e38fc612b453c47e382962ac453281af0b2a2a1cbc9879f0e660bd452782cb146d165653285951576189c9618709149e28dc3ccc2cb0a8916560a58ab114ca1e642568a970c5206bc2ca9249159d1e6643788730f32052c2584799868a4ed42a6861d0a62124c7dd95ca8b1b04cc2c644fb89f64f923bfc6452a5a083ca73470f82965bec5584653829a13522caca6502962ac452789430fc5163616d8299128d119e0d785108297052c2c68acf09e62a942379483159a13642558a37152e1904099862908cd1636a418acd029613642558a3714ca239c54b45458532516a2a0c63905a24e143cc866288cf5bd425042f7ac6a203a0e5d3f90c99052e0a58d7b0396052c56784ab095e2a5c53c846b05ee5b3c54342f794ca56842c68acb14f20bdc4c78abb0b221cba1a4c2d12b8d0bde31c8a4f131e0b4414083490b6e0bdc561802d072b1914296952d2cf259ca1a4c66108ce17d217bc86f10e616bc2db8ac30c8a52c4296952d066a0d242bd81cd0061072e0e58a970b1a2b2c2548a7902962b3c2558acd0b2a4dca0e5c98f0b1a2b2c210852114ca0a040a58acf034a18a417b8a4e82971634565886d10de21cc0a58acd095e12acaaf97f314f22a5c164862908d60e542a08a87087e05e451b8a65149e19040998299056a1c24387870b0e2a1f843bf872d248e072c25192ab05e609541af828113d91506b5987750e662994b42898e872b15140a58acd09562a5c2578a790b1a2b2c29086530e9e15045618a870b165acc18f87710e920e52329c14b159a5fcc4378873298915160a58acd095e29e4bf9858d159621bc4398421085a148454394c50a835a84138c17307e1052e13884210a4218cc2a0814b034a163456585ef1a71052e2548a97034a108432987ed0fd61fd43b687770d7628dc0998f0f02960d6403894d92549150613884210a4218cc0d2864b0b1a2b2c53c9695096a10b4ad28a870fda1fac3fa87a30eee1aec51b8133028e052c08f8389071e128c234860f092615041a28aba84e328dc2c687ef0b5e49343f587770c6a04cc1388f0f09462a5c30786130952510c53c9695059258543728ac284e31fbc2d781330b1a2b2c92687eb0e0e1fcc34683590a8a17c416486690b1e09c41588abb03ee539a3f7c58d159619cca5d8ac329721fac38382c928b60a645274593882606a22a2cacb2abe19c433986e5159a18b42d782710a8916366918593297a2b0c6b68a871aae29e43f78a9709562b342c6831b06422aec2a686330a46185cb5c96128b1b1fbc54b84ab159a164c532924f0fe61d2469194bd1586355c53c858d0c660e5421085210c06069413e938e8fdf348c2c994bd158635b45438d5714f2) (q (ReplayFast.packedGroup 6 0x5492547ed8f861eba2c7d5f515dd11b627989b52ed2134a0a5c58f1982052c4eb8bd50ffa4d24624822d248e2c1a0a5c46d096a163c66087f50fda11ac731814a8fdb005441689e113025f54293846b052e56e44ef464da59657d231acb0b0d5a29ca2c4cfa105a511b631a84b10c9a190c23684f30ce20b242c7858914f60a5c4bb870910a11626326846d0fda163c40c8cc10b111fde11686828b13190c27986710592162423594350a7e435c52b93fb1301162627997f319fe11ac2d7946509e64b0ca2994350faa108418d85890fee5c1a40cc64309e619c41648c6d17b6277414082f30e5a1c2c40c47ed9982206c42587ed189521462a28b12909711b4660884b09b213cc961879710a230d492d8c4290a3330440d8803257a2144aee8bd290a3206c236884b09e613646608803257a4b0c3cb95dd08ce30e2425c81b0c9a163c660955f0592212c3fe87070a8a2c1a425d55f0592200c95e92c30e1257742a28b04903719342c7846d198231b461d92c30f2e206c26c84f324b6317240dc7fd0e0e557c16488198a8a2c32326c58f19821fac40c8c4d17c62c5416589e518fa11ac293822d0c992066b9487ea8fff16bc43b47f78bbe0f0cb81816507dd1fb6aed8c3c8ca30a044ee458f9706330440192b315b22904afa89b288db11b45be8c4517aa29bc4eb8b072bea1bec9a49247045a3122236c4b50b1e33043f687f50ca211b40a58e63002a11b441697d513be1fdc4cd47558e0a1d523fbc2972939052e00a88552faa29dc51482992942052a3facbdb14ea2c3414b82cb18d51fb600a88bd17062dfc52097d508da2e143fe85252c222b62153c46d024a0a9cb1947eba90631ba32fcb89280a2b62328ca711cc627622c7c58f0c6b2df46258c4517aa29bc4eb828103ce1a3c583458f9982163c32886351982197c3f58bd714e22c24165972313b21bf4140929c8fd71fac6ea8a568fd758bc29f90d713024fec1658a288cbf314c6ea8a748ca32dfc23687e70ee658cc520458f8b1e330432f86508d1f0b2c9ab465f8cbe31b44f187d914f5197e32f868f1386295c3ecc1e70fd11a3eb3489812d8a28a44cd95cd1621197e5ed89dd14ea1f6414b85af25760b2463546519482049432c870528e62b62327d42d18f9193614c82c12e3a1c5a31acc571baa29ea2c7c635198219343288ab70b1e520c3274651998218d4a878be318fa193e58a8299059650b44f2464da90231ba31accc10c6a2e0a2c7cbe10b1e2f8a31acb871e7e2e22317ce530afa106c3324611876a45ea2c4c0150c8e52ec3a786710b5e09ecad694c48a5700acb6b43c7a436485425e9046864f3174585965d13b50b4e279866c85375b24b8787d483f71a3c28b41cb8c8e1b9433682c90b5e0b0430885a8834703ec9e241318a525602064c2fd064d031e09982952cc5031625d83c6816f18ac40140a5814605da00ac0a5002a247c42880c7122a04c4b62888e815b0a5431d82d52b66203c40893390dfa1c2cb93401583960aec00a40a5802a01be32582ba80db06bc28a406ba41244cc2af91fa80d30b2c8a8924680bf45640bb401f8b621c3a00ac0b700de01ac034801f002a017c241812b1b5a3c4c28d948310f204947838f4b093a3d4202fc0ad06fe0294062806f00da01ac034801f002a032402f8857025620646d681a5268e0dc492787ed0fee1bf439982f5112a51cc09982d302463f146be8fa507f61ac202fc05f0159032605680b71266017e254805e815b214405680b7123e544c08f81310c6651ec14a888e815b02dc48f8131014a069444788510c6a19443f686fd00da01a414a82a3015a4e3a063c4ab00bd02de05280c7018a02dc036806b00d2525c17680c9095e068c295881b037206bc4668839055e3e2a064c0c7018a525c17680a5292e01bc0368131111e248c16a81fb0cae1914aa9891a814b222406480a500da01a411381e129de212a0fdc06d00d6602a064c1fb11c50296052890d01922414a7d88fb0b1218f414d81a31a0e242432687ed0eda364214dc8e3014a2434064890529f623ec0fd88e300de01a431788f90a4a193c14d83b08c9f18bc47c80c9120a493c3fa879b0c661624052890d00da01a4210925d0a1e078426c82250bf24d54339462f91c6493c3f6876d0dfa1624475855503c2193c425458980be032448280a5121a53ec47d88e300de01a422a8d07076224242c288f92ae25bb42fd88eb11d2187429194c70b5e1dc447f87c70b4e0ed447884f3099d032647180c903f724240e5c4af00bd03263ff88fb014a243432380c900de01b4034857d29ce15fc2d788f90a4618cc92e950103950326037806d0b1e539c47c40a5814a07ec68389090c5e19443f592510cbe07ec68389090b1223ec0fd85e70cb6032406385e12ffd16262f3865b0192031c03585570b6e16242f18f97093a40027cbc06f245d23ae18d833f254a23aa32fd5910cbe16bcbff88fa9b23238c22a806f00d212a4475846b109604941d8831b091107ee48280a503f6341e25788e283f7238c22a806f00d2242425483b103f623aa052c1a309c214ac05249198ef650c2456c8ad1c6e24649134c6b98d650b44ee427384e63642456cd07115a38a25bdcf9716f610bc5c34f97885610c45c84f7b85320a5c5184f4dadbe0bca79ccd5f264e557a798d6d50949) (ReplayFast.packedGroup 6 0x48da5dfce2b0ce111f60998ebc865b2f142c28bbe863314cc1b7832d08fa0c6279fc29930213c4e2798f078e9e52ec2ec88e89dcf04ccbde4ed18822104c7734ae9852a2ba2766c33f0aa93b0619c83f4820346ec8dc91bd206a04047654ea78c3a187c30b811d1cbf067c0ce86709bab37ec83c81451e8d2dce2258dd4936326c45b944d78576239a0afc47f09fa057c26b42d789d20b5a723c22b0452177413c85fc97e32fc41658b949c8713d44754e418426180271ed36715cd37a62be95d5099e1864b354dd5865a0dbc1d84dc39b86271a436c40b10d9370e5b6820317f5370602b80309b2316bcad74877add621da582c34516091d063a0952f1c320e347124d7daf4a380c1c591ce82b724240ad84f30dad0ae60a682b89a9704bc51b4c6b8a9631aa6a4c0bd0521109e94c84270cd90cd619a854c9a8f14b4a7383072ce534c614798129a0f116c3014b05919e15540938b04998307cc0f8803098ff4f5cbf6855088c702ec0678462857f0afc7204c73980229ac5bcd45916f131be27a8520960b4ed4097854d0c3a185c5824c6da53217ea635c48d0c4531861a5888e98bb04bc447830d0a99315e26d8ce098a7114c22080d0989b4ac4bbd4c45882217ea621c0b92d8530f623b862288b3111422c80d09877443c4074c39a9960ec261ac507033613525bfcfc90286380a5b4cf8101a11be61f686f907e12c566989576960b21cc2494ab780b65ab249cc1a101a124ce9b3921f270922f60a689388d1f4b0c936880f0d1d1fde2ec85d701a1005609380148f230a04bfb474b89d2263a364c133128d1b1609984e90e511a3e2f586608cbf197c577865f0d8a2da232fce430596238458b41db83b6090231ac627289d052e7ef8014813b052c04e865f0c8612ac45e86c90c6a11dca2a84fb150a23ac4f086d70fee1a3c2e687110f221d2cbfa47f794ae2f4c5ef89c3052e079c11691410a8e1ba43e2951b07ae372a347c6c909561a3c2d792bb0c020b9405d845e8d1f190c34789db18be2c2c7bd8c610a4a1d5616587f68c6b1b2431384ab126618d45eb8a5717ba2bbc4e1846f052e1d54afa46358c8612ac34789db18be3144292846f0c6924cea5e89330e211b2631384ab0d922da24f0c64309c627843014a8589fa557c0cc880891e3140436b46538766194a340c68111e1278e86b8b8893c3114c44a47eb845a5c3232fc7eb0cbe2784731948314f92786a4189e493bf53ac33749dd8c8e1cd431149d9845a372a4d9c11d087600c2499c1a1124759fc172491fa4a61b5a48ad2810ce50f4e48a891f07aa0f4c766491fa3860f6476849159da6475c1eb91c492135f3492b84f90ce1231e33896930cdd22aeb958c508ca3136ca484327a90631fa04ec651013a295c4e181e721ae2da204ec8c70ca202741938c630c4e5bea347c6271c790c9e32888c7013a242431388ab064e136448a828103ce1a3c4628b0a864f189c455955f05925a2c193491593b61dbc4cd490d9f2a0d42455ca73115628a2484c6270d932e043649248918f0274255814a8ca32f6c6368b83161a0b2c2a2870b0e5a1942063c641018d22f65c18bdb18ba2c343b7c2cb035e1dbc2a248b7852e391a33ad26125fe19d242ac6d7014e19c2212c22704d6088a04ec09d096d105611388b7044509ae079807c813b052c3f5890d09ee13cc27c809d023e049c0948425121209ac0068dc10c8e5f7c3f7866f01a216bc55b88550afe199436f8293295a0a9438087c72e1a5d54a88841490ab081c3fa857288f760b4332426b8296027408f84251212243427984f9024e495c09c812909ee0aec8df8fcd2076018cbb3810508f602ecbef807d026e381c8e9885523ce102445e86d304d6459c8c780df281522f6c0591270eae2c3a42ac26f1a9511ee416908305e2463c88981431c0d109609788bd1242215414b8de8882b26cc46389e4813b243415d8d5f013a191c006851b1229027648482bb121a10546af866f013a5f7c13c8275001a602c8b38ad9162208b44cd441581160234097842511790276484866f0296243415d8d5f09f213cc27b882d01a2245400684150c3a11ec23c87cb2ce602741038030882b03442498f952a761054b5a894b123e15cc00c94ad3001247e1119113044d24567a98fcd027e420a484c2bb121a13e42e882e501762422486c14b121a1b943388673001a505430c82bb23c6474c24e8fcd28724c9426e9287019603340da849302ee4c8c474490d921a05c429088fd122a191c15d9327001a246e8418e0702863f3248ac14b121a05c429088fd091e049c336807304f60aec11485731a8d243615d9327121a064c05394d31b59243615d975d05c9242613697528ca319441794015802a3b02482c015150923fe00a8ea691f700546e14873802a21ca47cc0151cbd1fbe00a87ee8b2700542c948f1802a31ca475c01527a51e4e00a8792877f00541df43bd802a0ef2474c01529891cd600a873491c7005498e430d802a0c320abc01502ad06a600a81a8839300540e44895802a3522447c0151f61222600a973690f30054c074877802a5e2a42bc0151efd126e00a849a887f005421f443d802a10f2428c0152831212e00a941c8f0300543c0482d802a3df240dc0151f211a0600a86809033005494440d1802a0342221c015088500c600a80308feb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac00c81f48053030c014837d025e02344b089211aea419c4b550b58c565eb283acda1215e42d42f69074a57f0cfc447854ca28f451cafc4fd589b621aa3f1c4490fc60cd47ea81732e0e4a3429052b99ad25294bac83eca56b14a443552b18b7e59d2956d6452a2a0cd401852ab8b7e1c3a954c52928914a7695a945c914f229cbd35157848e455a287c4e10a1d4a6e314862b14dd462e314862b1531143e287918b2b213186630888ea5231364bb88a9ea51706bc53052898f96124a8c8c6290c562a4a79ec44f298518d6a15938a8c1f50d43078634897f000c25f82491e793e260948f888f5b079c3d64cd3a50e4644669528186462a023d6c5870f59165619085951ca149f65688583158d49ceabb926b869a1d024aac52512a930ee61d8acea4d3279c0f38a7ea4cf11ac31e8a96a4bb079c50643018dbe0c041f94cd388ee334a92ac4430969015e02b81f4a49f4ae4387524d802e00a41a99772a497032c06685e4a47f03dc4825237814255ca5ded38d15751f4e2d991850fa62ef4407512d877e44b2918d1f90aca44c2917c27d2aed2ba614b8ae8a43b13a48f3460b94b6182c4e3521b9a524a9a904ca6b146e298a18bc419062d2f163208bc496d3022c5b449b38f2626ca238c12708e1041e031810690db099c436459d8706167239cc0e50e7147fe22a85208b2f05ec2cb51fd876a1c3a8fdc7c30b51479e237886aa3b360b4a6651c3911e154218ec66d063a14828dcc4191059025e06d80969f1f05047c751b388d60aaa8d7c01711d5223e30e888f0925469e6a39666a323067c404518f824a2e5a8c3c65f06c626c28c0c0b92dc145de2b591758e820ec404e48ad8a564bba33ad261047e4bfc33a80cb115945ce2e695eea2cf08b482dd42d293e5122029c053246123ee30f88fa9f47190431e8b5a9ba3416c7d181431ba1458607d845ea2bb17ac125515ba6fe1e628aacc530c05454e2d89448a2a31de42515147afe6177a899c0b500f91eb61b187aca25f189c9485085a10a33d2896c4190cd9445ea7c950ca22b0ed47f35007841622bc8034e5d8006350c0a08e5ca21f146c5df510b859626fa877d26125fe19ba873c2e513bd43960c986709f130d048554f1f8532526a6d5c4fd2f290a7e14f8f1f1b5605047c44d81827e3602797c4bf1e5d41ce2db96c8977b10843d1432d977a0cb26a0c1af2e29244e83989131a81438e0d78d0ca1bf112c76050dd89c20be286cc8eb0c01434e0d781faa1970b549784f518e3e3d42862c6190925423e70a90c5211d432697188d0a18b050c7ed4fe38de205041194d899fc636241c28fea9a1304cc5b342e99a120ba46b750b1a82a52942fd4f7ba1623dea0e2c55f038942e6bed85fca16f520c6a24d07a822086c68350b1a162382c1c591e8a1630e441c18e0ca14b0eb41134b6ba14a0b6c16a8b6aa14b2b6c1688af0a10b2f041168a18a06b03d447341018dc23f0481a81050201385e90491fb0716385a3d6c5250ace1eb42a15077a6f24cd2831c55d0ab644b282ed06320ba47a41c691f4a0c747e48319204a0e72eec60c82cb1699348e05d80bd0bc50a2e203828a85af0b5c69148a7914e0e4ca8c8e26a0db3854902838923f12346468906baf020b4416a8adc844f08ac9d68226a0cf20fc11688dca0c70e048f8505d870e0e0c8f65055a90640ce6a288389f9714947e54d49819e35227e5c627267533be06580b90521169ebaa8cef0b4d16d6a4185b499a75a7426842d785ae136c6694d2385ae33822dac5b509b6348a1ddcfe507023fb2059c3bb016520964128fc09ebf0c8419189e89c57022404780b5018638aa74fc4bd1c6136e68578389214534266dc814525ed33b66768d8a92f325e46848f5e9bc700b41a943cb87965b749f242e985d2362a676cffb071e3f9233dd2bf0cf6035476942318462376c2ad8de298cf33b43ab88cc84631574118498fa37a3f2c1579124915b033c74f474b8e96263c26d8c66806f00dc01a80028e831d044564d7d9afa40ca3e9c5b30fa5413e1a2845c99d706f4675981ca08f12748ea50339c0e477c1c491d2a06304dca0a95f8a05f4c9c6af8670a03309bc2ef4f7fa3aa44a42af91e69edb35f47bf47a38f461f0ca5a8f6d2ea9405e04e8a7ea01352f42e6862ea00f09e43374eaf88d63aba7ffc4f329752c5658a88189feb132c0cd93108c230c943084ff383c2047c9074ff1827636b2447c129024e223a7f7c9c717fa2fe434c8b6c9f7f2db411689c6891312242514c4f813a313a244d76509110296992928709ba02e40c880a49f774c946af81910a413c4e1a285549aeb0d8c8be4d3da8ca3c4a155c62b055510e6073843892cb18cc69e43bd8c7235d2013c027077907360e68964862f187418b4f9181ca3e427d8c44f07e916962d28a3694f300b453c4c71813a31c219ac52f06691e4e23c973c88e3123c3c94107820e11c2358c0390d613eb60329376851703641454fabae6a256a7d0c64128f10d8601f83609f3b0e2c96946ab84fa1aaa1dec01b07793e6e07190e68043060401049658036259218bc317125d3e5e31596109f230604bad41318c7a04c27c0d25326493dfe8e491d30702477a7bed21b24560e1471c4f7ba3f238541c291f09ea353a42be405d8142017275ed7db044538ae23283ee8a8b0b6c2a24bc58266) (ReplayFast.packedGroup 6 0x10b41b0423984720ac41dd8ffa85630e0c1c38fe084733fb47f4838d1fb9075e099837f03ae19fcbac8379294a00b409d8cec83af3fb435984dd1ae6428c7b481451c5101be0eb84450a1e01bc22c898d047228d45318ac50c760b54347423988b207dc4c687e725861dcc384880f1fc6160c51c8a6715324a9c16a92c70c26121c158406f8a1e075c0fb806f159229ac51e8a9d14aa18fc3148d29056501be0eb84450a1e0b9c2ed924f00de22bc9618a3514c6203cad9406f888a493c287863700de28e4533918b219501be31b8445041e493c11c81d70bb601bc287821305ce22bc9788a4d2c8a082a526c0cb01761c9c25784630372244c6d081af2ed922be314906b1a6d01be28781d7088a01bc5348ac715aa2b44ab7956d1475143e0eb8445047201bc10788af158e2b541a98ad10e4e12a45458ab5085e143a525c33f238511665648ad30b062b02222c23908b212b41098239042e4eac52581d70bfa111413c85e49497180413c8d2b041607341d8498d8c4e4642457c4ad0471116603784592b7e2b1c0eb8ad50e1e16fc31b8a6925e20b5451d445980de2b1c0eb8ad50472084c1078ecd277a1c3cab78ab50b7e59da11cc1d700de08e453e969b2c1e0f84568423983ae084c1078239131a22bc5268458915f083c10981d70472263410b8f132c8a082c06780bb08c212ac2ed870f041622bc05d80cb019e06e41bd8a4b20ea0c442c58a57035e29ca4c6c1f7131a153c2aa86030a6212ac1a290cf041526364c6901714ae29dc51482d502660ac4348881714f526364c685871582298451982d506c604cc7d0881114f74aaca0f498d946a2b2453182d502660ac4348881726ca12ac557423983ae084c0fb898d149a116453d8a351592298c16a85fd0b5e56cc408870b047129ee556858715822984519919114f52ab680b8a5714ee373c5148a7b85aa4bcc3874a4d949a29dc2c18a74949b16442c58ab888b32af422c8a7a931b083c2aa820f004e082c13c82130bfa083c0eb8027041609e406788af0e1e085c2a7852f06ee292c01388af041609e438786d3131a162c53f89811482197c8f5498d959226344d891eb1499292e5698a3914ce2b1453d85bf05aa385a0ebc2bb041e075c32197e9200d14ae97a82e483af196c03781d706a614ac5198a6115722af42c59017095e2ab43b78a4a8a57116480b84af0a56160c51c8a671566164e3b78a508a5728d45318aaf0ede293222cc5910b0e2b121a9d27d157d075e097806f0426085c0eb95772756027427186030bfa082c629801b005e34acb07864325ea4bbc0ec92e90622161c9458aac8623298c0d78aae83b312341a941d7825e084c10b81d9115e116415d81d7005e006c13b86430956440c9778311095e60044af852b2bf202743a0846d0b2606645b4445983b222bc0eb812f042e0aec321831108b130f60998d132491116613b8459013a46a43a096eb05c91166015801b04ee12b40e6812b076211648ac80a683b31c3c037910903b2557c3398ac7157e2a2c55a85af04f214a4105802f1d723f545548fa918793f562378fd483b3442409781d9057530f654d98272d51076632d82170c864aec803827903ae07649778d2b187a405c25681cd0a560ec427e8458987b0dfc25891a9187a4b4c3a051098426085c15d955f220712ac25781370a3249cc04e4fe394c228cca9b8abc9e5f3f8c25fc4bf1e5d36e66dc910307160e1c6db5103a13e0e4c6d945e98bd210da87ed48316c5438625d84fe9daf476c1ea8ed6864f29ec1934c63ab563dc2625c29505aa5c225f0c2db0d912e1e0d792d8838f190cb9181250df61c1ca2d846b038e031a53dca7b170d2c4e09295551c7529ee53d8c6316261dbc5f04a7b97c22c4c1658a7b052e12ac76f8c4a9287250c3ed468385b61a0a721c22d29823dc26f4c20305b655626e7c6270c5629d24f6d10921fa373c88189ed21c11b1e30c84ab26f21b1c23c84770c42187424684ad2ce619942bc82792b8a4c046f485e10cae084c3014de9a5ea027478087408d8f1234a5844cb802e44ca1e6d597079a5954301959709964c7436385051c8648fc10683c9083237a26dccdb91b7548fe98e96552c5217ea721d6550a9e531c2fd46c79c86153cacb808f2d7e1b1a721d5970c3a5af426846c789a211fc66044cbacaa023c30185fb27221064a63854d0a9e1b1c02d8e43099648fc2904e439c8613440f888fea63f101c983531dab2e3ae61e496bd083219ca130c08504c23ae276fc9771c9d38163b789bc9c031fbc24946c38d86508476f4d959c02381425e8d94a63711641d84c6d98da0ec298cd4d127fe17ea974d2e907060e446d9531786760f821efc09107bd3e66270846b159e5d2c40788150eda1e6c7cc92e2a623079c51d447b88f60dd2987c62b2ac94c1e06f82571f394bde1c5859a901b0e0440640e781ce1d9c1e8804883a314ac0e852f583260654aaf506fa6f2348cac185e286230c442134fb7a5761744afc4df3a0de3edc0a18df2a5d3424c1c58db09c1b0e4c1c38e0ca5cb17e444452dda99a578296dd37926014b4e94b979e9bc700646f152cf8c86443a966c0bb01720b94b9252cba6f2566a867c0bb219d419e13692ba9f273ca46db81411f2519fe1bd8379017a19fa75ec4132bf135d64e581af14152586be78ebc811b)) (q (ReplayFast.packedGroup 6 0x449c1bf802b20263cdc081817b224a143404a932722350256041863128164444bec910c80eb0eb4027842504365d4a01ec69d1575008603881a5028a3cdc26e88cc800302e404b80011d4603a469b4001807a449404b905f1bd2448c28683fd1f9e034c0408075086a1d843af87650d421b347c88095000200fc01a80212176375c10d911104fe026204bc10f1e6e03c46eb8097028203f47d2410f807a44940b19013030e025c05c80bb017a1e04751808101e2375c01a80f7222237a4891803d224a0ff47e7867b04b2095488d8273221903f608a938281270f64b978d2480f70e9c88f403d826a00f488e809700f6417c0bf861f0c363f3c6f4912301a602e407980e922223a8c02083d91a4a043c35286a70d521b3437b87690d7244a49d3911b05e209640d982890852045c8238742807b025c03d905f02fe3f3c6f4912301a6073c6eb80f301d2444475180812a760eb488f806707f603f479b803d021e024c34f81610f3a446c12d93a7225105fe0bf817d223635ec7d241cf80e204d633c807b812e187c30d80bd017203c46eb807b223a045c7d28141266a146c79b8491292e12ca03dc0b9017602f43c08ea301e2375c05a8851222201ec124824521765f3c886407b9bd2448c1ec807a821f025c30d8621017609149fa910c81fb043c1b0407580ea37a489183d1061d025e6f4912301a603f488f81cf1d46025c0799111026a44741ec8041224e17bc40687610d420a1a09ac097075a03cc8888fcf1bd2448c89385ef0c060c9a04bc1cf1d4637a489180fd223e0fec03a80bd017602d46eb813520be2144888809707a201d40e78ea31bd2448c187c3d522420f644e2911c826b069409a428781a602520e7c07501d203ac09a416185e223947cd4135a0be373c6eb40fd81fa073c75140fd817a01d4893953b223a3f3c6f4912301a60f6407e911101ee03cc82f8dd702c20a1c89481351ad25bc4890866712ae179c93a428787fe17a209ad11d1bd2448c1ec809100ea3f3c06980b90ad60c5489083ef07f210d42858c43252e525c25d84c92906404ca648b210b2e04d47d24161a0be1d843508c291b4103f603a953b223a37a489183d9012202f48938fcf04fa17bc0b083a71bae03f404b851b25060a1c1ff9121225235a4263856a82c304dc33283270ae2180204bcfcf1bd2448c0699127157617bc9d1407580ea37a489191250a1a417c07880f7045101ee7e78bbd0fa101d68928075223e073c751807b20be03c40b08097224105860788dd7006a37a489183fd1f9e51ac6f49123017a0f441ec967b223901ee04080671bd2448c7e7807b0e7210e46eb80f3061e444203dc3a11bd2448c1fe84391bae03cc8888255221a01ec3b087510d421bac890830307aa1abc1dc849d202612ec0b08fa48dd737a489180bb19da549c37590ba99db0f441ec911d06123a2221cc071034a02e468943a1a2520e8488880f720be03cc6eb80b9093a33b47d243a18102019c6f4912307fa3f3c069825b08721d7c3ce8e8503163ae2187c5ef224d073e07680e9045101d66f49123224a0ff403a83a122420c3c0e78ea301d203b46eb911104b601ec89487631d124d441f48fe2839f44946f4912307fa073c354876900f6444407b80f30cf3417c83a8dd6839f449403a83a122420c3c05a8e831bae03cc078911120be096c12a9129221a3a241e8929f2a4e19e485d8f372cb6073c6e04e839bd2448c1fe8e83222203dc82f90759852051479b4e839f9e01ec3b19351157530a603880b920e90e866f4912307fa02e474187630ec24d4435083a1222203b407b80f31d46417c1ea8679185141d62dc88cc87433f3c6f4912304b2446c83a8ea31a4a447455d83a11bad41d607480eb1bae417c0a288cd272e3cda7f1c13d22393a0e7e78de92246034c21a83d51d4603b4741911080eb37a4891912507fa3f3c03a8ea301d203b407591111d06375c0308de922460ff4069875f1d0a2334943901280f73f3c6f48e83224501d66f49123224a0ff47e780d3017a020403a8fa500c6062c3ce8fe280eb37a4891912507fa3f3c06980bd017602d403d905f01e24a3c6eb9111006a01d434e87691d073a0c89340979bae00d46f4912307fa3f3cc0c407b810237a4891912507fa3f3c05d9075004201840008dd701e6444403d9121012e092412290bb0dd6443203dc0611bae01ec36f50759f9e37a489180d3017a3f8e3af843507b23f8a823c0631f493f3e6f49123017a3f3c893838d1fc71c8c88e4fcf9bd2448c88f8387224d3ae680992871f4937a607a80fb0451373e4668145273e3cda614cc291199368633c8f369a6f417c6eb8d13919a33b60a28c298b723cda5e3c6432bf242fc3374b698e2237d451b4b5ba4c242e2563c63f05aa16dc6b14abd849651b43744ab391fe5e440184aafab460f82102c205200d2ab697a81b894f7067c4004a7391d64552526c6450969077e0ef88fe946b14a48a94a1da90630bc5b082cb179524e649c8bc68a270b24338866f09b216bc28982f10be924e650e8ac70c5630a486b92c30cb21cac38d806916b5080e14c820305b61c5c457c70b28b51a3e31d8de88a1f0f9422e84ab0699121e8f290471f9d1166ac58a7e888b1384a798ace8777104449c411d8c3a187c08e436189225fb2158c2570492020403383fb25f2) (q (ReplayFast.packedGroup 6 0x17f422384ab0a4642c40f0841f0212131c79c82a8898f16bcbdf8457098e588c2648571076a15ac7bd8b088ae3580c596456b876a55f4ae844c995ea0ed457e44c78e1e0ed45558a5d14e2131c517445788ae28ac5468a5914da131e16a8f7a88af115cb018b1888af18ac93b82950df61c0c3b984c708ae18ec7578684898f538464442a9805215540d9854d0c2e195c26380252962126422d82190bfa16bc255852303c20084084955f10ae0b240cc811d023e15ac264857105521c0c3b985a51c864b8c5c645a593aa24f44ce89ef0b2f0d8c0eb4571945629644c181cf148515ae26483b50ad629744c38a47039e28ba2b5c2a90e061dcc97189f71c862e5a264c70f2fca0aa414a8840898f00a42aa94b10a9a185c32b82190bfa12ac298852f0c3e107c08093d703e6330462e8891205e0ba2014c0290933040401085208053107c0d98109020200a409782bb093201642a6888f096912666d6928700be05dc25c96c70aa911261c58f5c88733bb44028ea880530aec20f8109290606cc0808e072106246c0a28f5300b2042c2aa94b10a9a4f5c014888e886b520c3878a1d26962f2a214c31f06c6482a212d7d10a9d107e0d980210202341c2aa83ab0a4106ce010810123fd008608080212bde4ef420f826f084a1794a9684af043608640d981a1033e4152212c0212bde34c408084a909f2219442b41b38366030c2844021884a14642fd841f0c060424255802104e608649ce864909f246ba212c5190c0617ec20f83e10b4a13e44759483005106ceba393c310310426080844f02125c1cbcd95fd28d22c52084c1012bfa113c08485fb00424e4420f82870bc9042622783e1262e2abc13f87268203147c30181b3041a086421285fb2722146c0809483036a20b440d926f083a173c08444258a3e180c28d81b328d2526410c812f011e022404591e323be476c81d8ed7097a24921dfc20f1a8d040628f83bf0a9a1b7428d84af0c064e442fd81732a86525ca4a86b324964e7417690b1083235f40b3865f02010efe0d986170cae147cb0b41b3877e153c257851f0a36180c359827d0bf616bc2aa86dd063654b43f985230c3a12ac0b88167259e0b9c08e84d111224ab4212864108520a5421a81b31d5e293c54b87171b8510d614a8641089210d465b9459179910d614a8435087111267578a97180110e65ca971f175d10d616587550512279a214c6410e1e10a452a8a6b039e2652214c1b31d5e297452c976f10d51096212870f145e28f490e8a2a884b1094a2c8ae715b62bb490e8ade884b2cb458c8b33243a2c921ffc52f0aa50efe15d952d0a9e155429886dd044d0ee64df8a2305a227421d0d31116a90d4e26e96e509250cae314862b14590ca6591842f16c90c56b2983450d12223a189cf150abe3c0a187d4d32fce05da144d06d1c1a47d41c58e10850f14b42a687230efd09fe301821b0a9a5bcc1898c6c83eb00bc00e81f484eb5d8c1a942738c8a5b2ca5841ef93f22fd45938b99059607bc4178a9083df2c9c5cc829904fa0a0465685fd152216bc0f78b69195632a4294875483df32bc59382d50c7618acb1c95eb25e1070649681c1146e32a20e7c799288a54e20e0ccab125a14a40e08ca710f25adc2d78fab190a603424d8d3115222c9c42b971f02be326a0e0cbf515222e6459387990e121bf4afa89f883670b546b141878bba09e44524097a50e357c04b417f905a058627982d304f619c209ec22d05321a0a084c9391a8a0422087c10f000104d68a4923b0aca489a08bd14b0abe48a2087c7571efd0426aa991be81fb351483c40e98fe23e6c37740e7986a13fa04cc4bb079d025eb7284d0812b092412d85eb10dd01ee1cf86de80eb12ec9384047abaa24ec2248300804317eca4b841f292a4e72000c02120be05c4010905f0002011c6eb40018002448c010905f07560ebc552851f096e147c25890c50cad0006000802102e6417a023cf3702821acc7d24001808e447403d8fa50042417c00080751bae05040b88f3680f70084359905e809b042c1b04047808e0e3489340479d4601346eb813d008e1a5a01ec73d00790136751807b009a012c85d8f37224e14fc1ec804101321b4439d8329012e0caa03dd127000201f404a8ea3043642ec1ec80990e760ca417e807a81331a8c6924097802204940f74095a24e3a8c1ec80db222217bc04b90130132025421b409987f60fe41fe911f2242171489240978bde04bc1ec80db0042417c00080951d0e1ae421b912122520fdc1fe81a9224a446c1df8275159a443204ac761008f1a846924021800200846eb80951f4a04fc79b810900ea012c552911f223a448c17e838107f603948938099202604140738ea307b2024c69280970b2e011c28686a9123a44443b48e8681cf02547d2813f1e6e00846eb804b000201d488e8aa52246042488f82fd0702039404c901307f605f403180e901ce011e04a8fa5027e3cdc0108dd70096000403a911d154a448c084911f05fa0e04072809920260414041912700c6349c10d90bb008e0ca439b873f0cee1ad40e081c30c7a126493140e980020f4405140e78106449c88882230bde039c12c8255223655248864099821a04ac0b484831d46025e1ec8806812b4a1c0108dd709ba357c000813b003201f41d3911f00ce0ebc89183fb01ca) (ReplayFast.packedGroup 6 0xb4c2fc845b112a06640c642d389e60584049970704a6451a13bc9ad221627420b0c16101265c1c27982bb04ee0ebc04b8dac84ef12d47d4923d2155068e049970704a6519427995f905a619cc30c84cf136a35a40cc82bb083e068c13b903511c5094e279840d082616220b0c1610c3205ac4da416189e619c40b081b783321b5a0b0c0932e0e0b4c209816109e60c740c6c4f32bfa11b2049d46509e6024c0db8163136a134c30c8161225a05fa0c5c993024a27f2049d46509e61324049818b095613142578cff2abe40c428f81a91096027407892728317520c27989390316064c12982d3031a18642678d6905ca09dc15d87570001094e0c58193012651942e9827b10ae212c07884d6831b13cc1698619099e26d46b492870576121a0c5c09328ca13cc33985d30baa20b2049c4c9065a06dc28f84f32abe19cc3388619136a063ca418939099e0f6c943930b1ad20ecc2d784f101260274006818b0576602a0c5c9392fca2d8c09887ed0b4d024e27986730ce21864267841909ca094c4da818f29060f6c94383b30b5e557c28584bb06fe059415d8f0b0002062c76a91dd23a246f44c7855f07f628745aa809322f5062e00080651e16196c285818b1f9239947e083fd010206349ba418b80020194785850b0316127472c91cf1f0646dc767918907fa024cbf28b550c6245ea196c4f109e60cb405d80bd01e2451c26b432d832644140c982c9099213c427a827709e657e415d82d30c3226d4943814d099e35a4111810f1e1e078449c827526960cb227ac4f328ca13d406844f1a1d203dc27986710ce6186413784cf08321392264c4f30992134c267818f0c321b5a264c4f3099257e433982d30c3226d4a4189391ad20aec27a84f101e2241413b810e89e3147c27984c909ea13c4b3e90aa89eb033c48a44f189e61324afc8d69096a24540678e9d0761132601084190992177a272d46509e624140d49619136913260b0861902ce26d2263c13315d512664c9934b137d115e48890a2888f00d401d8eea883f043c1d0d48312710e16851909b070a36ea1a7c5b30889007e00f8ad0836712b40d984a9198e0d3c0d78c0c869f12b40d9834f19ae12a466383a1095a06cc504834f19ae107c37e872b2a8e303220fc4ad15522824b1681e103ce1c9c66743a1ae3232420d9c4ad09520e8420f81b32b320e8625684a907422ad40d78a68874306cc0d784ad25861de41d08803256649dc58043a1895a078476696d3062506ce25684a91426200c95981b316950d3e25684a9069e111c1d0894d14264afc66e81e721ae2ee21d0c3a1035e4b0c3bc834f095a5b4c5804447a55e2ad21d0c34f095a12a41d0841fab322ad21d0c34f095a12a4acc894d177211bc95f829719ba28dc7268938869f12b42548cc7175a30343b78b3e86270e844d641b3895212b44a692772bea07845258cdc830f5c443ed41098a4e44ba080cf952c8d00a62d9870e804300840808029277a1154b8381b32a5a14b4a58839f02121864106857e82130404010802908aa4ef429084f118de5d844754029804204240c38029099e13c427a976111d6146430142a9875650442aa4029ab2e00a2145c5550a9a14bc66041b38042040429084f12739061e23b90588053042408096bd2bc21482010c1b30052115c25582a90a9e0a2c0d98109030e1324b2f8425098e0d3c17d8499088e107c01081010a72179c02c831309ca0e2c6ac44e586b237e458781331d650c4e2af83131e3a050c6ad44c983660a2c08484c7036600a414582a9084a047c084834f083e04046d686551f291266084828b0052107c0d98101093212ac17484c7a54604ea22bc10908ad111e01481090366111c22bc4ab04e5111e0848101036600a420f90b1093212ac22b828b254604ec2234499851606cc084805888af107c01481b32162042414581010956359c79292a302763c32154c109051600a40d984ab254604ec14580290956042430f81b30c2e500402a852f2f6614b43f9864b083e008408082e90552000ca9a8d590a72179c49442a98202107c29681b30fe60aa4223c3a5087336cc214c13f1b050e960a28f8e855314e408081090366107c014864b051612ac29797b30c3e185ca00805505d2179c15481450716211c72e42a98552100408081090366107c01485310a5a0a2c255852f2f660ba41d2855f0ab610a409f8da72f2e36f2214cd8d2f2e35da1d2c0290366185c32b828b0956042430f940100aa4a8c2968531083e040425c824124ae2424be68179249617f410989b11bb2379c6d78d4d01ae0992154c0290366185c14584ab0212187ca008055254614bcbd9852d0fe6597c325841f0042040429c813b05523cb491a42a9874a179c154842907163a34415859e885342740a18fe6855338bc711849d1b090a2e014864b083e06cc0108109020214e42f3855529621534858861709ca195c24c8219055210a4aaf820f2a924c9cbbc96c71d861b5c0bc8447087238bc7118d531bda0a2c6fb443988ae211c76384391df1115e1c583912415111e8548e331c6110a601485552962153430b86570366126410c85fd088e5efc15485af09560424272852321620784325841f0a72179cb638457098e234432f84291361131e9008e0f1ef6211c76e42a980521554a58854d0c2e195c0d984990432)))) (q (q (ReplayFast.packedGroup 6 0x4e46b4883702da1a840cb826f1d4a159476d426f8cba077648788df059622d20cbcef5093a39b2011c19724c2065c38f807f0106020411f97cf048202ec0ee8a87106e35a4137844d059e0f6c2b280231ce1113612081dd0106020473f81a90016154c27086a687b74bfcbed871f01060b3c2b2901b202240542f6865d0bfe25ca167c24103ba4bfc04180870102021473b903d001619742a986a484df414c80e85652091065e041808520520b3c0428083205601fc0cb89510cba0b9c8104197810602140cb802304de409a167c083010a40a403f85af032e020c0428023204e06a4137c50d02e6400a0d4c083010e021447b895104a6251485394510b5501fe03f8083010a190c35496a1059e09bcaaf95f921de065c8148efb23b206a4801892f00460f3c81384770a1a07bc18e96c5113d09be16786a92d42190c04180850d5e169c95d902123b216bc04180851a42065c03f844d09fa5af40b9809f200603443fb83db04de20dc6b4900f203e408c178856328922402226c44d305a4a322d3c083010a0b3c35486af032e008c813866b205606841648d212d42190c03f85010ba224dc04f80d10b4e09b480f85ed107625a443a8ae9285a23522e8c085010640ac2e8900f150e20dc6b4856520451abe32190ee859f1aa4167955f2fe6066417246a98c86020c04380850d5243bc81246a982da190c0438081010a43bc75b46a7810e0214352c9592aae25b2351c0472d451a867558eff0aca3bc234bd5a92b7a495a242c4af09091a1641186838c765e3a242c4ab090a1a5c42c44858106021c0428683109a214c40f88490d0a21d401088630646121442d80471102429c38c87c729b91a16314908a8d07021c0408085024a3fdc34188c3104e22e4023868511be008446a824d0dce1f0481b88d28d2f23b445f953f0e2e1c2c3cc88968d0b020404281252b1a232c341d0412a7d19ee7ab88da8cf301147214677875e180a339c71f12c1199e571831c8ccb2c040d78b4a8c93445c7c940fd85ce03f2319c62b25924b0cb0097748c630a8c18e461b8cd657ea2f7d48314410456b7281150c4517a605d939a8bbb019495b45cf86f20dec017930288774d04078843b00f9171e42588f88b07160c2c383268b8b13e4872979a8b4f215c068866f04da17fa2d2c26f20cd165697a93468b134bd478045778c8623c22b8d11707260e346c08d648ad715ac07080db1a8515ae6db80d51d1514b619084f58c4e196489787053045074e09281d289e7520c4d644f1a90620fa0dfc255037e4faa277c16109611396315960689af5a841e4432d8a5a0cb21fec5b301590a0e961880f0e56200c38582d52c720bd414183fc89930cd41ca4487a85e38ea23fc7730fbd0e16974838486173924a3941d986160762236c5870b29107e066841e822b045409d418383064fda22dc6331f45115ea418ad0888715dc6f2441f819e3b42206c629249110164cd8b110c562b6414b865f28590b6e5c18a75161a2f6c638862b0cb20b6c31d82970e661c1434897272f710ff614a95b32a96588c953840b0302540a1f3c1411ff5061616a863b0c4e06120b0c1610e4d0aa607a82a886ef08b47d9432d8c8a351c2a8431d8e1e094c4c48a31039e297a169d2bf07c1061601492f0808b079c2938297045a4d9c79991410e021bec02281550f8e4d24a8d824b0b5216b48c180d907ae099c20281850e8d09fe3f5949f2fad09a628f92ca84a7292457082532d8a07ba129c17f290612b45dc418d86ee5d64297854c82ff292404d81ef2d8a2b8204dc09b012705fc5248269176e2e045709775031a1914b378b7113722e3c22e8281085a024c09982531f7a086410991a6831b06340bfc17f04d106360c68bb684d32ec457089b92c9a292204dd4831771024e049809a84a72b8479c8cd31776244c3628ba283af5dd424541b78c8a195ca58877f073e0c1c1ca418d95c212b45c08bb306c6162c0eb417f970223249da8ae102660e545d990b106c633ccb228a49006205fc37d83152bca2e3c5da8a7917465f24052911482ff2b8409986410e0e1ddc5e284a505921364aaf891282c30cecad1844b04fd026ea4b8ae1026605846af809a82c3557c5708133177605845d184e9122646f20b0ccd30137244c7e04093a92e0b9a023c09b008e024c7ff85d909e6519469e81610c42133c2e3923d088642ac25a41618136024c3238d3d09e605840bf83e710a905fe0b080931a7a191c96e41618126519469e84f3008e3ffc2ec86e51f52134c0cc92548137058402380930c8e34f404d862108ee5d3496e416189e6596c049864702b6134a04dc09309e61b9432381b71369011e049874f28ca191c0bf80930e9e13cc7ff85d9008e5194b83843f08da191cbb8815a808f024c7ff92f518de01cc2798093095e4bd4372819901720c3c04984af01724bd463784f3297a1b940cc84d304d2494ca58809d304226d423f83d1008e06740bc84ab0cb6142c25d80a725fe04ac9eb803302c24ba40c68d890de2094c04d8e67071634fa129c6a30d3e4d443c684ef06be3f746c184751f7106360a18233031a026c34f93f327ee068e6cc83831b3506366a783831aa1058606081610f1e4c4c350809b1cfa4fdc73541619efa13bc747835f2132115a049d46509e6024cb83825303460584321955f2fe6) (q (ReplayFast.packedGroup 6 0x26c0cf828d08fa557c0ce82e488fb196c0b6837f0136067c23e90310a3a1c8497285fb0b5e17cc2c385250c2618ba28ec6430cb6026c29c819f02da0dfc32b821f0ac614642a9926a88fb525410985d0889b086432b419f88fa28bc23e885d089a067c32d809b02da278428e8e51150514763d0934908fa261c52e870f2a72291a23ec65b02da11342c3851d08fa079c317447d8cb605b4226858708fa281cb8589a088fb196c0b6844d0b0e026c292819f0bfe226c4f0852d1635113628e8aa3089a11f459c851d833e196c28e809a88fb067c32d809b052a11f428ed4bd0b9a4ecc300447d8cb6026c097819f02da334450281e713c2169c8a0419f8cb6026c0b6851d033a4aec2d7819f0b0e17ca0cfc65b013614740cf8aa3089b334450296f91671067e32d809b0a3a067495d85af02da18bc0cf8a2f0c7a1eb20cfc65b02da026c28e819d2abe067c97a847d089918be2cb89a0833b196c04d851d03324bd405c816d06fe06840ce95f90b5e17cc2c385250c26281c4d089b70c5e047c18782e88c5f261c14a89c90cb6026c0b688b7054a280438084ab2bfa1e9c7af94b48c2718bc3098a5d2df23022317c023145e226459d867915bd184e2ff870f148e0a643aa45ff83ce51dc93b45f39546301c5d38cd1140a2ce414b85270ea9147628e94bc8ac7196c2b141998332066caaf45d18c8640222d6c45f2f3e13122d3c3211919158ea7e816c8aa7257c22794692aee171447544898c86195ca5e85cd0a32390431743db8eee1c1c32081331e622f120abc15711110a6e14d8b3d154e12acb628ca085372cf41f28aa70c56026c666864302da33146058b131c7606bc65086fd28e649dc08f81e1241e577c647409b85362a9c0b6809b19420c8c59e829509150a6e1ed809b02da16441f2829b0912261c14083e502da16442f994b70e1d12260b683e50b220a6c19184890aa61ea43b992a48aa705b4a5b8a06891305b419185912f120f9214dca8f053627da1edc09b181605b42c88bf314ba272419181e725be1eac382927715e90a6e14087fb05361cac7a6409b82da0f6c2c88627013605b4b5d83e4813705b4255837f18062cd404d8a01039e330a226caf50b2e301a1edc4ab167a302c662876f175505b61f2816d29060f6c66b8327095e33143218aa7181612b45898ca087b70f94a418489013a0f6c2268ca32afa2aa21edc643095a12bc1ed85a70aa610842b185ad15062a84547831d2bba4b447e34563895a29744798be917e63abc6028a372bba149c2b18c068aa7190c1ed85fb0b9a154c52e8c0717d22fcc7578c050a52158caee45ad8a0a2634b7d45a78c8612b425783db2bf617342d343db87b61c3a2d3c55314ba301c5f98eaf0a5253842b1c76b1f2e2bd22a9c98d2df60c74282d57d03dd1226010840d18b229c45eb96fd18a1103620686170c86153444e97af063650d4651440d838210346064485852e459a206c021198e2aa43128b130366328a0e0c021095a070452e831d151e06bc20643db998630245898c9e838318ac01084ad07b60704b7d8bf287b700841ed96f71c761222226c625036505b61f2844d02da12140b6948318b112161f294830c4a2cfc0d996c5194511360b69483155105b6226848502da3abc52e8bf315ea58cc14a94e30ed6133626c87072d0e557a244d6c5166905b6257816d063a28bc3b78a4682db190c257848928b205b2244c25316262e5a242c44d188229c2226c4ad17ae12b404e844d062a30da226c4ad14e218ac25588aa88673294abe8aaa87cb2aac5a0948319b20f9462d84ad2da10f961f2948319b10f961f28aab194a04942358b41052a1904099972312ee1c0c35b87790ee612221f2cc0f095633245a0876f175d0f6e092955485f3091412490cc848f3ac4355824721a90b3e1f297b284df0dfc911424f807610ca0eec61326d906a618e97750c61065e21792ed2916514a0b6cbf3095e2c9416581ef2d1a2a3a043d15d1c8501160118044810b30fc62c8c7d1faa3192011d4830045020e38993848047008c43d80230106021433d4023890a008a040c125189501fe09281ee8047008c03f8083010e020417381970352237c44282d502d906a603f8023032e0b9c0418087010206a445a82cb02db40fc0b68edc835301fc011819705ce021c1688d35010602144344197810622e448788f711164d8c38d88171ad9008e041802309b2065c0d488b911164d8c9c08d568353065c01184d9010602140d488490d0621120d4c02309b2065c0d481dd04a622140d782f883bb020c042978f1e6618dc31d81e103ce20dca9688a08353020c0428685104d065e03f80230a0a254446f890f0106020417388b5059639d40b981af2009008e04080850046065c0d4816d1d7506a603f81a903ba093c2708832849f01fc0d481dd049e1384129424f835209bc41b808301020214162871902aa1f1c16789451e2e093caf9893e859f01fc0d484e103bb020c043808511be0b1438c871b0f8e25b42d686070cb106a603f81dd09c219740d4426f8aae065c011807f010202146b4826f035213841ed82cf1cb10f6e487816503ba0b9c04281af20d109be2ab8d69032e01fc1ed826f010a45ac2ad917087b701fc17342cf893a4a1c7304197804601fc040871f24c256ec11f86970196057426681db0c8a) (ReplayFast.packedGroup 6 0x185c2a7821b2abe591414681b7041614e42f397d92496179499283f71072246c000825f0a390a2e01084b0831b180c0c683af055106361458603074617f4209839d29620632156c31509610a2eb22867d1c8e195430184210bfa104c2d7864b004214e42f385850aaa1534b5581e10c3a148c297860b0cd20dfc9d584ad2d8e5ed434188912f7e0a2c15683e3023e05dc0a686850a620494948468592263e641f29661024a28f2156c8d105590f8e01086850d2e0c740d4825307c613bc37d46978c524c3c54f96da8d0b3abc8bf4683895a4eac2fe80210b5e192c42a845b081a047c153819706160c743878fd514b119a633e85850a9a17f401084b1010a224444742ad855a434c0f7460ba68e165492545858c060ea42fe84130042161486785e50bbb021425845858c060ea40108345096114c67708e13108e481a280c4e116f2065a277c63d2365139e9da8fa910120f34c0693892b09045e08b855d0ab644ea245c40514510f8e010848b16ea304c1f18afb0b1a0214615448b8042122c273945903de1dbc59544e797365b14572448b8042122c1298ae5052a02144d886c91791122e24581af0ede250c0428b5c891700845a287990e121c2c37e87150e5a49dc0348a0c87c751640cb43db83c23c4a1ddd5b32a96102c16a82950e661c1434882f305ea49dc95380e30302174215bd0632461065e27789c717f60adc0cb8af3055a2ff41dd84b0856f2bcc52d82951b3a2db4468942c832f13bc257819718022bcc0f7858d16d9065e25782ad032e2ff2156c2ad17ee0adc1f18a5a855b0f6c28084e717f2122c0b08af3055a2fea1edc3db1b3a139c5fc8c010c6e4ac45fd43db9802140427081ee856f1404a418bff09ce2fe4579863f03de14c452d8133052a271cafa86fb24a21c1c15b855d0abe2b3c1ed8c008a63139c7e58bf88a0300845fb89c714b6079c2808bff09ce2fe457995f50e021e9c8e684af17a914065fb84e717f2161430544efa9062ffa273ca5b16da271c86b81e103ce54b45fb448b95e62fec2458bf7004213bc156448b95e6155c5ea85870b2d0eee2578643205e04cc52d8295138e011c75780c708c61becafa927717ee0784a4b8bd50c86443c1dd90ef1f0e3ed40a2858b1af22fe4196c2170659118e3208133129d031e14a9473018e1bec26c87072d0e19c20cbc4b116da296c4e390d703c2079c5fb8af30266190c81784630e4e065a231c6410266296c14a86431b3a19643fe87050d220f6cafa82b706b2157c5fb81f729ce2fe20cbc1ef0bce36745f3842f1ff6065c8c0846305c90f8e0f389c6855b520c0f782ad07c655bc0d7943b173d0f8e0f781af07c60a9c4c6924887c7190c0f781af090e26145408a99063f221c7fe9546855b520c0f78d9d17fe296c4e38be7055a2ff43f3842f10061f943ae879b25661f1c34692772bea3a6c0f08bf704920f8c7f742ad94b60a54a418bff0c86271c1568bf72bea1c0437d87c7269209fc5b642ada9062ffc3218a5b052a23bc6ce81ef146e21e4c06836517f2175429484b11a625c840af8bf2854f0a9c27381ee854f0a9c273831c854f138c32183652bc60a9c2588d3102be0ab4ad342a7852a0a9c0f085550636122a153c2950cb60a8c381877309ce0a9ca8b8c8b063e05b2273c1af1e7212c46988aad1879116e155808500420cac22d831d2df6289a22dd57d065607bcb7d8af28557520c042956f1272139c5988a3b16c214a43fe845b08d60aac57544e789ce5aa418d855503c20214ab7948322861c3c23594a10532294a273c0852ade520c33d8a9b13fa32d42a785290c2e12145cf43ff863a338c5098abd04a5075e0f781d706390eee7df8bfa82bf126c0af80d0816b0cdc1ff4085804202d404284e7113a604c2fe85230b5e0eec05f81b91016047ca4188dd107e25ac721887c87774afc2734085810a00849da836509ce5f1c19f8ecd084e5bcc136c5f901f619bc33681a104da0eeca2a850080a7014c07694330aa9139e01080b5096d0d962e98c4527c902d601080b50a9e155424895a710f231842e9836511d6066475344298c920ba46dc8393070e10a46b34365804202d42aa84912b4e21e42e9854f0a624ed418a980d06962acc256978d017215da05ac085276a525c2568315004202d41a5849118d6569c10c84e3198221e430188770232017a05ac0210a9a223c05a82192f1908361c583831c3d02163238643290624e430b889d2ca64ed42a6854f26320c6c341965f010a17f42fd82190419021632386430c5a19a40109483127216bc04285d303c2179c2ee842106ca4c043429483010a139c3878ce30c56220a273c46f06c614a42738a8b0b022c82273d1e71a72252427346858c4a2cfc8a18aa889cf11bc3c484bd09ce467c8f980e92139021663e852901091a0e30b93b50a9e594ca2a8a79198119ee0f097311535083610685f9021d1776301821b043235f2011c0230bb90a0e011828281d3008c0744679804658fa318c02310d9062601181888c5f008c358459d80461672089c0230225041e01181068c27008c7d645f380464c322e8c0232a05169e01194248b33008c3b340138046004a2b1c0230f3914b601192f88a3b157c2cc8df90f6e004498a8e6e88fb2dec12941fd992627cc1168b92833f5a94544419d83fa0c84940409b8cb6))) (q (ReplayFast.packedGroup 6 0xd0c18e43e78c560c721e7c3a5077706bc86e43a58616122a1a1d2c30cb2203c1dd430b83e60274029864305ae52c433e94f71586351a16bc09317ba2c3c62f876f1709024e0f9830b00a60c9c16b83430502024c2458ac714fe18acc028b8a86870c2c16b809313ce07cc029832706862602185c2db0c4e024c1d283cf0616279a1e7c2db079e0e9416b899b07c7189c961880f0e1218dc29285812f7a125caa543cf85b60e9416b970f03ce203cb1183cf0b7e2c421e7c8e1283d0e9616b8627012629fc4c0970f0faa203c1d283270b0641ca1d2c09314fe1164514941f0b5e58ec2fe42d793860e9416d862705ae295a1d2ca5703e6014c193809317ca16dc31b862b0cbe4bc2049c3a503e60274029832707c6024c52b862b052a1ff4b47811f119e12ac5e98bd9099a5242049c3e3074a07cc04e86430aae59148039031205e04cc04983cf1a2a347c2af8d18812707cc32184ab0126121c4ed40938c5607cc04e8053064e190c1409805090e024a1f1c3a503e6190c5148aef0956121c58543a5874a28a4abe8b06874b0e9494d81f3013a014c19383cf2d8a275c140980516f90f3e0f9809d00a60c9c4c08281300a29021d2c3a514ad0f36140977c874b5b140cb4343855a1012185d657162d0b5e40192b30b1d067e0cf831c83e7520c0f942b7aa6e0eea0f9c1f314f90ab6315956d050507ce5c482b7190602747258939055a31f200ad04d068a07cc0f8801519810ab64f2862b055a0c9c1168a34856f0a5c3158be305a2193c4f242ad94fa279415682db03ce278a156c9e50c5624841f08a37010a24e463e825f171214a424242a98a5213ba153c2a7008e3274237948319622a4c4c68b29052a118c3fe42a783de2a4c12f8487032d08ae15d822a84e310fc4748521083209c2144ca3b0e1e29a44c981cf14a5004e3b4801284bf097c321956f1ded097e12f86430c2e0a9c1448cb1173e398c4fe42a784be5b1412f86432ade2cc45b086430c8e24e4294846b0c5a4fa4575428d81c617ca144c67b0a9d097e3218a9b0c2e097c55f955d0a99097e32186470c5a24e454d846b14763c7c5294247915a401a118ccf708ae2f3cba78954836706cc25941c19782079c52941b79d62091c7498ebe83370f9c71b4135822e04d20c6c41902c10626b40867082c347641e740bf86720fba029c05309b2192c01081b70312525c042818d017e13f40cd81c108b6058420696ed09360a9c7538197023e0c2c48e91fd14b106360108189010a190c1b284e3036e070422d81611a620a9c06881972d8a213a0c4c053004206244518c43100220620c4c18900a6068405f96450042058424d84ff079a006447f8c96831303340db8021055a4e74010845f22c25e8a0afc125061501ae15b806a81474de48804053831a0a34b22864b004214e42f381b70416028c118837f02c2014c144854f0aaa0e7c1d683a90bf6097ca63966502be062492595c326f24c94154922723f238a489f8e730c5e43fa0afc23102be557a154c59f0f761d8c1548db30ff23892154c59f0f7e1a744238e571cd23a5a144c18d04620584029837f0146192c29c85e70432086c32b86170a9a0e7c6ff91d3108e3b3a118c18d04620a2410c865711820aa4bb892ac855308c401084e709610a26118802109623c4c273425f914e48ac71388471de108c612f81c1036e42c40519645031a0a34105828f004212c4679807d051201cc11884dd264a233cb75423185160b5c6338fa70432155424882e904620e94a92428b9c4e3fac0a190a0851306341478021096233cc03e81c1036e42c405185fb051208642aa924b09224c94214848b0e9604cc7f54289831a0a3c01084b119e601f432b86170552153212fc18d051e06dc12f82190cae185c0e0802126f212c49ce965308bd097e0e081b7004215549bc84b1273a0d1422f40a3ac8a063414681b704160a3c32580210a72179c051825f0a9e155430e86dd12e24de4556817303265e540c4828884bf063405181b70042086432b94970c2e153412f83a926f24e7212fc18d0146086432b861904be059c268425f831a086432b86170042097cb2984b084bf063410c94970436591414681b70416192c01085390bce014c17382888147028c0af82e7038300842ee415f836e0634146828f004212b40b082e70cb6525c32184c50cda0864aa1980d0b5e155422d831b054e065c36b8df50332126c0af81c11d4e547408f877106161f1c3879209112629620c4c55507524e72051d645031a0a340db820b051e09f401085e72abe097c10c9543043e155430e852f2ac60a2c39384ad07520d0c05183cd0bf64e741fb9293099e557c92593250b5e0dfc18d864b0a72062408e811f07c62a7c0eb86330a010f8e29888d1122630ec4628c7283130dfc18d955f0c9614e40a6810d031214c446889131876130c219418985ae192417481d70abe167c28687bd0ad63e1483086cb03110a2eb22818d04be08642aa821f2abe0a340db820b051e192c01085390bce12c4679834501460f347d48289a30e0a22118c23105ae4532144c3590511097e1f1825e8513147414480731c2e0adc16b828a8a3b1d2c298442586c23fc21f1c18d0cae185c2a7821b0a9a1094154c4912ca602946d6428b9c260e2c903425f8cae185c2a6828b06fe0ea42fd818d0cae) (q (ReplayFast.packedGroup 6 0xe140d18391028a1122077c6430a3257e403984ab095e215407780492d8e07520d1c2db041a12f40d1420d841a389a16dce1b0706388a053c177014e022c21f4293a1e6092477242898c86056a13acd99097a386a130c741012508c68ce83872331075602386430912091c11241c78c8611ea077c4af0a3203bc75e846083671204311413d808e026a01ec4ad007903f66aa8252817f19044b1409f95aa0a5c5e8403d89520c54a41803d2b7e027a01ec03d09fe16d417382bb216e46f204fc1b3007b00f4ad180bf2906191c18c83392156047c23b94551f12049c6d587ef0062277497782930af616bc2ec87f7087a027c1f783b301fa0a9414440fda9061c0437d87c70e0e03f4baa90850b5503f6a418b61143a516a05fd483017d032668280c917a1035e7ec908d0286384a05fc339215612a40e3816302d2053405f94551f1200f418c81270062568c2ab811f012e0dfc15d8d4505b60b9c07e82070ce646fc41c91b51f823b2c8af853f0a7619941d384c71a1205f47c180d704c210d409e8498838f12a419c90ab012e11dc40484d5082e07543609483057605d40e3903281932b5467d8a23010e340a05fc4a9067242ac04b90df02de520c15d8d4505ce03f47e081330cc900f618a94830192437c49c83392156047c185803d2d1e09d201ed4831272032486f83392156047c1858133012e120c1e8837f04620ecc05f83af074639ac7f68fe51b16111c01e430b86262d8c5aa8935147508c606490df067242ac08f9483127256fc11886930e1e33d450f81e71269032619c8175215500f601e80c8810f149c7b8870102aa0a5c0f38087294d0b6e55f8a1919ee33746108281035e56245e041c7875e3b020c8c19102ed05b600d801d0a6d04c69c282432f05031eb1e8d10813705b404980c7074a026c0298c0b0262301c2c5859715e904c609880c701360e940b684b1062a014c22e8af5026619140498c03181610c4604834f13920f945b7902f0cea0dda098c0c7074a026c0298c0b02da024c098842d17d2071c2648c06838f031c1d2816d01262bd4099864109563abc0cb836309461de437e972314b904c60b68093018e0e9404d80531816071c6038af50c7e12ac757813306c6128c3be87b3026230220e3c3a5018e026c0298c0b15ea05b40498645095629740cb8eaf18120a540928641026625dc1fe86b70ef21f541f2814909460e2cb58409b818e30140638af514ba0a541d2809b07ca071c0cb89770e1220a45b741c7818e2bd452e8295074a12ac0638af518062f845b741a99eda024a0c2c46b0c5211fca70416d874a12bc1bf816d018e300c57a858d16dd031e06383a5030a2a840298aa7145e261c38782811042291a0c2c0c7145e031c0d48aa7074a026c0c283e4835306a406383a501360f9416a863b0c4e0c74686933f1006069426c92bd23fe12ac049957f151d06a61d2809b07ca0b54871417f8c560b6a063c1c702fe031c31583a503520c2c3c88ade835306a427280c6838f06a40d7817f018e079c0e3957b15bd0a6e2c5809283530e9414d81a909562cd20d4c0c702fe0a6c0d483a5086632fc0298cc50502582c661429b83520e9414d85e700a60c2cb628c9c8537116c0bf80c72d8a3284140960b193d06a60d4843302fe079c06383a5095e024c8b18b972eee327a0d4c17f018e079c12981a9052e1bec38388291669071e14a82d50dfd05fe0bf89a108665b144fb417f818e26842728a00818f031c4d080c7074a0f9414a817f0956071c4fb417f88b2031e1f383a5080a014c14d83e5050205fc255845b10420e943218b97231e031a22dd57d164905fe1d283e50c8605fc2438b3482ff0f9c1d283e5080a014c14d828102da0dfc3218821090e05fa202c3e7074a0f9404d8b37140610142198cbf174a0b2ca9c871325a90f9e1f38a0688b328043b789b687cf2cec1d283e501360f9c665443389560e92202c3a507ca026c3218c9d07fb0494063c46b018d0f9e1d2805305360a0414a8ba905960f8e17988af0e590e96a4183a4879f079c27a43bf8952024a1d2cc0d15522eb414b8a090c4a2cfc165942d19a90c9e216809286470c8c049430b966e014c59e42db87c60d0a16bc0e3030214b2110d4831d4107cea41982682bf0dfc6b8409d837a4f6c734409382be024c5be830b024a024cace8ad88127024c0f9809d04420efc16884ab074a0b6c16b8327079e027431c830b052e25dc384880f28b6461458843cf813a0c2c58383fd18910b5e04e863906160b5c0f3899b2d8a275a1dfc30b052e027432d865f15de08840f984ab1dbe2f52049c09302be311c1858125287e2e120afc1f30956088204ec30b03e608840af84ab074a02746278b172e460a5437d87070cbe516a1d2c1f30c8a195ca9683bf2961057e110809303e62c3c63c804718aa12ac0af8c46861707cc110809314ee0c2c53f90170e9e0a1ca4a430b83e6088418584ab14dd0c2e2358629145218ec52b8a410f321c24348871510be205c92395b30b421c3a16bc9332bd63c82110c3a506162f6411082db17ca13843138aef0c760b5c19396750b662f7a16bc6272bd108861d28a570c562bbc16b82212a590e961d2830b14fe0f3c16d8b17052a49a4b1043cf86160e9458b829505ae2364a9643a5879e0e9404983e70809103616a8e4e880b) (ReplayFast.packedGroup 6 0x11c51b83a10b0e024c254842a808f029c028844f28d2008407f82310a4e011cabb95af146e16bc2e983a10f463cf431e87af01da159c42b83630b8a024c254825e83e7079cb2195f106361c047d88155012248bc12840a7808e026c02880a708de138c267802101fe08c429386ad09c9029e1df825f00a2008407f8047013608c429383b50b1e029c33684d909821e1c3d281f301263944a3f8d4b074107ce023809b00a208c41da83bf0b1e097c053866d09b213043c387a512be008407f81f306ce519c1e5849883e7115427c812f21b1029e0288047013608c41df825f076a163c053895f004203fc2d785d50b9a19acbaa83a10f8a1e94728809308aa07cc09788e883e70ed401080ff2eaa1f143d283d1296a519c30881f30797079c23f43bf808e026c028802101fe0f2c2d785cd074208c41da97550f8a1e9472883be87970144118804701360ed4028802101fe0f2c32383a12bde024c96092fa8797011c04d80510cda13641e595ef0742008407f80931ca21e843c1945e87970f4402383cb01360ed4028802101fe45cc0498321146e04bc71f9214890b19048ad445b899e079c271442b84be154a202c42b01250f8eb1083d4874b139cabe84ce82bb057404d434f8c72138483842318e1e116c2458231090e0a041a783a52f0e0b5414a83e28463116c20284850912021407f862704611226244862908b61014118c34f09161ff49a483a505a249b4118870e81ff520c07f40a7a906029a064d4830191027ea41809e8b43520c33d41c1a90607021ffd48307fd07f6a4181fc8627520c1894277a90609da00fd483003d131ea4184c68317520c0c543b9a9060ee22cfd4832f89166ea4192f68b2f520cba7458fa9065eba2c5d48318f51616a4197aa8b07520cbd44571a90621f22b5d483107914f6a41859a8a77520c2cf4531a9062522297d483120d1476a41890a8a03520c4ba44ffa9062dda27bd483182d13bea418c3089cf520c64344e5a9062c82271d48313e5133ea418a8a899b520c5f744c9a9063252262d483124d130ea418a688967520c529449ba90628ea24cd4831535122ea418c2e8913520c65a4487a9063402242d48312d5120ea418b0088ff520c4fe4461a906284a22fd48313a1116ea418a1e88b3520c5114451a906339a224d4831695111ea418c32887f520c682443da906326221ad48317a110cea418b66885b520c65e4405a9062f2a1fed48317250fb6a4189be87cf520c5e743e5a9062baa1ebd483173d0f56a418ad48783520c4c943a5a906340a1d1d48319710dde2c38092869f520c1a7896b06ee28dc155434fa90630bc3878a1d069d0ddea418bcb0e1e287c07f81e726ce4acc05b870e869f520c3158d0127f6287a014d48315aa00a422b4339a086481c25e920086335dc404d431788ee026a185c2812c7228b2169d27726ce265a042c08505a50b6e855809a8583380431142b1899e026a149c80901350a265b58bf0850b313478241c3838617ca11bd309012503fe5e08c2101fe2afc5e08c212b7e0a5c93690d712a64d2416082431431052e015814a8463431c86b415ba586196486b872b0e3601a207fc2cb16a9029e38886710cde24e426c85af2569020e0418d9280b32b4c5b296c519750146257809300a2016407f874101fe0164053851b09ee13e402884af012612ac6968f432b620ba4324857107260e346d840ff814e13dc27c84af099603fc2d2911281ff03fc25794d3014e146c2558d2d005a56c40ad40ff895e525c10e94d300b203fc02880930956083411882371ebe0a148d891071dfa0a24a208217037a4522144c0ff00a20f5c3519232850b03fc257809300b2014449e83830d463b2211bc231095e024c028805929a6525c10e820d01fe029c26c84ab008e026c90c90f5241a24f411b8363050a286cb338a16846f16442c3853d046e18042e68285143508de4fd8991030a26aa118c4ab095e024c028805929a6525c10e820d014e146c0ea80ff046e08c4144893d070e3b941ea86a324150a26a4b821d29a6024c77590f724220394a4b82171e7244dc11c817d056108de1c68f5f07023bcc87f91a507b251040de8217227d08361068237071a0e0477990ff0492469211bc23105260e1c775824921ed083610682370706466c87a82491dd108de8d8910704923bf2106ceef2342092487d41d583aa427c8578383212d07560ea909b070e424a0eac38d0702428a02cc4af03aa534c25780ff0956029c951939900b254ec28d805103b310a404941d581fe12bc02c84ab2546029c28d815b851205da07fc0ff00a212bc04983ed07ea1b7ca69874081ff056c0ba80ff0176014425780a70a363d9ca9d80931e7210a20adc0a700a2011c1e040ff80a2528c05384f709f2011cbfe80d081df2adc11281d91a21029e3218051177e1482044c41d08f501460538047011212acad89285095e4dec28c95f90826190c077861f00a203fc33e914680a3104c28c867100a2043418b81751df60fcc230405182b6014418b83f3123d03bebbd86230256006c14e40a7808e022425595b1250a2a9432185190ce257e403984af00a652f46268df510e60752044c51f0a320224afe80ee81131464afc84132fe6190c338851f095e024c023809b01de114405380892646534cc10843f046e066423d81a385d2))))) (q (q (q (ReplayFast.packedGroup 6 0x8c422b84b301da0c7443f80ff020655bc3fe87e725524d243e0879b0742072cad184d925d6024a081c87f01fe00f40498431020659bcb4d4103a8a617c430391fb0fa903b61ea823109661a3c24d40e9879a0b44302860d2859039621784ce81c300441f040d18c76126a059c03d01262c142c880fe81630d9c0588eb504863b12058c2f922ad029e07a83ab014e087c32b8619075e5f9c24940a7875603d41d797e7095601f4a6990ab003a5714bc6409da32640b425e9194812f0c84049405f870a024a023cfdf0619004ebf3849309610046068814f0c862da4029805f014e03a48778247008e4b342f3822509623ce455685a506fe2f1c2e9818d00e615dc04b8179033203842138c6d01625de49f683d1013a05440b08013002203946d381bd1b4900460088599086e1d843a880b3045e35e46d4813f1ab90276023814f00a6017c05392cd16d2190c07484b1048e08942d28bc700e6025c070842718da02c49f6831b155a3ce404e40e1829e190c4b78f95076102c60a7804700be190c0538b69048e014c07482250b4a2f1c2e98577033205e42588073012e06341bf92cd155a3ce487785e7084e31b4240831b0206188c14e801b03760d541e88013013b038432483d1029e190c79c9779008e017c0538b69048e014c07482250b4a2f1c2e98577033205e42588073012e06341bf92cd155a43bc2f3809d07f603b421b83050ec61d84996875106da14a4059409d87a20dfc2f3809d227e42f489c8acb07f24e8a04ec3d106fe179c09580b107f2027487c412b8b3210dc12e876322fa43349a88aca80275de40094103829e190c79c8b69084e5de405380470962017c123805301d208942d28bc700e631b42e98577033205e404b818d06fe4b3455690ef0bce05b429b835503760f44095801382a205840098db31bd6376c072825d0b31004e0098e311bda36d46ee855f01ca0992009c30302ea369c6c78dbf1ab603940818043002610da0bac1750abe0ba20bad27f0e8a4cb498287631be24f7a0b0cdef1bbe38b46cf8d6b1b9a38dc71283030206010c0e2415182a238b42008e2482a30fec1fc8e228257179c023814f00a6017c05392cd16d2190c07484b1048e08942d28bc700e6025c2138c6d02da0d541e88523063606341bf8aad1e7243bc07080ed016219241fd83f921f244e404ecfe705ba0274157861b23e50386070864881db03b409584370ec61eec174912f0a7504ae88390d1218243ec12e8f9c81db39a434e8769086e1922074c1d103ea023414e8537036503460a786430cae011c05384b1043e19da053c05f029e190c02380a7118e4bd449186d6814f2da40a78643095a40c4049805f00a6011c053955f03125c9494b8e5f01d231a424688b103aa10a432184ad1162011c13680d081d3053c5b48643095a024c02f8047014e5c9472f819902f2557c94b92bb031a17540c490310136196c2f380ed0b5a09b41f994d302ea0e147bd9779047e0a7c12c82f101d21fc437a835f0dde1c7416f82e10266598415e8fae81db024c1878740814f053c79c8b690c8612b48188efb014e22c424681d500a631a4049804706ca0344136842881a3014c32180ee814f053c77d84ad00be029c03e80192f9a0c3a053c14f1e723bec5b48643095a40c4049805f0136014c0239175083e16b42bb816107e606640d081750345025e321805316d231341b095b118d901de25f89791279017e023814f0c8601dc25680a714f2005c04b84fb11d619dc5b4814f00a6190c0538077292e12b404b86d714f2011c00b84fb11d60344076805f044a3edc8038205039a34ac98d405f83ea08744ae8d11084e05441d8890300bd03b653c801b003a05b403c9007053a109c3118225156e0ec40a896c7120605da068d3d7050a04ac13b8224802f005c0764097829e029c0ef819909fa134a03bc14f014e011c1258077257649bc3008efb0b5901de5b4814f0c8609fc23b81d5014e077c7d4866b0496175427d945500a6034404b80c72062011c475807683ab4bbc80340778126089402480f51e0201dc486820d047241740ea8d7505560abc16c8587139a06bc50642d9a2323ab492290c28557268c4ce846d134d09fe02384b08497053c023824a83bf190c8ec84d6814f053c02981df014e09fc22981df029e011c155824b10ad0aae43c814e84ff180c0a781df2946190c27d804711d6092e54284b083bf092c0a7864309f657ec9d5844b292e175422694a314e6084c6d5923703bd09de00d900684971abc0a7c14f046106c60f393670e021bec3e39349052e09fa0a7c42b055603fc2438297029e4254279414f8856121c15595bf01fe2da41d08529008e179c0a7827708be118431f82970796160486b92c30cb26014a1d81f903d21c2438d81b1056a491c1b981070de5053e14b95bf01fe14a411684890a5e053c12f905a829f03fc294848b013658dc24481e7045a0a5c37487170f8a546c1258f3f2fae5c344ec80d9029e0b649a6448b83ce0a5c23b96410e2e1f1479f865313b112263269538890f0aacadf83be85572da4155442b96d212cc1f6842b055603fa22ac297052a0f92215d64d07c90f2e1f6829709e609dc89a43bf893612cc1e0888d09850d9e8668e97048a436a07ec0fd063903b609595a6814f51549264047814e51a4028802101fe) (ReplayFast.packedGroup 6 0x36c06c8f448467550483e422b9ea608ac7a497591e9609dc1538d611e9e03d4458422b84da09747a794a51e9507760ee872883fb115c19384ce83d738e474f8da2837306e484f90af04ee36da0dcc1b9053e0a9c6dd41b99b6609fc851419f84fe0a9c21c41918af20e820acced3231a0924875406d867e22c405e821d2cfa085c07880bb09960d2c13594d3068a0cdcb2295750ea654b401886170d7e177c093817702ba05642558bc700da3bec06089af22e244c42d1806b0f9d05661d08231228a0ed426481fd053608fc8be414b9f9204fc8404117a3ba12f481c406d867e22c407880bd01760d2c13594d3091a01b4bac8345066e016c097849102ee195c0a6928727ea591477d8217043a00c40ae85df038a045c0cf847d054e18ac14b80b1100626bc959908926d63f4a08bc117136240348b78e95141904e67b294ff1c49024eaaf9705038a032c68d406d866e0cfc1ca405b80b612ac036805306c101b602d8093045601b432283ab095604bc1ce8139019e02f406684110826563c39a87ef03d6052c1f58441037231dc14881908273016c049822b00da19141d584ab025e0b8c30f85350e6a1fbc0f5814b07d6056409c93252b36119472d89b30176057468d823d03234c940f584ab05ca557c15f80c7046626bc6f98191139e26ac4de876f1421064611c85eb1aea42420acc73502b2064447d42e380b6024c115806d0c8a0eac255812f0af215fc13c92ef05c6195c7ca85e7002212b42fc820f006248f411e80e706a2124415883d107d604e408a815905d908ce119827701610bb61738f2f135e0274176830f06260c86709827723ed0c4e9488123097a45b476e825510dd0c3e80590211cea095472242ed9e123d6c24e8f5485c70bb4171862285db0cbc199845c85c700c408c977b095a09a4187814a845701b402d8645025e1fd41ce96b48273593c629409380b60d04255834708ba123400896eb100248f4158801925b6083425c405b80b60cfc09c809280b703fc02d83a90471016e02d845701fe0c6c2cb90fd052a45041184157a4861142049c3a9096d016e049806d073a016c2be85f9156d016e049804f00da0e740088965046204bc02d81f705c6186430e85790bf208aa049c12f00da024c0fb82070fea055c316823105c70214adf80ff0a4e0efc22a96490795055e1d4812f1f2a02141a8844f096d024e1ce812f010a0ea4036857d0b5e17e41d580ff0462149c008831b01de2504316940d216e1e8492887c10b5219842c1406d80da0c84049836107520b8a049c09300da00441ea83a1025e0c6c04280ff0a4a055c22c409380da0e84190831b01260bb419f80ff063a1184afb844885db024c03683a106420a6c17180e108a1024e036832101260b8c1b080e105c5024e049806d06360cfc1d080ff0a4a130c22f815783ce44ba049c06d07420c6c0498157067e03fc2928313225d055e03682e3064203841b0409385aa196c03683a10642140c04982e3068a433cb7582ed2c8a082c03584130bc9024e036833f2b7e581a036c3a902ae014c008806d0642108418d835d06aa00440498a6115820c7416a95ff047e04cc1b1cfa11021024e008823f0126308c66f876f1785024e099829506c6304416a97bd081a3e8438686fd0e5a1d2433382f5028a024a1b1c133052a00444e0894686ab0d54678435d86ee00441ae8c2b06bf33843b78bc886bb0d74609831d02664974421435d89c200444d89365102a1e6c28a8311052a1b220abc32107520d841af836302ae01b41af832106c20ea467c850f1cf6123440097510561055e1908361075239ec097864302ae12341d5835c86c7309c1bb8c1e80db0d7c190806d06c20d8c5a94361867e413a036c32106c20d94029801108420d8c57c8b5709c201b43ca92512c622d421b1c36306c10d960298b4306c70ea41bb436186be0c845a28b5900222d742708053169e108457d891700d90d7e1af85e7064212b414d823908ba0d145a7435f8bce0c8409783a9053608e473d845d068a12341d5835519e2190c0ab835d83aa03ba1aacab9052a336c36482d518350c861d484ab07420c841714139857604e2190c29b00420d1426484570c56108418d8231247a4bf418b851905610b8e1d0837701fd04e6248851f075636b4171812f0a3e12441d58dad064204e4227814b027504e61d58dad250e0c3c0a5925302710c8601083451f010c3e1f58176861b0a7c8ef4305896a293432b40ed832a346a014c02901d90c0e18b82b085f304f418e80111d22115a178c37f0a790b861bf853a85bf0dfc1b64093872e024a16ec39901250b661cd8092859f0d7404942bd86be024a155c38101250a9e1c38092853f0e240494285871e024a13fc393012509de1c5809284db0e34049425d8706024a125c3910125091e2188092847f0d8c04942398b22024a117c4bb0a11083625d92568137134404d420589a6026a0efc4d5013507461e1809a839b0f1404d41cb89fa026a051d7ef0145071600889de8377014c2d041b386120b3a0d1c03d087506660288588812b00fc04a418d80a22ab20bac011228d0216029808482db0a9c6594161afde14aa0a8c0112ca1053e2af859a825703441ea410388ae12cc11881030b5e16c401483a10c8e19bc24d82c905325f5c9a487fd2b7e59bcab741038b3e)) (q (ReplayFast.packedGroup 6 0x61c21a81910fd2097427a41918042079c1ac86270362094cb9c96770fd2186430e85af0ab606420d8c4a90041061e021827b0205039631c866309b213a414940438206003407f80210772117c1f68459030e118425480830c72019c15e82cf0086198c33084d909d213b412d8293029a55a40ff8d5503c607a407180e48107150404184d909d205341494043901e205c37e87150e664d9c7b8918312565ee40f18043024209540bd828c820703fc08184b28317003422c80ff03ce0f5209ec33707a900360088021010e00f409e800d25720e8411f82bb23a504f60108087007a12dc07f80110042021c1188527003e191c01e8627027a11bc22a818b0362162ca53418b88be0fb424284f2803f021c008801f0965056e18b854682af008401e84b68257138423040e1a53a2992068c3230441007e081801f01fd008609590b70042038406884550316056c0ab90fc82b70084068845501c204ac85b862b0376056c27941bb88aa42dc0c5862b055a0bb422c418b8c56117c0add42d0461055e2f781318c56056a095c15701a103861c680d1867e12ca010c0112ade06ec01080d107aa0c74961880f05f103460dd80d101c255bc3fe9349285e1cac14b801121ae04ac216813108fd04aeab7955a81a303840e983d68043034423f80d10932008407f80e1079d03460dd956f0022062c1ea84b305a20344267844f00220f54259812b0459034600883d5057e136406841bb8986065c0c5c1d301c30384261957d032d038618d80e1093211fc1eb827b03761552070c011063655bcabe84b307aa0b44070818b064a09320c5c01107aa12cc168956f0316093607f94b106c1062e00883c107aa12cc168956f0ffa0d3c93687c1063a09f40c5422d85a238741a7933f034a496418e40e18646038407f418bac3e4eac11885af0fd60ff20abc62b0022055cabe81ef074611fcb74819682af021c25a87e30c5603fcabe880308fe600c1eb40e5824217ca043c087031603940ab87970f0a136ca2f823082af039404381570316136c92d40e5810e062c0728157062e08b41d982b109b209343cb925a849b039418b822d0766077c0a683850e2a50bc96186090b3e0b1a116c0e5010e062c0ab8385045a1e5c3cf942f0e66130c0d79547078108b6217822d0f9a0c6c16d811f1f8e50fc261422d8c563f1c261418b870a021c266876f09c903961d280e5010e055cab7865081cb0e14072956f0ffa200c95e92b3045a065c9b381e1031508b604381572ade1f9c3cd8e91010e055c217838501ca0a5cab786590e661f94346875b04be4b2408f822d029a08141d98e79012205dc0d2851305e908b61c2956f010e03943fe93490fca1a3412f81570a2624aa072c0870a16133c26180e5045a021cab79264845b133c18780870a16130c07284ce844308e43074157870a004426484570c560a5cb1088030ffa078495e81570746062eaee92a501fe0c6cb33823105520e820abc0870022115c31584ef02ae1364b6d415782ae004422b83850c561ff49a48293029a08844954157810e142c00884570c561ff43c18156810f004404385ef070a08c427781cf21f9055624982c1024e589c2218e52810f08c41c28155063a13dc2308087050203fc1ff81e1045a18ac51a838682ab0e141188011027a0e2c315815509e2138c1da87fd06ae50fc3c193490f821d6ca5783a10c8e062c92084d90ce23c1c16484a90842494c9a3833282ab0e2c09e8231070a08b43158357285e3d5c85a865902aa1f1c39582c90e0a0e2492f85ab098a13341db82cd049a551c459952a8717130c1c2859f0782218424d43898b5e16c41c44087863a14c42308045010d055e264830f02ad0e16259838b016e1dec12983852da60f921c5c4b30c560ff41f6801107ce13fc9fd82c9071612a41c6d57d07ad0e2e1408327288e17dc2d7829b07135b8c1d0438587fa0fb4259862b002204f43f2868d0f8e02dc95983e704a610bc22a82a303c207041188385070f54b41d043858b625a7c12185f48313346c0c490e08707123c0b1811705610e0614f92a11e950dfe2748c56861b0c3413b82a71c050c361868e0686e70db46fe829f23810db615582851bfd0d9e0ef96bd01350d960f3846086c308c497983a082130424118435da0f237ec41c81450b723d1a1aacffb18d23dd40cd813f0dba42ba1a5d051247212f491943419ad63dd413b8f64858b38b425e8e3484f7398c07f410389860f0431386590e36126ca9c8230803f0f0408184570ae20b1426c801f2ade097c33686710b5e09ec13884c30dc6171200fc3c1007a115c118966f07420a6c31e823f003e1a6429487b0858b0b141d0966f067f0f04ab782310986196424d871b2a710b1622b82c52ade08c42cf8a34858b0f04081813d08ae00f4237863d047e127c3bc87c30d3208c215fc3c107aa1ff49a48021066e03fc25982310b0a5c6c83282c507660afa19bc4c305a212ca072d56f0ffa494418e80e507aa0be6aff849a81cb55bc3f3879b07a2004412f82f908ae03941e093fb0ffe511a072c0e506390ccea1f892b023e053425e83df02ed03960728456811f023c0ef432fa0ae371c0a18f9e822f045c8eb43139ede3de425e8f1a861f0ed411842ed887e111c85b93fa85c75b9404d42bf829a0812068c0d1267d00a601483c081b7) (q (ReplayFast.packedGroup 6 0x41402884ab1e0a5b64086903905d608f48dd8acd22c90416006804100c6052c7a784b109224714bf380bd0172525c8ef850704ba473c1ba86df005a0c0c106811680c700340318f4f025a01048409287207205ec0828d73095e0eb41d3949723be01fc8e291cf035e06b40cb812514d651f422282670b39041600684ad1ae5018e006810b1e0a12b42dc80b92fcd010600680f1008212bc03e88b1003a47142558063239e0c141bc406384ba477a020cf011e5606547e491dd008207a4a69404181e23b4c0318033008201f41d691c480c700347698f2b1f92018c7808193237606548ee937901e25fbc482903902f206640828001042208548ef90eb231a3c2c0ac93f1012a0964566886f0d3e47848b285e70ac641bc2ba8ab12cc904167958fc91e02064c8dd937901e25fbc4829039020a06548ee86dd238a078c875941103d30e9c24e91ce83c70abc30982fb05fa601c8e7407180e205145bf84dd1e9d074e1238c8081c734ec07141cd983233945a68253039e28520e4c4ad00190706255800c837712bc00641b186823dd46b5975904963d820cec00d0c86107cb82418ba92e00320c3c297052a2bb207fc1eb030e0a9c07f4187830e389a013c0272c9505a60868169041a07441f741879c4612f46cd415b833a0bfa03fc07f0639055e06a8de081531edc3df93150d3a4f7c0548de0827b5254006408f861a5d64047412b805602341134109880a0c9c5084103a1ee441c15590fe81933744197824b04ba372204fc09f04fe09b41538e18813f027c71082ab1c5102ce05980b50192039412580ff858a367a072d213097a4112064c27f04da09d205ac0b504fe09b470f40b59c6a092c90b40b383d60f1c142834a813f0a1414f921081231e4c0e4873525de59ca047c0431bfd022e0458043861a010c8e9408b9c0e37fc02d830c810f0eec597408594ce2b4c1dd8a3880932d142708b5c808b3fb414f8ffa808709fc8e7402f84ba092c6ff402984ee08ca010c6d703124f2c68d401f93460ab450a4015801a12b4029845c801b003400a801f0052133200fc0150042147400680850462005422f84ef00420f4404384470c72130c31596c10f16136414982b909fd005600f802f0042003418b8043002a0574630854e802b007c00a802f0042003418b80b506cd00be017800d276a0082017c021003e0c5c00a8087005e01140ae831903be105c99a817700925dac05c975f057642dc1ae40458042003400f831700863302017c021003e0c5c01780438116023a017c021024e330400640158042007c00683450d12223c00a800d00421a241a2888f062e41fc01e802f039a59bc95c847080530c54010401f8052007c22c83ed07820114043401f8052010c00f83d5026210ca00fc087003e00a40218045852e003401092c91fe6435a021c00d004210d42598011010e11bc31583e70cb21ff49fd86ed0e0a1e0c16480430766490426c86710dca18641f283a104763e5a021c281001a00841a283f301220f6c12840298cb6010c01484b30c7213a431590b7267d00a61a4862b0051010e1f683c10c560d22014c00d004215c427480850a820a0422b400d805203fc313800d0ffa1ddc02183bc805300840068029016603fc31384a9008a118409596da808b008418b8029016603fcb9c809f035e12a4022409f8166003407f86271c3a12ca006c00d07aa10d40c590d6805300a400680ff027a040c04f80ff0192189c01080e504a6571c0ab831c81cb040c07f81090052027c07f862707fa18e4b2c80e4820703fc014845b01fe03240818365063904f621e818b0213025c084409f801a03fc1dc813d02b6079c04f83e282b7056c05980c901fe189c168823704a5056e0598029001a10f416883fc808b011418e410381fe189c11b40e581660b4401480ff0042133c22d81568193003485b80b3020603241e08231039e126a071c6df06050326006802901fe032421e8097031613d2064c0210206032405980830bce010c07f86272b8e055c0f3856b01ca05346c9871501c5039631c829301ca13644078811102e1bf43bd87331ee211cc252415782ae4d2a081c021016600a400680ff0c4e10d41fe84b30c72025cae383ed062e079c2a3872d0eb21f1440882f505e6198c0d284d90a420c0c21083b307ba09146e582308193056c08180c90052003407f843d031610fc04b82390a91056e0598029001a03fc1e0813d03fa115c11c872e819302cc01480210206032427184c90502020a064c0b305a203fc31380210192165cae3956902af056c0a6881101c9032607f809704720322081c0b3005203fc1f683fd0b160f9c04b83270fad038e31c82d10e56203cbdc86610cc6038c0d3825b09d614b2064c32718ea08c2059c0ff08be13fc72a8705290e130a022c0212e721182014c23101660034022813d01fe0f542cf80290c72364440940b3808a010c00683d5098612cc18e859f0fb6138440788110e2a1deca8f9782808b055c08180b3001a116428080ff046201140f980c88167040c0c3802101fe0b440d88639010609f411895770bde02cc3e941b185a2008407f81e72ad24d9c0c8c14d0df649440724103801a10d41f681c10205061e27f8297001a111c07f845f03ce0a8c37d87070a8a120a081c4ff07ca131c421404381fe0034081804303ce) (ReplayFast.packedGroup 6 0x86c1358305003a0de400280730002064c8c380e5238101ce0dd826b003a0704182837901e65f9c10a805105ce147c039810f1362365a03ec05105ce06eca6981110a3203d403e9411003600749bd818d1f8220c48de411180a206eca6981c103065f9c78293412b6202e405e810d0222148411783f506cd060e0dd94d307ea060a0c9d1b5055646da0c1c1bb29a6060cc1481bb29a6060c94a801b0002014417381bb29a607040c991b51d963d1cbe983d90333260c09289e8832701440dd94d3031b26bc12081b683070144173852102ee365c7fa83d302dd023e0e081bb060a023a0bdd1c1116237fa0bcd1d123aa19748db4137aebe16ea08dc6df026e0ac206dc6d7019a036a08cc11b0232188a0bac04d1b8a29aa013c027115105be1448b6b164505860e981cc82bf136c27481cc804f07c40134159806e5ad2072c8d106462702049c0e5242d0036049800c82af5bec00640a7814e0032028c0510019054e0e3800c829f1694006414b88c60032029c0530019050e2ca800c825f0664006412d872a003208bc28700190456139800c82171b1c0064105831a0032076cbc70019037e0b0800c81b705d400640d5a5ea0032069cfb7001902be818800c81573ce4006400f801e0032054d7050019028eafc800c80c7563c0064061aabe003201fc655001900de322800c8047190c00640078cae0032001cf75000e3d9401183a70005008e0038f65006e35ac011824b00c5008e006803f00463d146b580071eca000432a80a3073e3d8423a86950d364d643de806101523cec10780ab0a7e3cd2054c023000e3d940fb855d044a3ddc0fa929880c3001c7b280231e8a057c2f58f7712de4a6201fc0231e8a35ac0038f650002155c1cf8f6108ea1a5434d93150f7a0bc40af853f0bd63cd47bb820f1e764cc47938f40800f008c7a28359007e001c1a0403f80463d140008217043a000c79d8f3504ae157c74086db0f7e0bc429f83ad1ec100de0068037095e000e00082171e76087479a81bd00463d1412b8f7529a6000c06d82490ab23ddc01f981f10e2155ca0a8f64807f00fc12486d526a61b3c37981ed04721a1a01bc00d00a2008c7a28d6b00c2037c2578f750682092c7b09759060e54ec8d585572ce23dccae18f771eb217ac3184023801a000401184ab043e35ac7ba80a3095e0d0412586df1ec20c1c67e4023801a00041098f3b04323cd40548695262a00dc0de821f015e4c9409d8d5f264e05e40158f731eb2008c131840327be195405181151ed6155caf340af8002084c79d82191e6a02a434a9315037a087c7888d0f1eb2192407b85ba815300dc000821f1ad6086479a80391eea3784127834100c73d848d580cd26f24c943244037801a00047ba812f04263cec10c8f35043e35ac06980dd1e52018c4b893792fde16ec482818d1e2206547ac8f191ee60abc43386d526260d6c0c14007801a12b40518f7507623d946b5827d01be001c79d822504ae4c7c2af93071ee610242008d5f1eee3dac78893a706123d644ae82af07d2080401b826e800f3dd47b2800701be00041078f350072378434a9359015602a42ab820702be1b642f58f77015e53a47a040af884608d2054c001041e02a479a40ab8002083c79a8f7505e2155c054c06f0da650fc0df8f4081470034029800101463d1429c8f750caa35ac0548f65068212bc00382f1029e155c2ad8f3b1eee176c13c8f39038a0584324400781be00043db87bf262a1a746f08007007221c479a820f1e7502a60068d6b00a600040518f4501be3dd432a80a904961b7c7b08f6b2eb2351c2ba820f0e3e3ddc79a8f410bd64f9a054c00d00a6028c7a285391eea35ac1cf84af1ec211d434d87bd05e20b842ab85eb1eee176c20e8f390bbe5fbc32440a3801a3dd400080a30c8a02a4055821f1ad6092c6a38f608157084c00040a981460004006864504260864a73839f2ccd028e29c8f750002028c0558d6b0426086479d8f35007206f46a490191eee157405482f08157087c00040a38002087c0d84071801a0874196406381ee028a026cdd32ed9012e0cb82d51459010629082b100121b7c8fa4035a50e357c1714009a40a097413b91ed0dba3842002c00d27b21542000c0411c06000400286df008500160029081001201041b880350a36058c08b8204806b00148408001001201041b884b126f2123c1c1816301da077a004c04b000b00040208e03028a2dfc7a7804d021606a49cc86df250e16e408b80cd052656c41ba4001801a01042578001000a4de43598371095a56c4a4a837c800b01047018071210100060208e0307620004840814516fe01347a74001801a473c8ef80050ab647842af800104f2155c257812f292e4de4837805302a200d49478fc8800b01048e783b123be380c031853906760bc43db87bf0e7e1a7400282df0012055c6f08ed301a650ca002c00d23be12bc02080630a720bc43df869d0f724c4c1d8833b239e525c70180af0156101c2008de123ba475c00290e127a2054c81c406380820ec470180351f9201347a7814500971acc8404035801a01042568e03025a050c1b8908102de56c461c8ed307a2035401a93a502ad0106006804100c6052c02584ad292e34cc17387e723761dcc864404b801a0104031814b1e9e012cbf394d304d602ec05c8ed3231a)))) (q (q (ReplayFast.packedGroup 6 0x31c0ed809124f223ec18c814d02be18d41508f2f06d2284200fc0d501be00a200bc025005a005c00086b3006e4eac2258173246e0fc4a51817102ce084c1fa807b11f615fa00bc00103924de436081370056023c4c697ef006e069493c85e1003e4b0c970948f0d6e203c2108059002e012cb4c857b073e0e9c1078207088600c4234805d023e45fc0a3808702662cca025c6590e0a1ff43e093490c3a1cd4050833d00f20ec41f7856f076624bc112814d03c2023404d8ae9030e580c02582d281371ff43e0870f02ea0214b3692c714d50236151870f02ea0214b3682c314a9016626d8318805b009404781c9131a00dc0d2812f020a03540a186d701d61364016839f07e900b61d8831b291e075a015c00126f25fbc01b85331f2a0dbc2bc857f042e2dcc1d881430bc100960e49379011e00dc02c802b004a02349f6802d025e050c2e39175044a4f34069402d811e07244c69379034a1b0418c95990059016604781c9131a4de40d280590c3a14cc1e480170e6a01e404d86c1005a5664158409b8c3e18749bc97ef011e00dc0a180ed0b8e45dc2b68ab680b3023c0e4898d006e06940b881672b4e026c02c80d50dae1364a47802c8137023c0e4898d2fde0694340802d000200dca4792e10842180c109857f2baa136c102402d805a0c74a2c825280b307244c6855700b2007e00f802c80b30164970408f8002026c0dd808e8137026c0e080a2814b26744fa89e903320382051c115066a04b204dc001011f4de408b408b863a244c9a58252810f065c043804b0776267a043c087032d012e0cb8281258a18ac0258d2e803f0c7400f96c515ed007e18e86290116023c00f8a10811f023c6749723243e52a2047d5470e561bf4b91408b96925c5c4d14045808a362a03ec5d70836028a014c051005100b60dd81c903dd00a60c48060800f0424014400180fa000409d8d5f0376001c09e8011005a022c1bf8318811700b400093271abe001c09e8011136246f2016c001027600ac003813d264a032c10580cd005a0df400885e5021d01f6003813d00a600046b9812b027501ce07f829f04fe488491584bd2095013636f8723008702cc1024007800204ec016802b264a033406586b3264e13740558043000e00dc10585e306fa043c4d88dd4808700046b99325027601e40658cef0056001c30b80370416088c046895b014900be123840517d9001631c846b09c253b2000c0010c2e001a000c02f0a9a0014017804d008607242a5833100a601cc1d683a900020cec18d81e1031601f408f817105ce20e40eb816f11a2559c217808480fb001ca9981671b5901ce6608c7f2b4d010e09e802f00a60014047807d0116010c2f48072811700bc02985cf06f635241144043861a00041b6804302f501f60478005096200bc02980bb017a239c1bd807d0002022c1b9408f800a12c4026802f0316014cc14867f2822534c07a8d232ebe310c8e58001032606340bc404d805e04f404796450aaa089c0268414811f00bc09e9645214a1552039c07d11cd013610580bb116100be002802f011e04f4039804d032e026c2c696a7147d026e18e8c13182214940c24073805e023c002807316522be45a18b87146501ce017804d032e289cb028998809b023c0028073063a06bc02691ac80e7023c017898d000a575c282402f8392023c32d813d000a00bc9bc813706f6026c0398c69268206a2039c00103924de41bd865b20ee5fbc1c080f920de03ec36e8073238d03ee8a788250cba382207cc1c906f6001c0a88619051e124c18d88b1061a05ea04dc0050cb604dc9bc90772fde072496d80f9000e241430c809b02e2068c412914f09be244a017c1c9027a00bc33f8183154a0eac07d81ad20f6097484141ad827a0724017867f03062a9407d83ab035a3f0c12e8fcc835b00bc0c18aa5027a072409f822a81f73f1407d907c830704f40e4802f0cfe00040c691d304da060a0c6c1c9054e0aac7e69083239204fc248822a83073f148e0907d092203ee09f8f4a805f07246d68c691a1600bc000826d123500be0e48dad18d2342c09e93a9005e246a047c18b011d03ce05d90e6811f03ec079808f027a00140e681af047e06345ab83772106060c8e94193839a11740e98000831b08fc0998fc51f16060e9bc837a81f7023c002818b01f60c74088ca3d021b1dbc52a40fb8392062c07d957d166503ee0e4818b052a5b140b6909513fd03ce047813d000a062c1af8b5c811f023c0c58b02811f04f4002818b0266345c6158c1914d6308c14a85252e4206140cb81c9062e08fc08d8fc480b30164217898d01e6023c19496c51911023e047957d1631023e141808e81e72a3451583bb14b10166042805901e62bfc5c38b2e81e726341a1808fad4e065a03ec0fb0521015e2358f2308cd00a64f5824713e1009eace8b42800b0014013808f0a3e14640dd807d2eb207046d68425123606cc086831900523652013c07d000a070401380070c2e15346d696d900ae089a013c005004d027eae1837a804f147c000851b00fa06ec003809f0c321b7c08d8167016500160138005037601f433f8051075622c4000975f236e0a9c8df4027837601f433f94d30382014400288b1017603cc4d79187103a009c11e407d838206ec1824073855609b48e940058376070402882e700fa) (q (ReplayFast.packedGroup 6 0x7424888b10c92423c06b827f0a1a36ba00ec013001d000e01286df08f6033499280bd018602241818019008a142c26d8003080a05bc00e8493002605a4059401d892222c4174827f2299000e01290ad1ff204fc001849102a90066012801912de0de200cc04505ce018c249801d037200ac8c380191c4a05147b240198a1a00640a28e26805701242869207005647da024d1f5240a09dc708401d808a0b9c6b9801f1162534c00e802d017602f40a885e100aa01ac02c804924060a9c8fb40498a1613840248bc90ede30aa02cd19700b243c2031c0450a160b9c26e84910036007c009801d29a600b405d80bd02a2178402a806b002e465c0818059a26233ac77140559362461c09a913d1f4e04cc12384e116c9011602281c1122501160e480450382094c17381cd063a009402a8059023e0b6c870815f23de481c12e91f700bb103c23d40599aaa06447b84055891a0e7402d91f9008e481c0af849d006a3f6a023c41110024cac07340458382011483b8047063901160e0831d03820114023d7750c56094c17381c9039a18e4023808300aa18e4237815f11ea481c9018663054e2464408405584fa073412982e7052600d40a6808b01fa07fc49587170e361c2c40b86610cc616bc20580430302180433c82b3169204fc2f58fda808f2bdc362945b052622f4384404589b25dd40228c1915ee04cc3944045a1c20c5c62184d905ce073431c8663101e205c37e87330cce0bd408f813f092607246af953b11623f6c0cf8fd6808716fc38780430b7e0114abe81c91659011602185b7008a16fc5af40458b7e1c3c02980430b7e2d449f789a906ee079c2a187ab0e0a38f2021d2ab00aa01142b2855d0086149414a862b0c6e155c02c865d055e011c3f08779094d011e234804708de046c7f68d5f2455016614a8637285e1c2440782b500b2125c33140598086149431593e080ab05fc0214045852a18ac90d8044809b0c8c2929266808b010c02283770a4a0a5431b823f0ad21ed434880be808f11ac02340458086149414a862b0c6e0114023c1c9032d011623587e10e1202fa021c5bf0086307402185b70b7e0112021c2950c5618dc023856100965ef405b87c90086125ca724043808618dc2e08047016e4acc93b81e500ca15840fc804b2f7a0a5431587c905aa4b1c0be81070225012e3158d28808f0a54315921a808716fc2db8043139601160298c2c80870a542df85c10b6e170c31b804500a60b5441a8042808b0b544b38043a8b61a4438588170e5a198c17a82d705e5010614a880f1022205c37e870b0e660a9423997bc800301c4000403f80da0002019c06f000100b610b8000804b00fc000401f843e000200ec21d0001006e1d8826080330064153827f1acd00666b7829f1ed1005e00b826d04ba47d200bd1ed054e47a2007c019001e09b41428e14801f38441259204801300240dd851b0a3e005c012800f02ce010a00cd1ed1c1609fc8f8400f80020094004805105ce005c0da851f1f76146c01b81bb0382023c2ab94d3001e085c10f821d252a0fbc00d8019003a0904b39861d05620834370802d078e024c03b82a7003e11ec1fb803302ea04944684033813a44ac76c90ed01b21742016c2e701ca1b0cbf180a4804b0004004805105ce005c28f851b006e06ec0e0808f0dbe05641308f5129a6085c10f821d252a15f42bf801d0832187404c802501ca0104155826d23f1009602882e7003e0094153804122f243d48cd8243135d009617380c1135e47c200fc2e7016226bc8f4401782e600dc00481c1011e06ec1a6851f0a36059c00b830107e2033c1048f950afe18744974017806e00240e0808f037622a411e81b500a20bbc28f834d294620b44a58de30636146c0d2829d02e609c437c83012b5e15e40e892790a4611bcb17819711a20bd4bf1872d133e27fc52789848013005c9bc808f0962002496d801f004a012c0198163268200b2019c10b092500969bc9077025e054c8ba401f802e002425893792cf6123400f81951a36059c0ef401fa6f2005c00484b1091a59ec01280370562007c00093792fde4b6c36e8723011e3f7cb3d8e3f235212c424886b3006e155c2f096992c4e15f439a8047042600cc02a815f13da01340228e8f02824d0a026c02b1de2468c04a922c80570a9c13b8e34804b005c00492db09624de404780110d82009436e967b1fbe1c8c24682b102be00a40c7820c805303fc039923904ee4892012c4b126f200dc025847b04c203c408580128013005c25893792fde00dc00480110d8200949738905052605cc01483f2804b4de400480110d8204dc00b84b10d66023c01b84911f2a1c8c246834702e6569c06381db0122059c18c811d125e018c1f885f900b60ce406089ae80131acc00b84b126f25fbc047803704d20094097810501aa43bc076815301d603dc77d80210b5e05648ba80ef062e252c18d84910ada15cc08c81df076600ac25884910d663cbc00489ab1c0a273a004c4b1092209a4359824706aa04e411c8009139626ec16589a480573cbc5078a11141608e48bd4025802e09a425893792fde00dc2f086c1004a38ac025802b062e0552025c16529a600b6026826080570fbc014d1d9013100969bc86c12fde178400b826909621acc0478037034a124436e8723091a0d1cad381732d32) (ReplayFast.packedGroup 6 0x494401181fb14d5008e31d91850e1d0086a3e813f23590076000897b14720cac9fd8a26802700040ad400d80260034528800d0026264451c8a67039e1c3a009c001003a004c006898d2af2065c4c2828103765b9c18e401d8002004c4c6800d001600740cb898506162a7200ec00100262634006800b01a22b045308a332e8a262a00cc133144d004e00080132af2065a009c001001a004cabc8a2c80270064009800d077606ec18e4019801a002c00c4013801a002c0098019800255e454e4013801a004c00c870f0c7216cc010801d05ee5b32010c001145a5d244c2401d92f60f345124019800200340058a6b032e289c009813301c200d400a80a314c500562ab8043053608fc80094151fd9004e000800d00162b4c8c58a9914ce294423582d114720b9c09980e12e760a64242803509b2148c784831918fd0036345800d2d1e00040058b2f0c7200044688add1ee21bec928918516590036000968f00161a2c599400b8016003400980010d16065a009c00100a20064282400d8002002c028831d001a289c51681af002a4b8a006c00100a20c74005800d0026065c971846b0ed6052c14c8a3e802b1dd43b687330f2e119c26c8f6300c1004e0288001063a06bc09981470d6e1aec3b6873125c6551c4c2400d80022a6435e8a6680170004028807f001600340098001001a002c028807f000200540cb8a3f08d60a640a580011b3a1ff200ac0010ede2914314805709b2018416493fb12f90036000800b00a201fc1958157144d002e0008125032e014400c807e800f00042824003800201442584001802a002c0e480010022014418a800d003a000c23e8007080a091c0104007800e04c458e832716910076006800b0002004418a801503920144011801d04a65dd4014813313462d24140832700560b2433785af0bea1f543ee86fd0e664dacaa3402b85020bcc39587152fae2d1a014c0512ddd00865c8876f163d00760068001002a00663158156801b002c0008011062a005431581c900a20034001801915ae2bc457f8af72e3204fca1f401980020144008800b03920c540068133000500360178beb064e3052001c00b000200440288003004640bc00681c908f63fa47fd825d04ee3f8401f8d86802b0004011800d0016072423d801100a20c74055801500060c5400c8a2714ce28fc52c8133053234747f494910ffa12540a540198022014418e81af003228e4515831f12f50066028831d026634740ab4015863a091c51c80138b26299a006c0cf019a0b94054400b8026072400080231f2a005402783510016014481784cb11620064016848d092202e4b5a800d004200c40ae89b2802b00040118013001600248178491002a016c17440158002008c81781c900160064009849100120762009c00b0392000400880510046005400c91751cf60084009831705b6034c2b9856d2ef5004e00080510022072400a800b003245d422e8e2b0046004a00cc00100fa054a00ac00b0002072401184cb005a004e00697410581003630f982d2ce5002e0e4800d00020044028800b08ba02ac057802302023e54246835103aa2adc027814f24f20762005c0010022008c005848d068e004c68881d5044a053c67790e6802700040088023116202ec05c90e680170004057800b04c2534c1fa400d800202bc00582610022014401180db001a0c5c0e580f300250036000802301b6014401081a10019002e000801100a206742f485df01d9000e18a80148003072400080450a164de4360800300120b9c1bd801909b6002a00cc01923ee481c36e825d23dd000e00080091362000c02180450c7a142c0d293790d821724005c1670525000e022850b000205d431581a50006270402981c9062a05849704003800200240ba800302de00f44d883770fb226ba001c001001226c4022850b07a2000c9bc86b31d3207244e984910dba0ddc202819b0681000e1e880450a16000400493790392461c202809725b60dec90640018392000400183ab11fa534c022850b2512029c73d400380060004022800b0922016c1748035250e01d418981eb028a136c85940198642481a005c003008a0b9c00c800b06a6136c06b401980020094022805d00be00740d78018803b000c02280250016136c1a9828b230e5ad400e848f05d209dc12e8e1e803b124c160812705390066a2588ba80170a4c0b582da8007000401280450a1629ec45190e1188649ec208831700a611ec073804723b2124c009800302ea27040938873135e079c0644003808a142c00090e1062e011c012841108f6310c009805f0926039c8ec8801114606bc08f80450a160b9c093812900624bbcb5a924b00d60c446128c6316e90006022850b000243846218317000622c40094003804a0004022850b21c2002c6af8c4304c21244001400b92de34b2001c3170926038c45881d880030114000848d091e5b9418b84db000602d4174400385ce0114285802500021874310848d091e0c5c23c800329a600b43e583f52ce60334062816f0b96461c2028ec88007003c01696730b96005c0af920680030114001800104c212440ec8035250e4c9426d8177005202e400540018032000c012801f099600b4000857d11ae0b04265804f116202ec05c80bd121a45542f04003804a011428582e708f602f406693250006))) (q (ReplayFast.packedGroup 5 0x4c002801b0002002c00b800500260a54008819700120064a2d87090dfa57d44ff40198002004446840178002004c0068005002e006400dc1250c7e0a54235813312ee1adc38487790292051ca2d80bf0942128c06e836b0b4e4d446f0803900765234ada40178002004c0068005002e00660cb800902d9005e00280130c7e0a542358133047e25dc8a840158002002c008800d16ae2be45948b8703762d0a009c00b000a18ac007800100222ccc021863720d64bc2007d57d0009002602180ac800b00040058011001e28f4029800500120c740d7898d28762952007c0090016014c00c40098002002c008805300360024a3495af089e55dc9c88025003e05d4173800f1f2a022467e91b900290026000800b00a6006c009834d002205d417391f1004a0024019912b002e01748f4855f2d522a5200bc00f0cfe005a004c001000a002c029801b00260044173834d02ea002484381a70356155c01291f116b645a400e85fb0112005a00ec02500ba14648f491ef04ee101c7058265005a44aa00dc00d000a002c00881bb063a044400cc005063a06bc27083bb0a22245c51940158002006c2908de30e4a4e640ec4005944e001418e805114d625fc3878203147d0016000800d14c2065c0028323064a296400595fb002216bc7cc8a6a800b002c0088a6b0002065c00c8004801b014c005c015009600040068015024a002c00e8b33032e1e645d0401d800200540068125032e00740108b2f1dce00040068015024a065c02095b325ae102c14a89310e121c2c37e87150e5a0a8c17a82f3034e06ac12d852d00d22e72010c001003a00540068125032e0484091862b0042008c09f8145034e06ac0158295008256cc31d97bd25ae210c15b85bd08161c2c3a6872d05e617ac2f682dd05b2019c24a82fd03861852015c001032e2b7401485b301d2267a014c0011659008e000800d002a04940cb801d2d210086000801d002a003409281970376350403f401d8002005400681250016234200ac015001605d200ac01d001a002c00a831d00420eec08640218002008200ac1bb003a002c0068023002a04cc0178ad30052077401b84d909d200aa017c00b005e000454e862914d64fec4ca402f803a04cc0118015001600340ee84d909d20094015c0350a420b9c02e8f8d1fb63f4c0a2825d1afe0eac7e84015803a1acc004800b00520054564829b026608fc7ed809f1fd90056005801d001200a49278009034a005499c8a62802b1acc099801480532b4c5628043047e04cc1b1941e8047000418e800d0016008c0d78021832e00845354023863a0074005808500160c7412385170f2a) (q (ReplayFast.packedGroup 3 0xa54000800b0022602484a846b004500060068005000255f400d40018006004c0028001024a002404080148013000c00680050376009a000c003001a004c01581bb2bae0002001c00d000a55f400180130012007c00e8017039e008a004c005002618ac004802500420d0c0f380292eee0062010c0050c5600241a18020804b004c002862b00120d0c0124001800207ba015c001131900960008b28804700044ff40218002267a00fc001166500760008cb6803700040b6401980022b7200bc0011741004e000800f032d00260028013052a005c00c8377009a0004292800b002200242ff89fe8013000400481968033) (ReplayFast.packedGroup 1 0x180130012000431395d68007000c00281bb000d0026004800b0022003c00f4009800a002c00880092d8a0072004c641000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38137 : (runProg 6 (evenMask 217) (s38137,get4 s38137 0) p38137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h78 h84 h90 h91 h94 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s38137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R Z7292 u116 116),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),(R Z5285 u86 86),(R Z7785 u116 116),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5616 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6842 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4311 u90 90),(R Z7448 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5363 u90 90),Z1197,Z1197⟩,⟨(R Z2131 u107 107),Z5706,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3325,Z6933,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4455 u96 96) u117 117),Z7552,(R u1 Z389 1)⟩,⟨(R u1 Z1668 1),(R (R Z5441 u91 91) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2449 u107 107),(R Z5869 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3568,Z7038,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5196 u86 86) u90 90),Z7675,(R u7 Z714 7)⟩,⟨Z1819,(R Z5525 u93 93),Z1819,Z1819⟩,⟨(R Z2664 u116 116),Z6756,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3724,Z7185,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4192 u86 86) u90 90),Z7334,(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z5310 u86 86),(R Z7821 u116 116),(R u84 Z1017 84)⟩,⟨Z2030,(R Z5641 u96 96),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6861 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4347 u91 91),Z7471,(R u78 Z291 78)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R (R u43 Z2212 43) u44 44),Z5765,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3373,Z6960,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z443 12),Z4508,(R Z7591 u28 28),(R u12 Z443 12)⟩,⟨Z1724,(R Z5462 u91 91),Z1724,Z1724⟩,⟨(R (R Z2504 u110 110) u128 128),Z6245,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3609,(R Z7072 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5214 u86 86) u91 91),Z7713,(R u71 Z751 71)⟩,⟨Z1848,(R Z5550 u93 93),Z1848,Z1848⟩,⟨Z2732,Z6776,Z2732,Z2732⟩,⟨Z3775,Z7209,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4252 u86 86),Z7367,(R u1 Z42 1)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R Z5328 u90 90) u93 93),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨Z2059,Z5664,Z2059,Z2059⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6886,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4384 u93 93),Z7496,(R u71 Z325 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5407 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z6983,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z548 12),Z4654,Z7618,(R u12 Z548 12)⟩,⟨Z1753,(R Z5487 u91 91),Z1753,Z1753⟩,⟨(R Z2581 u54 54),Z6715,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3644,Z7113,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5234 u86 86) u93 93),(R Z7741 u28 28),(R u1 Z819 1)⟩,⟨Z1898,(R Z5575 u93 93),Z1898,Z1898⟩,⟨Z2842,Z6794,Z2842,Z2842⟩,⟨Z3801,(R Z7248 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4288 u90 90),Z7414,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5346 u90 90) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2079,(R Z5689 u117 117),Z2079,Z2079⟩,⟨(R (R Z3233 u61 61) u64 64),Z6905,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4420 u93 93),Z7519,(R u7 Z341 7)⟩,⟨Z1578,(R (R Z5424 u91 91) u93 93),Z1578,Z1578⟩,⟨(R u43 Z2407 43),Z5846,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3521,Z7006,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),Z4704,(R Z7645 u28 28),(R Z651 u93 93)⟩,⟨Z1771,(R (R Z5504 u91 91) u117 117),Z1771,Z1771⟩,⟨Z2626,(R Z6738 u28 28),Z2626,Z2626⟩,⟨Z3690,Z7147,Z3690,Z3690⟩⟩,⟨⟨Z864,(R (R Z5254 u86 86) u117 117),(R Z7762 u28 28),Z864⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5595 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2875 u117 117),Z6815,(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z3835,Z7267,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R Z7305 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R Z5290 u86 86),(R Z7796 u116 116),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),(R (R Z5628 u96 96) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2937 57),(R Z6847 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4318 u91 91) u96 96),Z7454,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,(R Z5370 u90 90),Z1206,Z1206⟩,⟨(R Z2161 u46 46),Z5716,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z6940,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z405 1),(R Z4462 u96 96),(R Z7564 u116 116),(R u1 Z405 1)⟩,⟨(R u65 Z1692 65),(R Z5446 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u107 107),Z5977,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5201 u86 86) u90 90),(R Z7690 u28 28),(R u7 Z722 7)⟩,⟨Z1825,(R Z5530 u93 93),Z1825,Z1825⟩,⟨Z2671,Z6761,Z2671,Z2671⟩,⟨Z3738,Z7191,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4200 u86 86) u93 93),Z7340,(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5315 u90 90) u91 91),Z7826,(R (R u84 Z1021 84) u116 116)⟩,⟨Z2038,(R Z5645 u96 96),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6867 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4356 u91 91) u117 117),(R Z7477 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2279 108),Z5769,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3380,Z6965,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z484 78),Z4548,(R Z7596 u28 28),(R u78 Z484 78)⟩,⟨Z1735,(R Z5467 u91 91),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6425,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z7077,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5218 u86 86) u91 91) u117 117),Z7720,(R u12 Z765 12)⟩,⟨(R u108 Z1855 108),(R (R Z5562 u93 93) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6781,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,Z7221,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4259 u90 90) u93 93),Z7380,(R u65 Z62 65)⟩,⟨Z1088,(R (R Z5333 u90 90) u93 93),Z1088,Z1088⟩,⟨Z2067,(R Z5668 u117 117),Z2067,Z2067⟩,⟨(R (R Z3069 u91 91) u107 107),Z6890,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4396 u93 93),Z7503,(R u71 Z329 71)⟩,⟨Z1553,(R Z5411 u90 90),Z1553,Z1553⟩,⟨Z2334,Z5822,Z2334,Z2334⟩,⟨Z3449,(R Z6990 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4665,(R Z7625 u116 116),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1757,(R Z5491 u91 91),Z1757,Z1757⟩,⟨(R Z2586 u54 54),Z6719,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3656,(R Z7129 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5239 u86 86) u96 96),(R (R Z7746 u28 28) u116 116),(R u1 Z827 1)⟩,⟨(R Z1920 u117 117),(R Z5580 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2849,Z6799,Z2849,Z2849⟩,⟨Z3818,(R Z7252 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4295 u90 90),Z7425,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z3255,Z6911,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z361 71),(R Z4426 u96 96),(R Z7525 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z5428 u91 91) u93 93),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨(R u43 Z2413 43),Z5851,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3530,Z7011,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z683 78),(R Z4711 u117 117),Z7652,(R u78 Z683 78)⟩,⟨(R u43 Z1779 43),(R (R Z5509 u93 93) u96 96),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2637,Z6742,Z2637,Z2637⟩,⟨Z3696,(R Z7156 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z884,(R Z5258 u86 86),Z7769,Z884⟩,⟨Z1957,(R Z5600 u96 96),Z1957,Z1957⟩,⟨Z2884,Z6821,Z2884,Z2884⟩,⟨Z3854,Z7273,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,Z7321,(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R Z5295 u86 86),(R Z7801 u116 116),(R u84 Z999 84)⟩,⟨(R u71 Z2012 71),(R Z5632 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6851,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4324 u91 91),Z7460,Z247⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5375 u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2177 108),Z5730,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3339,Z6948,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R Z4468 u96 96),(R Z7578 u28 28),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),(R (R Z5450 u91 91) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6077,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3579,Z7048,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5205 u86 86) u90 90),Z7697,(R u71 Z736 71)⟩,⟨Z1834,(R Z5539 u93 93),Z1834,Z1834⟩,⟨Z2678,Z6767,Z2678,Z2678⟩,⟨Z3754,Z7196,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u86 86),Z7347,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z5320 u90 90) u91 91),Z7834,Z1038⟩,⟨Z2047,(R Z5650 u96 96),Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z6872 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4364 u91 91),Z7482,(R u7 Z316 7)⟩,⟨(R Z1362 u28 28),(R (R Z5399 u90 90) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5777,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3386,(R Z6972 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4577,(R Z7603 u116 116),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1741,(R Z5471 u91 91),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6545 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z7084,Z3618,Z3618⟩⟩,⟨⟨Z778,(R (R (R Z5222 u86 86) u93 93) u96 96),(R Z7725 u116 116),Z778⟩,⟨(R Z1867 u116 116),(R Z5566 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2826,Z6785,Z2826,Z2826⟩,⟨Z3787,Z7232,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4266 u90 90),(R Z7390 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5337 u90 90) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z5680,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6894,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4404 u93 93),Z7507,(R u71 Z333 71)⟩,⟨Z1557,(R Z5415 u90 90),Z1557,Z1557⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5828 u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3491,(R Z6995 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z620 u14 14),Z4671,(R Z7633 u28 28),(R Z620 u14 14)⟩,⟨Z1761,(R (R Z5495 u91 91) u117 117),Z1761,Z1761⟩,⟨(R (R Z2610 u116 116) u122 122),Z6724,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3663,(R Z7134 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5245 u86 86) u96 96),(R Z7751 u28 28),(R u65 Z845 65)⟩,⟨Z1924,(R Z5586 u93 93),Z1924,Z1924⟩,⟨Z2858,(R Z6804 u116 116),Z2858,Z2858⟩,⟨Z3825,Z7257,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4299 u90 90) u117 117),Z7438,Z141⟩,⟨(R u71 Z1167 71),(R Z5355 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5697,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6919,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4438 u96 96),(R Z7537 u116 116),(R u71 Z365 71)⟩,⟨Z1614,(R (R Z5432 u91 91) u96 96),Z1614,Z1614⟩,⟨Z2429,Z5856,Z2429,Z2429⟩,⟨Z3546,Z7019,Z3546,Z3546⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4724,(R Z7658 u116 116),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1797,(R (R Z5514 u93 93) u96 96),Z1797,Z1797⟩,⟨Z2656,Z6748,Z2656,Z2656⟩,⟨Z3712,Z7162,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z894 84),(R Z5265 u86 86),(R Z7774 u116 116),(R u84 Z894 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5607 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6826,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3861,Z7278,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,Z7326,(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R Z5301 u86 86),(R Z7810 u116 116),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),(R Z5637 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6856,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4337 u91 91),Z7465,(R Z271 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5379 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2204 43),Z5752,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3353,Z6953,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R Z7586 u116 116),(R u65 Z430 65)⟩,⟨Z1706,(R Z5454 u91 91),Z1706,Z1706⟩,⟨(R u108 Z2485 108),Z6205,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3594,Z7063,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5209 u86 86) u91 91) u96 96),Z7705,(R u71 Z745 71)⟩,⟨(R Z1843 u44 44),(R Z5544 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2689 u20 20),Z6771,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3760,Z7201,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4236 u86 86),(R Z7357 u28 28),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5324 u90 90) u91 91),(R Z7846 u116 116),Z1049⟩,⟨Z2055,Z5656,Z2055,Z2055⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6881 u116 116),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4371 u93 93) u96 96),Z7490,(R u71 Z320 71)⟩,⟨(R Z1366 u28 28),(R Z5403 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5786,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3434,Z6977,Z3434,Z3434⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4622,Z7612,(R (R Z541 u76 76) u107 107)⟩,⟨Z1749,(R Z5483 u91 91),Z1749,Z1749⟩,⟨Z2560,Z6661,Z2560,Z2560⟩,⟨Z3633,Z7101,Z3633,Z3633⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5228 u86 86) u93 93),(R Z7735 u28 28),(R (R Z809 u76 76) u96 96)⟩,⟨Z1893,(R Z5570 u93 93),Z1893,Z1893⟩,⟨Z2831,Z6790,Z2831,Z2831⟩,⟨Z3794,Z7241,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4275 u90 90),Z7405,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5341 u90 90) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2075,Z5685,Z2075,Z2075⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6899 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4414 u93 93),Z7514,(R u7 Z337 7)⟩,⟨Z1564,(R (R Z5419 u91 91) u93 93),Z1564,Z1564⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3505,Z7001,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z626 78),Z4691,Z7637,(R u78 Z626 78)⟩,⟨Z1765,(R Z5500 u91 91),Z1765,Z1765⟩,⟨Z2617,Z6731,Z2617,Z2617⟩,⟨Z3674,Z7140,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z853 65),(R Z5250 u86 86),(R Z7756 u28 28),(R u65 Z853 65)⟩,⟨Z1937,(R Z5591 u96 96),Z1937,Z1937⟩,⟨Z2869,Z6809,Z2869,Z2869⟩,⟨Z3829,Z7262,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4306 u90 90),(R Z7444 u28 28),(R u84 Z183 84)⟩,⟨(R u71 Z1174 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5701,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z369 71),(R Z4446 u96 96),Z7546,(R u71 Z369 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5437 u91 91) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z5861,Z2437,Z2437⟩,⟨Z3551,Z7024,Z3551,Z3551⟩⟩,⟨⟨Z705,Z4732,Z7662,Z705⟩,⟨(R Z1815 u107 107),(R (R Z5520 u93 93) u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2660 u116 116),Z6752,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3718,(R Z7170 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z932,(R Z5270 u86 86),(R Z7780 u116 116),Z932⟩,⟨(R u7 Z1981 7),(R Z5612 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z6834,Z2914,Z2914⟩,⟨Z3866,Z7284,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,Z7295,(R u1 Z4 1)⟩,⟨Z943,(R Z5286 u86 86),Z7788,Z943⟩,⟨(R u7 Z1992 7),(R Z5625 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6843 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4312 u90 90),(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1202,(R Z5365 u90 90),Z1202,Z1202⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4456 u96 96) u117 117),Z7554,(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R (R Z5442 u91 91) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u107 107),(R Z5871 u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3569,Z7040,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5197 u86 86) u90 90),(R Z7676 u116 116),(R u7 Z716 7)⟩,⟨Z1821,(R Z5526 u93 93),Z1821,Z1821⟩,⟨Z2667,Z6757,Z2667,Z2667⟩,⟨Z3733,Z7188,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4195 u86 86) u91 91),Z7336,(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5312 u86 86),Z7822,(R (R u84 Z1018 84) u116 116)⟩,⟨Z2031,(R Z5642 u96 96),Z2031,Z2031⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6863,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4348 u91 91),(R Z7472 u116 116),(R Z296 u86 86)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u43 Z2213 43) u44 44),Z5766,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3375,(R Z6961 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z454 12),Z4510,(R Z7592 u28 28),(R u12 Z454 12)⟩,⟨Z1726,(R Z5463 u91 91),Z1726,Z1726⟩,⟨Z2507,Z6325,Z2507,Z2507⟩,⟨Z3610,Z7073,Z3610,Z3610⟩⟩,⟨⟨Z754,(R (R Z5215 u86 86) u91 91),Z7715,Z754⟩,⟨(R u108 Z1849 108),(R Z5559 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2735,(R Z6777 u116 116),Z2735,Z2735⟩,⟨Z3776,(R Z7213 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4254 u90 90) u91 91),(R Z7368 u116 116),(R u1 Z43 1)⟩,⟨Z1077,(R (R Z5329 u90 90) u93 93),Z1077,Z1077⟩,⟨Z2061,Z5665,Z2061,Z2061⟩,⟨(R u121 Z3045 121),Z6887,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4391 u93 93),(R Z7499 u116 116),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5408 u90 90) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5819 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,Z6984,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z551 12),(R Z4658 u117 117),Z7620,(R u12 Z551 12)⟩,⟨Z1754,(R Z5488 u91 91),Z1754,Z1754⟩,⟨(R Z2582 u54 54),Z6716,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3645,Z7122,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5235 u86 86) u96 96),(R Z7742 u28 28),(R u1 Z821 1)⟩,⟨Z1899,(R Z5576 u93 93),Z1899,Z1899⟩,⟨Z2843,Z6795,Z2843,Z2843⟩,⟨Z3803,(R Z7249 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4291 u90 90),Z7416,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5347 u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z5690,Z2080,Z2080⟩,⟨(R (R Z3234 u61 61) u64 64),Z6906,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4422 u96 96),(R Z7520 u116 116),(R u7 Z342 7)⟩,⟨Z1579,(R (R Z5425 u91 91) u93 93),Z1579,Z1579⟩,⟨(R u43 Z2408 43),(R Z5848 u117 117),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3522,(R Z7007 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z679 78),Z4706,(R Z7646 u28 28),(R u78 Z679 78)⟩,⟨(R u43 Z1773 43),(R Z5506 u91 91),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2629,Z6739,Z2629,Z2629⟩,⟨Z3691,Z7152,Z3691,Z3691⟩⟩,⟨⟨Z873,(R Z5255 u86 86),(R (R Z7766 u28 28) u116 116),Z873⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5596 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2876,Z6817,Z2876,Z2876⟩,⟨Z3837,Z7269,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z7311,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z5292 u86 86),Z7797,(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R Z5629 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6848,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4319 u91 91) u96 96),Z7455,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5371 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5725,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3333,Z6941,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R Z4464 u96 96),Z7567,(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z5447 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6001,Z2454,Z2454⟩,⟨Z3575,Z7045,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5202 u86 86) u90 90),(R Z7691 u28 28),(R u7 Z723 7)⟩,⟨Z1828,(R Z5531 u93 93),Z1828,Z1828⟩,⟨Z2672,(R Z6762 u116 116),Z2672,Z2672⟩,⟨Z3739,(R Z7192 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4204 u86 86) u96 96),Z7342,(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5316 u90 90) u91 91),(R Z7830 u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2041,(R Z5646 u96 96),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6868,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4359 u91 91),Z7478,(R u7 Z306 7)⟩,⟨Z1352,(R Z5396 u90 90),Z1352,Z1352⟩,⟨(R u108 Z2280 108),(R Z5770 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3382,Z6968,Z3382,Z3382⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4562,Z7597,(R (R Z490 u76 76) u90 90)⟩,⟨Z1738,(R Z5468 u91 91),Z1738,Z1738⟩,⟨(R u57 Z2521 57),Z6457,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,Z7079,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5219 u86 86) u91 91),(R Z7721 u116 116),(R u12 Z775 12)⟩,⟨Z1857,(R Z5563 u93 93),Z1857,Z1857⟩,⟨(R (R Z2743 u54 54) u61 61),Z6782,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,Z7227,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4262 u90 90) u96 96),(R Z7381 u116 116),(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5334 u90 90) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2068,Z5669,Z2068,Z2068⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R Z4399 u93 93),Z7504,(R u71 Z330 71)⟩,⟨Z1554,(R (R Z5412 u90 90) u117 117),Z1554,Z1554⟩,⟨Z2336,(R Z5824 u117 117),Z2336,Z2336⟩,⟨Z3470,(R Z6992 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4666,Z7626,(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1758,(R Z5492 u91 91),Z1758,Z1758⟩,⟨Z2596,Z6720,Z2596,Z2596⟩,⟨Z3658,(R Z7130 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5241 u86 86) u96 96),(R Z7747 u28 28),(R u1 Z830 1)⟩,⟨(R Z1921 u117 117),(R (R Z5582 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2850,Z6800,Z2850,Z2850⟩,⟨Z3821,(R Z7254 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4296 u90 90),Z7428,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5351 u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5694 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3257,(R Z6915 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z362 71),(R Z4430 u96 96),(R Z7526 u28 28),(R u71 Z362 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5429 u91 91) u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u43 Z2418 43),Z5852,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3531,(R Z7014 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4716 u117 117),Z7653,(R u94 (R u78 Z684 78) 94)⟩,⟨(R u43 Z1782 43),(R (R Z5510 u93 93) u96 96),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2651,Z6743,Z2651,Z2651⟩,⟨Z3707,Z7158,Z3707,Z3707⟩⟩,⟨⟨(R Z885 u20 20),(R Z5261 u86 86),Z7770,(R Z885 u20 20)⟩,⟨Z1963,(R Z5601 u96 96),Z1963,Z1963⟩,⟨Z2885,Z6822,Z2885,Z2885⟩,⟨Z3858,Z7275,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),(R Z5296 u86 86),Z7803,(R u84 Z1001 84)⟩,⟨(R u71 Z2013 71),(R Z5633 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6853,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4328 u91 91),Z7461,(R Z268 u14 14)⟩,⟨Z1235,(R Z5376 u90 90),Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5748 u117 117),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3341,(R Z6949 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),Z4472,Z7579,(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),(R Z5451 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6173,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3589,Z7050,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5206 u86 86) u90 90),Z7699,(R u71 Z739 71)⟩,⟨Z1837,(R Z5540 u93 93),Z1837,Z1837⟩,⟨Z2680,Z6768,Z2680,Z2680⟩,⟨Z3756,Z7197,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R Z4227 u86 86),(R Z7351 u116 116),Z35⟩,⟨Z1044,(R (R Z5321 u90 90) u91 91),(R Z7835 u116 116),Z1044⟩,⟨Z2051,(R Z5652 u96 96),Z2051,Z2051⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6873,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4366 u91 91),(R Z7486 u116 116),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5400 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5778,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3388,Z6973,Z3388,Z3388⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4582,Z7604,(R u43 (R u12 Z503 12) 43)⟩,⟨Z1743,(R Z5472 u91 91),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6549 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5223 u86 86) u93 93),(R Z7730 u116 116),(R Z782 u14 14)⟩,⟨Z1871,(R Z5567 u93 93),Z1871,Z1871⟩,⟨Z2827,Z6786,Z2827,Z2827⟩,⟨Z3789,Z7233,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4267 u90 90),Z7396,(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5338 u90 90) u93 93),Z1129,Z1129⟩,⟨Z2072,Z5681,Z2072,Z2072⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6895,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4407 u93 93) u117 117),(R Z7510 u116 116),Z334⟩,⟨Z1559,(R Z5416 u90 90),Z1559,Z1559⟩,⟨(R (R Z2345 u110 110) u125 125),Z5831,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,(R Z6996 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z621 u14 14),Z4675,Z7634,(R Z621 u14 14)⟩,⟨Z1762,(R Z5496 u91 91),Z1762,Z1762⟩,⟨(R (R Z2611 u118 118) u122 122),Z6725,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3666,(R (R Z7135 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5246 u86 86) u96 96),(R (R Z7752 u28 28) u116 116),(R u65 Z847 65)⟩,⟨Z1925,(R Z5587 u96 96),Z1925,Z1925⟩,⟨Z2859,Z6806,Z2859,Z2859⟩,⟨Z3826,Z7258,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4300 u90 90) u117 117),Z7439,(R u12 Z156 12)⟩,⟨(R u71 Z1169 71),(R Z5356 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5698 u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6920,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4440 u96 96),Z7539,(R u71 Z366 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5433 u91 91) u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R Z5857 u117 117),Z2430,Z2430⟩,⟨Z3547,(R Z7020 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4727,Z7659,(R u94 (R u78 Z692 78) 94)⟩,⟨Z1803,(R (R Z5515 u93 93) u96 96),Z1803,Z1803⟩,⟨Z2657,Z6749,Z2657,Z2657⟩,⟨Z3713,Z7164,Z3713,Z3713⟩⟩,⟨⟨(R u84 Z906 84),(R Z5266 u86 86),Z7776,(R u84 Z906 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5609 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6830,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3862,Z7280,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,Z7327,(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R Z5303 u86 86) u117 117),(R Z7815 u116 116),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R Z5638 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4340 u91 91),(R Z7466 u116 116),(R Z272 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5380 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u43 Z2206 43),Z5761,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3357,Z6954,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R Z7588 u28 28),(R u65 Z431 65)⟩,⟨Z1712,(R Z5456 u91 91),Z1712,Z1712⟩,⟨(R u108 Z2487 108),Z6209,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3596,(R Z7066 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5210 u86 86) u91 91),Z7707,(R u71 Z746 71)⟩,⟨(R Z1844 u44 44),(R Z5546 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2690 u20 20),Z6772,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3762,Z7203,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4243 u86 86),(R (R Z7360 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5325 u90 90) u91 91),(R Z7848 u116 116),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2056,Z5657,Z2056,Z2056⟩,⟨(R u57 Z3031 57),Z6882,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4372 u93 93) u96 96),(R Z7491 u28 28),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R Z5404 u90 90) u117 117),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2295,Z5787,Z2295,Z2295⟩,⟨Z3437,Z6979,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4644,Z7613,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1750,(R (R Z5484 u91 91) u117 117),Z1750,Z1750⟩,⟨Z2563,(R Z6665 u116 116),Z2563,Z2563⟩,⟨Z3635,Z7102,Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R Z5229 u86 86) u93 93),(R Z7736 u28 28),Z811⟩,⟨Z1894,(R Z5571 u93 93),Z1894,Z1894⟩,⟨Z2833,(R Z6791 u116 116),Z2833,Z2833⟩,⟨Z3795,Z7242,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4283 u90 90),(R Z7409 u116 116),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5342 u90 90) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z5686,Z2076,Z2076⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z338 7),(R Z4415 u93 93),Z7515,(R u7 Z338 7)⟩,⟨Z1566,(R (R Z5420 u91 91) u93 93),Z1566,Z1566⟩,⟨(R u43 Z2402 43),Z5838,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3506,Z7002,Z3506,Z3506⟩⟩,⟨⟨(R u78 Z629 78),(R Z4695 u117 117),Z7638,(R u78 Z629 78)⟩,⟨Z1766,(R Z5501 u91 91),Z1766,Z1766⟩,⟨Z2619,Z6735,Z2619,Z2619⟩,⟨Z3675,Z7142,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R Z5251 u86 86),(R (R Z7757 u28 28) u116 116),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5592 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2872 u117 117),Z6811,(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z3830,(R Z7263 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4307 u90 90),(R Z7445 u28 28),(R u84 Z186 84)⟩,⟨(R u71 Z1175 71),(R Z5360 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5702 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R Z4450 u96 96),Z7547,(R u71 Z370 71)⟩,⟨Z1659,(R (R Z5438 u91 91) u96 96),Z1659,Z1659⟩,⟨Z2441,Z5862,Z2441,Z2441⟩,⟨Z3563,(R Z7025 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5193 u86 86) u90 90) u91 91),Z7667,(R u7 Z707 7)⟩,⟨(R Z1816 u107 107),(R Z5521 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2661 u116 116),Z6753,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3719,Z7171,Z3719,Z3719⟩⟩,⟨⟨(R Z938 u20 20),(R Z5274 u86 86),Z7781,(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),(R (R Z5613 u96 96) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6839 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨Z3868,(R Z7285 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7298,(R u1 Z5 1)⟩,⟨(R u84 Z944 84),(R Z5287 u86 86),(R Z7789 u116 116),(R u84 Z944 84)⟩,⟨(R u7 Z1993 7),(R Z5626 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2933 57),(R Z6845 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4315 u91 91) u93 93),(R Z7452 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5367 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5710,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3327,Z6935,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z398 1),(R Z4458 u96 96),(R Z7555 u116 116),(R u1 Z398 1)⟩,⟨(R u1 Z1675 1),(R Z5443 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2451,Z5872,Z2451,Z2451⟩,⟨Z3570,Z7042,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5198 u86 86) u90 90),Z7677,(R u7 Z719 7)⟩,⟨Z1822,(R Z5527 u93 93),Z1822,Z1822⟩,⟨Z2668,Z6758,Z2668,Z2668⟩,⟨Z3735,Z7189,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4196 u86 86) u91 91),Z7337,(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5313 u90 90) u91 91) u93 93),Z7824,(R (R u84 Z1019 84) u116 116)⟩,⟨Z2033,(R (R Z5643 u96 96) u117 117),Z2033,Z2033⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6864,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4350 u91 91),Z7474,(R u7 Z302 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5393 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u43 Z2214 43) u44 44),Z5767,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,⟨Z3376,Z6962,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z456 12),Z4524,(R Z7594 u28 28),(R u12 Z456 12)⟩,⟨Z1729,(R Z5465 u91 91),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6377,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7075,Z3611,Z3611⟩⟩,⟨⟨Z758,(R (R Z5216 u86 86) u91 91),(R Z7716 u116 116),Z758⟩,⟨Z1851,(R Z5560 u93 93),Z1851,Z1851⟩,⟨Z2738,Z6779,Z2738,Z2738⟩,⟨Z3778,(R Z7217 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4255 u90 90) u91 91),Z7372,(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5330 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2062,Z5666,Z2062,Z2062⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4392 u93 93),Z7501,(R u71 Z327 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5409 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5820,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,Z6985,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z557 12),(R Z4659 u117 117),(R Z7621 u116 116),(R u12 Z557 12)⟩,⟨Z1755,(R Z5489 u91 91),Z1755,Z1755⟩,⟨Z2584,Z6717,Z2584,Z2584⟩,⟨Z3649,Z7123,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5236 u86 86) u96 96),(R Z7743 u28 28),(R u1 Z823 1)⟩,⟨Z1902,(R Z5578 u93 93),Z1902,Z1902⟩,⟨Z2847,Z6797,Z2847,Z2847⟩,⟨Z3805,(R Z7250 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4292 u90 90),Z7417,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2081,Z5691,Z2081,Z2081⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6907 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4423 u96 96),(R Z7522 u28 28),(R u7 Z343 7)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R Z5426 u91 91) u93 93),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2411,(R Z5849 u117 117),Z2411,Z2411⟩,⟨Z3524,Z7009,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z680 78),Z4708,(R Z7647 u28 28),(R u78 Z680 78)⟩,⟨(R u43 Z1776 43),(R Z5507 u91 91),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2632,Z6740,Z2632,Z2632⟩,⟨Z3692,Z7153,Z3692,Z3692⟩⟩,⟨⟨Z881,(R Z5256 u86 86),(R Z7767 u28 28),Z881⟩,⟨Z1951,(R Z5597 u96 96),Z1951,Z1951⟩,⟨(R Z2877 u117 117),Z6818,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3840,(R Z7270 u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,Z7314,(R u1 Z14 1)⟩,⟨(R u84 Z997 84),(R Z5293 u86 86),Z7798,(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R Z5630 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6849,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4320 u91 91) u96 96),Z7458,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1215 84),(R Z5372 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2164 108),Z5727,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3335,(R Z6944 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),(R Z4466 u96 96),(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R Z5448 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6005,Z2463,Z2463⟩,⟨Z3577,Z7046,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5203 u86 86) u90 90),(R Z7692 u28 28),(R u7 Z725 7)⟩,⟨Z1830,(R Z5532 u93 93),Z1830,Z1830⟩,⟨Z2674,Z6763,Z2674,Z2674⟩,⟨Z3750,Z7193,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4208 u86 86),Z7344,(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5317 u90 90) u91 91),Z7831,Z1032⟩,⟨Z2042,(R (R Z5647 u96 96) u117 117),Z2042,Z2042⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R Z4360 u91 91),Z7480,(R u7 Z309 7)⟩,⟨Z1355,(R Z5397 u90 90),Z1355,Z1355⟩,⟨(R u108 Z2282 108),Z5771,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3384,(R Z6969 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z493,Z4564,Z7598,Z493⟩,⟨Z1739,(R (R Z5469 u91 91) u117 117),Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z6469,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7080 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5220 u86 86) u91 91),Z7722,(R u12 Z776 12)⟩,⟨(R u108 Z1859 108),(R Z5564 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6783 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3784,Z7229,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4263 u90 90) u96 96),Z7383,(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5335 u90 90) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2069,Z5670,Z2069,Z2069⟩,⟨(R (R Z3092 u44 44) u64 64),Z6892,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4400 u93 93),Z7505,(R u71 Z331 71)⟩,⟨Z1555,(R (R Z5413 u90 90) u117 117),Z1555,Z1555⟩,⟨Z2339,Z5825,Z2339,Z2339⟩,⟨Z3472,(R Z6993 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z599,Z4668,(R Z7630 u116 116),Z599⟩,⟨Z1759,(R Z5493 u91 91),Z1759,Z1759⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6722,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3660,(R Z7131 u28 28),Z3660,Z3660⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5242 u86 86) u96 96),(R Z7748 u28 28),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R (R Z5583 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2856,Z6801,Z2856,Z2856⟩,⟨Z3823,(R (R Z7255 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4297 u90 90) u117 117),(R Z7432 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5352 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5695,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6916,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4431 u96 96),Z7531,(R u71 Z363 71)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5430 u91 91) u93 93),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u43 Z2420 43),Z5854,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3534,Z7016,Z3534,Z3534⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4719 u117 117),Z7654,(R u94 (R u78 Z686 78) 94)⟩,⟨Z1788,(R (R Z5511 u93 93) u96 96),Z1788,Z1788⟩,⟨Z2652,Z6745,Z2652,Z2652⟩,⟨Z3708,Z7160,Z3708,Z3708⟩⟩,⟨⟨(R Z887 u20 20),(R Z5262 u86 86),Z7771,(R Z887 u20 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5605 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2888,Z6823,Z2888,Z2888⟩,⟨Z3859,(R Z7276 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7323,(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R Z5297 u86 86),(R Z7806 u116 116),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R Z5635 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6854 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4330 u91 91),Z7462,(R Z269 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5377 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2200 43),Z5750,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),Z4474,Z7580,(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),(R Z5452 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6181,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3591,(R Z7051 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5207 u86 86) u90 90),Z7702,(R u71 Z740 71)⟩,⟨(R Z1839 u44 44),(R Z5541 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2683,(R Z6769 u28 28),Z2683,Z2683⟩,⟨Z3758,Z7199,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4229 u86 86),(R Z7353 u28 28),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5322 u90 90) u91 91),(R Z7840 u116 116),Z1046⟩,⟨Z2052,Z5653,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z6875,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4367 u91 91),(R Z7488 u116 116),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R Z5401 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5784 u117 117),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3390,Z6975,Z3390,Z3390⟩⟩,⟨⟨(R u43 Z509 43),Z4584,Z7606,(R u43 Z509 43)⟩,⟨Z1744,(R Z5481 u91 91),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6577,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z5224 u86 86) u93 93),(R Z7733 u28 28),(R u78 Z788 78)⟩,⟨Z1879,(R (R Z5568 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2828,Z6787,Z2828,Z2828⟩,⟨Z3792,(R Z7236 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4268 u90 90),Z7399,(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5339 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2073,Z5682,Z2073,Z2073⟩,⟨(R u108 Z3107 108),Z6896,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4411 u93 93),(R Z7512 u28 28),(R u7 Z335 7)⟩,⟨Z1560,(R Z5417 u90 90),Z1560,Z1560⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5833 u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,(R Z6998 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z623 u14 14),Z4676,Z7635,(R Z623 u14 14)⟩,⟨Z1763,(R Z5497 u91 91),Z1763,Z1763⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6726,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3670,Z7138,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R Z5247 u86 86),(R Z7753 u28 28),(R u65 Z849 65)⟩,⟨Z1928,(R Z5588 u96 96),Z1928,Z1928⟩,⟨Z2860,Z6807,Z2860,Z2860⟩,⟨Z3827,Z7259,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4303 u90 90),(R Z7442 u116 116),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R Z5357 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z5699,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3263 u125 125),Z6923,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4442 u96 96),Z7541,(R u71 Z367 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5435 u91 91) u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z5858 u117 117),Z2431,Z2431⟩,⟨Z3548,Z7021,Z3548,Z3548⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4729,Z7660,(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1813 u107 107),(R (R Z5516 u93 93) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,Z6750,Z2658,Z2658⟩,⟨Z3715,(R Z7165 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5267 u86 86),Z7777,(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5610 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6832,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3863,(R Z7281 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,Z7329,(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z5305 u86 86),Z7818,(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),(R (R Z5639 u96 96) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6858,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4342 u91 91),Z7468,(R u78 Z284 78)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5381 u90 90),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u43 Z2207 43),Z5762,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3359,(R Z6957 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z436,Z4504,(R Z7589 u28 28),Z436⟩,⟨Z1713,(R Z5457 u91 91),Z1713,Z1713⟩,⟨Z2489,Z6213,Z2489,Z2489⟩,⟨Z3606,Z7069,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5211 u86 86) u91 91),(R Z7710 u116 116),(R u71 Z748 71)⟩,⟨Z1845,(R Z5548 u93 93),Z1845,Z1845⟩,⟨(R Z2691 u20 20),Z6773,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3763,Z7204,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4245 u86 86),Z7363,(R u1 Z40 1)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5326 u90 90) u91 91),(R Z7852 u116 116),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2057,Z5660,Z2057,Z2057⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6884,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4376 u93 93),Z7494,(R u71 Z322 71)⟩,⟨Z1461,(R Z5405 u90 90),Z1461,Z1461⟩,⟨Z2310,Z5788,Z2310,Z2310⟩,⟨Z3439,(R Z6980 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4650,Z7615,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1751,(R Z5485 u91 91),Z1751,Z1751⟩,⟨Z2564,Z6713,Z2564,Z2564⟩,⟨Z3641,Z7107,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5232 u86 86) u93 93),(R Z7738 u28 28),(R u1 Z814 1)⟩,⟨Z1895,(R Z5572 u93 93),Z1895,Z1895⟩,⟨Z2834,Z6792,Z2834,Z2834⟩,⟨Z3799,Z7243,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z87,(R Z4284 u90 90),Z7411,Z87⟩,⟨(R u7 Z1141 7),(R (R Z5344 u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2077,Z5687,Z2077,Z2077⟩,⟨Z3231,Z6902,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z339 7),(R Z4416 u93 93),Z7516,(R u7 Z339 7)⟩,⟨Z1574,(R (R Z5421 u91 91) u93 93),Z1574,Z1574⟩,⟨Z2403,Z5841,Z2403,Z2403⟩,⟨Z3517,Z7003,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z632 78),(R Z4696 u117 117),(R Z7641 u116 116),(R u78 Z632 78)⟩,⟨(R u43 Z1767 43),(R Z5502 u91 91),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2620,Z6736,Z2620,Z2620⟩,⟨Z3677,Z7145,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R Z5252 u86 86),(R Z7760 u28 28),(R u65 Z856 65)⟩,⟨(R Z1947 u54 54),(R Z5593 u96 96),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2873 u117 117),Z6812,(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z3832,Z7265,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4308 u90 90),(R Z7446 u28 28),(R Z189 u76 76)⟩,⟨Z1182,(R Z5361 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5703 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z6930 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z386,(R Z4452 u96 96),Z7549,Z386⟩,⟨(R u1 Z1663 1),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,Z5866,Z2443,Z2443⟩,⟨Z3564,(R Z7029 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5194 u86 86) u90 90) u93 93),(R Z7671 u116 116),(R u7 Z710 7)⟩,⟨(R Z1817 u107 107),(R Z5522 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2662 u116 116),(R Z6754 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3721,Z7179,Z3721,Z3721⟩⟩,⟨⟨(R Z940 u20 20),(R Z5275 u86 86),Z7782,(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5614 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6840 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨Z3873,(R Z7290 u116 116),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,Z7301,(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R (R Z5288 u86 86) u117 117),(R Z7794 u116 116),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),(R Z5627 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2935 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4316 u91 91) u93 93),Z7453,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z5369 u90 90) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5715,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3328,Z6939,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z402 1),(R Z4461 u96 96),(R Z7559 u116 116),(R u1 Z402 1)⟩,⟨(R u65 Z1689 65),(R Z5444 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u107 107),Z5961,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5200 u86 86) u90 90),(R Z7688 u28 28),(R u7 Z720 7)⟩,⟨Z1824,(R Z5529 u93 93),Z1824,Z1824⟩,⟨Z2669,Z6759,Z2669,Z2669⟩,⟨Z3737,Z7190,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4199 u86 86) u93 93),Z7338,(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5314 u90 90) u91 91) u96 96),(R Z7825 u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2036,(R Z5644 u96 96),Z2036,Z2036⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6866,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4352 u91 91),Z7476,(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),(R Z5394 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2215 43),Z5768,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3378,Z6963,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z473 78),Z4545,(R (R Z7595 u28 28) u116 116),(R u78 Z473 78)⟩,⟨Z1734,(R Z5466 u91 91),Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z6409 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7076,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5217 u86 86) u91 91),Z7718,(R u12 Z764 12)⟩,⟨(R u108 Z1853 108),(R Z5561 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6780,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,Z7220,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4256 u90 90) u91 91),(R Z7375 u116 116),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z5332 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2064,Z5667,Z2064,Z2064⟩,⟨(R u121 Z3055 121),Z6889,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4394 u93 93),(R Z7502 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5410 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z5821,Z2332,Z2332⟩,⟨Z3447,Z6986,Z3447,Z3447⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4662,Z7622,(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1756,(R (R Z5490 u91 91) u117 117),Z1756,Z1756⟩,⟨(R Z2585 u54 54),Z6718,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3651,(R Z7128 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5237 u86 86) u96 96),(R Z7745 u28 28),(R u1 Z825 1)⟩,⟨Z1919,(R Z5579 u93 93),Z1919,Z1919⟩,⟨Z2848,Z6798,Z2848,Z2848⟩,⟨Z3806,(R Z7251 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4294 u90 90),(R Z7421 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5349 u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2082,Z5692,Z2082,Z2082⟩,⟨Z3254,Z6910,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z344 7),(R Z4424 u96 96),(R Z7524 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z5427 u91 91) u93 93) u117 117),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨(R u43 Z2412 43),Z5850,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3527,Z7010,Z3527,Z3527⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4709 u117 117),(R (R Z7650 u28 28) u116 116),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1777,(R Z5508 u91 91),Z1777,Z1777⟩,⟨Z2634,Z6741,Z2634,Z2634⟩,⟨Z3694,Z7155,Z3694,Z3694⟩⟩,⟨⟨Z882,(R Z5257 u86 86),(R (R Z7768 u28 28) u116 116),Z882⟩,⟨Z1954,(R Z5598 u96 96),Z1954,Z1954⟩,⟨Z2878,Z6820,Z2878,Z2878⟩,⟨Z3841,Z7272,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7320,(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R (R Z5294 u86 86) u117 117),Z7800,(R u84 Z998 84)⟩,⟨(R u71 Z2010 71),(R Z5631 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6850,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4322 u91 91),(R Z7459 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1227 84),(R Z5374 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2166 108),Z5729,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3337,Z6946,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4467 u96 96),Z7572,(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),(R Z5449 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6029,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3578,Z7047,Z3578,Z3578⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5204 u86 86) u90 90) u117 117),(R (R Z7695 u28 28) u116 116),(R u71 Z733 71)⟩,⟨Z1831,(R Z5535 u93 93),Z1831,Z1831⟩,⟨Z2677,Z6766,Z2677,Z2677⟩,⟨Z3752,Z7195,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4216 u86 86),Z7345,(R u65 Z33 65)⟩,⟨Z1036,(R (R Z5319 u90 90) u91 91),(R Z7832 u116 116),Z1036⟩,⟨Z2044,(R (R Z5648 u96 96) u117 117),Z2044,Z2044⟩,⟨(R u57 Z3019 57),Z6871,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u91 91),(R Z7481 u116 116),(R u7 Z315 7)⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨(R u108 Z2285 108),Z5773,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3385,Z6971,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z496 12),Z4570,Z7599,(R u12 Z496 12)⟩,⟨Z1740,(R Z5470 u91 91),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6497,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,Z7083,Z3617,Z3617⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5221 u86 86) u91 91),Z7724,(R u12 Z777 12)⟩,⟨(R u108 Z1862 108),(R Z5565 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2825,Z6784,Z2825,Z2825⟩,⟨Z3786,Z7231,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4264 u90 90) u96 96),(R Z7386 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2070,Z5671,Z2070,Z2070⟩,⟨(R (R Z3093 u28 28) u64 64),Z6893,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4403 u93 93),Z7506,(R u71 Z332 71)⟩,⟨Z1556,(R (R Z5414 u90 90) u117 117),Z1556,Z1556⟩,⟨(R (R Z2342 u110 110) u125 125),Z5826,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,(R Z6994 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z615,Z4670,Z7631,Z615⟩,⟨Z1760,(R Z5494 u91 91),Z1760,Z1760⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6723,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3661,(R Z7132 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5244 u86 86) u96 96),(R Z7749 u28 28),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R Z5584 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2857,Z6803,Z2857,Z2857⟩,⟨Z3824,(R Z7256 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4298 u90 90) u117 117),Z7435,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5353 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5696,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6917,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4432 u96 96),Z7533,(R u71 Z364 71)⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z5431 u91 91) u96 96),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2425,Z5855,Z2425,Z2425⟩,⟨Z3545,Z7017,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z689 78),(R Z4720 u117 117),Z7655,(R u78 Z689 78)⟩,⟨Z1794,(R (R Z5513 u93 93) u96 96),Z1794,Z1794⟩,⟨Z2655,(R Z6746 u116 116),Z2655,Z2655⟩,⟨Z3710,(R Z7161 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R Z888 u20 20),(R Z5263 u86 86),Z7773,(R Z888 u20 20)⟩,⟨(R Z1972 u110 110),(R Z5606 u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2897,Z6824,Z2897,Z2897⟩,⟨Z3860,Z7277,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7324,(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),(R (R Z5299 u86 86) u117 117),Z7809,(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),(R Z5636 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6855,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4331 u91 91),Z7463,Z270⟩,⟨(R u57 Z1242 57),(R (R Z5378 u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2202 43),Z5751,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3352,Z6952,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),Z4476,Z7582,(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),(R Z5453 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6193 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3593,Z7062,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5208 u86 86) u91 91) u93 93),(R Z7703 u116 116),(R u71 Z742 71)⟩,⟨(R Z1840 u44 44),(R Z5543 u93 93),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2688 u20 20),Z6770,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3759,(R Z7200 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4235 u86 86),(R Z7356 u28 28),(R u1 Z37 1)⟩,⟨Z1047,(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z7842 u116 116),Z1047⟩,⟨Z2053,Z5655,Z2053,Z2053⟩,⟨(R u57 Z3029 57),(R Z6876 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4368 u91 91),Z7489,(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R Z5402 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5785 u117 117),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3433,Z6976,Z3433,Z3433⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4586,(R Z7610 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨Z1746,(R Z5482 u91 91),Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6597,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3632,(R Z7097 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5227 u86 86) u93 93),(R Z7734 u28 28),(R u78 Z799 78)⟩,⟨Z1885,(R Z5569 u93 93),Z1885,Z1885⟩,⟨Z2830,Z6788,Z2830,Z2830⟩,⟨Z3793,Z7239,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u90 90),Z7403,(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5340 u90 90) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z5684,Z2074,Z2074⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6898,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4412 u93 93),Z7513,(R u7 Z336 7)⟩,⟨Z1563,(R (R (R Z5418 u91 91) u93 93) u96 96),Z1563,Z1563⟩,⟨(R Z2347 u125 125),Z5835,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,(R (R Z6999 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z625,Z4688,Z7636,Z625⟩,⟨Z1764,(R Z5498 u91 91),Z1764,Z1764⟩,⟨Z2613,Z6728,Z2613,Z2613⟩,⟨Z3671,Z7139,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z851 65),(R Z5248 u86 86),(R Z7754 u28 28),(R u65 Z851 65)⟩,⟨Z1931,(R Z5590 u96 96),Z1931,Z1931⟩,⟨Z2868,(R Z6808 u28 28),Z2868,Z2868⟩,⟨Z3828,Z7260,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4304 u90 90),Z7443,(R u84 Z179 84)⟩,⟨(R u71 Z1172 71),(R Z5358 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5700,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z368 71),(R Z4443 u96 96),(R Z7544 u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5436 u91 91) u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2435,Z5860,Z2435,Z2435⟩,⟨Z3550,Z7022,Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4730,Z7661,(R (R u78 Z700 78) u110 110)⟩,⟨Z1814,(R (R Z5519 u93 93) u96 96),Z1814,Z1814⟩,⟨Z2659,Z6751,Z2659,Z2659⟩,⟨Z3716,Z7166,Z3716,Z3716⟩⟩,⟨⟨Z917,(R Z5269 u86 86),Z7779,Z917⟩,⟨Z1977,(R Z5611 u96 96),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z6833,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z3864,Z7282,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4191 u86 86) u90 90),Z7332,(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),(R (R Z5308 u86 86) u117 117),Z7820,(R u84 Z1013 84)⟩,⟨(R u71 Z2023 71),(R Z5640 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6860,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4343 u91 91),Z7469,(R u78 Z288 78)⟩,⟨Z1296,(R Z5390 u90 90),Z1296,Z1296⟩,⟨(R (R u43 Z2210 43) u44 44),(R Z5764 u117 117),(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3372,Z6959,Z3372,Z3372⟩⟩,⟨⟨Z440,Z4506,(R Z7590 u28 28),Z440⟩,⟨Z1723,(R Z5461 u91 91),Z1723,Z1723⟩,⟨(R u108 Z2498 108),(R Z6225 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3608,Z7071,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5212 u86 86) u91 91),Z7712,(R u71 Z749 71)⟩,⟨(R u108 Z1846 108),(R Z5549 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2692 u20 20),Z6774,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3764,Z7207,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u86 86),Z7364,(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z5327 u90 90) u93 93) u96 96),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨Z2058,Z5661,Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4383 u93 93),Z7495,(R u71 Z324 71)⟩,⟨Z1464,(R Z5406 u90 90),Z1464,Z1464⟩,⟨Z2313,Z5817,Z2313,Z2313⟩,⟨Z3441,(R Z6982 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z547 12),Z4651,(R Z7616 u116 116),(R u12 Z547 12)⟩,⟨Z1752,(R Z5486 u91 91),Z1752,Z1752⟩,⟨Z2576,Z6714,Z2576,Z2576⟩,⟨Z3642,Z7112,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5233 u86 86) u93 93),(R (R Z7739 u28 28) u116 116),(R u1 Z817 1)⟩,⟨Z1897,(R Z5574 u93 93),Z1897,Z1897⟩,⟨Z2836,Z6793,Z2836,Z2836⟩,⟨Z3800,(R Z7246 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,(R Z4286 u90 90),(R Z7413 u28 28),Z88⟩,⟨(R u7 Z1143 7),(R (R Z5345 u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,Z5688,Z2078,Z2078⟩,⟨(R (R Z3232 u61 61) u64 64),Z6903,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4419 u93 93),Z7517,(R u7 Z340 7)⟩,⟨Z1577,(R (R Z5423 u91 91) u93 93),Z1577,Z1577⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3519,Z7004,Z3519,Z3519⟩⟩,⟨⟨Z638,Z4700,(R Z7643 u28 28),Z638⟩,⟨(R u43 Z1770 43),(R (R Z5503 u91 91) u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2623,Z6737,Z2623,Z2623⟩,⟨Z3689,Z7146,Z3689,Z3689⟩⟩,⟨⟨Z859,(R Z5253 u86 86),(R (R Z7761 u28 28) u116 116),Z859⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5594 u96 96) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6813,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3833,Z7266,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z194,(R Z4310 u90 90),(R Z7447 u28 28),Z194⟩,⟨Z1184,(R Z5362 u90 90),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z5705,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6931,Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z4454 u96 96) u117 117),(R Z7550 u116 116),Z387⟩,⟨(R u1 Z1666 1),(R (R Z5440 u91 91) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u107 107),Z5867,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3566,Z7035,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5195 u86 86) u90 90) u96 96),Z7673,(R u7 Z713 7)⟩,⟨Z1818,(R Z5524 u93 93),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6755,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3722,Z7182,Z3722,Z3722⟩⟩,⟨⟨(R Z941 u20 20),(R Z5276 u86 86),Z7784,(R Z941 u20 20)⟩,⟨(R u7 Z1987 7),(R Z5615 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6841 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z3874,Z7291,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38137 ok38137)
