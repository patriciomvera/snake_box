import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 7822320309438543102010) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128261) (lf 134702523777060) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369789635) (lf 882786896194338836) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 1116998269764829248) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 918844282260521032) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 8781280757807751200776) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856897071) (lf 909811792493494298) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 136347495612427) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 8855464092651374805076) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434569) (lf 7305703361494888349704) (lf 62127843434569) (lf 62127843434569)) (node (lf 1818814) (lf 7010555475006696325162) (lf 1818814) (lf 1818814))) (node (node (lf 12684894363) (lf 1008900880974135340) (lf 12684894363) (lf 12684894363)) (node (lf 855786745484361882) (lf 134699301863432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 7453178237092054122508) (lf 6510288969) (lf 6510288969)) (node (lf 3211583) (lf 8191264200311683235902) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1138823) (lf 1035926879670681652) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1080966172667199546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 134701583761450) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 7453205264187376533526) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552868493) (lf 109960491778120) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 1080973869248593992) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979639883) (lf 7305586267904576503816) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129789796432) (lf 7453340377673756033056) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 5704425491) (lf 1080987064931844192) (lf 5704425491) (lf 5704425491)) (node (lf 29140413874196) (lf 1117015860944044118) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107619411) (lf 7969849198544423469064) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 891806191687614506) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 9150422829054728552500) (lf 2080595991) (lf 2080595991)) (node (lf 1432179320012783646) (lf 1103500665357533196) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 51683154083914) (lf 7969759128750899150860) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195211) (lf 972888576092667978) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 102263641784378) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 8486403099391829803072) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 134704671424600) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008761233574) (lf 972878684648833046) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1187975) (lf 1080976068271767563) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8855473093253559795784) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099788) (lf 6493974564656153624584) (lf 43985633099788) (lf 43985633099788)) (node (lf 64877763379250) (lf 7969786163542802956324) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10671546515) (lf 1117019160754192486) (lf 10671546515) (lf 10671546515)) (node (lf 12416508055) (lf 9150621008329054142554) (lf 12416508055) (lf 12416508055)) (node (lf 117112149942421) (lf 8781559980984648679432) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 7453376415266868084784) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 918833285802065972) (lf 1318945) (lf 1318945)) (node (lf 4362584096) (lf 1103469879702585366) (lf 4362584096) (lf 4362584096)) (node (lf 52232909938767) (lf 8191264172823892541452) (lf 52232909938767) (lf 52232909938767)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 918839886428602432) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 8265123235300205346880) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 16442523728) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 7453205266386399789082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 9150621000632472748108) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747535) (lf 6272640657369000624136) (lf 7449747535) (lf 7449747535)) (node (lf 66528440295513) (lf 855785095410728998) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738707987) (lf 8486367059599694495788) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 9150666050922397696102) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 7231790286609372577804) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 8412724202890844700724) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 134700510019610) (lf 13356277955) (lf 13356277955)) (node (lf 53332622901328) (lf 720657311219318804) (lf 53332622901328) (lf 53332622901328)) (lf 900814488306286603)))) (node (node (node (node (lf 548869) (lf 900818890580885556) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 8412616119798322495546) (lf 11611185315) (lf 11611185315)) (node (lf 97926681079912863791333380) (lf 134701181108260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 891794097059708948) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155211) (lf 954873081494143048) (lf 1155211) (lf 1155211)) (node (lf 26391299309580) (lf 8043735289215570313288) (lf 26391299309580) (lf 26391299309580)) (node (lf 119310502125705) (lf 7453151213295266594824) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194343) (lf 6272631663363885400096) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1117009263874359380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192781) (lf 792708308187611144) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 7969786166841337839658) (lf 3187075) (lf 3187075))) (node (node (lf 12684894349) (lf 1116987273641639980) (lf 12684894349) (lf 12684894349)) (node (lf 1548475) (lf 1103512759717183496) (lf 1548475) (lf 1548475)) (node (lf 136904298930389) (lf 7969714092754625363980) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 1080962875944468532) (lf 1204363) (lf 1204363)) (node (lf 1324114368627269638) (lf 8412724206189379584058) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111747289221) (lf 1103490772168654896) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391796839) (lf 7453223278585886048278) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7527046280383705464964) (lf 1080973871060746312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 8486484168583169130568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410282221763) (lf 8191029983444245594120) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107185) (lf 8191264183819008819232) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645083369476) (lf 1117015862219309152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557064724) (lf 1117018059967332438) (lf 3557064724) (lf 3557064724)) (node (lf 14698569923) (lf 7969876220142187741192) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 8191264189316566958122) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 8412580087702768582708) (lf 6375596055) (lf 6375596055)) (node (lf 1581247) (lf 1103472078591655956) (lf 1581247) (lf 1581247)) (node (lf 122610245066955) (lf 7969786150348663422988) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244369) (lf 118754235842640) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 1026922978950807610) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 8486421113790339317824) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848774) (lf 134702925742142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 7453367393773962166294) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 116557292945492) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 9150666034429723279432) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 7453205256490795139080) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7453340379872779288612) (lf 1859795) (lf 1859795))) (node (node (lf 5972877333) (lf 136348770959466) (lf 5972877333) (lf 5972877333)) (node (lf 104465954128038) (lf 1026943867457142880) (lf 104465954128038) (lf 104465954128038)) (node (lf 1098995421161226388) (lf 972852293282758664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195163) (lf 8191264192615101841456) (lf 3195163) (lf 3195163))) (node (node (lf 12953329823) (lf 8043735278220454035508) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 1103478675795738646) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 999876090070286348) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3187075))) (node (node (node (lf 319495) (lf 981890280943468608) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 9150593972437638709312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 134705073422430) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830449360938) (lf 7453232287984164061210) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 3288473609) (lf 123154631229526) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1026937269984608340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 747672310303211528) (lf 6375989319) (lf 6375989319)) (node (lf 8121024600) (lf 101166210482214) (lf 8121024600) (lf 8121024600))) (node (node (lf 85232590957989897410068490) (lf 8043681230626878980140) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 1103464381204840456) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 111063023288394) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 8486529193584326639668) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1103478676466827296) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 747678908983590932) (lf 123710025179297) (lf 123710025179297)) (lf 954857688331354156)))) (node (node (node (node (lf 286739) (lf 98961818288135) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 9150485882748046737466) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853827) (lf 1103489671985922086) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383442468) (lf 8781559987581718446100) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 954873079279550536) (lf 97318390292621) (lf 97318390292621)) (node (lf 972888033719779464) (lf 666607518621007880) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 7453232291282698944544) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 119853881704459) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1035947767908483158) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 909828288926007304) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293443) (lf 909828291207708714) (lf 3293443) (lf 3293443))) (node (node (lf 103364831690892) (lf 9150593961442522431532) (lf 103364831690892) (lf 103364831690892)) (node (lf 12685058221) (lf 1103472078054785036) (lf 12685058221) (lf 12685058221)) (node (lf 123159866671304) (lf 828753600296828940) (lf 123159866671304) (lf 123159866671304)) (node (lf 3342661) (lf 107759119499332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 9150620990736868098106) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 1103503966308384816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 7969741119849947774998) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647185) (lf 954875280517398604) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 8412724213885960978504) (lf 1433647) (lf 1433647)) (node (lf 981896882577490058) (lf 6272586614173472079880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175186096) (lf 7453232293481722200100) (lf 16175186096) (lf 16175186096))) (node (node (lf 12147925125) (lf 1080989264223535204) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 136347495776342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 7969885227341442498568) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 7822320306140008218676) (lf 12819112095) (lf 12819112095)) (node (lf 1564859) (lf 1103489670777962516) (lf 1564859) (lf 1564859)) (node (lf 122060489244826) (lf 972878683977744396) (lf 122060489244826) (lf 122060489244826)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 1116994971229945914) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 8486457142587358347328) (lf 101166882275492) (lf 101166882275492)) (node (lf 927851487757353094) (lf 1103500669115629636) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755017) (lf 7969885235038023893014) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433735) (lf 1008922874092453972) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1080976068271849548) (lf 12819226795) (lf 12819226795)) (node (lf 112713499443340) (lf 720650714149552136) (lf 112713499443340) (lf 112713499443340)) (node (lf 2040053) (lf 6494019617145101828134) (lf 2040053) (lf 2040053))) (node (node (lf 2214764553) (lf 1117024658312331376) (lf 2214764553) (lf 2214764553)) (node (lf 104465551376534) (lf 1117015860944126048) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326235) (lf 104465953521726) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454609) (lf 1008905279020646452) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305118384) (lf 1103492969447112726) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 7969669061156398088212) (lf 15101321375) (lf 15101321375)) (lf 9060401163))) (node (node (node (lf 1368199) (lf 1026926277485690944) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 1116998268758081600) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 6051162634893771505672) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676941) (lf 765696604417376282) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 126450683002891) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 1117009263874195540) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972619) (lf 6494019600652427411464) (lf 14966972619) (lf 14966972619)) (node (lf 136905573990584) (lf 1071957877524906022) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14698111123) (lf 9150485875051465343020) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559979) (lf 1103473177297993736) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901719) (lf 828744804203675660) (lf 8120901719) (lf 8120901719)) (node (lf 3260715) (lf 130854232637520) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 9150620987438333214772) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1103492970118201376) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 891813891221798932) (lf 123709958062240) (lf 123709958062240)) (lf 1026915279751708683)))) (node (node (node (node (lf 1138821) (lf 1008905281906409524) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 981886979388653626) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 134701315325990) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 6051252714582900473878) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887797121270329483274) (lf 1026930675532202056) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130303739125925) (lf 1008916274136924232) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 6272568599774962565128) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856913489) (lf 882806692772347936) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1026943867054456918) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 101164197412872) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3178761) (lf 7305793452179133595690) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1116987273641803820) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 134702523580428) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 7231889365801174908940) (lf 1794139) (lf 1794139)) (node (lf 3260743) (lf 909835983359918150) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 900822189384204346) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 7822320312737077985344) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167501956) (lf 134703329247300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 7969786155846221561878) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1026930673317609544) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 7305604282303086018568) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 765702101975515172) (lf 974899) (lf 974899))) (node (node (lf 954862087049461892) (lf 126453166194790) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416606375) (lf 9150593986731289870426) (lf 12416606375) (lf 12416606375)) (node (lf 46734747664404) (lf 909801896888844296) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 8486403092794760036404) (lf 14966579355) (lf 14966579355)) (node (lf 1564831) (lf 1103500665894404116) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 7453376395475658784780) (lf 1826911) (lf 1826911)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 900825483422728203) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 1035933474257289280) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035941177349128326) (lf 134703462809670) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642313) (lf 8191264178321450680342) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 116555346771979) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 8486529206778466173004) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 7969732104954111623176) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 8781415882289246978086) (lf 8121147495) (lf 8121147495))) (node (node (lf 48379988181000) (lf 7379535393577343860780) (lf 48379988181000) (lf 48379988181000)) (node (lf 16711688377) (lf 1080989262411546724) (lf 16711688377) (lf 16711688377)) (node (lf 4353854988144777773126) (lf 6272559594774731063308) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3195173) (lf 909835988728627270) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 1080962874132316212) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1103512760656707606) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 828750302298767380) (lf 1843297) (lf 1843297)) (lf 837764098019508268))) (node (node (node (lf 13490004101) (lf 105560230330379) (lf 13490004101) (lf 13490004101)) (node (lf 837764100167843978) (lf 8043699260418551283784) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933166948361) (lf 7453115184498247565320) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 909828290133966874) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 131950455947350) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 8486511196778003169364) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 7453250292487068925960) (lf 16040845519) (lf 16040845519)) (node (lf 16376496316) (lf 8191264187117543702566) (lf 16376496316) (lf 16376496316))) (node (node (lf 120409073868947) (lf 8265096202707324796972) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 1103486371437723656) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865737) (lf 5903651734897633214476) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244337) (lf 7453367415764194721854) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 864793388808405050) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1103512761327796256) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 999900282278887444) (lf 7181475939) (lf 7181475939)) (lf 1080958476085461003))))) (node (node (node (node (node (lf 90117) (lf 837768496066019380) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 900822185827434554) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150469) (lf 1103486373316771876) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 882786897804951572) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 1116998268757737483) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8855355999663247949896) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 6493920521460625080328) (lf 57730333745161) (lf 57730333745161)) (node (lf 110620845065368920025317422) (lf 7969903251635556663322) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 136348770959446) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 9150611997831264501844) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192783) (lf 7453277314084833198088) (lf 62128917192783) (lf 62128917192783)) (node (lf 15973728446) (lf 7305703380186586021930) (lf 15973728446) (lf 15973728446))) (node (node (lf 10403094669) (lf 1026915279752052780) (lf 10403094669) (lf 10403094669)) (node (lf 12953559227) (lf 1103500665089097736) (lf 12953559227) (lf 12953559227)) (node (lf 8120967257) (lf 8781343810401557757964) (lf 8120967257) (lf 8120967257)) (node (lf 3244351) (lf 909831585313407038) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 98963160465419) (lf 1204359) (lf 1204359)) (node (lf 1324083581831888902) (lf 1116994970223034426) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 117111478853765) (lf 134702523875376) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 7969714098252183502870) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11610988677) (lf 1080973869248479239) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 1117002666804428872) (lf 130303739076749) (lf 130303739076749)) (node (lf 99739700883462732043010058) (lf 7453160220494521352200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796400) (lf 7969849211738563002400) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 46732801122323) (lf 1117015860944044039) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557179428) (lf 1035953265466703958) (lf 3557179428) (lf 3557179428)) (node (lf 14698586323) (lf 7305793433487435923464) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 8781541985277836836906) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 7379562419573154644020) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 134699570495500) (lf 12953575611) (lf 12953575611)) (node (lf 51683154083866) (lf 765688909446594572) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342667) (lf 972888577166475338) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8855337980866691924032) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 16443179112) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857387475110) (lf 101165136936982) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1302673) (lf 1080976070084001868) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 9150620998433449492552) (lf 7449468967) (lf 7449468967)) (node (lf 42336164282380) (lf 828750301493461000) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007267) (lf 909828290805055524) (lf 2007267) (lf 2007267))) (node (node (lf 86871553228934) (lf 131948912394251) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819259559) (lf 1117012562409242714) (lf 12819259559) (lf 12819259559)) (node (lf 119311307415701) (lf 972852292208951304) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 8781541988576371720240) (lf 3293463) (lf 3293463))) (node (node (lf 6510092321) (lf 8043699249423435006004) (lf 6510092321) (lf 6510092321)) (node (lf 35738289045536) (lf 1103472078725873686) (lf 35738289045536) (lf 35738289045536)) (node (lf 12913153249393756520526) (lf 909804097522712588) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3309935))) (node (node (node (lf 1105927) (lf 954868683179196480) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 8412697187890150195264) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 134706147213392) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320979018) (lf 6272631660065350516762) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473613) (lf 119855827861590) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 1117004865827848268) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 66528373178456) (lf 882806693175001126) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10404224882845061103626) (lf 9150449846254446313516) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576115739) (lf 1117024657037197418) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882133) (lf 7305577262904345001996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 111063023091786) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 8486511179185817124916) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1103472079396962336) (lf 13624713411) (lf 13624713411)) (node (lf 53332622901280) (lf 7453223277486374420500) (lf 53332622901280) (lf 53332622901280)) (lf 900814492802809900)))) (node (node (node (node (lf 155659) (lf 900818890849321012) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 8486403096093294919738) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115941660810297348) (lf 1103478676869480486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 909808493958610964) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 109960223178824) (lf 1269899) (lf 1269899)) (node (lf 24741830492172) (lf 8265096218100487585864) (lf 24741830492172) (lf 24741830492172)) (node (lf 119310502109321) (lf 666607517010395144) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058063) (lf 7453223284083444187168) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150666041026793046100) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 8781442887394336833544) (lf 62127843418129) (lf 62127843418129)) (node (lf 3195139) (lf 8191147095726255112234) (lf 3195139) (lf 3195139))) (node (node (lf 12684796045) (lf 8486484153190006341676) (lf 12684796045) (lf 12684796045)) (node (lf 12953559221) (lf 1103463281961631756) (lf 12953559221) (lf 12953559221)) (node (lf 136903762026697) (lf 6272631652368769122316) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178821) (lf 891820485338775620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 1116991671687872519) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 8486511182484352008250) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 1103492971191943216) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 7969732112650693017622) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 1117002666804314119) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 981894677043822664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 675614717875765256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175186156) (lf 909815092638990368) (lf 16175186156) (lf 16175186156))) (node (node (lf 12147925139) (lf 1035953265466703883) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080990361923141718) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 882780300735184904) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 909820590197129258) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 8486367063997741006900) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1103473178103300116) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066907) (lf 8781442889593360089100) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260753) (lf 122052770775120) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630814725) (lf 1035930175722176523) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 9150503900445091135552) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 134702925938750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 882787997316579350) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 116557561380948) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 8855392030659290234956) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871693) (lf 720650712538939400) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 909817290051633188) (lf 1859763) (lf 1859763))) (node (node (lf 2214780937) (lf 1117024657037197319) (lf 2214780937) (lf 2214780937)) (node (lf 104465954128022) (lf 9150612004428334268512) (lf 104465954128022) (lf 104465954128022)) (node (lf 1098997070629994644) (lf 8781623031379431981064) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244315) (lf 909823888732012592) (lf 3244315) (lf 3244315))) (node (node (lf 15100813471) (lf 8265096207105371308084) (lf 15100813471) (lf 15100813471)) (node (lf 106115691323553) (lf 134702523662358) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913148743045081579550) (lf 6493929535256949604372) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3219847))) (node (node (node (lf 581639) (lf 981890281211904064) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 9150611986836148224064) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745223) (lf 134706147213416) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177957) (lf 7231889373497756303386) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 125353386082390) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 1035944469373567060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449731143) (lf 7969741112153366380552) (lf 7449731143) (lf 7449731143)) (node (lf 16712106200) (lf 972878685722574886) (lf 16712106200) (lf 16712106200))) (node (node (lf 12550660251) (lf 8265042159511796252716) (lf 12550660251) (lf 12550660251)) (node (lf 34088820293658) (lf 1103466580228128776) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510288983) (lf 8191020978444014092300) (lf 6510288983) (lf 6510288983)) (node (lf 3162411) (lf 1071967774337515594) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 8855464075059188760628) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 134702523744288) (lf 14161600707) (lf 14161600707)) (node (lf 15101313240) (lf 7453250299084138692628) (lf 15101313240) (lf 15101313240)) (lf 981879282806915083)))) (node (node (node (node (lf 548899) (lf 98965106901044) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 9150503897146556252218) (lf 11611185285) (lf 11611185285)) (node (lf 125907571876035) (lf 1103490771497566246) (lf 125907571876035) (lf 125907571876035)) (node (lf 55531914428452) (lf 81370840432660) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 9887652990688889487364) (lf 1026930672914726919) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 8855392028460266979400) (lf 130304007577771) (lf 130304007577771)) (node (lf 118760746303624) (lf 5903633718300100444168) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911023) (lf 7453250305681208459296) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 1080983766665396314) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 119853881704534) (lf 1532083) (lf 1532083)) (node (lf 101553901283135817486237712) (lf 101164197216264) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 972878685991010346) (lf 3318163) (lf 3318163))) (node (node (lf 103364428988556) (lf 8486529189186280128556) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548469) (lf 1103473177566429196) (lf 1548469) (lf 1548469)) (node (lf 136354476007636) (lf 7453232280287582666764) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162439) (lf 972885278631592004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 864793392096739386) (lf 1597603) (lf 1597603)) (node (lf 1892519) (lf 1116994970223198266) (lf 1892519) (lf 1892519)) (node (lf 8412634141899923931268) (lf 134701986414640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 6494019608349008805910) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 112159246434380) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 8855446071655795523656) (lf 3288719403) (lf 3288719403)) (node (lf 981897982089117834) (lf 6493947543058389352456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175169712) (lf 828755800930730020) (lf 16175169712) (lf 16175169712))) (node (node (lf 14295408773) (lf 1117018059967332363) (lf 14295408773) (lf 14295408773)) (node (lf 9002839869819446395028) (lf 1117024657037197398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48384216547396) (lf 8191246156226359771144) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244303) (lf 101166881570864) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 900818887292551220) (lf 14966595743) (lf 14966595743)) (node (lf 12819325103) (lf 1103490770289606676) (lf 12819325103) (lf 12819325103)) (node (lf 122060489179290) (lf 101164465848332) (lf 122060489179290) (lf 122060489179290)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1116994970222805003) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 9150539929242110165056) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486430125394151096454) (lf 134703328591940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 891795196571336726) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 1026937269984591883) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1117004865827684428) (lf 16040452267) (lf 16040452267)) (node (lf 129756131049612) (lf 6272631650169745866760) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007269) (lf 828755801064947750) (lf 2007269) (lf 2007269))) (node (node (lf 5972959253) (lf 7379508371979579588652) (lf 5972959253) (lf 5972959253)) (node (lf 12953526453) (lf 9150666047623862812768) (lf 12953526453) (lf 12953526453)) (node (lf 52232641470487) (lf 5903624713299868942348) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178785) (lf 909834889216999492) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079184) (lf 1026919677798563892) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305118368) (lf 134700241387542) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14967070927) (lf 675621314945531924) (lf 14967070927) (lf 14967070927)) (lf 131950724382727))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 9150666030031676768320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 6272523563778688778248) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 765696606027989018) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 126453166162006) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 8855419056655101018196) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 828755799051681800) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7453340380972290916390) (lf 2007277) (lf 2007277))) (node (node (lf 14698373275) (lf 918828887755554860) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 1103475376321282056) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 7453160222693544607756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309867) (lf 118759604682840) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 1116991671688314932) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 134700912476192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101264032) (lf 909828289731313684) (lf 15101264032) (lf 15101264032)) (lf 1026915282369413164)))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 1008908577555529786) (lf 15369281669) (lf 15369281669)) (node (lf 117111747322053) (lf 1103512761730449446) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497435301) (lf 6493974572352735019030) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731940485) (lf 1035937874518523976) (lf 9731940485) (lf 9731940485)) (node (lf 130303739125901) (lf 1026930672914841672) (lf 130303739125901) (lf 130303739125901)) (node (lf 50032947060803) (lf 6493929528659879837704) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 909828290536620064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1026943867054456843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1035951066443415638) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7453367404769078444074) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244511) (lf 1103489670241091596) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909905947) (lf 7305676342096147333132) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293511) (lf 972886377069412422) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 918836583665713163) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 900825484362317888) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 134703463465030) (lf 1630279) (lf 1630279)) (node (lf 130857387704518) (lf 8781442895090918227990) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 647215) (lf 1035940071326973963) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 8855464086054305038408) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 7453178234893030866952) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 7969759141945038684196) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 8486529214475047567450) (lf 12416606359) (lf 12416606359)) (node (lf 48384216432660) (lf 7969903241739952013320) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195157) (lf 7305766433879904206896) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 8855337974269622157364) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 134700107366420) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 891789699013197836) (lf 53332690034775) (lf 53332690034775)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 900825487919087680) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 105560230510656) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1103512763877933126) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 909809595080851478) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600842271574581133446) (lf 116557561544788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 8855464088253328293964) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 8191093033839028895752) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 828759099599880230) (lf 8121147479) (lf 8121147479))) (node (node (lf 48380659269640) (lf 9150422824656682041388) (lf 48380659269640) (lf 48380659269640)) (node (lf 2039993) (lf 1117018059967381604) (lf 2039993) (lf 2039993)) (node (lf 4353854988144777773078) (lf 6493920523659648335884) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3227941) (lf 108863999836230) (lf 3227941) (lf 3227941))) (node (node (lf 3422855203) (lf 1116991671688151092) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 1103469879971020826) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 7453205263087864905748) (lf 53332690018385) (lf 53332690018385)) (lf 864785695515344940))) (node (node (node (lf 13490069641) (lf 105562445267008) (lf 13490069641) (lf 13490069641)) (node (lf 837765199679471754) (lf 8265060189303468556360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729259970569) (lf 7969624018563054534664) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 972878684917268506) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 131948912230411) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 8855446078252865290324) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 8191120055436793167880) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040845503) (lf 909818391173873702) (lf 16040845503) (lf 16040845503))) (node (node (lf 8043618172539877081226) (lf 8486457131592242069548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 1103489669972656136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973385289) (lf 6125012663782550487052) (lf 5973385289) (lf 5973385289)) (node (lf 3260721) (lf 7453376422963449479230) (lf 3260721) (lf 3260721))) (node (node (lf 29140078338083) (lf 8486367067296275890234) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505183301) (lf 1103473179177041956) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 101165002719252) (lf 7181492323) (lf 7181492323)) (lf 1080958477897957420))))) (node (node (node (node (node (lf 155653) (lf 864790093561856052) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 8043681238323460374586) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 134701180911652) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 7453376399873705295892) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 1116998270033264704) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150503904843137646664) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 828743704423596040) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503521126143666798638) (lf 8191264180520473935898) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812111379) (lf 1026940568519524359) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 8855473099850629562452) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 7969786148149640167432) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973728446) (lf 7453277332776530870314) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805747853) (lf 1035922479141011500) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 1103503963624030216) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 6272613637970259607564) (lf 8120901705) (lf 8120901705)) (node (lf 3277119) (lf 8781560010671462629438) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 98965375500340) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 8412697184591615311930) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 1103486374122078256) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 8191075027137100775446) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13758472325) (lf 1080973870792310856) (lf 13758472325) (lf 13758472325)) (node (lf 6936768500368374268044) (lf 8265123239698251857992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813212455107) (lf 675614716265152520) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129789599792) (lf 7969885240535582031904) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 3556941829) (lf 1117015861950873696) (lf 3556941829) (lf 3556941829)) (node (lf 3557179412) (lf 125351439925334) (lf 3557179412) (lf 3557179412)) (node (lf 14295916739) (lf 7453367386077380771848) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 909820588586516522) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 864790090273521716) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 1103464382010146836) (lf 12953575611) (lf 12953575611)) (node (lf 51683154018330) (lf 8781415867995595816972) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178833) (lf 8781623067663315697738) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 1008908580441292858) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 9150485886046581620800) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 134706147819630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 7453340372176197894166) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 1117004865827602439) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 1080973869248757832) (lf 7449600047) (lf 7449600047)) (node (lf 43985633050636) (lf 7010483398720960593928) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007251) (lf 972878685588357156) (lf 2007251) (lf 2007251))) (node (node (lf 2214780949) (lf 131950724382826) (lf 2214780949) (lf 2214780949)) (node (lf 12819259543) (lf 9150666044325327929434) (lf 12819259543) (lf 12819259543)) (node (lf 1098997070630109380) (lf 999873890375827464) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326231) (lf 909823887121399856) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293649) (lf 9150503893848021368884) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362469408) (lf 1103473178237517846) (lf 4362469408) (lf 4362469408)) (node (lf 105784551419033653416149022) (lf 8781559983183671934988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342703))) (node (node (node (lf 73735) (lf 954868683447631936) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 8855419045659984740416) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852103) (lf 134704670769240) (lf 48933703852103) (lf 48933703852103)) (node (lf 60480320978986) (lf 7453223280784909303834) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 5435957261) (lf 119856096297046) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 9150666036628746534988) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (node (lf 8121139304) (lf 891813892429758502) (lf 8121139304) (lf 8121139304))) (node (node (lf 10404368998033136959498) (lf 7822320301741961707564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638576050203) (lf 1103458883646619656) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 7453151215494289850380) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 972888582535184458) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 8855446060660679245876) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1103473178908606496) (lf 14161584323) (lf 14161584323)) (node (lf 53332622835744) (lf 828753600833699860) (lf 53332622835744) (lf 53332622835744)) (lf 918828887084204043)))) (node (node (node (node (lf 286731) (lf 918833285130780683) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 900822187169611834) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115943860034904068) (lf 134702523793446) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 7969903248337021779988) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 109960491614280) (lf 1400971) (lf 1400971)) (node (lf 26391299260428) (lf 8412670170690432434248) (lf 26391299260428) (lf 26391299260428)) (node (lf 118760746303684) (lf 7969660047360073564168) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 7969732118148251156512) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1008926169741606998) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 882806691161735176) (lf 62128917192777) (lf 62128917192777)) (node (lf 3252619) (lf 792726999885283370) (lf 3252619) (lf 3252619))) (node (node (lf 87971266199692) (lf 9150566939844758159404) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953559213) (lf 1103464381473275916) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930377) (lf 7453223273088327909388) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195205) (lf 909834883848290372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 1116991672695062580) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 9150593969139103825978) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 134701986218032) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 828753600967917590) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 1117002667811340360) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 8855419050058031251528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 927853687049044106) (lf 6051225685288554807304) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507124990128) (lf 8781559994178788212768) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295408787) (lf 125351439925259) (lf 14295408787) (lf 14295408787)) (node (lf 101716973625493) (lf 1117019159478976598) (lf 101716973625493) (lf 101716973625493)) (node (lf 981901281160872082) (lf 7453376393276635529224) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 8781559999676346351658) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 9150449850652492824628) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 1103478675661520916) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 909828289194442764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342673) (lf 1071975465952804952) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 1035930178205564986) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 954868679890862144) (lf 12416589961) (lf 12416589961)) (node (lf 127007083520195) (lf 1103490773510832196) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642343) (lf 7453376400973216923670) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 981901276328181844) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 9150539935839179931724) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 7969714090555602108424) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 909817291662245924) (lf 1728691) (lf 1728691))) (node (node (lf 5972959255) (lf 1117024658043895920) (lf 5972959255) (lf 5972959255)) (node (lf 101167016493206) (lf 8855473106447699329120) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232775721031) (lf 999873891047030792) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277083) (lf 8781560002974881234992) (lf 3277083) (lf 3277083))) (node (node (lf 15100813457) (lf 9150539922645040398388) (lf 15100813457) (lf 15100813457)) (node (lf 106115557105825) (lf 1103489670912180246) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321435) (lf 828744804740546580) (lf 15101321435) (lf 15101321435)) (lf 98965106622475))) (node (node (node (lf 1122439) (lf 1026926277217255488) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1035933474525855808) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964745) (lf 5460866824533992112136) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177933) (lf 7305676349792728727578) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 125353654517846) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 116555346788436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449862223) (lf 8191102041038283653128) (lf 7449862223) (lf 7449862223)) (node (lf 16712106168) (lf 999900283486847014) (lf 16712106168) (lf 16712106168))) (node (node (lf 14698143899) (lf 900814490588217388) (lf 14698143899) (lf 14698143899)) (node (lf 34088820228122) (lf 1103469878763061256) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526426882121) (lf 666609717644263436) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 118759604551760) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 9150611980239078457396) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 1103489671583268896) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062240) (lf 765693307493105684) (lf 123709958062240) (lf 123709958062240)) (lf 981879286095626284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375336500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8265096210403906191418) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 134701315129382) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497681093) (lf 999880488116797460) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9887797105876965343236) (lf 1026930675263766600) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059301) (lf 9150539933640156676168) (lf 103915460059301) (lf 103915460059301)) (node (lf 118760746287240) (lf 6051207670890045292552) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080995317645164718) (lf 7453277327278972731424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161207443) (lf 1117012562409111559) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 1080983764853276758) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461298487312) (lf 972878683709308936) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326211) (lf 101166479114282) (lf 3326211) (lf 3326211))) (node (node (lf 103364831641740) (lf 9150611975841031946284) (lf 103364831641740) (lf 103364831641740)) (node (lf 1548461) (lf 1103475376589717516) (lf 1548461) (lf 1548461)) (node (lf 136354006204616) (lf 6494019602851450667020) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211591) (lf 999906876395864132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 864793392365174842) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 9150666026733141884986) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 1103512762401538096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 7453250300183650320406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 112159514869836) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 9150593976835685220424) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 828747002958528520) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 7305676355290286866468) (lf 974947) (lf 974947))) (node (node (lf 14295670933) (lf 1117018061242564708) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 8412724223781565628506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48384216547348) (lf 891787499989942280) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260687) (lf 972878686393663536) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8043681235024925491252) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 1103492969312894996) (lf 12819325087) (lf 12819325087)) (node (lf 120410617757850) (lf 7453340366678639755276) (lf 120410617757850) (lf 120410617757850)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 1116994971498381370) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 981890277923536960) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035937878814244998) (lf 134703462613062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 909809593470238742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 1026937272601968724) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 9150566957436944203852) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 6493992579054663139336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 7231889380094826070054) (lf 2007253) (lf 2007253))) (node (node (lf 5972860937) (lf 810742496698466348) (lf 5972860937) (lf 5972860937)) (node (lf 1515701) (lf 8855473108646722584676) (lf 1515701) (lf 1515701)) (node (lf 47834326425623) (lf 6051198665889813790732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 972885284000301124) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 1035926877187522612) (lf 1335331) (lf 1335331)) (node (lf 869299194305052832) (lf 1103500666028621846) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14967070879) (lf 7453178241490100633620) (lf 14967070879) (lf 14967070879)) (lf 810742494416699403))) (node (node (node (lf 1122313) (lf 1035933476740448320) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 7822338331533634011208) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535120437257) (lf 6493884492663606050824) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 7453277323980437848090) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 7114244107) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 9150566961834990714964) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 7010528434717234380808) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 909818389563260966) (lf 2007229) (lf 2007229))) (node (node (lf 120407194820755) (lf 9150503889449974857772) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 1103478674856214536) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 7969669056758351577100) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 122058139566174) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 9150666023434607001652) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1103500666699710496) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 101165002522644) (lf 1859683) (lf 1859683)) (lf 94565113888779)))) (node (node (node (node (lf 1335429) (lf 1026919680415924276) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1026922976333447226) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1103478677137915946) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260036) (lf 828750302432985110) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11611021453) (lf 1035937874786959432) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 1035937872303800392) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829040083011) (lf 828744803935240200) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856716849) (lf 972878685319921696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1035951066443415563) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 123152416637014) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 7305766411889671651336) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7453376411968333201450) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 7379535397975390371892) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 1103490769752735756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342663) (lf 108858631127110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 918836587893719098) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 8043681241621995257920) (lf 12416508069) (lf 12416508069)) (node (lf 43435608825923) (lf 134703731900490) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857387704486) (lf 882806692101259286) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 81605370723245044590002182) (lf 1035940073810214988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 9150611991234194735176) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 8191047997842755108872) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 8191120070829955956772) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 1080990361923141643) (lf 5838725143) (lf 5838725143)) (node (lf 12819308711) (lf 1026940568922259546) (lf 12819308711) (lf 12819308711)) (node (lf 119311307530437) (lf 8191264170624869285896) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 7453340386469849055280) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 9150485879449511854132) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 1103512760522489876) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 909804095912099852) (lf 53332690034767) (lf 53332690034767)) (lf 3162479))) (node (node (node (lf 13221666949) (lf 918839882200645639) (lf 13221666949) (lf 13221666949)) (node (lf 58827026571307) (lf 1080969471202082880) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120453701) (lf 134703731245130) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 8781559988681230073878) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1187857) (lf 1080980468130512980) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 9150611993433217990732) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 738665112659066888) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 7453277330577507614758) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 7379562415175108132908) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 9150666049822886068324) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 828743704692031500) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 972886383511928902) (lf 3309861) (lf 3309861))) (node (node (lf 6644080675) (lf 8855419039062914973748) (lf 6644080675) (lf 6644080675)) (node (lf 5033730115) (lf 134702523695130) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7969714097152671875092) (lf 53332689952801) (lf 53332689952801)) (lf 864785690750451723))) (node (node (node (lf 900799099506311300) (lf 1080969472745799744) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 8412634141893413404744) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 8190984947447971807240) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856929871) (lf 101165405372442) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 131950724382806) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 9150593983432754987092) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434573) (lf 765686710423339016) (lf 62127843434573) (lf 62127843434573)) (node (lf 1949918) (lf 972868785957175334) (lf 1949918) (lf 1949918))) (node (node (lf 10805797013) (lf 9150539918246993887276) (lf 10805797013) (lf 10805797013)) (node (lf 855787295844155546) (lf 1103490769484300296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901717) (lf 6272586616372495335436) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 909831583702794302) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275619) (lf 9150449853951027707962) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 1103475378200330276) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459523) (lf 7453340371076686266388) (lf 7181459523) (lf 7181459523)) (lf 1116987274648551468))))) (node (node (node (node (node (lf 286725) (lf 864790093830291508) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 8265042167208377647162) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 1103500666968145956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 891794095449096212) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 918844284475113544) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 954873077937373256) (lf 26391299309604) (lf 26391299309604)) (node (lf 110514274869385) (lf 7305577260705321746440) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143398363182) (lf 909811794104107034) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 1026940570868416602) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 9150621005030519259220) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 8191147077034557440008) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 792726998274670634) (lf 3162371) (lf 3162371))) (node (node (lf 12684894357) (lf 1080958476085805100) (lf 12684894357) (lf 12684894357)) (node (lf 12685107373) (lf 134699302060040) (lf 12685107373) (lf 12685107373)) (node (lf 123709622493385) (lf 7453205258689818394636) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309887) (lf 891820483728162884) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 1080962874132037643) (lf 1597575) (lf 1597575)) (node (lf 1324114368157466630) (lf 9150566947541339553850) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125908377247941) (lf 1103489672657010736) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 720658410730946582) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 1080973869248479243) (lf 13758734477) (lf 13758734477)) (node (lf 8707709976289488486564) (lf 8412697192288196706376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416455883) (lf 7969669054559328321544) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129386946608) (lf 909815091028377632) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 5704687637) (lf 1117015860944044043) (lf 5704687637) (lf 5704687637)) (node (lf 29140413874196) (lf 1080989262411497558) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295916691) (lf 882780299124572168) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7969903260431649685546) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 8043645206227906461748) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 1103469879568367636) (lf 12953575599) (lf 12953575599)) (node (lf 50033282596890) (lf 7453277316283856453644) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211601) (lf 999910174930747466) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 1026922976333217803) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 8043699256020504772672) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 1103492972131467326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 7969849206241004863510) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 1117004867103031372) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1117002666804592712) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 7305631303900850290696) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 101166076461092) (lf 2007219) (lf 2007219))) (node (node (lf 1543675913) (lf 136347495776267) (lf 1543675913) (lf 1543675913)) (node (lf 12819161239) (lf 8486529217773582450784) (lf 12819161239) (lf 12819161239)) (node (lf 1098997070630109332) (lf 74773770665992) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162395) (lf 7969903263730184568880) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 954862082821095476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 1103475377260806166) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 972854492306014220) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3252619))) (node (node (node (lf 188423) (lf 105562176667712) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 9150566950839874437184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874311) (lf 1103512765085892696) (lf 57729796874311) (lf 57729796874311)) (node (lf 60480320782378) (lf 828753601236353050) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 2214731785) (lf 123154362794070) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1008922871206690900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 909828290939273254) (lf 8121139288) (lf 8121139288))) (node (node (lf 10404369013426501148682) (lf 900814489246040108) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 32439015923739) (lf 1103463281693196296) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348809) (lf 666609716033650700) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 999910180299456586) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 9150593965840568942644) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1103475377931894816) (lf 15235326147) (lf 15235326147)) (node (lf 53332220182560) (lf 7453232284685629177876) (lf 53332220182560) (lf 53332220182560)) (lf 954857684640038923)))) (node (node (node (node (lf 548875) (lf 918833289358835764) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8855337977568157040698) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 1103486373450989606) (lf 112713432342723) (lf 112713432342723)) (node (lf 57181383442500) (lf 8191264177221939052564) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1663115) (lf 981894679258415176) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 8486457146985404858440) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514207752328) (lf 8191020976244990836744) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194287) (lf 828753601639006240) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 1026940568519524438) (lf 1482931) (lf 1482931)) (node (lf 101553901350691461298487368) (lf 891813890416492552) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3260675) (lf 8781442906086034505770) (lf 3260675) (lf 3260675))) (node (node (lf 103364831690900) (lf 8486511174787770613804) (lf 103364831690900) (lf 103364831690900)) (node (lf 1581245) (lf 1103469879031496716) (lf 1581245) (lf 1581245)) (node (lf 1117015867454554312) (lf 7969732107153134878732) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227973) (lf 972885277557784644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 9150611983537613340730) (lf 1433767) (lf 1433767)) (node (lf 8412670172896167502018) (lf 1103500667773452336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427989127207) (lf 7453232285785140805654) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 385041) (lf 1117002668079775816) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 9150566955237920948296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981897982156300426) (lf 6125012661583527231496) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507124990128) (lf 828753601907441700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117110136283283) (lf 1080989262411497483) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 131948912394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 891787498379329544) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 972870984980430890) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 7527172400960118521908) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 134702523645972) (lf 12819325087) (lf 12819325087)) (node (lf 122060489244874) (lf 101164465651724) (lf 122060489244874) (lf 122060489244874)) (lf 3211615))) (node (node (node (lf 10000343173) (lf 1080966174479351866) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 8043735284817523802176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007486189767) (lf 134703328395332) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 891795194960723990) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302663) (lf 1008922871206674443) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 1026932871938097228) (lf 11745452199) (lf 11745452199)) (node (lf 129756131049668) (lf 8191075019440519381000) (lf 129756131049668) (lf 129756131049668)) (node (lf 134155586912434) (lf 972867686445547556) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 5972877321) (lf 1117024657037197323) (lf 5972877321) (lf 5972877321)) (node (lf 104465954029718) (lf 9150621011627589025888) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232775720983) (lf 5534689831825006821388) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 909831590682116158) (lf 3293467) (lf 3293467))) (node (node (lf 15101075617) (lf 981883680853770292) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 1103490770423824406) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321423) (lf 7453160227091591118868) (lf 15101321423) (lf 15101321423)) (lf 109960491499527))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 9150620994035402981440) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 5682227753418909384712) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 7453250302382673575962) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 126452897726550) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1080980466318360660) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 747672311913824264) (lf 13893198023) (lf 13893198023)) (node (lf 136905573990584) (lf 101166210678822) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12550627475) (lf 8855337969871575646252) (lf 12550627475) (lf 12550627475)) (node (lf 32438948806682) (lf 1103472077786349576) (lf 32438948806682) (lf 32438948806682)) (node (lf 5973401673) (lf 8781316788803793485836) (lf 5973401673) (lf 5973401673)) (node (lf 3244331) (lf 12348883024) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 8855473082258443518004) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1103490771094913056) (lf 14161633475) (lf 14161633475)) (node (lf 15101313184) (lf 7453277320681902964756) (lf 15101313184) (lf 15101313184)) (lf 1008900880973791243)))) (node (node (node (node (lf 1106053) (lf 981883684142137396) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 9150539925943575281722) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 1103500667102363686) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497681061) (lf 7453178242589612261398) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 81000834017446539126980612) (lf 1026930672914726923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 981894675970048072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 7969786161343779700768) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 1117012562409111563) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 1117012562409111638) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298454544) (lf 999900281473581064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3350935) (lf 7453340383171314171946) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 9150620983040286703660) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1103478675124649996) (lf 1564735) (lf 1564735)) (node (lf 136354476007624) (lf 828755799320117260) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227975) (lf 909835981749305414) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 900822189115768890) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 7527172407557188288576) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 134702926594110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 7453277321781414592534) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 981896878281670732) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 8486529204579442917448) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 7231817306008113594376) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7453250307880231714852) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 126450951569419) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819308723) (lf 8855446081551400173658) (lf 12819308723) (lf 12819308723)) (node (lf 396363501956268052) (lf 8781541966586139164680) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3293455) (lf 101166881767472) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 8265042163909842763828) (lf 12819095707) (lf 12819095707)) (node (lf 1564847) (lf 134700107169812) (lf 1564847) (lf 1564847)) (node (lf 999919527894007962) (lf 7453367388276404027404) (lf 999919527894007962) (lf 999919527894007962)) (lf 3228009))) (node (node (node (lf 11074117765) (lf 900825487650652224) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 1026926274868330560) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177416278150) (lf 1103500669249847366) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 7969903249436533407766) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 1035944471588290644) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 9150593979034708475980) (lf 16040452263) (lf 16040452263)) (node (lf 129756131000460) (lf 7453223270889304653832) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007221) (lf 7453250308979743342630) (lf 2007221) (lf 2007221))) (node (node (lf 5972959241) (lf 9150395803058917769260) (lf 5972959241) (lf 5972959241)) (node (lf 1581241) (lf 9150621013826612281444) (lf 1581241) (lf 1581241)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178789) (lf 107764488405060) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 98963160743988) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 134700241584150) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926708908190) (lf 6493974571253223391252) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 810742500255236140))) (node (node (node (lf 9740205138888510980100) (lf 105562176831552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 918844280918343752) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57730333745221) (lf 7305541231908302716936) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080994217999302828) (lf 8781442897289941483546) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879456909) (lf 131948912230407) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 8412724220483030745172) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 7305676339897124077576) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 7969903258232626429990) (lf 1941693) (lf 1941693))) (node (node (lf 120409073901723) (lf 954857684774584364) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 134702523547656) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 675616916899020812) (lf 6510288981) (lf 6510288981)) (node (lf 3211569) (lf 130854232637544) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 7379562422871689527354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 134700912672800) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 972878684514615316) (lf 6913040483) (lf 6913040483)) (lf 94567328989228)))) (node (node (node (node (lf 1597573) (lf 1035926879402246196) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 1035930175722405946) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 1103492970789290026) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099008066820260004) (lf 7010483406417541988374) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 13758505101) (lf 109958276907019) (lf 13758505101) (lf 13758505101)) (node (lf 130304007577741) (lf 109958277021768) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979623499) (lf 7010438362724686807048) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454063665) (lf 101165808025632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3556941843) (lf 123152416636939) (lf 3556941843) (lf 3556941843)) (node (lf 29140480991253) (lf 1080987063388209238) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 7453340364479616499720) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 891806190077001770) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 837768492509249588) (lf 6375612447) (lf 6375612447)) (node (lf 1432179870104141854) (lf 134699570298892) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 50033349713947) (lf 765688907835981836) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162443) (lf 972886378143219782) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 954865384912748602) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 8412616123096857378880) (lf 11208532105) (lf 11208532105)) (node (lf 47834058006599) (lf 16443179088) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071983720075411622) (lf 909828289865531414) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 112157300195339) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1035937872572366920) (lf 7449468971) (lf 7449468971)) (node (lf 43985633099844) (lf 6051252706886319079432) (lf 43985633099844) (lf 43985633099844)) (node (lf 679987) (lf 7453277329477995986980) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 1117019160485757030) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308695) (lf 9150612001129799385178) (lf 12819308695) (lf 12819308695)) (node (lf 119311307530389) (lf 909801898499457032) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 7453367408067613327408) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 7822338320538517733428) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 1103466581167652886) (lf 4362584112) (lf 4362584112)) (node (lf 53332690001999) (lf 7969903243938975268876) (lf 53332690001999) (lf 53332690001999)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 918839882200645643) (lf 13221798021) (lf 13221798021)) (node (lf 58826892337187) (lf 1116998268757917760) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166964805) (lf 134704670638160) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860028488) (lf 82470352060438) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 8855473095452583051340) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 8781388844198808289288) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 8781442903887011250214) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 864785692227010604) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 1117019159479009382) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 7010429357724455305228) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 108864000032838) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 9150566944242804670516) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1103492969715548186) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 8191075026037589147668) (lf 53332287299617) (lf 53332287299617)) (lf 864785695783780396))) (node (node (node (lf 1138699) (lf 1080969473014235200) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 8486421118188385828936) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 630578721601978376) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929839) (lf 7453340374375221149722) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 792721505079361672) (lf 136348502523990) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607917) (lf 8486529211176512684116) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 8781415865796572561416) (lf 53331750412361) (lf 53331750412361)) (node (lf 1949886) (lf 828759099868315690) (lf 1949886) (lf 1949886))) (node (node (lf 10805797005) (lf 981879282807259180) (lf 10805797005) (lf 10805797005)) (node (lf 846779546229620890) (lf 1103492968507588616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769417) (lf 7305604284502109274124) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326257) (lf 7969903271426765963326) (lf 3326257) (lf 3326257))) (node (node (lf 29140078338053) (lf 7527172404258653405242) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 1103478676735262756) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 7453367392674450538516) (lf 15504023779) (lf 15504023779)) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p33750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f404b82e909fa3c922e0c2b700da03cc026874d00d21d8c7378e350106068c03e85c11d2603b40a68f111e4e092c2448f2b1d6e3c9478e81d709ba43da2e0cf110b8244360788f24a20f19d426745c1820e020c03490410ece1ecc39b87430e9e02f409f84d9030a05946f585990b8205247948f270bd23f7a86cc69f1e494106034824b21b23ada3b1c2b7220e077c042806920821d8c3e3876f04d209fc885ce65049639e2883c1df010a0adc1b2826d0ede1f1c3b19106a21318c4726510780d20adc820474d8e9a39a2882c0f11de91d36717810703463b5c1b28085056e058c3a687c10ee209b40ec8eb104963b9a881c69f1de944063c383a0a183170486050ff830a379a22cc07308b1427684e826ca1fb193c795509da13a1d323c3c7b30f0d429e85387668f070b040d1836520820e843b187c70f051e8e3c487a28e8f1f243a35097856a038c8208281212d43ee1228350844b1f1c3e5875b0ec61ddc10282250c8e0ba287cc031086d43de3189044a1eb06bc06d50f3806610da840d08104d93f260468fc8a1e318345aa50ef80d2089239ac73501791c36034870ca1db09341e950eb8a423f2a874d05d012d439e17a80daa1cb1a7428950e38f261c62870c2bb20811e863e587a0a1bf023416380da895f023c257472f80ca02f439787c90e3201dc003904486030c0406d44b3811e12ca86ec0710592036a86dc4750a21435e0d1808321ad43660eb8222a1af041c82f50d58072025a868c4db00ca0f7c86850d380ca43462348446a19f03a42748631218543363d28512a0b3137c82c50cb8576416239cc7390179432605e872f0f921c6403b50c78bba3f52862c71d0f51430e237879780ca1e5a860c0bd0e6a1e163e08785074142fe1b386c0a17b1cbc05e50bb86ca0e82822d0450449425e04990970ecd42e638e8778a16f0ef417650b58bba145a859c7c10f0942c639f874aa09f005405e904f0e1542be3d98772a15b0424855c06f037a050a854c1a3010642a23c7c7c70f1d1e763c4879ca1530e740b18787214f1ecc3a7505da0ba02f2398c731017942961b29051817a41440b14fd5817a145c7ea872ea1471c74393426786ca099a850c5210b76168a84fc08504cd42763e08770a1371eb43c4872ca1331dcc84bc7b30e551c4e38987aca12b09a424d8773002a1ecc38850938a3e42462be8534a11f1cdc05e4ff9861a0c923b5c76b1ff20b9a846c30d06dd422e1ab83d0a11308ec1a4508784820d42842c1cf07a9420e11e8350a10302f4827876ca0ff1f243b5507d8f8e1d8a38ec7c70e39417e03380bd20be04fa83dc30d064541e63b6906105d140fe0278fee8e4b1f2c3924733a07e0ba2386c0bd0e661c343b18228a0d3021403481df20d209a43b090778f961db283ac06920d141ce0cc80bd012a417639787c90e451c5e3ce8713817a1c5c39c47098ebe1d9c38487130e321e6c82e50718e6602f23cbc0bd0e5e1ccc384870d0e321e5c82ed05d00ed41be05e84470e6641b63e38796a0d71d9c3d9879aa0d3077c112506781b600a40a1506581260b9c831c72520c31f2c3bb473f8f8e1cfa82fc73f0f8e1cca3bec7130ef9417600484468e7b1f2439e505b8f821d3282cc0bd0e661c343b19040a0af01a4825d04b01794136826875ea0ab1f243af47498f961d223c9c7c90f25414e0b280bd20a31d24827c7cb0e61412e82587368e831d043e08764a09b1f2438c473b8f961cea821c08d20853f960478fe4a097088c824c7130ecd411e2fc8662a08b1d9c05e87130e6d410e168827682f7022c0bd504183be088a0bdc11102f540fe05e87750f921cba81ec08b02f540ee18286b2a0731a2437f41f18daa106c2a241ef83de07c436750378a1a1782375c6d10b161baa190c1f9064140d603d848ea067027c26b502d8dae40b2818c51d0a691bb636883590dd940be2ae85e2a05b0c3c198502b8ad6409a814c6d10dd9409e0e185e2a04b07a401a502383860f02810c5210b45407e36886eaa03b073c2f9501b86f60df418c8274a0331b3c80bc02f0062182280ac09f039a0642809c1f505a609d2808c2d104e5403e1678274a01b101c00a878b0f921c1a805c6d30a8940262b090078a3a14ca802c37b06fe02340f382d104e90a560f3829504e5400e27a8fdea0030e941bd4fd789ba1a7c7eb4fd387d23f4a56fc08f09de0fa42594ad995b22b7c323865315c12b7e572864915bd2b6656e8adb0c9a2b627ffcfff1a86119c6984fff9fe2351c2358d2e9ffb001c00082b5044a3fee174875f1ff31f243ba4ff7870e0dfa7fac0c3018e175a7f9c38d0df13fc623e84651a69114603984509fdf01b407c807c9fdb1e647f5c7c10e813fa606680d3006907a60f481eb0d9d3f9e03984ef08a13f9627884b29fc71aac35982cd1fc313e406d4fdf8366175a7ebc0090002119c2228fd70a253f7607c806d091601f2378c58d0de11bbe36886ee9fb70f347ecc0fd06113f5e3c98fd58f921e927e9c08f09de12aa7e8c6d7043218927e7c3950df13f361c786f89f97127c2d04fc985a609da7e3c1ed04e53f1624f86669f87127c2d34fc18db63efe2b886e695f73efc57d8563163d3efe2b4857515dd3ef6292852700693eee3738fb98d720c8a7dbc2e30d4d3ed62dd8fb38a4216827d8c2e3050d3ebe283850d15ad) (ReplayFast.packedGroup 6 0x33e401c843f029e3c9c0f081e30c4e3cac31686310c5e3cb478e84f717be1d2c0b2859920063ca42cd86c097bf1c7403b845b08ad10fe03482230eca41247f5871f211e04fc26c80770e22116c21f83d921a902f615a824b017a3ada1cec26b03be0ad41ac839d1b020a043afc2690ede41f4870439d83be0ad43a6826d04d20d941408db486b309ac79e839d04d61d7c7378f1719f2020c0d183591d2605446f5814b1c6a042402a80e9183e0ad4044806902ae3c9c78890ab1e522f7c11181d71d6e427478e90bd1e552f7e8249115211d0d6615a80e917be06bc07a8f170346020c03481851bd6041401d90d703ae3adc0aa8f111e4e43a4114870d2092436c38f81d300ee0d6422d8596a1d3015c0d780f501d243a4838908f0e721c743be87ad00ee43f439982ed04fa0eec05481d3096a176428a8f24a1d306bc86d835703a5436e2f491151e51110626c862708b6110422b8f1ca1b3147c360862f1e55435e0c28deb007603a415a806904461d84824871f211e136403b870b08b60f6421e90d588a23c725efce35028e06146f5475f84d60ad41ce8069010a077c3af8bdf1a3e39fc75080e9029606640a890e11c8a37f43b0904920ee423c134827f1d92042402a8c470112055c7bf90ab1f0213a47bd8f4f213b0424037833b065a04e429f86cf03d20fb401a4bdf83be0ad487087610eca41dc859826d06ca39841de819d073d1d7e0ef8085056a01a407a875f1a3e39fc62380e921c21d84824907d20ee1c7c134827d04fe06147648dfd00ae041401d80a90e1601dc0a38155031239147a78f7f035e2f7c83881a521aa3e025efc45b07b2136421e84511ef51d7e3af81af01ea077c04282b500d243843b0904920aa41f483b871f0eea09b4134836504fa09fc65d8bdf030a39940748dd500ae00ec054807702aa062473c8e83213a41c40d58e8521ab050c2f4802f06ba074a84ec0f5213a0bb41dd81d30bd23a0426f8e84a13b1404740475f83be0ad4870876120ee09b41b28cbb1c2e06140a38dd4873b09ac79e839d04d61d7c7498f171e2203b415a824b1d6e3cac0eb822320aa1dd486c8ff08ebf1d7c84e8e7ea1a7041485b475f83be0ad4870876120ee09b413483650ebd0e76135839d1e7b3cf473a8f0521530af4835c36503be4106136874d8ede170683e8222873b0134079826b056a0e7478b85c1035e01f422d910d0e9a0eec78881d3208217643b490551e561eb43ba8f250d3e0ba428c827d096a02a23b9d06b088d1d3678882b520824154795877521b20bb21cec26b056a077c870876120ee09b4134827f073a0d94885439d810a1d32135ce691de63b5c76e8365057a0e746c9828101c609ac3b79077215e1c743bb872b1dce1dcc67380390f8e3bd4174850700ed1dce6c980e31dae0a04734824b1d6207643b9439d9cd23bcc0d18ed7057a0d9476e90d31d220ef41ce878120ee09b400890a8a1a743fc734810503460af41b2816322021d3a3b5c2b30ed51dce15e8772a0cb020483250978102425a867c08121d141160349044a0e7038483950bd856a433a384c06b0e1142de15e87668f0701a43c14267810a099a85ac0eb21b541a626f90b49fe30adc85b4fd78582435a3e5c0f11fad1f2626e90d28f8f020486a47c5857641a23e1c47f1fe11bc636886f080ef019403b41638106058a111c0690445025e040809684d302141344165810605920b4c08302d1111e035844681270204049444580d61112225c06b08951126035844882cf020c0b3422780d2089a114c069045104fe033813e8947021c25140958102025204cc08101311f0628484be84db0214136426b810a09aa3dbc7c70f6d1d6e3e3875a8f7b1f2485e47078f921c1a3ddc7c90f791e7e3e4879e8f131e243e247b98f121eea3dac7890f691eb63c487ac8f231e243c847b38f661f0a3d8c7b30f711d763d9875c8f1b1f043d847558f821d52385c7cb0e151d663e5878c8e2b1f2c3ac40158e2a0052388c71100291c3e38780148e171c2c00a47078e0e0052870c06921c1404e0469012a01f02348075011811a4042801c5e920050a5604682948957023c25540a9811202a230fc6d30c3d0cce36b8332866b1b5c19a44ad811e12b2258c08f096109ee046827a84e702341394275811a09d213bc08d04ed3f1e0468fc684f3023413c45478daa151a229c07308a501f6036807c828701bc0a1461d8da61872312c6d30c49188636986208c471b4c311454b8daa152a2a2c6d50a89152636a854886631b5c198432f8dae0cba22ac07308a9115e03984569fcf0fa47f34fdd80a63f723b5c76b04d11d7e3af8f4ea23319c437c474d8e9a03c47be474d8e9a3d3a1aec6f90ce20d7411042a185421be288bc24b1d6d445626f8f248edb19d4153422580d21dbc112876ca2270a046d6511182021d9a887c24b1b191dce042836504da1dcc3d9872b0ece001404950f7856e43da84ece7903be021415b824b1cca09fc84e8268a1ef03b41de82e6a13b1db43e58777213a03c40768ea6a13b0adc17382e9077a3aac34f8ea6a0c30a0413f8d8c8ecf02140d18365213a058a3b1d0610ed91d7e13f824b1d911d360ef82b504963b247c1827f04d21db43e58f7d0eee1a7c17447379d6e092c78840bd81c601a40eb82850086088c3b3875f0f661f2439b872b0eea)) (q (ReplayFast.packedGroup 6 0x2a425a90bd1d2606648669115224206fc79450cd8f7a4332890c4d909c2036c16c8f2ca17b075c34f80f1056a06c41e481d30bb242f288fc1d7056a0ba43bc875b20fa43bc3188f1d090e3c6c025860d0409370688f8e691d02077c078824b1d0e399434f8dc0a23f01d439d4ecd805e08823b5c12b041600d239dc35904d602f439d80f31a7203b40cc81df00d20acc042904b09be13843b5473b817a09ac1ac873b1d9a03b40cc8d3916fe015404481df00d20acc0428d41211e1ef485787a504d209f413f80a919ae062c25a86f90c5e349469f869f08e6144a889cd391a83136426f84dd09c234f46968d4121af06fc03990d69d9b015403e824b08b6077c88980ed05661d843b4905520ee1eb43ba826904fa09fc0548ecd1d9612d434f851903860bb2889c1df0566088a6e0c27f20f11dae6a086fb1a791cee0ef82b30e7609a413f876b1912051488d476b8496378c0a291128ebf35043168d3e8e6f0f8422c43598ebe0d6413580bd01d2077c15987371ec636b4140803904d241e43b790af0e3a1cac03b85070f8d1cde07481df056602141cb833f0e6e01a40428dbd1ae606848709049211e137c270876b1b8144760ef874c9b7f06c40ef8069010a0f2419f81d31ae606840a78dbf0bd236f46e084df20951dae37d8dc48ebf0d64074826b00d20acc04280bd0ebe3a6c19f8e2103423a9c87090490ed6423a86cc62708b10a8e1b0816285430a8c1504ead9d4e1dae27084df1d5a1bec754475f86b209ac05e875f030a03d40d880e903be01a415980851be6051c0aa8e3f187a3d948328ec300ae06243b581d30bb217a47b18f670df2069426f82a30c5e1ef4054911d1ea51dae0d88057031203d404283bb0ed61be413e80a90ce243640a141e983d2088288ec7a5096a42d284ec0771c0b4134870475f81ea06c40748069056602141e481d3030a0624702833f213a015c3af509d81ea00ec0a3815517a2395c2f48e551cb21be40d284df0c5e39248388475176b1c7403b475f81ea2ed46e78e0b0df21d7c25a8bb50bb206840a78e0d0bd2383c37c84df099a1ef46ff87a5216938160ef82b321fa06147028147213a09fc889c33f1c51381607481df1bc6382c13f803d0f8a41e403b86270d3a116c23a84691c2237fc702910389ee0f8422950fd8e321d3682a822286b309ac05e83590e9a03c40718dbc8e9b077c04283970e9a1cdc63c474d8e9a3d8c88981df20f21a7c7b4474d84961d321acc26b06b243f2820c6310ee641d21acc26b06b203c469c80f122064102874cf690c623d62820c0f1213a09fc765435981ea02f41358359030a32248328cd700ae410413e80a91a2212d407a81b10792074c69c90e922370cfc65150e98bb201a415980850342052469d85e91a7a137c3de87a521d21452820c1df20f243a469c475f854602a21acc0bd04d61d7c125904104fa013407a8185049601f41599117009a06140c4824b036230f41ac511783be02147b1910d9be63da471f81a102923d942448f590c62435626e9044a083077c82090788ebf09440ef82b321aa1d7a885c631220b0f6c223510384963d8a830cc3d0df11cde14087368e9b077c830907905661d3479e8dc30d3e36f2880c2d9055313dc06d42a585521bdc15250ff8836133a87ed0fd199141e6159907904d143f687e90651d1543f61258e9aa0cb077c159827f20c943a634f8d3e86b30d141988359005e050a86cc02f02260cc411050d785b2036a86ac04d01ea09f405484b504fe06c40ef82b30792092c76681d300fa176422d8ecb0d3e42f628c85c10f5142760ef82b320cb1cec13450419ed21a7c7b1474d9d9a1a7c765473b83be0acc3a6426b84d63a4405e873b19ce3b9c19f814b1c5d3bee2408efaa0070f8421a473b84d61cea79ec04303b22f7e049909904d11cee74880ed1dce0acc1258eb11df609fc0ec826920ee1ddc88182e884d702f41358ee7072e364c39d8eb1067e092c7178ce7034200e403380e305020acc04280930e4e1c8c395871d0f7a1df403b82e90a023bd239dc0e30502070404281d90e6f0f043b5426b817a09ac77343e587ce0f94367462f80ae0a8c26680a8873b06943de426b867e06147178de704d6051c673435981ea02a488c822086771d6c3b7426b8566092c7588efb04fe0764881826920ee1ddc88282e8817b09ac05e8f3c83c70d9482040bd86b209ac05e839d1e2e3c446ce8e93077a04a475b80e3183e0ad40f18cf90072052c0a890651c6a37ac0ab827d00de0cec084805b065a3c9c09c853f032207a4367838f0e6e08820f1cd9d1d260ef488b8129856a038c021828520c902f6135839d1cde0d646ce80bd1e2e18bc67c803901c6068c04182b500d204a43b090490e4a1c7c84781e180ee025427d8f24825306bc0d182b5044608a400881e303c2075c0948deb088304240a141298072038c04182b500d2110439890710e4a1cec3a4871d012a058c0b2807702aa41ec094851f07f214ca220c03901c6110438c871b0e8e1cec0b1816520f6436409447378c0221ec01a4441888201da317c73701c60ad402181d70b370a1411187610e4a024a05ecf17069e38d404181a3017a33e401c80e3056a051c0a78deb1e4e166c114870d2092436c38f807708b616442a18f1b08f63caa2cdc0e3056a068c0418107017a) (ReplayFast.packedGroup 6 0x6bc77a82cb0796446c0e98ef789b2173c7b390569deb3d2c1124e919d223bce1268cba9d230f3c6f380fd03be01a41268c891d22074c896833f194606840a48d3b0bd234f4758c4df20ad3a460cb81b10366347c89e8d3c9cd336d45e88ec89bc742dc6f1810517a235926f3cd39049a3d8a673c66d06110896734822519ce01947588e9101ce05440a58ee71bce38bc084833f21563bcc77c8ef709be3bd21f6c3ed07d61b3a77bce9103324204008913a9d6308946738f311dce3bd41128ce7017a3bdc6f381851b263ac401c828301261c9c38e8efb00ed44f626f90809def03f40328e69020a051c0aa8ee71c5e3bdc1e781af03a617a477a8ef9034a137c89d833f1de544ee04282bd214944e61c9832ea103021415e8365210144de83b826ca26b413487743cd879a1be2899c1890df144c674d80ef1ec541962e790e10dfa1d84346907720ca0c22897c24d225b347c8698c88a2571a3437e5129861e0cba893c48900f944961268f10a247137c3de511b80de06ec06d51158902396a6f1d0d31bc53cfe1668f3ea227328c19f8d10a21f2f441238cd6a1eb136482b50d58332068471050578576077c04290569ecf06947b3506584fa09a27f0c24d1cf1078e0f18d1e9e973d3c0ef90b7020a37ca7a3c2bb049a3b0c7b48f530c1a012c19d4f4580de43d27a0c1a303323a8279fc3090cda1be2758c2471d613cf61b281a302c53cc60758ef49dbb0e5433782ac844b08947734e95837e0d6219dc1d904d20cec1024e4d8bbe144271bc3db0889089612680bd844a3cc411280bd1e21340e8778013088d1cee1a286ce8d0713d422c44fd856a18b434d868286b30b647f0426b89ea115a05ec2251cf209ac0ef82b5017a0a0413490af0e56038c0428069044a0d640cc908f01323d8c27e9078817b089473c82251b5a0d6411280bd0e7634440a8814b1be638fc615c1bb08812f7e1f084f508a11cee0448359033203b413582b5044a02f4079804d00fa143e287806d010a01a471f81bb21c2412484784d901b60b647b584e11ec5143e0ef8085029a3d9424490e91eb243547b14225817a143c1128edd1e0a1cec74a8bdf1e82340a5efcda71dba0aec74a80e117a2092c75f4bd185063cf239dcf0503be0aec6d38c2b0e76340c06f803917a237bc19f8e37029e3d1c0c3876f04fa0a0c75f805b22463cfc7a582bb08f644525e8c1471c991dbe01c80df17bd1cee78282bb1b4e092c75f82831e7a03947a242258a1e02f4135876f0e760cfc70b8225029632ea112c0ed1cde077c15a8d81050209a41258e6500860894743473b8e762f4419f814b1c693496186836897a30ad40ef8d2500722f42692c33f029635ca39dc0ed1a4a367439d8cf89e9312f404a4d258332020c07682b500d2077c7a48d2520ca446a692cf49006e077c0cc808301da070415a8069028a05348878c79191234ec1408f3d008a09a466b8d2520ee0cb42a18731027200a407f9112a21f077c0cc808301da0ad40349065a0ca0a04022826920ee1cc4076828103be0ad413490af0e56026483c84fd097d4196832910ea24318c46e14f4983be03b415a8bd118f2443c0ef82b504fe09a41128dc297a303b41408bde8edf09ac15a850f17a239bc6c081df0502038c134876f215e1c743958f49197600e403b87c720f2141c7404f4984963cf47324bd184d60ad4034850f017a0d646ce80e317a233e47a490bd810606846ce80391e4a42f486bc7bd0e32370403b50bd89c2137c79686fb1e513d2619f8e3497a3038c39dc2b504963adc0eb82850086024c393872b0eb641f43be820521de0ba43238f2a84d739a41358ed68a1f02f4287873b1a062f4474a8f418296393619f8e3697a30cfc0c28e37028e37ba39dc50f017a1cec67c8bd11bd60cfc71a818502963a4a6e0c4811e552f4619f81471c691cee72680f50a1e02f47a090d71c9a03d47a08dc1017a2f4439d4e4987c211425e8c19901ba077c0348f4900aa0cfc0ab814b17a2395472b90bd1c52448413e818b2246392401f8e5b01ba0acc2409115a22a01da891c32d0a8604e401782210c361be2890c1df20f21a7c72d5115a23a1c627a0c3591cc1393628780bd1e82393486bccbb067e052c70b4e4d9e82370405e873b1c9a01547a450bd8566021413f803d04d241e43b790770e3a1cc428080769ff700242224e4d867e39340a58e5a9c9b0cfc0cc80ed03be01a415980850112052c72a84810d3e41e413e80a9096a433426c84dd09c2137c7268e5d21ae39627a4c15102960cfc6e74f418a1e02f41ac8cbb1cc206146ea833f028e385a73ac2b50c5a1a6c7fd90ee9b8309ac734450f817a370476e8f45011201b407991151cea020c78282bb03be01a4026807d08b63d2c2878e95033203bc7a0827d015212d482287bd217a1e940df85110bba3d2288ac4df222a06fc7a44f418576077c03482690f8a41dc85e8731037e137c7a4450f81e601347a5807d08b63c1415d8e7500da02240d883c903a606142ec833f1bde38dc08281a1217a1f1483a827d0eca1da40548feb0f5a12d488a850f0d323d3416c80db09f213dc7a48f41223f155c09f511589b2138406d82d91e9942f631686311e9a44047a04dc1817a370476b8f2501e239bc04182b500d20134079806d011201f4125845b1e563adc34f911f04fa))) (q (q (ReplayFast.packedGroup 6 0xcec71a833f1e2e0b041238eb703ae088c0f1876120921c9438f81e08677449467c8e6f044a06146ce8039079e03f40418069183e0684083833b087e3c5c16590bd0586061c79686f90d520c24795827d01261c9c38e807709023c9221fc2c1087d0cee0eb82471d6d08968928cf91bd6051c0aa8e351e4e39bc07e83cf035e074c2f48f29034a3c9407590db1bd600ec0418069067e3c5c16090d683c7020c03482c10346412a0c5c2250316078c07380eb01be0cec753443d835e0f2c0e943c78daa1be219dcdbd1ec60cec72a8147030a382a19dce8105760cfc8358f7c83c7078c0c580bd22621d7c12680ef1a71078e0c5843d03c606146c080e51d01078e05e8225087a078c19d81b108820f1a21ec1e31cf2078c0c58225017a0f1c21e80dd199206bc1e581d305960aec0ef808920ca446a21ecef503c7089415d81df017a3bcc1e3833f049a078a1e3c18b017a0f1c0778de6878f02f469d83c70316322405e43c7878e02f469d818b01ba089405e8de701ca10f43b382cb079606c40e985e9069a1bf436686cb062a0c5c6888dad00da3f74044804d01b600d43e2c4f707e51d9e68880dd1992013403e84890f8910f6056843d0362093415d81df0ece347a21ecde701ca0f3c06e843d03a60b2c2f486fd1a82093463c4d41879e09340c48b7f0df21aa414f8308878f062c05e83c7191234ee3af8e9a991332240c28cc99ec603946d6433b9a22092481f818521520cea644c24d1a7203940c28c788ee3153c09f43c7878e1dc46448149049a34ea644c24d19451dc61268c888ebf0934664443d83be44ba1e3cf651be6052471f418b844a062c21e83c71cc23a0473c81511baa052c70b833f1cfe067408490ab1d623a121e3c43d031608941e380bc8a1f06ec0a144fb807a01da1e3c2bb03be01a4042850f059613ec0618197037606fc3b8814b1caa38fc3af8e59078e423c3de90af0f4a09a413e83090d2e396c24090688ee302147538d411d3641c438e82471d163aac01e848100ed13ee27d8771088243546b9814b0ebe415a6b9cd4120ad1dc627d90ad0a1e435482b8ead02961bec6f1450f89f60aec03480851e821dc428781bd21523df482c8f8099cf00c4086810f08b21e1631a86ce8ee31104287c50f1e82077c15d876786ca09b43c287708a1f3a840a58e4489f701a40ef82bb19ce13ec19f8f410a1e1d9c8404d419d4e137c7544767a1a613ec3b391112155339e6f981511d351d9e3b38e0a8a1f37f40a88ea089f713ec71081511b9d13ee0a3814b1bb510f60c58225017a10f427d8dd5057639e40c282471b022f4473244fb81fa051c01d81551cf2385c74183cf035e074c2f48e811d0a13ec19f8e7e89f7137c15d8069010a06ac838871d00ee1204743443d817a08940c5850f0576077c67381b1030a061c21e84fb088238fa3b7c6a9061113ee07e83cb0362074c165814f1b5a41847b2876f0bd209f418486a90df910f6287818505760cfc6b981a120ae143c0d883cb05960aec07e81d3030a0cfc6b981df020e053c6a086fd09b201a40428dbf223a438401c876f0e461c64824871104fa025403b83d9087a0c2422d84fb1f2e1a242294d418bd21bec7d084e11f49339e6a082bb030a42a46734d739ae62f441238e289bc739542708e5c9a7b34f40a381551cad34f66e7814f1c19143e07e82bb0a1e378c1e581b103a634f46d68039223a1c6403b8f6309023da269ecd3d0596022477b911a9a7b34f471f4de38a1e35068548f4e9a7b051c6f9450f81fa0f3c28781b103a60aec19f8d3d1caa373c01d911d0e32445403b4d3d8342051c0a78e0b1c1a17a482b876789be383a287c2bb03be143c3b38ce7848e39a23b3c2471bc5143e287803700b242a47be8f7908ea4272287c3cf01fa0aec0ef80690a1e42a462381890df20a7c67380a88ebf395426f8e588a1f03f404280d5059a074c0c485d90a1e3df46fe8c471f0a05542708f7f0bd21be47c0829f034a02a43de84b5099a1e9485a8f788a1f068c8408767020a382c2708e10831708940ef80bd1d22143c65d8cc91d9232ec6888d391a7a347c15d818b01ee1d7a66bc459091d062e15d8cd70332062c3afd10f18f1062e1e38b7f0576077c034808501123504398908f20ee4124134827d0152062c79f875f21dd335e02a805b18f22f4466b4d3d8332077c034908109be34f477c90ad19453be60ef8107216d3b266648c89028a444c89647c58576077c8748f4f20ea0d9489b87608a1f02f41268e79017a089412682490f8a02f411280fb1d9209340448ef9009e01f415d8e9b0332143a77ccec9031603ec027807d049a09247a08efb01f6077c0348f4f1ec630f477c9081090e13847a38f6b04fa3cfc0544efb831643b277ccf4f1ec63d6426e90808f8b0aec3e24ec981f63f841268f4b031a0b2c044804d00fa0aec0ef80851ec63a6c886819921ea446a761c2cb06113a4605e822505763a44761818518f22f4466b82471a213b0e05e824d0492089415d81850f8b36b45e88ec286770aec6da8ec91f06010c141833b0f8a18343188f79090e3dea748c0bd044a3a4468880bd044a3a4473c80bd049201b41128e9101fa0aec0ef82db1df23d2c6f182cb079606c40c986f7072a3f6c355868d01b60efc43d4ef9817a089474880fd05760224026807d222e) (ReplayFast.packedGroup 6 0x46961d2838307a9468e038806f07620c4c1a851a180e201bc187834ca33f01cc038919d8bfe1902758c6dd1d61466e038806f07520d3a8ccc2b520891c2638490eea32f1b2436681f6a32b09ec13a831323270e1c1bd5191836a050a8c7c1d7231b0b0c877518b8a222ed65da87a8a3130134079807ca30f13dc22950af81ae031c0e94f7b87c612aa2d5c5ab20791d3e1b282810e9e058c00280111ef51d3e3a7905b215e1ca41338007012546162ce816887430b141d04f7b85663dea8c1c1a1020e04fa8bfc0670352423a8bec3f10d9d43a62d68fd2a02b0b2414881ed04e92cbe1ca8b1583220654085903c95a313cc1f884ac930f1b6c4c38b150b9a1c0437e8397076219e45108b2f0d721ad41b5866302ba125c2d949878db21b6c59586b90d6e40541cb83b707720ec4510917d0b72173c47e88f901b6288459790e91f962b4433a90bd130d45f647e88f90dfa19e434880db165e1ae485e898722fa2b4433a9182a2fb1ad489650e9965e3f2c568917f06d5405636d86b70d721b6459588fd11f21c0437f85b90ba2173c34980db202a28841c48313165e166447e88f906f20dec0ae90e91f862b42874c0db22fa09d40508675230140565978fcb15a2460c37b8675130e43a40ae9014a3072cbc2cc917f21d2261c05091819a72134a8bfc59902ba027c69c9160a2fb00bc11b814306a13bde1c18ef6a0cf01bc833517b87061be28bcc6890df945de36c86e2a2eb17e4307517387521c028b8c65322df18448b6c6b50dc9421637b9084a2d706c47b151698dee06440c780550151459e2ff861ca2cb19ec2fd8662a2c70e5433a80a70555458604f90150dee134a8afc413084a00d287cc01b21f1457616d86a2a2b7338c77184631dc90876044808d0ce608741565159a26a01da8abc3970dfd45561428d96a2a7023c04585b2a2a30aec3de514f8a1217828a6c3ff0c1d452e33586f8a293080483d51478aea1b9a8a2c08f0116146c28f85b50fd9450e336913ca283161c2a2513f842a0a9217fc38d0112023417f90eca25f0e3c044808b225d126e34387b3211d126624c849b209d44f6047808909a544de2fc8610a263023c04585cd0b6544be0e78190a25b127c33151258aee435a886c08f0116443288ec51d0aca14d288bc261093e3ada88ac5f904c2127c33451138a3e15dc888c1270a69443e044808b0321443629185b4a1eb16e42d150ed8cde0aaa874c26106dd33262718cc8a1b70c341b550d78a3e14d286ac7170889434e02c80a8a17b09841b450b783e607d436750b5810e13943de50a9858206ac83845c98bb61722840c0f7052202a283cc0fd20d706c406d5069898e1be2832c0fd20c706cc06d50619eaa11d47b6505989ee115a825c2c7051e079c1394f3b879e0f2479d4fe380a201f2560c6570ca62b027f0c64d0ca2192455d4fdb8a3e168a7d2c5f90c253e8625c84b71ac13e5e17183be9f0b35a40a78d4e9f0703d46b3476789ba11a43b384489f031a740c5c66103153dfe2ce84a29ef70a047bd4f7d80b604e27bdc0932132427a5e8c2bb0cc22f427bcd05b0e5202527b5c1a1020e058a7b3d0c50a253d9685180928d0b19843424f63811a0b4406d4f4f8206041c6a84f4b822e40f27a3c70b0e353d0602f80349e631814367476385660b9c3b1909e84d30acc0ec827f04d13cb6275862b088d3c9e83182e89d4313bc7504f17861e0e4c1984f1186ea404277dc29f1df303dc0544ef787463bd618983789de7029c0ca4ec98a3a157c29a4eb18bee1b02756c5f70c210cbe108832e9d571b2430e4ea98a4607c2753c5230a893a861f48452887319ac359442f885e007c21c4e9b8a46151a748c31106fd3a2e29185489d0f020404288f09d0b0c143564e838842152a740c0fd0bd606cc7f14e7f861e0cca73cc4270c4539a632986e49ccb160c3734e6182e616c272ec30b0649396630180349caf107426b4e558a6a1adc3734e458386179a71fc6b50c1d38d609985489c53180c30080348603148c2d742f185e20c02710c3870df1385e347868d1c19384634780da9c1f1b6c3734e0d8bde24de0e681cb01b524762ae86e6921b04d419a48f185c60a22425c8f1121a212c48e85cd010e021449b86fd1b9f19e4333492b88421512478c083010e169c29088f091770e5c1e0484b926e22ec0418087010a19a46f186bd12560dbc369884b127b0e2437c48bb9176373c49e4dfd83ce09d245dcde7117619c449b8de31255379e04380811ba9378e04380851b81376e17b83d09bab14242604dcf810e0214335892b126e37062fc86689b7f13cc34a4dad80d21e6c836904920e200348774d73811203d406d4d418dee133a69dc3e1090a114269cc4af09660f8c26b4d1f8e4a1e52664c3df08de32262238767a1c601da3afc4f5035a16ac0e685d6887f00fc074847b00ed0cee6e286331b71089633a84d483c3039402284bd012d062e13f81d920f102f605e818b1dae449467c81e11d2605440a58f111bd638d419f8f170582039c7378199010601a41128d9d00723c9408490ab1e52137c86b4225867e3c5c1608e6f0332020c0348f2500aa03dc08490ab1e52039c26f85dd0e721ef43d687191b8201dc288803d096a3adc14e80a883c33c448928cf9044a078406f81851b390786112912519f239bc0c28d9d0072)) (q (ReplayFast.packedGroup 6 0x413a2c4c5650ad615c457e44ff8db21b92069c6332319009e037806d004e034c8e08ca481a713fc013806f08d211bc72f402789fe034c231846908de009c7c840d3804e478a031c51f0a65009e0318f9f09fe1c4c0368589028e47848d780271996116c8f9807100da33a4318893f0cb224ec8e491d50bd223bc2ab8d44804f051c22d91af23c201b401391c91996165c2f491fb1a89009e22d8027002e034c8cf843281a7116c8f981470b821be48d7853d00da165c66580d3004e17a4899818109a61cfe2d884b28b8347cc0138017086a479c8cf807100da47842e0863119d1170646b8127103d16260a2871280c71c4c0a2806309fe119c234845b23e601b465e858918fe1334899458988b613fc233846923e601b40138017086631fc0608017015219cc899435d8ec2088a031c4ff08d23e7c38981031a26010439f835d237e17a4031846708d201b469f8d4d0972155c45940638bd20394048808108ce137423480d100e201b4031802509a619d413a8cef1a7e33f46a683df057616240d4873086bb116c8f98027002e009465e8e9919520f3c37c8cc7086612d433a835d01ca119c234807100da33bc68485c119b9331e072846708d201c4036861b19de34fc6848cdd0972170265ec469237d1cfe22d8cbd0e7e13fc8f986f908d232a48df4cbd81a6009c26384ac8e7f1c4c27f8f9f01ca0104234845b23e6040c069806d004e46fc2f48d4d0aae1cfc25645c183ae0ad42e091e88e7f12d403685e920d2060404a87270e7e460c09f81a919790a561b882948fa302040438d9289ff1c4c3e884fe8b37075c15a859a8b8317043934c7785c60f12490d1d308ea11ec7ce4891848e187a3e8c07300de1f4424081471c9d1f46039806f028e394a3b7c47b1899156636d855889ff01cc03687131a1e1dbc27f8cc700da01cc03781451941162604281df0e151406070809489ff01cc036806f1942040c2c48d2f1d3201b4039806f19420f2468e81a700e233941e78d01056a03c427f905f1fae020465c817f18ed13fe654806d00e62df427f84db0a0234b449091c50df11626036807300de328408188911a62116c2f48d2f1a6606a42c487d111fe478c79d8d011a6a195c328865911d623bc47c82470bfe472430f4f3b80da01cc0378ca10352137c0388ce5056a03c482f489180da01cc037814919411dbe03680731a5e1dbc3e18d308edf01b40398d2f11221c4c0378ca11a1e2df422d8027002e051409e8cc70bd234cc26f90cb0df21dbc33a86730866478a3b7c4df00e201cc0368ce501a203048a891eb056a0b041618d011e761dbc69b51eba3da01c4039806d19ca0344031802520e241f487091eaa3db0344039806d004a02148f5c27519ed454606880c100e601b400b80e501e231dc68080a90cda0f3c18450cb80e201cc0368ce501a2018c012818907120e5463b8273010203948658cf68b1301b40398d2f0bd234cc26f807119ca2df422d80d100c6009c00b80250b12478c8f384310df212d40c48389072a31dc13980810082039404a8cf722a21c8a8e6c6c90a91322e2138eab0a912246036807308b622448e68d308e27322c38991e380e601b48f18d231a5e11cc69a51e380da478c8eb8d2aa3c7118422e91e0a3bb11cc69751d788ce478a645d1dd08f611d464591d6a3d30a1404b51dd99161c4c03991d3a3d23e1a7adc66b22cd322e237846908c61c4c7c84c878f6a1d12389cf9f08b647743898c8723a601b46454713990e01b42348467192114563898514990f01cc0368f5b190d470e0eb82229eb73e7c22d91dc9a2701b47ad91c323da344a8e1cf5b08d2470a7adc06d00e6343c8f58f5aa3f7155c47c865911fd3e7e039806d1f3e1f0c8fe91fb1a5d47f6235846d1a8d3e7e7cf91fd23f53e7e039806d1f3d48060ef9044a3ff080419451fd88de11a47d45075857641d24a6c94d05c622028fdc0731c0d47e638a8776a3ef19bc37c51f5871a0aba8f9c027002e1b543698434a3bb150c8ee51f18a8616528eed1dd0a86479a8f7c17306260dea8f6c46f1edd47ae2408f5ea3d312047c551e7804e005c21a86710861476e234846f23b53e7e7ff8d489f1334c47c4847b1f3d479635c83249c0f381c23f84811f3d381e7cd84831f39321e6438e07090238228f1c4611a4d47860368d46a3bf17fc30f51dd8046005c09c91a78dae469a839c08320e5476e2368fa8a3b3118c7c851d780e63e728eacca90df1474e2378e129d33033c06081d29c7b38f40a58e98a3a311bc7b951cf8cea029c26b51cda35e165a8e5c1d72331472601380170cda19ac21951c581a6009c8e251c7819e03040e98dd8a38b19b425651c380e601b468784671a313226009800719114706039806f00da32ac2338ca0a37f01cc0368cd108ce331a8d6c389235946f6335861ca37710243ac871aa37317dc3074dd980de01b46ec51b79a3e02526a6c46908ce35328dac6730df142e685c82e8912322444738581111522462b5856f112146ce68a814d193937666678dd9190a01bc03691b1828a32726ecc06f199e01b46614ccf999e052c0a88dcc999f37640a38e1c8e8343bc3a0813e903f469c40f4ca9819e03041c781d2991f01bc0368ca9199e051464751af86b640a2779c3951de546b60b9818ea35701cc03891a98d12190a8d3c3930df1) (q (ReplayFast.packedGroup 6 0xd846da90b3074102ae0408085010e367433788b30fa219ac3e680ab001e02dc05980b5087622e46c681e704ea08841698051067631e46d687c8917310ec3e88087010222e463c806d0fba0cec321884a8fbb19ac33780830102021c6c080851b3a1bdc03f86a91f920b4c1ba80db035a1f7245cc0ab016e02d4043808108d2448438447e18f9a1aec14587e5096a22fc3f087f890bf12bc256852307c615223f0c7cd0d7622fc31f87e5096a0204042866b10be031c3f584ad0066007c1f183e9044236646cd8d8b1b3e117481a87e090bf1f3435d8025117e18fc3f284b50102021445c88d309e613bc6cd8081010a36946cf885f0156003c0018081010a11a403b87190f263cb46d148d38c7e021404080830f9a1f9425a80250d7622fc45c8d7d238a0a2c03f84af02da036c17a88f49173020c04088b311a6036427984ef04ea09dc01981f5096205cc45c48d3895e12b401983ef1cc209e242fcc731b2e093435847e1912e08043f047e78c661c2231fc7cd0d76009414587e5096a1f9c42f87f911a603d42f780f70516217c04380850cd618fc7948f251d2617746f1891a8c7f0314459827504ee079c31f48d38516217c3f284b5015201540268083010e02144698e6f19f237ac0bf81511d25234e25a80a9003a22cc13a82c7096a02a4026805704a51fc60b985b28fcf1f3435d802505161f9425a87f1018e03cc25784ad0066007c1f183ef07d216c442f87eb030615243fc87cd0cd608843f347f185161f9425a88bf21a602a400e801f009a015c3f884ad01b213bc13a87e70ff1233e0b985b10d9a0dfa3f3c7e50106021433589090fce398c75e8eb902fe17bc74485dd12360ffc46747e7891e1f9c44b83f911a51f9e10087e69213021c04084c2917f217c145c081010a0a2a44fc083010a42323f8c01f00aa3a2c25847eb818a031c13a80330959009635d87cd01020214012828b92861fac3358e99125900963e686bb0102021444f88bf004a24240fc828b0fe124260418087010a39bc0dc80811b3a19ac3f2885f096a01fc75b88f501ee3bec7958f2521a6005c0268f1b19f211d43068897091e0bd427a80da91eb02140438dcf0d61009645f87cd0d76227c42f88b3004a031413a827703ce0c1c31fc66b0dee020c04380810c7e36046c6837511b31f7407c82528c7f03cc12940258f9a1aec42f88b3117e227c335800d016a021c04088d90fa200946d388f503ce088413a8dc300a2017c1698c791b6e371421f862d226900960418081010e36040dc88b30fa21aa41638dc31b8a09d4316802503ea212c86f84f50c7d23d60408087010636040dc807f04a601b4358886f89f20b4c06d47dd810e02046da8da71b0e0f541de886f0fb9236645987e5096a02a400e804d00ae09d41638252917f1f3435d87e510be12d4055800f000602dc04180870102021427884ad095e00cc00f83e307e20fa42d688bf1afa39ac73680a901e639c4658845d00ee1c643c98447118317ec33448bf810602044598275018a0b4c05488b99b0635fc6bd86330c8a212a44fc7e510be12d43fcc7f90cee021c04080850516130c33481f907ea17d4310487989ea34ea3f8c85f0ff219ac6f187f090bf19cc33787f59bc624ba3f5c9430cde1fd235dc7cd117e1aec3f587e51bce247c45c901c8fcf0ffc3f34847840245c23f5c6bb0b721f94041808701021fac4238de70986169448f83f507fe244445c8ea711b11fae43c86bb0b721f94041808701023a1c44f8de70986169448f83f507fe1fac3f3885f1d4d21e635d887890df080443748bf8f9a1aec3f288bf1bce247a45fc7cd0bd622e635d885f11b2209c47a489f908e1fd242fc6bb0fca161c04380810faa227a423c6731259208e08e83289037161c2f5480d839e17ba3f7c17318fd1aee3f2880d010e02146f186670cd219e435d86fd0fde16e47e589091bce173448d47ef8dfa16e43398fcb0fd6379c2e687ee901b021c0428667010e02040428e5305111f960438081010a206c339866b0ce222fc46087e50cce19a433c86bd0dfe0a241cb82e310be42f4406481b9036020404288b90cea19b43f8892f125a0a24171886f0106021c04286670cd219e435e86ff06de0e94423481b9e1a208c33a881a9e1b02140408e9984020a2a41dc3130691209e093911c9047378c3fa481b9bc622fa406c3a510751f5628384c08f9b1f543388823101a206c41387cd010e020404286671ca71a7426047cd8f9a209c40dc66b0fab208c6f1881a8f9b1f3403f80870102021441187d51ca6212c3338de30cd219e440d85f50dfa19cc31e863b0dfe08c445984f5037e036c78680f71b45394e411808722c91f5604080851ca6206c33987d49ca7194c8d7882e8fab0a243ea4e4f87521bfa703c37b07020e1c8094d939912089a6a6c6cb0c81351607487089a2713cc16986948e1332243844d0987fe3e9267ec0fd0be133be32a864f0cb22d5a674c4691241337666e8ffe99cb0dfc14790048f8733746a387c31a9133768ed8e0699972c1c1ff8ae0998f191c32a8653158532f655e8fe1156d16ae08c85aa86b301b407983589953075c160822298ff148c2d8493f8c0e00d249dc5750dc5235e1ee84b7094522ce0f6900e8813012c239860d0811207e1ca91f68e270adc078869f1fa9170604181070342) (ReplayFast.packedGroup 6 0x10ca963c35f20514b163598249091d4b0e1f68458a5830ffc8ba52bf831e064495ec05502714aee33c92b2a573125c26752b789e212ba95ac49707ea133a959c2e30d494ac62dd9026a55f4a04956c05903254aae2c8901ea553457c30e52a791660cf41bc52a5893e4592951c2e30d454a862128620a53f049c192529d89e212b294dc173071248ea804c3f920114a6634686aa845b08b432052978cf21bfa94ac57d23a54a4e91d815d0b464a462dc8db8a51f16e4380528d8cd6477a945c11d25014a263358624a50f070c1e252858b7245e2387d05b0e1d4a0e7e18b50a503063c0c980f5015149fe28f8fc2a4fb00740198430a4f71bfc34685d6a4f3014c12951778da617fc36749b784361892484c909137a279c2b989cc921326dc484857f136126de4db85791395250e25384ce8ac315844a185830b122bc22b0d27922ee158293ccae715fa15b45454561956a1584590527782860d3a93ac4f1237d49ce2fd867b0cc949c632c864f13e149be2c1857113a149b67e089d8a4d70e2492d837b0362063a934c6591371499e1bd837d011a0c62932c56b1311498e045808d06f9498605f80c903a6443a90dc389247605bc90d525f8ae2161454c521b871248ec90d816b02850c6618c831b0069497604580890325253630181f68ffb25343fe4fb78a1a3eda92dc18f032603d40e95259893e3ed292bc21b0c41495616986fe87e70fcc01a521b86260ec490d8350a4a703642eb514b8da6452a928c3e30959493e11985ff0c7949362ae854a9e37146c35f8f1aa3ab47541914d81823a3602925c2372493190431e924789ee1142729c6711ca53c6e78d8548a48b05742d3524381220a22920c671084e459a91fc091032548f60ae923b86260ec41bd52399f62096c91bc31307620de291ac6d30ce224f2919c397077d48c62ff8620a45f0a14194522d87c612c25accb590ca6196455c4b5996b2195c562522b8aba1ba2914c6db0dc9489e21392258ce21872911c66f1c4148862cb8544864f0804193521f8c0e1b3a90ec6490dc5486e4598378a43301f412c521786fe0dec1688274a41b04748f24327864e4834309521587c6017421952138c06083430f51e5a3ca1b9a908c603041e187a907c23306a148361fa811d0a91482e08e8e5ca413148c903c05f240b016c2a44de78cd6379a901c66b0d5547ee8fd8af8a3fb0c4c1c051fb8ad22baa8fbc2db22a147ce2908af0a3db19b435551eb8a3e47a628e8b16a3cf0ffc1fe8a80a3c7017c21a51e187f215cc03151db8aea475e1008fbaa3ab0c2c1bc51d3824e39528e4c3ff0a71361e6c38662a38b080489b51c18d8618ea8dfc4f30df946463d8879aa31b157480f4e59860e1aca215c6250c3e10ac72c518b860a0f428c2c569138d45f62fa81f90c3d45de2b185791531425e2ff9096a17742ec1e25171860e1ac28abd1af13e545460e083c4a1cf0c1c873513b8ac6274289ac58d203d233e1c488cea243157481850cb87de45f285dc2db0d6540061c183132001339e6738274a15319248bb50978466190283cc6791e5541a648f85389d273a4c5a550618a3a40d61ff8532a01f0854153500580fa094a7ffc6530cae26ea7f8c5970a8d3f863298655158d3f562148e349f8f0d5c1a74fa5804e22b242bc02710ad3e7e14b8291049d3d2608e8ff89e7705748464f2b872e1c0a794c5630aea2c6278dc11d06493c362be86e69d7b07041e04eb98ad22ba274cc12721253a4e2af8b289d1308cc3214e878062007c09c4e7187e212ca737c3b10e05379e1f88de699cf0b1c6734d9b83ea366a736c67922ad39ae2b18579153d398e2ba85791565394e20e91669c0f1b4c37c4deb8b76178a6f3c3e30c39373e1d287009b8b194c3744dbda3ca1b926dcc3b10e0136de2fb86470c1d337612b828f04a91f0e66e87c29b6b03c48664da7a0c234526d2c4f30d5d368e06a81d29b3f15a47074d9b83ce187a6ccc5631c1d365e20f84d69b17087c3114d878d7a0c926c1c5950bd536060fc83289013009c4044d7f8db21b9a6bec2150c4935ee2b985751579339e16986ac958307b4167827a928715cc2ba855f154524be17d86b2925b14d448fc6bf0649246e15b891181e21cca484c5730aea26f247ac0eb23151d3e15b874e8ed7085c3b548d9834644ea46bc069212d234e32484fe917f01a485445c989be17223b3c0eb0ecd22e615e90ba8ff313dc67347f58d96381a1acc08906b110f607e843c8fcb010c8f447e188de475a3eec1a523091dc60d487708fa3192456047cd81ca3d223e4c2cb20f11f1e33686b284cf0af4133476581da3fc235dc4db11ad140602085008d1706bc0a1463f822246422d5c6471d590e8606f87c6852b06e42d5428b85a20a5210ec391043902ce1678fc68157015c11040258d761f343f284b5051600943fc86730fe9009631f80830102021c3f08d81010a3674012866f11661f4405580d904ee0dd4381808701021a2c27b8dc3109618c46dc40ab8c7e1f8405580810c7e021404387e11b3a19bc459866b010636043e686f7018a09d413b81e706ea363418388d8815702040438dbd015636e433780851b3a1f340598d8d0677079c13a82d3058e1ac2059c073010202140438d9d0cde22cc3e880831b0202cc3ee8dc51b861ac431682c721be463c13b81b70eca))))) (q (q (q (ReplayFast.packedGroup 6 0x3a403b47ef819e1fbc2dc91af11ce201406081d310a221a46cf888090d3070c817485180de01b42b58ccd234621446cf882c90a33f049e0480586ae466a3f7d17311ce21443f7880510d2215c711858b104e218a711cfc1110121a643488e6863f0c7c3604805900a21a60e192cc8fdf239c2b580cf01821fbc7129173100a074c0e18e228fdf45cc473856b0b76033c060806f00da008c00b81d3191a04e471181c310661fbc4344e2380e601bc7114e2591ce15ac06780c100de01b48b981d3199a3fe2711ce230aae3a926efc11d1d15323e1cc83be90a346bc6ef8e2522e6468c6478f4910a138966cf88e69bbf239c2b591af1c1e20b2647c8e7019e030403781d31102323c0e18ddf028e38929e0cff910a14efe8d788808ee713ac0eb8772a77b08042d551bd804e222c21088d311d5249621091bc91cf249447353bb86aa4682668c147028a33429dcc64d0dc94ede365834ca76b15747074925a35e24942b886db235e1b9c4924f479e8e01da9d9c07300e201bc32093b18d960d428b3c42122cd22e60d188b89afb19cc6be4e798ce239e21acc1bf06b11f9607187e4a42319cc908522f82121a2a2cdc0df0b35126604384988ee718cc3b980d285fb48bc1e242ef85fa0bbc06d53af8c8618f43028450a75b08548ef432f87220cba9d5c6930dfd4ea6118863ca74f19ac97953a58c3a484c8af53a387221be29d0c05d08614e7e0e883aaa73b0b8c1e14e118d1a38429cdc2cd20c90eae1d683ab01b54e662e685eea4af0c5c18a919f0bfe4c248af925726ad4e5e6fb8d15028e39029cac05900ba0632094cf351d8a36c40948eeaa727022404784d4a723022c04785b4a107420c1a5538f8cd640ea9c6c5ff271708cc924538981e602a29c3c601083218723a7c0e30e9d4e160a8814519354e0e335842d136d4e06115831503ed4dfe0fc907aa6fb0c34360537b869e08ec30f93798d960d2a9bbc603041a4dd611581f6a6e715c42c2888ca6e31614543536f871e073c0ca536d8a3e14e29b5c5950be5499618c9264a4d7148c293903ca4cb49ac01a4da3818a368a8d8c1ad2079455602e81389e6300d40b792669d770e4c0ca819102563aea784c30f1e613aa6130828694773aa42b1857914753b1e7638db305063c5277fd2651321333e6678cc323623212760c95720f6256a75fc4190a4a152275dc08b00693ade045808d06fd36366c68ebf05023ada759c66b0c3d36a677f91551d6528560478a149b4306fc1bd4d8f9b1e3c246d482831d81363e6c7827f050a36826c7cd8f05023aea9a3c171268d4da61638272a6cf3b146d882851e691f3602287cc84f3079c13c5365836e40f2991c2612119377658b9323166128561f180348aff15fc5038579142915fe2ba857e9ba312e48394c8d999a3774646814b1ba133366668ca702a2388a666c145028e33329b1c2d104f527ce4f989568a1f0d342878348895312a426751f38a5605c48f99361a53a16d28f9c5af0b6212b40b88fe8a3d347cc8f48af482db05b42d8526b825a05bc935535fa6ae1b3a9aec30d2179497e2c1925e8aff15fc500535b869a4d6608a86ce93e7268413089f2a6af0c549ab457392e226442b9897ca6af0c5c01a53558d6e14ca9a4d34924b54cfe0b885b49b37366c13d4a4d949a4cfa9a9cfbd006a04b42a35351814e134a9a7c6cd06914d36086810f0d9d4d2e18b8348a69306cc0c74b2f926e036c04e8b2ea68f14ac2d8533fa67e294a526c57d14994d1673087f1268714a4256533d89ea124a576c57d15d929362b88a4c8af74cf42bd856515454d06585856516654cfe2b28a5e894b134c69c84a51fc939ae014932092ef15f42b8897695db15c4576456d9cd62a442b68aec9d5328e42b68a4c83e33aa40f8533d95e215bc54a533b92fa15944c453398c92194c4f741f1883607c42a585250be617ac0c28fe509a14cce12d9332a66f05cc2da53358cf24b52999c4970cd14cc64cb820113e14cbe115834ca65b17ac2f985cf126d4cae1f08454a65327d432a89bca64f095c7f18250a64b192c5b05323893e2b4a98dc3ff26354c8600c813924b94c7e4cd820113e94c762dc85eaa2a31e843d343b585c645420b5c389076a05ac1bd531b87fa2a1298bc3ff262d0ece1d993198d1e1bfa91ed23d1f854c5e1fe8a789c2f385c37e51f38a3e47ca97dc6470cf64bea92ac3b324aa0de298ac57116313ca62fd86649d733ca475c5313823a151a49fc605127d43fe33690fe845b181c116530d823a4c32988d2e921414b6e10092daa61f16e42f152db86520c8c08e86bd25b61522986c3f50a954c2e105821700694c261198605089a1902983c44f0c814c1633684d6a6072bdc6cc8b18a603426c28852ff8aea3eec031860d0dd14bf633692f28f3f1e7c39152fba26e1a8c13f92d4a5f303c434e82b90e654bde12d86790cc94bd61d89038a5e71a2435552f18cda24f2977c5091c894bb633b86f8a5d70ffc1fe8a8294f70ffc1fe8a7aa5d305740c74ecd80b63b32973c55f20c14b5e2dd92d6a5cb070c2b592e38a12179a970c15d0b4524b62bb812712594b7e1cb8f96a5bb0b8c94352db87ea184a96cc49709a14b5e2b585e2a59f4b3c2f152d58bf21992969c4f90e010aa603982a8a5a3080419152cf8b724b3645d8700a597127c25f52c987ca) (ReplayFast.packedGroup 6 0x32c6044808d04c2200433782fb072a0aaa2e5c08f011a33e467a8cff09c60d1c37d8c9919f6041c0d085570b3a172c643884098df023c044808d011632c46378cbb04c251944008cb71d0212ec4634cd386ca4b5265ad1af128132ce0468cf2990302340458c788f2b1e546404caf84661904656c6cb0691320606680cb019202fc11986410d9631f6833835098f30e0c1be47958f2a40a44a4808f011a33cc6888c790cc2346a63cc795011e34440458cb520521bec8a98d1712310e16046808b070a3a423cac35b197224d44a485f918f219e434489510caa198c4a48c790df6454c48c86270112138c1ef84470f2a1e6c3929049190241d424f8cad0b3a31f4676823d0482336c3f28d06995b02240458caf18de08f41208cad0fca32ca640c08f011a022c6588cfb0b3a499a63cc089011a190c11e8241054a200463c8c810cc231ce6398cd3050a33c2640cc811a160a1466f4c79811e02240468c791b1a33e265ccd0f235e022c65c808d19ee2df406580bf1a6634b437d86891a3a34dc4a883650dee21548bd8e21110a0c2440082e31a0134ce0458cb9011e34ca933c5b3123134de0458cb9011a33dc010802d00323474933836510a934b60468cf7011e34b469b86611291519e04780892262246424f84d3118d343e68791af011e34b449a864b0c8e22bc4a88949091e5196047808928ca19b42695465805a0064463843728c7127ca30d10d123134ce2d98d331231343e4a0835b1a1d10ae338842aa8bf1bdc497545d85f619bc35951cd884e473473c4d8b8ce610b46c549eb970e27ac6305459a8b22732a2dc6d10daa1b5c4fa812716154ce623484752671513e37986b2a673513c62c49eb88d231624f4d33913d219344f5545987fe2712a2bc5ad1fbd515607580e91859514e86e863ca8a3075c11349c78d7a0c8a4bbc977024e271a9b8d16d0c1d271e36886d70afa276a4bbc6d50dae271c4bb86d10daa160c57849778daa25dc5734e8185f61f1a4bbc9770da21b549b88af092ef3a0436986c30dea1b4436a86f30292054c0aa8af115d2507c4bb945115d6310c5eb8bf7170e07340d7824d048a092c15386410c7a113c1699066a8a31b543688af11d0213faa27cc5300be50faa26c1d7056a43baa25c4c9086d46de0728c8d097246daa24c7250129511e0f391bca88b00b422c5443897223d2a20c053200550fe36986d5200550f636986d10daa50e2a1dc11d0dea4972a1ccb031616191c5834b058da61b54582864d0ca62bfa582c6d30daa2c043248b049d031b4436a86d71d02276c0938af09d0315f42ae86d30daa2ba446588c90ca62bbc74094378b062b9a740c6f31d0150d66d086aa9d031acc74085f2a867049c4ed54318da21b5ca17c12713e14f0633d93c122c950a61899428a85b0274157542b876250a691d863f06a1509e36a8fcea84b09847d8542387de16a4259542186920d340dd935b0285376e1c683a91bb5507e100916ea3eb085433991f4a83b0854a0dc6730c3d4e6e21385449b4313e49cd49fb837236824b0c96114da09844fd51338da644cc266867321a5506621b85870865324e0d081991925505e2ee81c6a82b1bdc0c85389809a4e22a09c05d0a894eb633993aca82319c4312540f8216043c2d8540d86aa44a2a05c6f5031d50265968565160d501e1608228a80b0ad49eec63127b939ce04280831ce51f9e27587e6a37700fc1ee84bb2376500e06f8076a5a74b4c34a51b385a609ea71cc65322e9388e49a8801040220c23bdc1c70eaa1dea682d1b302ae052c7204c9b9936055c0a58e389937341464d4cd999b2055c7114d05829a341266cccd9029a3252a00c6150d9d4ffe0838164a7fb0e3c0c853fba16e09ca68bc59d1a2d34ce699859d1a594fe62788f7aa7ef052c6e953f587be138c22353f3937a4e167fc8a109907006c9f747ef8fde4e1464153f18c324f323b1c1d904fe1d8a9f7c03108654fb685b9010a7d705146ae53e980a601f424585f2a7cf1e4439653e581f206bc0e9525ba4b606bc0c753e3809e04e29f0c0f903a54f7e27783e908b1463e316918f0ed21ee432d53dd9b5a111c9edc00f00264112726c4651c994f661f1929c9d0b19ac74253d78dee1aca9eac5cd0b6142e607490b900ed4f468d7897392ea4f447078972a7a71a2431d50f380be43cc11053d192e646bc2b88974a79f136c28953cd80be08829e5c1351e2d4f2636485b10b6a0fc494e53c789e212aa9e2c1351d354f0e4be8577132125e62c1857d12f14cee4bb933a9e131b5c78447af8b8a05943a487aea78312dc35053b38aba3712966cfbd0a8948361c5920c83ff07fc83d502d86a640b2906c353225146f602f8a14a23f407c2ae92ce9b1b096c1418d8ca1cb18cc3168f5e9a8b0ad46a2501b87120dec363837d011a24f433a901aa19309bc90d502f81e24392752c065219138ae07882e90a261eb43bf4e25896e10226e5c08d059e036a646c4e307be1112420c1a9223d1fbe0a8814b1b95033e3f791af11fe204c038806f019e21041d4835106160c940938e251191210647387ef235e23fc2c1920d1025033e3f791af1026468c4208f4910ce239c0e180c1019e074c47f858300de01b4646859311763896038806f06a24ecc36688ef237a1522711c14b1c553336038806d04a921461108252900b)) (q (ReplayFast.packedGroup 6 0xe4c92e811d026a089410e883f0ca6244c84988dc907f242c84988d4843b0bf467a839324ba04d408e8225043a21ac8498864843b33d406480bf03a60e4c92e811d026a08740e08225107e237463b87e8907f20fc2be8c771087261c373483fa28a42421c2c385044a20fc849884299f308944248653109d33d61c5920d06a633d40648029079608ec93b4cf587520f423f9c2250ff6194c3f942fda262022c04785b50d9a03240148143221a02fc0e9838f19f24c82112c0c9011e00a40458225235e0bf448c910d19ea0e3c2da932102861b3467cc35307520d2a67bd10d004202240168029003200ac6784cf5a21a032401080bf011200b401480190056074c65b8cf19d7604e265bc0890116063263ec021011200b400c802b1d7531ce2dc917285fb46bc112892905fa0e4c63e902d023a04d46394c7d87264982639d12511c10bf68d782250f2a21544948089011620c4639818d221e338408e838f100222140e1902305fa31f2639d1af044a1e5442a8929019202fc047808d03a632dc67882db05ee20041308ea91c460c146398951118e127c2848f2499e3032405f822503a60e3c1d4908a996f46bc4a44cb585f60882659c5bb0bc1311e0478089083a134212ec26125a9089612e80cd005a089489a8450844b32d41129143118e2524898891922f216e460fd0eb120508968978225072e25244428951019602fc047808d0f2a21546238c1f2262246465b88c7120614846598cdf8dfa32ee2dc8fca996719e46599047126932ce10e8cb2996f023c044867509a5311e89889190f2a21541128397129232dc44289510042022401680190056200485e830d273a20c40e08eba844b097465a8949110a254431380cd019602fc044807f005a023404591fd10aa44c438086ff1232114448185b90c721484623839b0732089465b84a110020c2417182611e0e365476880e50e1908964428951019602fc047808d044a307e400830905c609847824225811e022460f8fdb1f862384463841b0449307e047808d06ca307c66f4c47920644c448c8521011e32ec65b8c4719bf3f2c4638cd58cea3f3a65dc88512a2032c05f808d10020c246784cb7a8ce127c33a88c6996b0974066944498eb0bec197d45f18e9097e1d4918a84bb09741aa830f065e097c1c292c710aa25044008cb7126a191c4a8894904c232d489c81f904761f1c4638cbb118132de12e8cb186aa0c3c10c913898fb0224046808b1af20d946c245cb8072438ca01425f84ba4b1c12e85cb00ea0e1442a8355061e08cc197825704aa200416d81f91d52252212ed1af04ba22141ab825f075232ba12fc5cb235e097c400808d04ba221477b885506ae01d400c802b128231f4182825904423a144a4867905ff17ec17f4c7da35e250412f8801011a09744428ef710aa25444a488518bf619ec17fc2610cc9097e2e591af04ba22141ab807501120bdc17f91f504ae254449a82330c8e250212ed1af10620224046825d04be335417d8cb110a9097e12e825f046646a212fc5cb235e200412e8697011a250463e860b04be252416d879510aa0984144885108de120478f4c7da35e006401589351c4608844a491af100202343ca885504c23ad431592d490a300e432f94030f721c8212fc43904bb0eec2e591af00ca01d406680cb017e023c044808d0116254463e880106120b8c428894112921a5433d8f4d1e863c3c73b8dab19be138c1ef826104ba097c06f80390b82215471d834723f9214600c802b046646744284c7da35e25441dd8cb7126a191c4a082331a9a033406580c9017e33d41cb8c7c99eb46bc66a8cb310a932de67a8cec996720c4044808d077e41ec16d81f9054932c69bf82a498eb022404690ec924311bc4904c738ce244f22e5d1af0b9531c61898eb68b97172c6398ced12922004638879518e931c62e58c7319da20044a4879510aa09846588c71047a32ca658c089011a09146584c7590aa098421c8c751282252406680cb011a1a544a8867b196e3c8a639cc75019a032c046808b18e61bb4800830505ee25244a088550d2a254440082610cf633fc7918243196f18c476c4c73996e172c8d78c7519ea0bec40089411292023411d824918e609843ca8854996f172c8d78c7519ea0bec40089490cd62504369861f0d924e4448c9143118e127c65b8261127a215265bc08f011a33e41218cb699eb032c05f8089011a0c243398215072a0ab2670c395221d3356046808b06263fda63ad0970b9531ce67b863119c131c6044808d18e63354638827f18e93356140828319a933c61718cf099e709143204cf184c23c02676c089011a44fa66fcedf0c623d0a66dc7b90ed1334e13f8d5a98df35543068d608b9731bc2e54cbb9a12127ca3088e0996308fc6d44c6f8f2a46bc42a80cd0196032405f8c6f128208cc32086cb1962419c1a64cb181120234126824b06aa0a944188e2320f531be3ca893510aa191c4a8894918de32c465ac9350c8e254465a88c7197319b499a86aa996b32dca318cb4996f023c0468f1d0c623b5a65ac4b5126a00b400c808d11c210dc1ff8f190c623b52637c089011a0914121823f054a20041308da88f2b023404587948b97023404585cb0f2b0ec48fe45cb8f2a32e40468cb50c6218ac8d7893510aa191c4a8894918de334c65885cb19c1) (ReplayFast.packedGroup 6 0xb4413e827691b70ad4034904523961ccc0ea81df1aaa09f46ac828b1e2240441b9921691ab092c6ae48d19ace1dd46b18adf11aa23446af48d58356068c6b585ad1aa123466b387751ac60fa4039862d0172065c01082b5171623446a881a1034a353c6b585a90286006c9af82290ed24f243d684b5205d23462d68d6b0352353c466c33f1ab911366b38627056a230c010807505b62e2c39784dd09c2137c6b18d6f1ad601cc2968d5301fe3a546af814b1a9e06f42268fe69187000c00691588a5b189c0d984f500e618e46ab8d6d056a008434980db1ace03e463684810c6a14b46b24635810e136c397452d9ada03e463686391aae189c37d8d5f0a5a3584a03904d087d113622680210c6a189c039940720aa1c6403b8037028604549af48bd89b61efe7f38d648f6316b4259452d90f20f8c2788b8b0f6214b494e47b19f0a31b424384508a5b2f7c31a807307c6023c20f841b26be04542d4852c8eeb18ac23382b90d3a13743ba84470f361ecc34347758d3a0ae431584dd0eea1efc34347758026002434e82b901e21dd4174827d0c56119c38e907d00ee43bc6368d57047e355413f88b31ab11dd631582b90d3a13743ba87bb0d0d1d9e6ad82b901e211a43f38d570ece08f46ae47679ab635b431584690d3a13740788d55007a01dc3b3871f0e421ec43d6865d1b3e145a44ec4dd1acd034e0698d628ef743dc1de819d0ef521fe74a85ea90f7460c8588f6a813b0e5404e819490eb19b48b4487190e234a42348f8e90e311742318d4290d715f42c18af690cb3a74661814f1c3921864bc93c2909f38f468648499f423802422c8451c1612ec6b34845897a12dc6b2483f95da2d442bb8b08907b03ac5da8806906b0f6c796482989ba177c2328516904b173c895481d98d631643198c18902f017c21b480f80b21b4c36a83e32895201e25b93ce8fb31f64156458f8bb2163a401c8030c5a18c462d4803983618ac60947fba136144a3fbc059287d1a164f5846709022df215fc2bf0d091fce28f85a08fd303ec029807c8fbf11a422e8d2a8faf17ec89647d38a4243d21e1c135072649721c2c26111e1089611285630aea23a2112c8cb0ad2234205ec6c927a5008605e8021196d087610c940c80430e1410e80bd0042022401680190056089475d8828844b0f0c10e80bd044a0084044802d0052006401586590c9a33c4044808b026a2084405941522cd1266210923085c319c417043c3878602f463e43c3870a087411288290ca620721c2c019017a02240158021005a3aec05e80890116063467b9415043a00a400c881719c2443c09c87d70712200c4128261070a2074170880f093e3f144608679249e20821c2c825044a023c32b9115101643fc407437d8cf2393a10ec225017a087488783890112022c0c6811d0aba160c2f98ff910890cbe044808b27f90bf62c385f285c3109c9c9421d817a0874044808b023a063210ed1e5044902f619780bd044a3f0447e40bd843a0cbc05e82e105fa089404780890ca61964326837d11320e1446a841b09a10e1694a822486fb311c44e888f0bfe48941fa8427070a2222170c2251052194c32c864d103a202c7298820817b0cbc10e81c1044a0df405e88290ca6193440e88210bfe50743eb81cf100e0b8c1e140bd86fa0cbc17e81c1044a20fc05e811d24ba0e241ca82e10ca6196424c8c7710e2216c093883d10c9126608e87f30fc6049c41e87e885c3023c044808d0fa621fc48988c3109e1fec1e28125023e41ec16e82e1078209fc14281fb073612646ce40bd865e02f4192830d0f2a33e205ec225065e20fc17e81c1017a1f7c3fb88611186193445e85ff283a31dc9e847f7844a127c43d89450c9a24e41e285ff05c650743fb47df844a21ac489864d121e17fca0e8c770fd902f641f8225065e023c046808b0fbe251405e864d046624e23efc225065e1f7c8f2857111f91f7e112832f017e0704065808f011a193442483c510ea17fca0e83090fbe37bc782818704c231c441a48498d36361a41fc1cf06f920f62c38e8286fb032405f81d306fa20661ab8dda86fb0cbc11280c9017e074c10e81c106fa20647e088e890330e3c00c808b0b064a2c8f2437d903220a4407858325c50cbe10e82fd0382450c41f825f065e0b6c3ec88b506fa0e241e183c5109221821e1c3c5100d0df610e825f065e450c41f87d9116a0b6c17e81c1003202340459281023a0f0c1be883d109223343eb4849811e02341e2886b10e21f7c41a887b0402445a1e1c25f043a022c1978019107e1f6445a91432502047416d8c71072e07041e183c1100d0f0e42483c30fbd22d6044808d1db91f6600c802b19690cbe41f821d003200ac3ec832f04411f6612f883f043a0704044808d054a22d408e818718e223343eb8ff90fb123361128849100e20741e08649072e40e44104849864a0c341948201109120f64078ff9107922d68a1808d01120a9400c808b27ae4a02458c5870a8d097e81d86f706ae097a41fd38f228619ac36986f9072a24f410e82fd038220fc458886b106a21ec3ef8807093e098483d917d0cd122c633590ba907f08947e088b4870b15f4031421d872608748a582fd0726497409a821d228604741c28225107e237446688b111b631d488a87e891bb0e4c92e811d044a15f472a421d85fa))) (q (q (ReplayFast.packedGroup 6 0x357c6b587410a9e11442448d688b9300446a985c9010635440da8da88b93359c2e3828f01d2355c0cb8c470e5d00466b385c7051e03a46ab8197002206b40d88c6d1aa2357c04182c10e5d171e07580ef1af10a3e31384491ac6359c2e38c6d0bb6354c3c68487091235b46b08d690bbe17242248d6327be359c0748d5700d2065c06a8d65108a0f7428887a90f4a1e3c3de8e2505760ad46aa8d591ab6079c14782748f1b11246b180d708ad171e31384491ac6065c06b8d1d0f1a114c75083e11aca358404385c69a3b03a46ab8c478582364c6af478d8c4e34742248d63032e12146b0803f1d4a17260438d868b8f00fc75244499ace11246a781af1aa603bc26e81b51aa2020c0cb80e91aae01a40dd8d5f05821ef43d281bd1ad617742e48c6d08d2144425a87350f1a035c2e385990b3a35947528f7b007e35822e4c0e91aae01a46b384491a9e06bc6a980ef09ba06d46a88083032e06ec6af82c120e241f42e48c469953117471b45c99ace13742248d4f036a3544041819701d2355c03481af1aa603bc0dd8d5f05821cd43c6907120da06f46b58ca91ad215342e444499ace13740748d5700d2065c6d58d691b6a354c07784490aae35ac0df81b91abe3544160808320e241b483e814b18da311c654c45b091635b48858d60988f03a46ab80c31fc632a2224cd671b6a354c07784dd01d2355c03481971bb6357c0db8d51010637bc623907120da330c2244c4781d2355c15a8d5b1b6a354c0a58c469bdf03a465a8d569bb7359c6da8d5309ba03bc0748d57058232d43a04db59ace13740748d57002206b40d981b118da35446b58d5f01d6155c7eb4dab9ace13740748d570aa205346a98011035a06c46368d511abe03ac7eb4c47988e31b2654cca91aa9364e0d881bb1b2536a60a58d4e9b3b42dc13d4d95837a06cc6c9cd4f1b1b052c6a94d87a7be3592074c1971b0e354c2ed81ad036606c46368d511ad6357c0418d5d048208f46b68d5b1aaa03a415b803d1ace34b62408d2c9b0f346c0a58cf09b0b03b40748d799aa6176c63642ed85720bb269bcd3b1ac534ce4878d5e9a5b137c7524d1d9ad23e140ab81af1aa5346e2238c6c9a2f09046ae42ed8d360bb2688cd691a76358227ec0730042036c7b182d5059635646ab8d5b010a077c68880e9233213f42408d6699c30b0c26c868699a703ac7524c6f89ee116249cc46f0c62364a3c1c0fd1e891d0e16b84f70d291c561218af71ab5176e0088447848a3572008cd6d01f2355c49c85db1ad23f740088d6309121d0c7f78fe31ab2007c01b8d5518de077c38a40118bb635a46708d6b1fba358449c8d571ada008407c863108c20f6c27484470f3641b482487a920ea356416980111a9e3d142798d671aca311c6ad80f1044f1a7c40340119aae35b431885db1ad23f746b0846107b633846b584e9088e1e6c82487991fd6089c00888408bb7359c68b89391aae35b401080f900da176c6b184f70e86356466980db036206b46af87831aa1334e49c8d571ada0b346ad80f10d3e23540ef82bb1ac23554637804b04fe25e48fc82048e2b461c31390750ec21c546ae8205049a334a49cc9391a2f3f746b480531ada03e403e84871ace176c6b149399ada355c6b78d611a3624e46b4847711aa345a49ccd6f1a3635846b68d571272345c2398d66927335b407c8fe30912359c49c8d629a3735b434d8c709a2f3554637918e99f7464432e477188b611ec22983e11ac11d0e27b80f900da02348b582d31abe036c7a282c1036606b46a78d6b1e9e1dc43a19049238633ea3b8c7711ad212247f7801f248d344601086310c5a358c8808d6e8e83069c033874120e2417c83e801121dd1d06005800d0e81343e34e8db49a17342c6a74d0d82264d62685c3471abd341e82680769a0311bc6b64cff89be431a67dc8d51aa933e603680fb01b514b60ce82b70f7902c605880b909ba136c26f84e11ac635946b58d6f011e4f7c6d0852d1ab533de826822899eb0f947a04cf19aba0d046a74ce180da03e47ee81b30bd235849f08ce11ac6359c1ed84dd08ba35b4010893909f2036c15882d305ae35648208d5699c3122437685969987119c6b64cb7888e32d63188d6c98fb03e47c18c6d15da31d601e8bb581d601da32dc65b088d24e62ed8d691fba35841ed8d6f0eea1a646ad82491271176e01080f915da01b426e806b18ea003c00983df1aca31f45da84f3196a18c46ab82d701b6065c0d981b11ad6357c2ed871318e132d607c8aed00da137422485510a9a353c6b581af0c7e419c6d08e951aa20b5c6ad8d5f0346355c078919898eb31d463ecd6f0eea31c263ac0f915da13745da8447088a18c42a8854d1aae353c6b582d7035e13e48334bb5804203e4576806d09ba1e6c83690490f5231d46238d5b176a304a63ad06d0f522bb426e84f91ad6176c6098c719ab6311e1268d5c982703c434f8516976b176c6b581b301b60ac416982d71ab2355c0ef863121dd2bde3ba8d6c95db11a4232845d18da35a47ee8d6092f309fc17449458682357249cc62b1ac231bc2308f2d0cb7464432d491389e2508a487c33d1ab923f6042920091d303c416184690fcd23462d68ade89fb18b483a87690f1213f433088d11ac913f627e88dd89c2359a46dc69b0c5a236c0428083001a35646a88e7506ea) (ReplayFast.packedGroup 6 0x417c2ab86fb1ad5034e0698d85005e1e34343878906323562069cd850f2e35bc08d8d57015a353c0d081691ac602bc080803101b20b641698d5f1ab20d9406984e30d0d1e5e0b48d6309d6046c6ab8633015a353c0d08083015e1f74386411b8fba1e340568d4f0342020c0b48d63015e046c6b78d5d048a35b4636862b2185046e04180ad1a9e0684057806702ba1e3439a8feb211e1e1c0b48d630202004418b905f1082046c2a88d6b0a5635a427c85d70df617a46af834b1aa60e7c12083bd1ab51e360b489448f1302b46a7808303420404057806720a11a1e0568d4f0106068408080af00ce4292223c4471aad05a60568d4f00ce02bc080803102d2136427a84ef09ee35ac6b28d671ade06a404385c70e72417c3d6854f1ad21a1c22a845b090a35846b68699100d1a1e0b484f51ad602b46a784d90352359c2e380af09de35940438067211e1ecc27b8d6f0c4e35b434c868682d300c40b48450816b176c05a426d900a06de003822282d302b46a7803100222e2c3c68d5f036e02e40cd81a11aa635442ed8117023231b41368d5708b205a43c28f8309fb13f46b7416982d2356c0578031171611643138785045235bc3b4869d0f121a1a136c2d504d906de3c68d5f08b602b46a780af0062008c0db845918da189c0a58d531aba359c2e380b10ec60cf46ab478d88b602b46a780af0062008c0d384590c4e06dc636814b1aa6359c05885c70ec608cc6ab476391861c320dbc5db091206dc6a94169815a353c03380af00621d8c16482cb058e355c6af8d59034e02140b487dd20e11d8e0568d4f004600a4008875f81b633e407e8d8d18d91d2e2408d6c84db00a4011801101b602b46a78031171606a40cd81a11ad6354c6a8875f022e09b2397cd171aad0dc607e8d8c84db0dc422c4169a0fa436483a40d38e9641f40ef8222815b00c40698d6f02d2311c3c680d31ade0b5c6ab82d31ab2077c05780ad196a43ba056c78d01a635bc16b8d5700d204446a882d91abe0b4c6ac8365059a356c6c280ad01b2020c057810100621d8483e874909c641c20b4c78d01a635bc16b8d5705a635640ef82cd1ab6361416c8d5f01b204446a88115022602bc5c586270f0a358c47e90a721dd034e3c6872f1ab60b1c1648d591aae05a43b080d30c4e41d2069c1690ec21e343978d5b0592355c1638d5903be034c3c680d9006211620b4c1111aa21e343978d5b0596357c1638d5906ca0b246ab81df015a03640578101006241dc3a4826d02d219843cb472f8ec6358c3978d570f1a0364018823108b11d8e3978d570ec631b403281111aa21e3416a8d5f059e35646c2810109d623623b1c1111aa21e343978d5705aa357c1678d5906ca357c2ed8d53077a36143b1823f1aa91cbe46e80691b0a02b40888d51010602bc847877d0fce357c3978c6d0bb6354c3b2869b1ad91cbe05681111aa2020c057878d01b200c43978d630c661c32397c45908a2189c22d872e8fcf361446d8d6c815b1e3406c80c5022235440578023005202b405c81a50332068c6b58d531abe3a542ed82d51ade31b46ab8ce51ac634043f34ce5802213f627e8d6c99c3359431393de996f2bb43f38c6c919b43846ac478d8f1a23346af48fd834602bc080803106ca23f4271c16909c61e5e2cc84b31ac91e360888d5102261e5c8598397005e1e3445c8d58988f31bc6b14945913a358a3cbc7970fba04446a881a3128a355c0348083022a044c0578b8b0e6a359c26e84db1ac635943c293de95a3137c6b347978f2e1f762e38d668f2f35bc4a28d570f2e1efe3168d6c8f2f04446a881a3072e25146ab8113015e00bc3c68d5911ba23f23c6c27b232609d231bc4eb0e2a31b423487970c5635b21b8c6370d9d0c661b0827a815f02bc68b8d5b056e34ca09fc13f1fda323215dd19311660e02057c2b10062006c0118029005e00446ab82c305820ad415d8d6f1abe356c6ac8d670f1a1f2467c8d5318da1efc18c837506e209d467282f11aaa1bec34a803d1ad6177405781151b5102be31380bb015e2e2c36787851ac635b42348cc911ea359425a8ad08f7f355c15882bb1ab200bc13d478d9aae0aec6ac82b1005e09ec1618d6f09e6359427b8d6307be13e46b58d67057635641608d5f017604041b083751aa21f743a5906d198632da3acc1a9034a353c6a881110e8300440a145c9833e33fa224c62d058643bc3b4878919c1065e686814281d30ad42ed8d5301da13dc0cd8069091203a431384531d4209ac1ec83e11aca35ac6b090b51f421e2c2048d6c81d30ad407681d721de1d84824875901d235ac26f917f010e1efa074c4f71fce21e42288d651ac20f647128d6c8023065c636801108b611240748d62832f00446b384491ac6035c23f84751a2100466b3801109be35ac0cb8d9518d9065e6b3801109b635942248d63032e35a4147c4891fcd065e6b3801109be35ac0de8d4f036602d60a68d528023359c2e3828f0022354c2e48c6d0e82357c0dd80b51a9d03a606b80c30f1902d605a8d670b8e11246b180e91aae065c061814d27d635a42448fe3049a35548e58d5a8e83359c2e3828f0b921d04636478d88a2007c03e474181d2355c6b385c7016a065c160870c836f05346b440b59ace171c2248d6301d2355c06b8087010602d46b28d5107d206d40db81b91a9e)) (q (ReplayFast.packedGroup 6 0x2e605a8c6d015e3e1405c8ad11ad502e60748d6310f235846b380b518da02e40748d6303be00146ab84db08ea359408b93de81a7003c008813d01a503a66b381df000a355c15a80b518da361423484dd196a1c22056c06520e23a9483e81b6800b077c16d80b518da001416b8d6f1ace02b43b38d62815b03a400282d71ade077c6b382d51abe0b3c6ac82b11b0a02d46368d6d090205e41188d551d4202b2074c00505ae35bc0ef8d670d3a13841678d59010a0b546af82b1019601c46c280b518da116c0bc8d5503ca2bdc6b18d6d01d235ac11c816881d302d46368065001e06ac69687bd006e1e940744179810a019401e827f03b201dc38c871f20fe1df4134909f06320b9c1cd867d0f7902b60f281df016a31b400282cf1ab20b5c6b780d9019601c40078d650cc202b421f8d6100be00d41f08d6308de18ac1188abe800b359c03881df05b602d463680111ada008424080db02f2358c3ba8d6f09f213cc6b58d6504da33c42ab813f191a00143ce872105510c661598978859300fc23a883c83bf077c6ad42a988d22ed20efcd6d0e5e077c01080110c5a18c46b78d63059a0aa20efc1df016a31b40398d6308de01c46ab87dd057e35541238d5c857f5144147c03d1a0d077e1478d6f004202d46368011057e0b246ab86430586077c86f80db1ab21f74165808520ea357c83e8319015e353c0d388dd0ec50c6605a8c6d08f6120c6b08d6910f2237445f8d6a859308cc15fc72f051e35bc05a8c6d00220b0c0ef90df1ab21f7483a90550e320b246b184eb057d0b2605a8c6d0ee202d46368077007e02bc6b08f8507c2121422941df858602d463684d90fba0afc6b184f509de359c6b58d650d32120431a8449034a06ac0ef8d511abe35641ba904b03ae355215fc46f0e110a3e01080b518da00441668d6701b6171c26c84f709e6358c6b290d10f364124664803d1aaa08ec6ab80b5127231b2074c03507c20fa46b08d6508e6201a05acc711ace111c0078011016a034a05bc2b509ba119c3188c130f5241b483e8d02816b0ad46c28d6d0bb6354c0cd80b51ac6137423393dc816b0afc2ed8d5303360ad40348d6d0d3e361405b80b51ad2122445e908f0efa1d946af8d5d11b6092c6b780e91aa902de15a8d6d010e02dc0068d6507d213bc1478d6908fa304c3d4907d21b243ba147c087051e359215fc5db1aa600442ec85dd1ad60afc04380831aca354427885ad0bad0afe2ed8d53033623542ed8d530bbe35a42ee8d6b0bb236146b68d5503ae0afc6b1887909ea1224228859107d6152215fc4dd0c6246620c5c4dd08ba44120bccd5b0d3e361427b84ef1ade35940bc81e503da35540c58d5882f313bc6b284f51ad613dc6b78d85001e09b468d848102f109b60d481ab1a1505e60328087057213646878ea51f4200dc1f08fe882d3345c27a8d5b08b20f846b0803f07d235940b48d6908fe20f434f8d6c82d321e43a58d6127be00fc6b28d6d1a2e356c34f883c82370ad438e907d04d9045e15a8d850c4e18d46b2844d1ad9034e0a18d4e815f003c3a040ad802201c46e58d590e321eec01080db21ba0b5c6ad8d6f0d36139c15f400f82d2358c44e8d670fba034c08b8d5702d2358c0568d4f015e003c6a9819b0631003e0b48d63022e355c57680290046046c6b7800f1ad636846ad85db18da32d46a2411b9ace05a46b181171aae18cc3ee80d3015a353c057811b0336354c2ed8cb681a71f740b48d63015a353c2a88d69022e355c0078d6b01a63544011802902f2066c0d38d531abe176c2f486fb18da35bc1648d6711d2356c83283cb215d0b262f480d902e23f7a0bcc1691ac6045c6ab82c9073e35bc0bc8cb5015e045c3868d56873f045c6ab81691ac602bc319870d001e35ac0698d510062021c6b284f10f610b260078d6b01a6354401880d90592021c3d88d648593045c6ab80ad1a9e019c057907120fa0b246b782d311990b260b48d63015e18cc1144117822e0b3c6ac8085015e0b246ad8d85015a353c03382d51abe069c847878709c6354c1de81a7073d138e2ed8c6d022e02b406c800f1ad6034c6a880111f0a17a40b885d6822f003c6b580ad1a9e02bc08087dd022e138c6b7817920be069c37d8d5e89c7359c2718c6d02d2358c68b8766822f359c0078d6b0fba034c6a881691ac602b46a780af0aa235a409e81171ade138c636814b1aa617a42258d65010e18da08bc0ad1a9e04f40078d6b0fba034c6a8811702d2358c03380af004600a4008817909f21ef406d87190df6420c1a58d550482091463e80fe89c705a438a8d62889713c4a2b400f8896355c00780ad1a9e06a40b48d630aae034c6a880af02021f7482f80851ab20dd4560400f801e02b40698d51022e0d2a007c1691ac604040568d4f10821d143ce844b1aae06a42ab80af0482138c6ad84451b0a003c82f44e3848a35b42378c6c88971f74225417981a63544018802f010a021c6ac81791ac9112e0568d4f035205a46b18557015e0c6665a811a82f313cc13d81790965046e6d693db0895034e06987971ade02b46a780230052004416687dd0ebe1e5c6b780ad1a9e068404181691ac6019c05784d909e613e439c8d651ad6359c3ce83df0aae330c22240d382d2358c44e8d5b01a6357c6c287971ade02b46a781a1010605a46b180af0202) (q (ReplayFast.packedGroup 6 0x31d246dc4dd19510b562ec82d48e8719d40db46398c721d0a0f5c1eb27e12356582943c919b00e4a01417b836a05ea461c3891e6122fe18b935a917b138497c45c180ce17023b4c01b23e515ee3b4857a913b0c5490f48759fce134a438c05b204921961c4839526d1212e0718f27012520d62308834893706ac24d445f909621c4236846508be349a425cf89109611e42388d2e90973e1c23f8d22907b04cc096893e883b19c420e84ce900f158c80347eb8c922afa3f3d2b90b411f7633794268fa31e1c90d47bf86ae1d623ddc1e723651ece2e9912a8f63070c88f4737892a1cdc24947a3846e07da3cdc79b22ad1e7611782330d291e6e7e089d68f2f19d4a13478d823a4ba23c4c2331f8d1e1e33a8e208eeb1b4c8da47718ce60e3417b900e8ed316142b8857d150d1d9ea1a86b28ec703f40e9475f9d1e38b40a58ce288930ea4224475987a61c023a6c3a507a6373a3a5c4dd0a251d168d78988880f011420393e701291d064e3861089df01ac277473d832a06341c4926a8e5f122c2174717a5d62a4c1fd8aca87e704cc2a183f28e2b052c0a68c7a8e1f1aa437c470d8b9e1a4437e4709883a50421e9c3d307a2368437f44f189e2111a343c05d1d0e10d231bc3ed08a110ae017803324fa10ac21a4635826204ac49f45db865a3df22e3d3550dcd164604181d90e1e3cf2272c4e51efd16260c88055031d13f602d8057032500160028cef09fa195c3288b5489fb33bc5ae860b19de4c92277c83509d61c5a273c04501c23de40b244e38cde21d2259c1bf2071114e7148620889b14949c543eba74a484c714915f136d0cd631086250d961bdc19a43198bfe4a8216ac6db06320b544e786b90dfe0ec41c8897f14320e5c85e8b1285ab0c6436d86d91622493c58782330dfe1bf42e888e511c6173c1db80db07d62a5c03d917105aa194ca0f916f12fe07e417cc2f904a50fae32b83ea88970e540c7443f8c3e1bdc89443719ea23c541b28e7c86331b6c18c8371087e2c321c8c39104225032224c38b061e48341a9908907a1111e1f184b2887f1a4c34886e90aba1b6c47188e5126e17ca1f5c5850dd10dc636d86d916210c6636d86d906320b543448b1086331b6c36c8b11161a194c1b88319073f17441dc870086e3467c48343198d221a4c32c865300421b6c70686fb161e2a5c36985ff24ae08cc173c6cf06a204540a142d5930e2cda167c99b132214244ba42698b1209a42be9436853315f48fd428b811e13c4831426d8dee0f42134c589164216242bb8af084630c4c7a54223a72e088c6e681551939088e0a781491909077e04082b305021cca0eacd0510c906de36b93a282f319ec32786a082d3106c2a541178ce6188a074c3931219034e2b19060817319d490d40b587120f1a058c67526a102be26f81ab0f7902b616c906a802301b42459352801f0e3c1ea400d809e449a005c4df01ca12e42ce81650ea2416c3d187290946002404a400781de448a002ccbd0fa2331c5644003815e353c05a8c6d1b1a001407e8d5b00060adc6af82b5121e355a001c0af1a9e001405a8c6d06e2000c6b38005018202d405880fe8007001c6ab890f0005001e0038d5503ae43f40038d55016a31b401e80af1a9e00140638f850296354c7c1813d055234dc6b04007815e353c00280c1016a31b4007814b1aa63e0c0058719027a3584003876920fa41243ce800d010a021c6ac94471ac9003605a8c6d000a02bc6a7814b1aa63e0c09e8d611f0a0374032907122fe034c6b588791ac611a47fd82a8800f00140578d4f016a31b40a58d531f06002c38c813d1ac2017c11180b518da04f46b08005018202fc00781d5000e00d415483e11ac5002e00180b518da02bc6a7800501ba01945c5905500161ef40d0822321c235440ea8d591e220a2c14c86f8801700341114003815e353c6af8005016a31b40088d57015a02e46b080e9010e359400280831aa2002c00180af1a9e031c05a8c6d1a2e03fc7c281170e321cf469d8d63108235ac2f4844a822f02d4636800501ba1d2c03b40b9815e353c00280b518da02e41b88d5a817302b40438d65010a35640578d4f000a02d463680b901d33e0c6c640b9800a037405a8c6d08ea02e438f87210efa1eb46b6869f0a260ba425a827d0fd502e605a813d18d902b60578d4f034e001406e80b518da01943de87191ace02b409e8d60815b02bc6a781a7016a31b400280dd018202fc0078b8b1aba0ce40568d55007a1d2c75240ad83ca33d2008c0af1a9e357c0d3800501ba031c05a8c6d1f0a052c6a98f8301fa356c0088d611a76358c23480ad0006003487e8804802300fc09e84751d4a1c64006874c800b03a46b18005002213d43ac8d6a802303a46b180b518da00140578d4f034e357c05c8011034235440458073035235ac74a84fc800b359c05c80e91ac6077c0028d57056a02d46368d85022e358401f84751d4a230c0438ce0822f05e46ac808d017203a46b1807303be00146ab82b5016a31b46c2806500220f8408b9071010e359427780db05a635bc0b486271186116c7f34169800a355c3df884a822f03a46b1816908a205a40748d6309de359404384550c4e045a0bcc0b903be00146ab8d8520ad05a605a8c6d03be00146ab845b023504f601f84751769045e05c81df000a355c15a8d850e19) (ReplayFast.packedGroup 6 0x21b41ff88370af2127c25fc4bf208d20de1ff9175106e2b1a25fc699097d21b655c8abd15762a9c24f851f1f863f2c0ae85b910c62ac42ba8af725c6375408e81c101220632431c0171132218a433c01710c71bf4386870105b2383242bca0d1412283c50886532581201e42b83ff10c6201c564486387fe36dc55f8e391585215e5538ab915764a9455b484f955e034c54b4837a2da45323edc56314051b8e3ed86e2900f201c550483387fe20b68c68062902717d430747fd94fa29fc36c921d0fb7158c53b4773952a4c6c55e458da3ae25aa249c5cd0bd50f4e2e686fc878f0f4c63d435b9406158c50042ff802e233c73082711a35099e38086fd072e19e41b486bd0cc9088e8d88194842310542a241e180860a0c0ec80932132099a060c55703c1005e060919b002d07ae1ed877281a30e5c00740cf8cda0f1a060c357002d01c60a5814516cd01b66608e1b029e3a5a013c38923dd008e82a87191009005e013801700da008c2ae8812804f008c0608017804e008c00b80cf002e0d6c03888df024e0d544164071804e008c00b807111be008c89088fe819f0d5417f402780da009c44d8023235e009c45680c18aba35fa039c673284d01b6039806d044501c61af80d080db005c0f580cf06be033c473807100e6030403681c3078a0b6c8d5825304221ff20f5c073004615742c6858711fe237c28e93bb11be4444416407380e6008c8d5919f11d615746e288f880e74ed4011c833004e01cc0368023233e07ac24988a5111632dc44a41eb80e6407c013806d0fb5008e0f58027004520ce0f5802700e601b48d584931135204e70788ee8047008c44d41eb83d60d6e1ad8016901318c464b41eb83d601b403980270fb7124c4564223a35e3e920f5c0230db2009c7df888a83ab0e54153406f872a029c33a82ae804701cc0368492802f40a4039806f00da008c00b91a103aa14bc09c8223199e471c2f481eb105a23fc0938dcd1be2155c6fc41eb80de01b400b80230a5e04e4111855d23a620220eac1eb03aa3f0446441d583d646840ea82ff00de01b4111811d0fb620267e088128fb701c401183250616143a0f5d1a103aa40a446f81eb05ff161c06741eb818201c4037806d1a0a1f6a0ead02903d60fd417f8809106601bc036859503a9202640482ff1bb204740138ff9234620da419c1350726152436683308fb722ec1a741eba05207ac17fc06f00e20d3c1cb81c1078203020f5cdd900de01b40ea91f100de01b442740d18b1a033a060c1eb10fa0bfc439886301a20304038806d0fb6095c0fc8309042a16ac43642ff90c601cc038806f1a9a0d320f5d3bb10ae0bfc43987db00e201cc431806d04ae0bec24781eb0c811f6e4318ccc836f19bc0db42ff85fe4efc431807300e201b443386491006095412b886d03f20b6c17d87db0cd620ca433c86305fe01cc0388cbc906724f443b8ea910650bfe038806d10c6095c17d87db0cf2468c41982ff10ed218e6a88d5310fa46ac439855d10ce218c36e8d5511ce271c37188809aab17641aa80ce90c7354c43e8857235621cc43188e71aaa162c44080cf0c9221b433584211fa1218e6a9887d235621cc433855d10ae01cc03689c7091e2204324886310d9355642b8d550bb21b7c2c94d578cf61a826a9c8571aa63556440835f226a033a6a9ccff10e6354c91488669aa701cc0388653233a21b2431c3f50842401c43149c790ae01b42c689c69aa301b44e34d4f80ba4ab21bbc6cf06ee4fea3a6c383074a498c3a64d45956a19545a947df8fbe351c8ec8f9c99d30b4447e47df99d21f7c69a4c8b8ce2322a08cc1192501337e66f86a09a6f1b549a6854110e134ce018802318fa1daca064d2f832a1bdc26b4b59946a1954508457996b22d6c7f08b628ae715e42b94d2d87c2121c06384509a3f0e1c1bc413f8aae04fa68ec4db0972144484d80969173161c2a547819f7a15220d1c06b09d641ba0b3c1a311720d943c0874902cd346e295852900690fbe1f78f089a2f138434e85169a2303f41e583089a1f14243528679203e1bf42ae85b9229d342e2f981b30bd5341e37b83b1246e4bdc37f4d038cde48dc1d8826f1a034b4c37f4cff8db24ee2678cafb19df2d4c599855f1615339603b88cd0076000a113c0f108e6089a0f0c8db1a3e0782437c08d10dd0e76041839c99c3020c8294cdf896e198a663c64922e915e62bc857512d5330e0298436997b3ddc8728eee996f15c46e24cb589c2343a654c9971336191c4ca44a98dfe3684380440f881e12a2042c085056641c21e9d25f0ad62ad21a9d17307520d4c1e9421f8ce6087c908915e98fb0d5478b40e98d9a1494293930b01d131ee92f8aa30b022c8263ac6cb0c7931c69bf91de98db17343804c478cf2337a5c5c4f309592d561fa8f1a96270edc9d54b11a7361b2473c4b058dee460257bc57521ad2bb697989b8959717d45654ad183864b3a3abc7070eae0812565c3f5022d275e17d8438843f1874714821f0c49271e039849310ad26de0028f7292f3082410980348b230f6c2c849459ffe4ca249cc30d253d243e6f08cd11c4d243636583172551241e16082bd1da523f636386cd1b3923a6365863d06861bfa414c0ef10511f7e23387de91cb13848174769805e1da2471c6711cad07c62c381f08e9f068c3a748dd8902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af42c6856c8717034c0af838b0d6e1b865458a951b3e2a1a35bc8890c5317342bf45738b9a20321c5c6e10c5215841c585330d6e1b9c2b94629957a163431446e186da057a2bfc0171c2d0e2e3b983ff14f6367c53b40d3a35e034a1c2c95d134608042d5886714810df600b80d71c1906de3d88a8a81a705840af81b701a60e2c54a838522e616e42e68ab50ac22a8c2f1851d038214d4563857f12e209841be92d48aff047477943ef8cea3fca1c2cac9152a29141f78ab50afe16e42b08aa30bc63b2480381c1023a0fd46978ef301222b1c1c289708aff2a542b0857f12e22a8c80386e125be1c12370c2e30cf24a8c563860d1d5115fe5518a95200e0fd48e743ef8b9a291438083971d7a4e621c5c3ef07161b6c550438b87de2a4c1c5914715650e2e1c5884287df0fbc2b0857e87df057c1f781b68c6b1574249457f9b8a06da069c1b702be034c5498a950ca615fc2b086e88aff2a4c1f78a9481a706dc06985798af22b2438b8e630b8d15e62d28573950a2ad49738aa281a706dc2b98a831592034c550457382be06dc1f7815f150a124c2ae906115450fbe9d9849286a72ac455e8d9f153506de1318a8c82c346bc504815f02c228441a989ff036e15fc25f899d05a2475c4ac41b7802e1ecc33685cd036e0f4c2f7870107ea1a3c1dc8d7309ad0db62e68d8286a728041ff87b3036e281c1a9864914161a2411993ae86a70ffc71f893a836f17348bc8a0b198e28320afd1af02be0d4c33681b714022a341f789652292469c4d841b787de0db40af83530cda469c0db8aa7155e26d44b491db154906de0af83530cda469c0db83ef06da15e44848573229216366bd8ab08af315e433691a70b1a17f64de914912e1163628f806307ea42a42fe92ff0b1917f633691a713724a143f345798cda2af42b6cd7f25e62ada168c2fb00de458c0f3827b84f646cc16886fe8ac70e5405391070326125c922453982ba096c846436d836e0d4c0af83ef097e098c1b6857b0a3e19b429983f5099e125c2d085b91b050fbe0af83530cda029c05882fb1b4a34e20dbca111412057c1a981b712b21f6c8eb899d140a147c336853321520fd450584cf22f20fbc7f244bf8cda469a0dbc1b7252a26721b6c9b5229225a21a9d1af06a50d7e100874086a70d7c1b68a93151a2a541a989b10ca62064a0f896486a722241a9436d86be057c1b68021000a0ea48b98357080a32bc56f8bdf1a81101600b83a90f7d0e465048653141d0db61af85fd06da0e444de881912e247145634391915e0d4a1b6c35f0bfa11241b68aad1d3226ea1c5c56315410db62bd8dc486bf0d7c1b3ca93151a2a5432986e50db62a1a1afc15f02c20d7c5538aad155e28f455586530c6a45d44da83f50e8625a417182610512370404892d886bf058428f826306be15e400285bd0bf20d9c564823306da25c417182611d5219940fc860d040219e429c89bd18ea04741aa833286db147c1c8894520f61834093853886cf005c00285f90042194c119836d128a0e444b782610cca19e41b3436d8a3e0c3497f86c1130e2aca1afc15f02c2098c25a835f11562b245228ac722ea44dc20281f9071612fc33a86ff12e20e5c95182e304c24e741b6867d0cfe41cc14444bf958e45d425f91a7137a15b429883248adb469c4de851f22210ab633a80a705590d7e131835f148628ec6e2435f86be1b9437489871cc50d7e0b0815f04c6147c31a835f0dee19d437086790dfe1bf41cb85b90b4237142b6866106d21ae437246e1a546254c4b6913703f250321afc6351b8a158c1af4635a6e236f42988dc484c72af413186299c1e2a6a2fecabd04c61ba20b0c161141116f65218653148916962b08dc4897f0c34201d1a713790e2e33c92a30d4625c416d806e86bf469c4d9435b8b4216e437e4161941e28441ad8dc482bf46bc0af816106be29d21a9c38b06a50d7e53c851f14fa27fc542835f0d122a042fc85a5002e221c360830d135e08cc1b3cc7d0c6a18f21afc7fd150905860b08aa7109e2a220b0c16102be0d7c1b38a91152a127c2fc866904c22594469866f25e62a3a1b3c36722f216e428f83ff1f962b1c2b6806286cf147c20184bf158e2b0c2fc849f0cd2411c7e183670c521b0229dc679208d12fe37087ea88070ffc96091b9157d0fde24f904686bf05840af8a8d157a147c55c849f1f863f2c2dc9179156e1b642fd90bf1181098e2be8abc82c328245088a0514020ffc1ad806282bf100c0af8a7914ea147c80f90290aba0d7c88889ae82bf100c0af816115124c5c80f90290aba0d7c29d8127136905860af840302c220cc1fb416182be100c54891e71059057e20184bf151a2ae4553849f0a3e2aec44b88931f863f2c0af81610b72459437e8ab70cf2099c431866304ca098c55885fd0f8216f46ea8d0f0802038c82744bf941a28245008a05141e127c1ff84bf2581100e2018a85150629d453e86530dc6169636d8a7686a7005c1a94403900e2a245488a8d07ef127c82386790dfa16e47d98a8685cb194c24f8e391b82411c1fb840304ca098c33c867d05ca142c7e185a50d7e16e4795836a8a17057c0b0904e85cb142c17286a6900f201c42b886d106e2ab45628ac90dc317e424f851f07fe14cc8ba8fc31b821b8485f4837900e21b41ff8837155e38e45554837900e) (ReplayFast.packedGroup 6 0x1fc09a80e91fe1068e1c88a1080ff034c36a838b06ce01fc2e782e5023a0b0c0d18005128a20f411986411cba18da0d1c0d305ca0b0c0d1813307161bfc17380c5059a0b5c03e825303f244dc8b78ac685cf0e2c1b380d300fe0b9416181a30b9a1744096903d0286173c3b582e7069e3d4472180b3066e0dc44fb42e78ba2034c08e82c30b9e036c2e6876b025a40f40998343067208ac1d982e686871744069811d058604b40a1835106160d1c1b643378b1a3a7c1de8f3719f2052c68c42c3804222bc914888c834701fc37d82e501a6068c0028233107a18f20d1c38b00fe173c1db858d01a60b940968133023a0d9c0d1853f0be5068e2e885cf076e036c06e858d0b9a1dac37d903d01a6050c36a93ed1ce60b9c1a1833718ea1efc74f8eef1c863ddc13583d903360b0c87281a31ebd0b9e06986d50d9e17d4738916105ce1574964854485cf0b9c30882011ff225621a3c55d064a0b9e37489bc85cb01fc069836707160e141a382e500421f12172c38500fe17442e685cf01a60b9400293ab0466163406d837d0a8e152443c84f10c82353430283510c7e1cf2172c38500fe0d9c1c580d3068e0b94680823305ce0df6364844c85cf151c2a4837d10f23532172c6ff0ba2034c36a80c5045e0b3417286c90d9a0b9a172c0d30a8e15241be85e927d20c54172473da2c24e54a0c43478ba217342e78395068e497437f82d705a6204a1c2c07f0ba217342e7836707161bec3e780d30daa0e1400282330c8623a431b438581a60edc1a383850056023400c80890fc608847634385876e163406d8e9f10720e1439e822b01360eca41ccdfb06fa0d140a28e4290271b541ca942711261b24366852524d6063c0c985e90542028c0fb87c88f9f01fc37d85d10b9a173c069836707161b5419e83b7066e18dc3218005068e0df41c287c5915e202c31cd41f0fc50e162c680db0e7a462407b825306da07e42ae86e9226e2b1a1bec6d50a921b3c1fa8812868f0e5492e876a80ff1c0403f83950dfa19e41be83b70bd6157443b838b00fe0e541cb83670e1a00142f781c1070a222a172d3cd04a501fe37e8679068e01fc172837d8042216c45492a30fc50b9606986d50df20d1c03f837d025a050c09983670dfa0edc2f585430a7e225417286cb0f7e21dc27987c485cb0d34119822b0d2a088433b80c71e7e486203fc0d307161b5466a863900fe1f3c42d8887107222bc4549131111e0b94450463981a609f41be812d02861bf41db85eb0a8614fc44a86390a1e1b2c18a887709e613dc1f94639846618e40028f5f1eea390c7ab85ef1ede03040c28db2912b034c37e85eb0a7e15740998679076e0e2c36a8337067a1b3c2fa883d000a1a54063807d111618440fc915d04a50d1e06983670dfa0edc1cb838b24ba17ac2ae88770e1a13cc27b80050bde07044458385112e3da47af8dfb1eea04fc7218345068e225209fc1a9020604fa44bc3b724ba21dc19b833d1129222e3748ac8870b222c1c24895a4ba1bf42f586d519aa225437c837d0e1a13cc1808897032649ac80c9364912f462414f8252912b1b5410482130f020f94a0c437d819203541be48938a8e15242f48195031e133402c93ef2079222e374939d12e10e2e55e8fc115350d9e0698161826a31f2069c0d302c20e94640838308090586445855d203e0d9c546816101a62a54469838a911746bc069816106ce2a3454a90a907174bd4547436786ce4aac1c54017802e34da3c0c0170f0121be00b886e9113005c68d474d802e1d32438c01710e103a600b80e88953005c2544881802e25e210fc017043d21fe00b890c907b005c41e4759802e1d623b3c0170ecd21f600b90e687e7005c1f94453802e114a145c017051510ae00b842a90ef005c7064873802e24fa436c01719e9218e00b91bc815b005c0564857802e21fa427c01726bd20de00b8e289067005c96642ef802e0bba1d5c017075520b600b939e900f005c70847fd802e36821f5c01707d51fae00b88c28fcf005c93247db802e28523e4c01726a51efe00b93568ed7005c59746e3802e457a370c01720c91ade00b8f628bfb005c3e442f1802e0bc22d2c0171ae5163600b89368af3005c3b54403802e3a5206dc01701b500d600b80348767005c7de438b86ce0584069838b0fa21b1c0b5840287170ecc1b3856102c2034c2bc838b154515e628e903507162a12201c3b11b72009c93d43b386a60d9e8d783668717366485492f515390d9e069816106ce0e2473583b307150d9e0b080d30dae06de40f921a82c3058451c8367036e2a3454985a515290d9e0b0836701a61b443e88a75150e0e24548857908062a222bcc52124790d9e0b083668adb15ec3744161a35e0582201c5cd0fe249d49a24263a47618fc1a5416182c2158413184030ada2a8a201c51d02c215e406980b904c615846cc8ac9148a100c1c4853307ea473c4b88201247115e62bc82628adb3714550416181a60e240b087d10d8e3adc92a838b8b2a0db600b932c82c3098c0b08aa3154229dc32992c1153d0586131857b0a3a40d47078a8482bf17349ea93430b65034e8d7815f01a60db437040d382be05841c580d30cda0b448d3836d0ada17f42b090a90b1a1adc2fc86e30e83259c8eb89b28dc7147436d86c1061a2bb235bcd9f153d16367078a988adb)) (q (ReplayFast.packedGroup 6 0x228c1aa830f1a66050c1a548a38c92383c3e7caeb252a27520b5c0d30cae2204328816a8c8b15c42be8ae88ad315f42b88aea86cf220403f85690c8a05843ee84510f9e2d1c5a489e1145217ec18686d91afe1b04192855d06cd1f3e32489e3131e452451546458ad24c0c44085690c922be46cc8b1a8ad301fc440856902c2114445187cf0c89228e32487dd11463f044ea48a39b3e287c8a489848ad322942b488a2914b15a4440889995fe366459145699102192403f8899114a15a456848a58ad2294452c851d114a40d452448a594da47b474086792436258496a45698ad215d457548a39d7235fa450c4110f91227600d80a891330ea403f8357060a226244dc58901524ff244cd3d707a1225e8aa93e3092908e61a4834b0472050483348958daa0ecc4274331876e036a09bc30f067e050c0848330825f04dc09748938d9220f42a3488fa826151a446c8710a91222e02f92789103220403f48878b1a17ca440c23300421a248bc903907720edc32184f522e2036a439c63f0fe91f1629187c483571a248bc92f311d2190c27a86f30c6d01fe03f86490ca606ac7e08b2a90870e24189925506d91e261ab8233075245cc2028789195a174437a8196835706ac03f802110e6194c42148738aba216e589836c835701fc324865303562cac6cf8b4c907345cc27c8e4e90271b343df84231c6915e657789d9127228820d5c021072201fc329868f0356383c52e41ab902601fc329868f035615e2347c5830ae22c7a2bcc9e51b3e27620d5c07f0ca606ac7078b1e835701fc32981c31c1e23ec47b91d70bc6179c1e283c10356137c48d42558e820952097c12f00690e0618983b11b720d442e8863f02860e04017919480ff01fc2bc864d02d73f04591407f8af219640b5802110262c4c03f868f06da15742c38e0f15d11a3e78686db252a274a0b5c16b0d1d207e18983892855204e1c9830f004234cc1aa82330a1d05ae0b585799f822c9a0b5c16b0726193432c802118fa503408e8579026a204c57f911d1645204e98480d282d705ac405c38f004210123f1c48b0a911f1636a920903d105ae3e2858302d61f8c6cf89d28fc71f8c6cf81c325c62b3c1e282db05c601bc4c147e383f2367c83d8a1c82d70e24326816b076248ec01387e282d70e241898659004208cc03f873d246e48ec0b59309243643240b7888101b60be603d82f884c70ec413147e3967605748508b228f9f1b6473247c59b3e295a3a0c73d261208cc03c807b0f7e0d241a683b722351cf622786911d111a3e7e08b188c8b367c5914639824e26f2308c395014e06420d1c1a3014e0d4a302c1cf001d158e08e85628b7b391c690814b1d45034e8d780d285770c4c0de81b905760d42278cc830f0106de2908eb081a706dc03f8e4f0752034c36a838f0e1e422a263c6d51f9911463ee921a86cf146c98941b7836e0d9c1e380d300fe11443ee84c7148a2b4455a44c79f821d02228ca3f15a22ac20dbc36701a601fc36a81b7071601fc06986d5103e131c37f868f08a1131e1db845188a215741b69373115d114622884c70e822a8a263c4c72292383c4de44c79c1e25c2228ca111c1e280a226c3f5023a4932219cac91f822a8220ac3b30a8d0f0e43986ce8757031416b900486fb03ac664407f80fe034c36a87d106f90e961d2829f053646940bf8c7886a73a6c2a38527044504a666c81291d1a053c70c412999b232fa03fc07f0dda04a2181c295078507be1598ed2825301fc069837d06a61134094854122e6244c268412981a61b5403f837d06a604cc09a83ef03d2113409493fd071e443c09684330df2165c1e39221082a131c01a81ef216e0f0c0dc903d0ba611441d586ff07aa0b3418180da87570eac37d80dd09e221cc32244f1800a3e8c77e8fad1b8e3b3c5e88f2e87870f0c380412981a61b5403f837d06a604cc09a83ef03d205f4226812d08660e3c37c83bb0b2e0f1c9108415098e16d48b98fdf01b23fa427c81ef0dfe0f246888128889b034c03f837d06a604b42198133071e02240c2844d0a4a0ecc27886ff07aa491c166822d25a513c61d4807e889b0e3c36a86f9099a4882219c38f0daa1be40e7843327fa4e649b2903d0ba21c02219d12f013e20342e785d101b60eac179908486a70e3c36a86f908663fc41c786d50df210cc2918527044613341a942238446064a219c38f039e4dbc0c784cd0a920a54406437d81a601fc226837c83473a6c2a3854b0a4e149421981a300b2088a226c81900fd0f0e180936487230e3c2024385a07a4ff21bec38f0daa4bb21b8c9b3152e29dc54f891f1f950d1e2dd85e485cf16ec8a7407f80fe0b9c1a343538b2e152a1a3c0d30daa1f4406986d507124bb21a1c11d066d0b9e03f838901a61b5437c8313076248ec68180e98c7e483a03fd1af01a601fc0748021115e226493083c310160e5431c41a39a9e10ca074c0e900fe034c173800503460df41a985bd128a0f1c36a889d06863f547f8812d006a10549104343868e194c1a188a711462acc0e191d70782179c2f1839b0732137c4884347959235149778a848687194c9438ab285cf01fc1e380e905ce01fc0698343023a1ba49f943439d361ba45228aa3156a4ac455743379de647dc03742e780fe165a156c39505590b9612a8251058703ec03e40e981a6) (ReplayFast.packedGroup 6 0x7460e893ab01b51566349863c89db15c42be8aee82d719c40b5440b881613b44e5440b8aea461200ac0150f22102a295c5b921d513b62ba913a8937160c98a449588424a221eac41b09ad0eb60de83ab83761c020bbc177075616cc36689fa875705dc2da400f81860eb40e484e3001e06e4354870282eb14ac2ea81750b6d0a6614c864910d50dc6021884a866713b424d405b80b600d2190c44f0bad08c6213888c84371bdc8ef420d92421f848ee8d22825f1b4c88c407f87f22b6a039c23100fe01cc2108d7d004201fc11880730666083410d8421025e0c841b883b1072e202c1d981f9125615742a4811d23ca0f5448686e70d361b6c4ec4371804201fc11880730666083410d837111820c8421083ab0d9620dc841810902823a2c68092530e010eae03f807304620084199820d04360ecc36986cf12560c4c2ae86ff0cf201fc118807306661084097893686e317fc9848894866701fc118807308420c84310833510161b242a48333076e0dc403c88a286e318843009231092a23aa199d23111d242b43804321884219ac9d386ab25124e1c63792c480e708c403f807300fe08c401087cf0756086c10683b306420ccc2a385450832186400b4333846201fc1998651041a008410d83b30da60dc430b861b0d9e482c3c04371841a008410d83b3270e22b43df812d0c9a1522190c23100fe0eac106802104360ecc36f924f114e402c34986910b2e163419086fb0bdd0c8603f85ff04621b7c1d5820d0042086c1d988a72016165c11987010b9a16e43c0811d233a10ec2ae92270f9e0ccc19086150cb20dc42ac89b48c2b27644ee85598a421562190c02100fe08c41d5820d04360ecc4538781023a45dc185832087571f3c03f8231115218541d583b12086210c44086032701220603f8881046222a41d586d300420ecc49f88a31d7e15243df9400914700842a1812d08a5220603f82311152246c216891d0669210e03f823111521f3c30a891b00424e1c9098881123a1f2230ac07f04621f3c45486d30dbe00842cb8335085a10643df88430c2a1b3c47c83b30762410c9ba484380fe08c436f8597066a1064216802124261f223e7c07f04621b7c010866b270624449c392130b2e1f22326c6d30c32228a118c07f196208c22e3ce59087f201c3554231887e01fc48f89110c9a08c22bcc5cd07a622246df85ae846301fc48f8911073e10fc38086ff1a021734169822f046247f448f807f122210fc2e386ff0cf208540fc8578846318fc11883508af315e448645c7887e01fc48f89110b8e19361d885790f9d171e03f891f122210fc01086ff1a020b4c166864d108615e42e3867303a9171e48f807f128a1c24488843f1a02031411786ff059a094c03c80a905a619346c788ab07ea10fc2e38d7f12f522ae03f891f128a10fc47f864d928a01fc48f8911087e340411786ff059a094c03c80c50e021c2401085e9091618843128d7d11561bdc05481948af315a432685710af1254e1ca8774928b01fc48f8911087e1b7c2ca83ab127f0edc010836c87571c0437f8d01059a08bc1d5801b111642ac474493b8db61b644ea491f8dbe09a421f87cf8dce1b6c36c87ce9237261c36d86d90cb22a72488c39f0042233e41288ce8f1331bc34186fc892b35f418480c719ad105e20b9224887f01fc2ff849506aa086421f449580fe493c34886930cf208cc8ce93ad004217fc36986df12360e7c06d87890702065c49d925700f60d441cb86fb092a34ec2f88cfd0382094c0fc891112191256010891b00fe4eb492786910d260e7c49d823301b601ec1c08679246212540fc891e927701fc48d8233249e1a4c1c08679275a1b7c477857b246224de0fc890c923f1574486491b80fe493c33c8233275a00842ff86d30dbe246c0fc820d04d2247c30d88ef10fe0fac68690830762243248fc07f0bfe493c36f861d0dee1a4c9d6891b1bfa48dc13481f900fe493c33c93ad1219246e03f924f0d2608cc8ce93ad00424e9c2ff86d30dbe477c91886f711de121c202925704a60b6c18482690186065c1a8839707620f561df83d492230f0452643d58dce383c35c8a5b13f242f44af42ef85de07441c683d4921b3eec3cd86e70d6a1b6c332899f04c2255247fc621091a180447dc6830bd523e668088df11ef03540cb48ef8bfe46741f0924891d7096419e825291d3188436588de91cf0c1c21c48df86a208bc68048cf90fa10e2464c3b72631229e20c88a6918310842c388c086670d5410c8e7f025e0ccc2a18b108ca3194432692688ca326ec32889ee825f086409748c180420cd44608544911b19c46459411025a2232461c58722820cd4460c5250a4e22b2199c3330dee5032456c21b041a00d2087c10f22a90cd631086c90a8904be0108621066a1804301812e91571b2c41b810906a122a62ff8021246210b420c924b1129229e2ff842d1129220600d842d110222369c386d300421874364888c8667484c0108355061e08647e8861f0666180409793a0914714f43674899a53a36e2440c0210c4a187c216883686cf34546fb81511d3905ae2138eab273501fe010807f11020d9c412816b073e21f4358880700f61cdc2ae8587114635fc44c48a5a46e22cc1c048a382d60d9c440807f104a0e7c010887d0d62201c03d87370b0e15749eb857f0df6))) (q (q (ReplayFast.packedGroup 6 0x267406580c501b20e8c32284af08ae1b3418a8317074e23ca14ac9530da60e7c136899d11e60e8c31186f71a0221cc2f7826b256e1bec14a86cd062a0c5c1d3c3f30a910a5636986cf074e149c14a8589076523ce2a5854502661b341d383b290e7443429183d318da17349cc85af076e13cc2c6484f919219242ae937306d918a68988628909742ac2f6461f84a60d0412c442581ca3472209c6e506331b6c36c88f284db0c4c1d886ff11be21cc0cb42378a3a4df208cc12b12f20e3c13685ff24620c64210941b243608dc82187a31cd6104c36987bf02321b8a11bc413084217fc1c786d31cd6213c3df810f02324abc4af86e3126e08dc1a8426d92f2260413643a38d92212c2a4426d92f20d5c136867305ee35f43b88ced24220e8c212894c84db0ea41ab838f12f204ac8c5826d05e63402136c35724360e3c12c826d00f2187c73583eb26f21804084817b25012606324855d12b125e6324855d203a497a4b2c01b0266088a44ec89d0709226e0e7838f1135257611988ef24611e8e18a87a2929b2b04a0d921126c632b21d3c22b12990e8e1d383a31b3518569a590ab069d0e160e7861507091d661d48758884b109420987ea866b10842c38334926f065c31f90ab01ae12b42d948a796522cfc5ad90eb15b921b6509849f144d20b606a83b91a0119160cb80db076e237a10ec21d1dfd18ee34481be86630ee419845ab876e1c022bcc3b902820d4227ec9b506a112fe3b98f5489232b7459f849f16b50f965258a71093e299a1c9ca2d142e157c511429d89fa4a0202bc05705390c8633788a6837f1bf437f863b037e0c821aad0b704f507460e8882c843b160c2b88980842f25ac67f8568841713cc1e941618ae22c7209bcafd07fe2b5a098c1090a1d04ae09b92c707ca12fc0b08393042e31f410e940d023a07e42d586d718fa04ac187813107265034105821d06aa267c11f864507ca12fc0b0860912f22594010800510da15e42c984908b57271c4d7895d126e16ac2b4495da68225724e3cb07160616ac58549bba67a1cda1f2c39306aa1b5c187821d18fa0584a0683e5026204ac105899f12ca08fc106c48f041a034a4dccaf1160e110c54a495988420cd23b9c9590ee5243e4878ae492cf259c5ad49b5a1561c024d8c5651605198e34c8662935f2c0c59485651606435c59f49a39d262c0a4cecfc920861bfa14ad365052a1c124c7c4231d151fbe2ea816c84331fbc6eb8cc1028e386a10bc30f042e08644c742a9807a0aa210bc137042d13b68a1839f104a117e43e87c6842f13b425f83552796267410b820b061e0d5436f86d718fa04ac4cf83e512ca08fc247845f01a5267e287901728412676187898f86aa44e24c2c48b0a8d13b61aa93cb026e13b2322c3b7045e0d22276c6490dbe191427685690db239a2304c55d092609a21f3c3e70c11260e115850e92f71b6c36c8b2292f3143c1178f730b2644c42bc496f958e2a1424f8aae92db25b40ab814d193d25b6662814f1c3d25ae276934088bf165422f485f90be0c0248ec59508f111f623e891d192125a682c86aa92cf28bc130899492cb0fb47f492c292c3454c44485b092bf088c05480c320792576585903116651c5e377826880ff1c5c03f48e9961223a450b437d807a0df2184c2cd061125664ac8b0307f20ff456e495987f60ff456649459002098442a49219f5e248249fc0d501860c2249bd1eb0a69089611288e11252157c481490f87fe2c2a3efd1030f8501fe03f8b0088fb243c0a893f688f311e43ef848308ee11f4693484988061aba422c845109237fa23cc7df126e11e42388d46926f34ac23f8f90925700c421a47159aea1c546c447df8fbe24ac23984751a9124ae6a1847b1f5124865648a850a122ad248fc4af256e44aa48eccd1195523e647c8ce28adf26dc1e3c3c724be15ba48dceeb029e38b2488ccd31d4a037c6d7490d921a18b43188f60921b3b943158ef091ff474468a48f99dca11a477447df9f263e3c2408d288b033abc6c882831da5083610687de8adf16042b78b2091d309844be43c98a0a2b920e8c70d0be6342c1e481d08d2b0b3434a482d8e1a1d6441685f29187108446143038a4e0c0a451c52311460f8c2da46599d361964745425584660952460c233035522d61fa84c48fb319bc04680890fb20aaa455c2db201d229e45a82f1285a036a451c52326c231fa44ac1f9023a4732446c41b239d22067f28db8909704cc09688369087473c3ed80b09017109ca08457588863c821d7d1310ae90aee1d782ba85ff454c17f442b81e2345a015c02b08550fc636483f08f9f116c405479181de1f3a2a0c0ef0f21043e2a0810e8ed30b2c688460180621da220bc601082d0dce1b98ce887e714fc1f9459b80ca3d1a0efc0390b35038e07181de8023014c00847af857232d23bdc1a50f5d10ae00e842a8a5b03b42964007833e001a39fc0ed0ef5002e0d2800a87e30fc439f480b89024ce22b4c56928111f8607a91328f9f13747264791833e505a381c2ad2666441a354c6710c3d0f961f2869380ba10da2b6c6df00e615b2348c6890d61196620d8596826f0c3c1aa823306920ee41a68393026d19462ae85f304d11936679848e8c9301cc374461780e61b9230ac1cf26de042c9fe41198d9e4d3408c45758b9a219a14ec29d1df1) (ReplayFast.packedGroup 6 0xc742d185a10daa2c1c665942f26d9168e0ea8a3116be17e468345a183aa24f4518434391de29bc0ea8a3107121b4c8a58b611f2e46d44cb40cf91de29bc0678b611f2e265c0f1c3c1077e070416d8ef31b0201ba067c31d03aa28c41c4945d22964bc40678b57160e4cc4a18832883ab078c09589f1061a23bc53781d520f60c940fc834283ab23bc53781e3072a04ac4f881d50643210c1e041d596be2b841cb81d512ba24ac38041d583aa2b844778a6f16c22d3c28481fb872e1c0437f85b90cf217941de86a483ab2d7c57081e3072a04ac4f888ef14de232483d81f903aa0e5c37f87010d1a16e419085d511fd075683d81f9077e349416d825b03a9078e09589f103c62d5c998907a83c7078c2d089410469078e2d08997025627c44778a6f06c22d841718f9720f60e5c4ae81fb168231dc59686ff0a421c0433c84f90b721a947d985a301de136c1b281e3133a1a543ce8ed08b43265c09589f111de29bc5a7907b03f2168496e8b608b4304ac4f88eb30b422d7a479c8f3165916862fa85a092bb0e5c6364843838215b2052c675014a210a4a6c5bb0bc60704988492b8b7223fe5a090eb165923be4a083908fbf04ac4f8479f8fbe11e2275c5ad278d12ae0208105010601ac27582b90e6a1cc482d872502ca02542cc84b5095512ee1ee84bb09ca1e7c04a48d78a864552439c4210529075633781d4909f213c4f642198432325413f8c988fd31a6428947e3806a1efc99747619ed212e46d9474b871e04ba10ac21524351c0e7dc86e4886746bc21945778aee2b421f6c70307da2a7436c861687db0fb40694703a35e2a8a1f6c12b07d917fe1c3923687db26cc2ff86d304664e2c32088ef07da48c418981f920f6280a354c5ff0d520462343c70d073e2c4c06d46398d96421c9bc45bd856a470a2bac1950322042c9f1450b80e608cc28586890c79142e364850b2456151213cd21b04f115be0f3812b0441143e8ba913707ea07e438144bf9fce4cac26743fd9e1638cc2ab8f0286cf161c0b4431788ba1d2a150c0f10e66433413e84b527110a76150829c84f70fb43c4426b92da16f2127c01b1255084e3f184bf0722034c3d1826b0c4e23048d78597078e25342878213062e1a1c9f18da684273104775894d01a6084c6fb824f231236c413d8cd500823c4c4b388e911ae0ff479a87e91ea9093e6d38d151dd625341b380a7279a093a1b3cdf7007612d46d883671d8a4f348f1867507c6134a135c7a3097e084c31c90290b2e0f1c2b78eeb0d2e01a41358f5d11fe4624027903f00fa03ec6d88f6d1d3a3cd426e857504f6038c7894639897e1d8437783c7188237dc214826b1eba151c31c4761a052165a1b3d45101be51243b0424f849e24fc3b18366897f12fc3f1c6df0b2e497c3f144bf92ba46bc2cb83c704c621cc3ee82d1097d21ce8d783c70b2e08cc43988ff8b2e0f1c1358f5d11fe034a135c26b20b21bf2439c243047e46247b9936710e6265225fc42f097d18e64dc8639285e110ca19495d846640a42b7c5970add032e38480ca929b0f247b6494593622ca23f1c0731ee51e0636a80790f0208ac21487e28f030ecc4c28780915f00bc00d822089d33b942748eec8aeb066c0cc8e410c7e39ea066c0cd005a1164010808d1282240c4578575128725144a4420f841e250c8a0460388420e8c30e420f8ce6180c107862292871b246c583b291c7096c939441d96b612448b24417883a04bc20b88e303124e647f285ee926f2714509897526462b8a490cac3165a2c1c8048ae091e7157c2dd80628b430c3413090bd1cda19922adc5bb0ab5147e7ad823311dd018e28f8063256a16823acc38f0eb1233e11093cd24091f6e3ed84d291530e1c91d48a1832e405c0a144b1a19612c2287c7a30466165c108850f076600d418b85468fc71f8c2a3489d9072175c8b9489ba69649da447c133131d21fe100942488531b243669420869b08443e484290266152a18bc31702120d32287c01b111e1b34287487392e2192c4cb484f93ea191c4f8483b93ce15dc4e643c992422d4c1e48ac8869b08cc1a644a58cda027c252426386260e2413140a381462592419c0392171084e1d8883a80c3028c1098079084604cc03047a3805e0c544c1478d914220ca052c0a51b2d191685188cc8c0f0a2c8df45c9a38a49ba2c1c94301b515e608492be8adb3fe43c690da8ab3226c44e903c8a170fd49b844ef877221f2226c6e926e211346de44e784020a1a15fc60b057d12be18b85788933181c3d143f189e60fc2108c5250421115e041850a84730c5c11c42ef817e0bba0d1c395034507a609581e886670b14199442d88c213ba20cc0ef0b91104e24c88a887e70c5443f43a78332139a008c41100210cd60488dd482c3160c0b042bf87f6034a08cc0cb275a032c08c849912b90466065928d0bfe189c08c80730dbe0cd422d92310466493c2ac8641090a121c1298fd90612194406e8ecf1dfa0afc6a4433592ba032a136c389246d032e136898101950a561d186208197032c36f82690c9109b632480cb24bd085e7fa886e8197032c19a826d0dbe085c324426d80e6104c11ac39f119d032e1cf856d109e21cc324855d26e617ac2e782350196163414a423592a61b4c1cf826d133a10b420c87c90f7e180c0fb823506d9032e4a986d304da)) (q (ReplayFast.packedGroup 6 0x37942a190290b2502fe06180c5018e16946c880f919c602fc3708edb021a09f414282811d5e09e4769410d9dd212f40bd40ff80121b2c36680c5181a09f414083771da503d6095810d11ad016e02d8ee9096a0e82004c00919c603d4775891b02aa37940618440801303cc6c88ee900123b8c25e80f51dd603e474785df01f63b6c29c80dd0f9a1cb43d684c90a3100260048d2d1dc900260798d91010203e474780fb1db603d4775805b1dd2037407f8ee3001212d425c8ee707c64fe427585991cce066417f81650202041c8558e2c85ff137403585df0ea2416c3a387ad0e6a1d4c41482df038d002677484dd01f23a3c0798d9101ea3bac29c80c30f221ea43d3906d0e4a14046f282ff001211142a884411c590bfe0798d9101ba025207fc0f91d1e03cc6c88ee901ba12f4022879128921e9a07ac05b1dd2037407f8ee500d6137407a8d9105fe03ec76d83431dc612f41ef8ee11dde1a7c18b87a920da062c37d890c87bf03e474780fb1db6020429c8ee901ba0adc0ce84c921990d0e17f80f91d1e03ec76d80f51b223ba407f8ee500b60374063805309160d0c25a84b91dce0f8c27584311cce150c0cc8de50956139c778434385fe03ec76d80f51b223ba407f8ee509ba14e406e83431d5e1f9439687ad0992144a1a1c2ff091603ec76d85391dd2034c30d8eef0d3e1acc21942ff81ea364477480ff1dca137402d80c7018a02fc67183431d1e1b8476d82ff096a016c07a8d911dd20e8625c8ee7097a4f64771434383820b2207ac05b01e603d4164431d872e0ef429683d710b10b26747834319c503fe07f8215863a364207fc05b1dde21e477185391dd2037425e80ff1db603f407d8ce3042a0e741648ef0873b13843f442c980b61bec1a442159d1e1e9c3928695042903fe02d88791dc63ba425e8091181a031c77782db0d3e18dc2448ce301fe0bfc2f48fdf059213847738ef127be16a43c242ff8a723ba406e8eef119a1a7c7b3405b80b63ba477685dd1d1e03e407e825682f714e432283a080b73bb402d8ee5063a36440bd8e8f01f20bfc2d18ee685ff03e467180391dd2137c29c88f51dd2031c25a84bd24a23b8a0bdc08100d63ba429c817b08320bfc67180fb09923b6a0bdc39d1dd2137c29c82ff19c603ec76d82b705663b8476985c50f521e9c83687a10e4a168477383df0972323427284a30aae399c2cc8e2d06ea05ea2d0cee901ba031427387e51d5e37f413e809889cf12d425e8ee307c62e2a17fc0750382030c17f439d9de21ed4040806b1dd2137c29c80dd057210ac3d287bd073a06a427344c98d3e3bba18ec0f701e6095a154cce305523aba02dcee91dda137c2d0831d1dce0fa402d8d9101e603dc6718edb0572171477887a917161c74264878280b73bb477484df00b61cb43d685c50f6b3b6c07e80fb0f2f3a3c3da8ce280b73bb42d0831d1dce0fa405f879719c603ec07c8edb1d1e0ae41598ef11da62e2c25a8adf0fca14047578de5281e079c02d47979dd2137c3cb8edb01fa3a3c3dac69502a237923cbc5390b8a1ea438e88cc8d2b01d406187b4863b3ba426f80c30d2a1ea43d3871d0e4a1e5c76d80f701fa03ec6c88e8f0972140418e47b588821d7a3cbc5391dd20adc77087971b221f3477188cd1a5a338a3cbc0f301ea338c74781510ebe30ac6f24783827a3b8a34ac5391dd2037428884b91b2203dc34a8eda8b433ba477684df0a7216846c880f301ee03d476d869519c6019477484df01ba1e941ce875f0d4b18fc73345c58a721a5477445a19dd23bb426f853901ba031c04085a11c5a019c0d487bd0e721e943da8511096a12f425c8ee31dce3f4c2cc85c50a9e34ec77545a19dd23bb426f853901ba031c06280bf0b423a3c07c878319c63b6c01c80770e421eb434acc131ddd168e67180391dd2137c29c94428b4302047748eed09be14e406285a1000e01940008ce301f63b6c2d18ee7084a09f414282811d5e37f476945a380ca338c03d8fe68b4314e477480dd018e1e9428884bd09723b8c7738d3b1fce3bac243815719c514e677480c708b614e4775847108ca3b8c7248ee48b13019c71645399dd2031c29c8eef08e634ec77145399dd23b942338eee89cf399c31f8e2c86871d7c0a890ad1bc90bfe3af815105fd0c763af82ff8882379210ac5011bc9078e5dd86f883ab14e40c9411791124cfc01a406f80de1eec8b140cf90fa4f5a05cc1d5146202e44778a6f05fe2d844cb82e3022e2d5c1c4812b13e24cc427383bf04b60e5c8ea40b9819e04ac4f881d5146202e43cb81e3160d033e17f8b6111de033c5a78a6f15c24b945964117819e2d3c17f8b61063a2b84284821503aa28c490d834304e2096c5af89410b122d040b993c90c02045c37188a31241162624f92cb159619a210ac1d5042a28c21a1c8ef0b1229bc91983428b130754518921b0ce60e24455434383aa28c41c48ef4863b075491a8a3083c723bc0678b4f03aa28c453781e3072e009c4798b4085ff075451880cf169e1144583812b125a27c2067c7df019e0bfc5a081d514620e24596852125250bfe1cb81d5004e28c2067c8ef14de07545188389019e2d040b9831d16c23e5c4cb83c1038216242e682fe863b033c5a081d514620e244778a6f28ba452c4cb8b5704020f040e088232359033e067834316ae) (q (ReplayFast.packedGroup 6 0x1bc421e889a803712e400d400b800e3a3c9178de51b2218fc73381af028604040048ee30016121424380411dd5002e5ef8fe71dda002c773404182aa338a008c2cd09e63d12006cedb0002003412b932704a2010471680071d1e00247718fdd1dd605246f284871dca154426e806b1dde1a7c010812b1b2205f473381a101c63b4c0f380111d0e03bc66184b50f960142077c619283a0cec07786f112d503be57d86ef19dd01060048ee304ae00049938edb1dde1a7c0038e8f1fba3bac020842101de1bbc21c8cf081df1084378843912d501066c880071d1e0024771825700024c9c7778021245e379402081af090e3b9426e8edb0d3e003402884b5028600bc00890f880a303943fd8094803700e45da871b0e4a039404a400d8002116c9934009801211cc77740099b220034671813d00121c6a009c2d304e900366c8800d00a2013c7578de51dde183425e804501de1d6c3c7840900361032006c00100fa364425e804501ca3bbc00682491d5e18340098ef10d320e743d4906d0f1e1edc41a840d0cbe3b942be84891dd5004e777800100fa00346c882491d5e183409584bd008a3034077875b0f1e1024206801307b614bc1038ee5024e12246f287f9112d03be39387cc8127138426f8ef10ffa3bb200dc013024e081a006ceef1b2212f40728edb0d3e006c7338093001a144a049c4dd09b6137c7728ee711a23bb200dc69f004212f407280071d1e0004006822711ca144c7738ef109b2137c0568eed1dc20a2c169874f1da500363d380098e4a1f32003c001000e338c0048e2d029a05147758de5001a016c0278ee51dc63ba41ed845d09ba04ac0778eef0126399c08381151b2212f407f87cd00360e9c07a85dd0e5a1fcc76d87ad044d04560048e2d028a37940038ce3009e00040a68eeb00b63b8c774800d1dca0f6c22e812b01de024c7338107010613740cd8067002a02fc07ac0091c5a05146f2800719c6013c000814d1dd6016c7718ee9001a3b941ed845d025603bc0498e67020e020c777806704923abc02584090f161e4c38388db0316076c0ee86dd0aaa1b0200aceef000212d4054827d01ea092484080151d5e3b4c1ff840103b21d5a07aceef1db6094434f82a1052e07ba00ac24921023abc769804b0c1a076400a40bf81063bbc76d82510d3e0a8428982b705661e9c7708ed30e92079c14b82a32021024e0858139030614bc6c8801b897a101a004c63f000e338c0008e670012379408281531dd6016c77180930052006c03e845b09123ba47778ee501de0f6c05f8ee500d6137400081bd00e60374201886f1dc2236476940dd9dca3bc44868f2d0d3233ea05fc0010126006c03e84891dca01ac77484dd01de3bbc22d8115006200a4017805b1dc6399c6f281050332020c0e08c0d1dda177407f8d91017e3b840dd873b0722037476d82510d3e0a8415982b91da63bc414b901281bb000401482cb19f2112c8958ec2817f020c1cb871311b23b6c76982c705221fac1394093a1560eac0a1405b8916014c1728249264d002608490ab181a001c6718001009e01f4095810927c6002477281c11dda016c2458ee91dde3bac2f885dd0a9a1bac0398b2080b704240038ce302564f8c08e813b18564d3c2a2855d02b10026244848708521512003c00700ea07040a88de502621d7a003c0750382055c77582c91dda05446f2875f0212039c60686cd0d96001c6c88039068a0c4c18a830f1dc2235c77180bf01ba3b9427488f70d4a3bb40cf80e702ba3b8401c8eed00ca016c0498ed3120e0022049c08104e646cc13e8ef101260b1482e40dd821230340a1863f0192399c25d8ee707d24f7c438863d1d5e46cc0f08ed2817f042446b8ee308ea3ba202ec12b0271016e7338ee100b63b8c02e854302720cac1888eaf03c223f4769405b87b6172c222400780ea07040ab8eeb059205446f2875f01ce019407a81b51cce020c0dd8ee101aa01540448eed033e04241898315061e1efc09c83d912c2150c0038ed3120e0d940048a190b3a3b9c1f48ee509d2456c86a400986ca020c8608166800f3e7c1394001842a02fc77680091d1e3ba42ee84df0a720374040805b0a221e9c3d287ab0e4a1d542a080950002010c01c80071d5e338c1248edb05ba0262004c1651bca03e46718009028e04347164165817e3bb40be8e67034a002406180c5018e16946c8808101f2338c01c80fd1db63ba405f8eed09be14e448882b705663b841b98ed28227051c6f2410d82261a2a07fc4bd26021f3207ac75f0226050a05fc0f51dc6002405f8e8f04f214e477480dd01fe399c08680fb01e63b6c6c89415008a12f43e690330e521cb43aa87ad11ca3bc437d8ee107ae0ef415b885d038e28dc83985df09ba3bac2448ee481ff043407a8ee3001202fc74782790d9614e477480dd0186303407d80f31db6364402284bd0f9a03fc394872b0e5a1d543be87ad11ca3bc437d8ee1077a0adc0e382eb0a06065c2c490ce81eb002405f8e8f04f214e477480dd02ca338c07d80f31db63644040817b1dd621e42458ee500d6137407a8de5031a010407f80930e460c743de8ee105721bec7784279833a066c77083451c5905ee05f8e8f00121b2c0618c0d029a065c716416580ea04363cb80bf80121b2c0618c0d01f2338c05f8ee3032e38b448d81470bd2) (ReplayFast.packedGroup 6 0x11443ee81c30226240c5118989021e0c3459480e31661044e0b2858b1f6a125c87f811307c9003e09589e70386003c4d6416782ca162c2c3812b0aba04540b2858b0b0e11443ee816702db24a45168991021e45245a541678b1615742f185b90b7645cc5688a5e82cb1f742c5812b08a224644ef898d144e043c0acc30d02634b4459f411593ce37ac4ed40cf819e2712089c587001f131c007889c822321cc5a5410f8cd6180a050c0a1110104366a0876c819f43ac3cd408b819e022c9cc410589fe0412067c0cf011617ba077c12b1379033e8d7866b0d660c1c35585b90ba21bec077824704761852045c2350cd6043435985e9019e450c8a982470042023c044808b1eea3dbc7b48e7d0ec2167445b410d819e19ac2f587670d6602340448021048e08ec1248f6f1a323dcc6d98f15000211fc0204105904241ec42640f590da28ca067d1af019d03be4039143023225244638c1f1231033e21c8eb30cd6480c0e580cf0bd61d9c37d8029028618e2067c66b0872480c70382f503021b4c49e82fb03123acc2fa85e907e2134c08c868d0cf216344a489430cc90286077866d014236e42d680f50df2129c04782bb019d03d637a86c706fd028607780a10b5a36e2050c66d014203bc67381f503e636e4489866d0d561bec1bd86f50d9d03be336893d0d8a4cda050c66d070e36e4077817705f603d415782a7014221bc35740f581de19b41c386f922961d0c6dc80f5052e134a07ac2fb0d8e0e1c3ec866d0556347c050884881df36e41c3866d0b5a129c07a86f9070e1b1c17d89fb23260dfc35b80a101dd03d66dc84a7011e0e1c18d89fb05e21f1a077c3870cda0aac157930504e2218a071d0bd1cda097206ed227084e0b841d140c9a31215d205fc07322e902a633686ae812707ec7cb4085872a029c0ea82ac806700cc00f8220810327a4427406ba35e2bf403986e50db62b9a02ed37f0231016e171826100e61a8c14386e50d4e19f433f86b50d7231dc334828906de010c6e840598b1a013e2e683d305b21c02026c59304d23192020ce05119900c606282cd28a50056088868a802302341ba82772366215c1ca801d00661dd4a0c400da45e17ca005c40b1075002627c80da800f0424027805c80033ba400480071d1e00040c28de5001a338c0a38e2d035e002c0e980890721002e00480071d1e06146f2800d19c6055477580eb02fe399c0c4800b1dca13740358001181a17a477686f9034a004477180590c5e133477d80a905523b6c14d871d010a3b4a008c009000e3a3c0bf8e67030a37940068ce302aa3bac2f48eed034a17640a38e2d035e00ec00588f9020a020c77283db01d6137403b8ea511ea166c39082b1096e32243d685a51dce145c27986811de1003600480071d1e06146f2817f1cce04140c4800b1dca13740008c0d2312013422d8011001a38b40a48eeb00b63b8c77780150bb217a477686f90aae236c3bd906d0b3a1ea47738c1309963bec76d401580163b940008009000e3a3c0c28de50022003471681491dd6016c771817f1cce04140c493491dda155c46d87991fd62102008c0092312116c02680071d1e06146f2817f1cce04140058ee500d6303400883cd0796092417b82f31df63b84757901b099a011c13b8ee30b223b4a008ceef1d1e0eec77284dd00d63b6c078869f00223bc448682ed0efe1ee4039865c802305fc0c4818504a23b6c0788de51cce041460683d1053a0d6425a8eed034a02fa006c0071d1e00248c4845b009a06146f2817f1cce0414041818900163b9426e806b000230349f2800d00b617a47718eef1dda1be41ed8073034a037400a80111db603c405f4011853e1c3c184400d800e3a3c0d781430062002404480071d1e46240c287810016303424681890df21f842668cc28017002404480071d1e002c8c484891dd606146f281491c5a06bc00693e5028600c42f587410d05003600480071d1e002c8c48489030a3bac243854b039e1c5a005c009000e3a3c00581851bc9002e671800b1dc611d407580071d1e051c716868b0c7e00c47338eef001a1a0c9ef8c6f1dda3b9c778859d096e1aec8a8839c801b001c7478ce3028e38b40058ee3021a1a2c018800d00120224000844f047217f412b400d981a10a423a845522ee034a005c009000e3a3c60681851bca051c0aa8e2d1dd6121443c863f08523f9c7768e670b6e3b9c2ce8eef00e612048148aae80130024771800b0022035c0718ce3123634ec6c880071d1e00440d68e6703663bb4071800b1c5a338c0a38de5020e06c4770800d0192024c03380e5010230347778041030e072446c870f127e337476940e3800e3a3c00881b31dda002c716800d00123b8c6c880011fba014c124807d1dd604ac757845b090e05242a78ee51bca043c02180d702da46dc2238ee68023002c006800900223b8a020cef1121a1a6419940119c5a001c7478001181a0d3c9db82cb079604ac3b188bf0022016c46b811319c500461b680211ddd002e0048ee3001a038c6718041001623e40038e8f1b2206bc0a1802900023bbc039801b1dce0044486864320522b0a071c0071d1e06bc0a1802f181a10a431f922f1fba0924775901f0a8e064c1ca88650b024cea020c45b0016001c7478d91001a06bc0a1802900023bbc039801b1dce004448686430172))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6436485250a46108c91687c9032e2d14115849f1a7a328c71784872211037e5a98b331d1606245a24015800a04ac040802101722ccc36e8015116222e40e585250a4e108c45087e2802b2ccc22d8b5303122d1474d8e8b0cb203d4451848b04fa00540bf8c9d01be35c20c4c56b0b763ed4810859f0ab505160958081024e01bc08e8153028a054403980b9000a07040c58193033e152c6538e41048a06220cfc005034a001405c8021033e112c030800f1d1605c42428411006a32841158808833f001405c819f199e0d5c01084850822106c2118ca1194a18c41678c97045608bc11e82410fce09cc10c4193800a070409581930c7e063422581a5033e14f420d90d3018603dc0a1802f119e187a0d2c48b033f3a2c0074193838205a40c9863f031a112c9c44193817234541a08ceb0a8e18b431885251a9631bc698418b804222c445c84230b0e149c1d98073045602e44258189994e38c424386311ca1061e002836700dd060632980b882f700442524177825615d20b9c1f900e61c0a0b6cb1102310286050889882cf108410740a3872a028a0b2c1a127fd032e35480ca82bf49b44fa413f90d6268a097c0c305dd008e01e80230b79045e52282e312e104561c48378821f46bc1c540ffa08e1a8425b860e81cb27447e091af13cd016602c80732452286a060c82700d501668d78a2c80230ebc0089398809f2e1c62c846318a5004689885cd002207340be85b3009e181c02c401b81ca03fa008d1af0256124c63683d30b9a070489885d90b324d1c02c81cd0c52136427980d109ee16cc2d7863f0b2a06040bf851b0d8a14a422d86f900221da410f827d19aa0a4c00d811301821cbca0c8037021d044e040812700dd043e08b810f01be36ec6e1813f1aed043e69a8cab027e34fa06fc0df1eca339200dc5d90036211456c80c08037000c2ae872f00360cf40878ded1bd20104648410f8a6a01ba00dc0031bea37cc00d8c84802317342d786c50df214a436685b302ba124c2ca863f0c524d1c0958c6d1b7244c40088953025e410c0898937021e21149bb86e2822722b408c410f8ae604ac2e68103021e049c4748a5315e22c2c17183fc821f04ac08789f48207255c093897c8023124c2ca845b0b9a16cc31f8629025617642cc801109a219dc13e80c101022b6403781271089030608980c11c123e647ce8dbb00921092060c1030006374c70a80c11c25040e02481170206396c72f84251aed040e0818114822f3e9c6e484251f5504562ab8841190e170a089cf8d1f2a380c725813f1f1501be0399438802317342d984930b2a16bc314812b18da0e5c027855d07a636e42b9913102263f240378010822714a4089806f102e0a92089c3f50a52146c33b841f022e08ac8cb81f90226045483d8649142d04564e680810dd1044e089879b010204544d689ab198e26a208ac6e91d824e744fa4113824e14da088c0730171043e31a85cd021e27b44a9811102e61fc491a820b02bd04463cd89a113e6099a087c9cd13b6401c1fa94590ae6473c4d69399076a255a067c9df019e276a07ac0f50b16486c4ad830d064a047474588a302ba0dac1cb888f0c0244342088035102608ac27e40f58c02223c886858b243604440fc8201021e0c3407a858b0842228c4b38f3a821f043c51741118a46162c194811d1d16108483d92db145d043e210845281eb377c19240d18ba613cc180400f8b1603d42c38b39001e070c533838f038204ac4ef810f02ce289c17b80d10ad9043e2c5812b13be26340b2858b13be07e41008111167d003e2c580f5001e2d142c38b390aba043c07a81130b1604ac4ef898d022a059683d921b144d04560fc82010e122cfa089c58b001e03d45a285870aba223459c810fa5c62b5207ac10f1032043c07a800f0b16157408985e30b762ccc971888d15a5044e2c5810f01ea003c095858713ce29a41e0811302ca42bc7ef881f0f3a39ba089c395072e162c2c38b210a4204ac4f38a2d1ff2047438085b925c24d22087c0f5001e162c2c3855d021e044c5a9899118ee29a2089c5e30b762ccc4c48c7714bd043e1dd855d0b16161c09580f5022a044c0e4889c81eb003c2c5812b0b0e157436a80f513ce27d44ed8831038616ec4d6838f021e255c0b689c50fa21d2c4f6879b13e6253497d92d5017219e441e81be82db453c4f3410f8b16276c2c389e7111a271492c879a81eb0704007858b0aba043c0e1816d072a03d45398a5f0b7622348a78a4a81eb1b5426383ef02ce05dc07a8a2282ef0c34192811d129a06545998ddd066a2b4a07acfb5214205740c883a501e905b608781c30382044e90d858b022607e483d89fd10aa0e42089c58b0222044c0b6832f072105b64b1914913f9044e49a839114d5044621086250c421bdc88783a2821f162c2c38929021e264490d811303f20804088410f8b16161c00781c1021e059659085210daa059429f812d026622a408e89290c7e0c9418583c30762237a0b3c2f7234905961c38ef3031e2b5c0ae9282821f162c2c38b210a42249c49181c1145a0c34089810f15ae0c9408e811f024a0e540b2818f03b23cea0b2c30d064a047413e83950ada112c0ae908d1f86169c15e9094821f106c2b18324801f162c2c384510fba059c007810f02d9044e83d8a2c821f162c2c38167001e) (ReplayFast.packedGroup 6 0x2d0c09589df05b60bec4c682011d52114451340e195ea04ac4ef8827162d030637680c0814b1ec405240c18dd644d409580c1134e29544138a4e818304ac3d880e5014b0304586406f81164e3c0378aaf147a1ec4552406fa35e299c0458b390256277c2bb8af5092a249400781f90d924c4c194405d876219ac045870125320aec2eb405b80b6254c02e80a500dd031e1c383b11b7250a437f85cf0f39031606280c70ed5029616a861680df01bc59a8d9f161d01be0068dc480bb016c8d7805d00de289c097818680df46bc0dc8aaf00de3fe408e80a5071a24640b3800f0a962cfc0e883f501e901be0dc8061235e06e45578b3915aa14241868325023a0d841c6806f014b049c57a406f801e152c037835280c30c3483d832503f2021a02ed1af155e016c0dc80e100c241ec02e40619686254c59f806115ea342456a907b144e09c4454816f01490186007891900c21e3413881c881c346bc5a181b9155e254c59f85f914ce245448c820303fa043412d92d524e619a433c80b902e62b5424e80e115ea003c030878d112607b431e40e1804a19fc33e92c107fe1a6434d9069098a0efc1e28123033a03848274173968617e40fc86750a1e029c19b860d07aa04748348af4821b46bc0dc8aaf12a62cfc0fc8b430bf217fc513830d064a05cc05c8647237219ec8b286a307ea337c24b82db021a2b520b9c11d123212640938af5001e028c20a405d8bfe289a02dc05d243646bc0dc81bb00b605cc4c68b3f144e299c10081ce80b746bc0dc81bb02e6071c4238a63120a289402d8b3c838f3f044bf417382e6032c0b98a27061a071c94f8af482e707e40b9898d144e299c0e7c2e31d522d0a0ddc1b9140a4dfc8d78aaf01a601cc27f86a9155101760dc91af03762abc90d8a0501a61d2c02e41bb8376073c0b9c1730195073e48c8390839341ec51341c7801e25620ddc1bb12160e420ddc1bb00421fb4a0f891883770d5c3a681bb037f26348a48a268377194c8b7941f03f20954469898a837304ac8d789df00e646bc09589df03721b6c4e741b9825646bc37289de835b06b41418285183906b65fe828117fd06962ed86d510e1067e2ed832d1d99064e6788299027e191c05c418b83163ce434f8f7083171a6434d8f32825f0e7c72783a922e620e41c18ef706264954437812f114906260088b4a822b48c405c40a186160452043c11d0109020e9d680b8804f379c0504025817e009400891af122e46bc0418087032500968d78927031646bc0c48853004e0e5c01288832046249a0c4d1af0311009637681a50ffe251c0cf89330da60094041844922f620bc9918852834b067c49986d3004a3fca0c9c1930b4d067e6f189468313227c0c441938a4224020c5c917010e3ed44804025825600920c4c12b105d05b65db8bad0d3a2ef20b0cfa31b8e12e47d4411984a60ce412c4105804204640fc810482932ebc37c4009836600220a2c7c3265611e209dc5fd095103d66db80b8817f1924006c12b02c205142ae8073001a126c0b681f90e0649ba006c13b001a05842ae80730dca1b6c4bd88ed10b500360a281f10256052436a80bf0aba01cc36f816d0116108474181f90a8a00344a9851b0d9a12c480e8fc10e06273c0af8811134a255407a8fc300b6127c43d8e5a829305840a2855d00e605240b681f902561c0c3cd416182c204ac0c4879a82c3182c0a2855d00e605840c5812b1c721b941fa86db0a9604746de893b102a161434380d3039a0bf20c5c161028a1574039812b24de38e49868dbc83130514039844c82c305140b0868f0fba058436f8073043a04ac2e44187870e48ec1d892371b7206e410b86fe82c305142ae807322ea1b941fa86db0db2261c2a5811d1b7a04ac28589d4828b01cc36f82690af6157437286db0db215f4465856916261cf444340bf828a04ec2ae8ea7084202fc008849a817f157475383f5017e00440b041498ae22c920a2c6df0c1104ee2c2857107d903d62b889c081bf17942f081c10aba06542a5806f812222d200ac00502560204093806f002a0bf4039811d025602040938145002a037c5ae80f5031e112c1c4931f024b41ec51a40f5800a04740958081024e01bc0398125028a005406f8b3316a615ac01080b90dba0e445398b5d0bee253c22d815d0c7e42845a28e9b1d1646b41fa8a350782409c2f3819307360e642df8cd3033d037e03780b90c8e2ca407a8b4b0ad6037a07ac0b90c8e01bc00281871162148c20e4015800a04740958081024e01bc03980b9028a049401080150276052407a8647072229ac0c488b11172161c36685250846062c3e441898172191c5948b4b01bf062432c80de831306245a540f5823a04ac0408127024a05140398015029204ec0378b3301ea2d4c0d28e8b1bd62d120d2cb5301722ccc36e8b5d0bee04ac04083f50327178c3098553063d03d60378005004222c445c8587039e1b3429284230f92062c5394015800a01bc46a8021002a03d45a588b11172161c0e581cf0d921b3429284230f92065c535818b845622ec1a840f5965215ac07a8e8b031337ac59f40f5800a2ca42b58b5d0836037e9718ad8802b001403780b911aa191c59986dd002a0d5c07a8b53215e15ac0c480df168a106c928930f060103d65b1800500de02e446a8021030e22c445c85870396)) (q (ReplayFast.packedGroup 6 0x6c04680210112116c120824d18322e1c61080411745006e0588031049a116c36886d50de61b5c0738b6d01b218fc5b4814d00e22e0c08581830b26235c5b284d70bb22dec2478b810bde006c87484db16fd0366018824d0482039c5b880b116da036436186c70dea1b4436a86d72816064474380fb01ee2da40a68b830b2617bc075863d08060d42075c6d10d0604445be40e7816200c412680d9048e090422d86f50daa1b5c0738be317ca03f407d8bc1029e2fd40828bdb257e0644017810701d62fca088c6310221041e08381a1007a13ec38c874702c60d8484e8be705224da2082c6d10daa164c36b8e8708b61bcc085818311ae2e3c26b8bed0c1a46ec5f884eb0bdd03f637a8ba7031e051c31f8bc081cf02c437a814b02a2039c0c7863f1749039e058803102ae052c07382470482116c36b80fb17aa2f0c01e84fb0e321c6c3a3872501fa042c0c188d7171a2f343e68bd281fb2f1407386c70dea1b5436b92bf03222efc01781010332058c1b08351213a0b2c5e3829104e503ee37a86d50dae03ea06cc6f50daa1bcc36b8bf7170e03640a88bd703c603ee31f8578806302c401880fb16ee2fac37a86d50de61b5c0a08151036a15e40a440fb8da2310c3618243000203ec61d86310c82044207dc6d10daa12243288c4080631b4462180b1006203f407d82430002041405c81af028904160398c42806302c407e80310d86090c9838cf881fb2fac37a86f316ee05040a88441029102c636180fd0162310c082814502ca189c2278c3b0c82470411d824309e630045bb8c3f06fa30f20b2c0fd01621b440828c4300e6051426c845b017206bc000823b048630045bb8165060a074c61f85d911ba03ac86281d082cb1b4c37a86d10de6005446a8149030a05f49178b9917ba2f2c466814f0e321d1c86b8164835f18c43168c3b09ee31120a2c0db21ba0512082c6c7036206bc1a540b184820f3c05880fd0d8e1d8c6d1810503620d42058c2410d86072c05880310c82113c2c640b183961b4405f83cf049a03f436b86d30dea1b54379843f027612a400885cf0b560cfc37e88571d8647a430384f7041a157405883f521f2235c0dd8b8717ae051c0f141d18da202e436986d70a2e1a5c323808111aa07264138b28809b1b4436a804c837714cc46a414182822f2a06cc14b049a2e1a018c6c301b200c20a2c6c705960d220a0cb7702962faa08bd31f065104566308b87014227ac881847518a5043e2408c4e81ff2dc45be8633171103be18983b10375034e2fc80fe814346bc05f80ef01a6254c0a08433021e29144b883b512e205042198ac7014228440ba88510dee31c405c40a1821e05042198971028a045c0e4811d014207e45638a85071246b40ca896f0122130c8b283f5022902860a08433021e291483d8f97050e28441cb825b01420c8a0e4d3850712051454283250d7e4a6c91d8aaf02ba3f0c5634145828a284491a80d2837b02440ca414581a619c463880b9158e034c4a9897102822144219410f81a6043c50889532435043e0a08433071e11244de814512e2043c5638175861a0c94991907b023a05740fc88510172477c9188671255d043e0878970828b2b1c0a0843301a64eb43b888e3017105060a0802701a505064eb80d2821f452408740cd8bf60332099d45d004d04b600785928253165c0a24105a15e3d12066c6dd046d032e2ea8700816b07e4405406d817e02e202ec0bf235e294a02bcb5113223aa402c4027a35e022c00b859300ae022c013851f002e158402e80cd06321b9a02ec66b00ba0ee438081bd08724dec12093b11121017633585c680af19ac3ca8db907620aec37f8e59100d009e01380570cd64a64464808b002e267405f80b511ce0fac25780da80af009c036800d0195009e473866b25322324013879500ae0172065c073019608f47b9406d802e022c13488e7116619ac94c88c90d2e02d41f983eb01b605041dc870121060d2c2ea8fdf0c4a1c24120824504d6434c0368d8f02521c5415b8370816b008411289431e5d015e1f5817501b5005e21c866b270e005c8b38421092a1e2496240178cd603743558689270e46bc09580b500ae04cc0968105106e3acc00b861c80af072433580dd00ae07440c6405780ae03dc869862483a3022c06e91af0cd64a649c384ad016a0c0c7f841c98cd6037494c86ab0d1246bc095813b016a041608280cc838f3afc9c641bba54e50a20dcc15d247d048e091835c804b009415041ab804a40320cec025085902be01280ae830f009420c4173804a1eba0b7c0251d49059e01288bc825f009428a4123804a1c2a086c0250e7103d6012873081af00943de40d5804a1c42060c0250e6501b664d806c814b40a412081aa80df12cc8bc405b80b602fc0378b45086644d43768b3714ca1bac2bb8af280df02fc03780d3018219b406a9135014a2cd43d886ed14c5029689a86eb025602944e789c901ca4b9c4e140a5a26a1bac37680a514c2295452792e7148d0356336812b1232277c59f80d501ea035c00782fd1036173c09d86b10d12201c07c873681af2b5457a91e9024e472206ac0f501ae035448c85d110ed03d65a1866d15aa04ac4ef866f131a080458b85f90de62ce49738af5001e184c1fa85450d921b3431d827b0919030605f806f01a6030459f80e10d66) (q (ReplayFast.packedGroup 6 0x36402a8b71056a0ba43bb87250efe1eb404c82ab1c56025c47284db1ffa2e245bf86271a25026636b86d30daa43cc25a809881b31b4c13e82810ade2dca060cb8701822e044078b7f09b601c4053805516e20ad407880b30da61b5434f8e2b05d212d43bc881720da0f845be863127e9030603886d30dae09f44578b81014e1b5436b8f7d16ce2e1c34f807328b502ee43782a68167015400d825308b61b4c36a80b301762dec5c091e307c22df42338b86817702cc5c08473170d02ce05980bb189e039c63040bb8166116c07e86d30daa015400d888b200502ce3e7807180aa01c2055c6d50da610bc37980aa814f006c6168b7500aa302ca2a80a70e361c9438c806500361bd461180b3175a05540a88147185e2fa45e4863f067e309416080af186217a41ab925a8167006c36986d50dae3a1c0598b9700721f3404a8c27096a1a4a059c6d50dae006c95e818502122fa40a58bc8814f006c36986d50dae04f461380b309f6233403b8bff172e00ec5d68c23033e3a1c05386928167006c09e8c270da61b54379845b08d210bc61480ab8fee21d2040c05500362e0460a8c2d180a5154147944c80ab08cc00d86d30da21b5c02a8c2d18c2020403980ab01fe02cc1008b5d05c60d5c53540b380360304a2a82330da61b4402a8c61000a116c05580ff09f61c7c3be823d185a1bd436a86f30dae041415788eb022631245db90f7030a2fca055cc3f00ab006c06082330d8e1bd405580d9017609f402a80b306ae23ac1a0837b021e30cc60482851746060c0bf847c821f006c36986d10daa1b5c0398113021e2f245d6814b02fa2fa2087c6d30da21b5c34f8b5d14e64c7c6018ba9077a05f45f140558162041c08786d30da21b5436b80151752061402a813917c604240a58bc2821f01cc36b86d30da2020436a820116ba1a7c1a081130221041e00d8c33181209fc61040bb81b20d5c06c80ab0036030411986d30dea1b4436a86f30dae041c4758341021e020446a8073020a044c15781110d3e02ec5398ba918060ef40c28be28223006c5d68bc9030a052c5f440bb91ba1c843d6803d09021a7c85c80bb125a304a087c01b28aa01946198c0918962f5c01e82b7034e059c6358d13022a317422d84db02dd041e055801b0182515411986f50de60a9c0828c3318123084083845b13d604547508c6b1f023172083c01b04661bd437980ab054e04146198c2105660304604803d21721a74635822f11d64b4a082c6d30da201cc65440d98156006c12c40ab818208cc00d823d184608f462180730f9e079434f80ab04fa03640828297186e2e6415b883281571b443698b5d0daa1bcc36b93cd015630e426b890e820b1b5c36886d3010207e41d8812481b308f4621869f0da201cc36b86d3010207e436886f5246e0492060c0c1047a2dda060c233170e01cc36886d300362dd45c0869f16ba252c36b808101e21bd4379825916de036498f8201055e203c5bf88eb0682136c5bc8b69056e069c06040ff980a08f461f40fb8c8e060207bc07316b903ae3068be281b32dbc3068b7a8163006c0d68b97172209fc5ca408d8da21b542c940718036094a027c8031039010631880b880632ecc3188baa805705445fb401f856a33dc402401b80361b4436a804f003e0284038802b006213dc72480fb16f5007e018801b0056491c00f82c280570104038804f00361b4c36186d10c82001417d808d16fa315412480d90055023600d8071009e028423380b117010106027804080e3013c0384031809e00c4020c24304822dda018c08d00361b4c36886f301d609340188969000a310a018c08d0062006c05086d30da20104002880305f602e432b899280830104075c0eb009e01cc5c340eb811a013c00d86d10de602e407584bf01fd0236361863d011a4702075c04f00361b4c36886d501d50236379801b009e1b4c36886d5048608ec5c48b8716de01cc046887501d710bc3b98b7a811b01cc027801b1fce2dfc36986d10fee40545bd8b730c1a19845ad404f809e006c3798fe7011a03ac43a408d8da61b5400d842f01ed013e00d80a10da21b540278c5908da0232027c6d500360284368848308de165462b40318036028436986c30daa1b5c13e8031006609248f1823b2492115402740fb88ee16545c140f78036028436886d50af61654628847b18c9013e02780f70ede2df207bc46108de2dea018c0fb006202c61268c3e806303ec01880b10036028407b8b8101fb31542378c6081f700c4058827d0036028406c868501ef006c05086d10daa1fdc48e40d980361bcc9c480d91fce03ae3fb84ce81b3093461d824d003602842338c428163006c05086d30daa1bcc5cf80b1173610bc43a84d3173a0f8c234843500a62d92058c01b014211cc5d140318122006c05086d30daa1bcc01880b1005621d421780d901ce043c5bd40e788f611cc5c040d98da61b5400d86f3012200c4058802b10ea10bc05086d1049a30e423b84730b2a317a015c0a10da61b543798c5508e61204626802b16f902c601880910036028436986d10daa1bcc6308c5910ea10bc6298471011b165463240318036028421d803100ea11bc4f54031806201c65c38041849a310a018c0910036028436986d50de611842338c4f170200ae217824f0056014c3ed401b8062006c0108c428063) (ReplayFast.packedGroup 6 0x3a846358c3318c2314c267869d00fd000e37e8001803e00041258003003e002400d86f30d66122c2448001002602fc36986c30da21b5436b864d002a30cc604801d0206041c6898285099e4e245d1401d8006007c004801b0de61acc00986d30da20004361848b0912193400a8c33048a306415a8c5918a60f6c0248c611812116c37a82a7239e344c04c84b718b900260098003017e007c00d86d30dea1b4436a86f30dae00740188009090e30246298531139a2c0c100826912fa01ec2f58d0b01750026009803112ee007400180bf003e006c36986f50da21b5437986d704d2054c2b289cd160601ec604800917ee08040e580bb020500c6632801d80260074000801b0da61b0c36886f30d6600c432080148063091400f401d8026000c05f801f090e007401b801b0de61acc36886d50a6200c45858bff0d3e301201bc01b0de61acc05f8c27189e1a7ca2d40318da61b4436a85310c1a2c0a00ec01b0de61acc36986d1185e00dc6034013800602fc000801f00361b4c36886f30026091400e8c2f180e319401884870d6600de62f8c510d3e18345ae4031982e319436186d118ae1904020401d8026000400e86d7003e1b549f1810b0006001c122801b0912122c0188c53186630246308c1917ae2f8462c804b01e20ad40eb83db09ba1702018c6d50da2164c0008013003e000c00e86d5000e00f401b85ee803b007c0008245000602fc36186f50da21bcc0f18bb90912122c32680310171004e2ae8003003e006c37a86d10daa1bcc36b8013055e15d403d82692676072c058886f0bd5004e36880bf0da61b54009801d007e01145d4860d1289011600f855d0da21b540c28007006e17b4134403f803e1bd436a86f303c606140038bf7029a2f5a009c6f50da21b54379801303c60614328401d803e1b545d88185000e2fb40a68bcc8027007c00082450aba000c05f801b0da61b0c36886d50de6121c3598641032602e42f981850061000e001801f0dea1b5436b80c8800702fc000801f00361bd436886d50de61b5c07c824b207e01f48c4801d00a60abc0018103002602c2001c6f300361bd415786d30da2078c5d48bad1762000c3068285132900f600f8fdd003e070403a801b0da61b0c36886f309121acc326803b802a056a01bc001003e1b1c37d90fa801331a46328c590a9a25da000c6d10daa00042c98c410da21b541344001803e1b4c36a8c3f00020284621847308ce30e4a208c3a8003310c00d8c23187e00ac2ec801f0da61b4434f80090912122c61d8c39016e000411f8c010c1a03da004c021003e1b1c2f985eb01f2100c00482d7069100ce05f8af0803f007c015c01b289d008e34e8c60803f008c02280a7003e00cc01b869f005500de0a88bf28067007c0118045014e1b5436b807100662fcc5db8f7d0212052c5e940338dea1b5437986d70d3e2fdc0f18f7d0212052c5eb401f80a2011405980a700aa00cc60a801f176e00dc0c28c0503be2e7a00fc01f00661b4c368801518c1007e02a8033182a014402280b3014e189c0408037003e2eda01bc01b28aa1b4c36a819f030a09f402f8b9e8067008c02280b30142029c02a801b0d861bd436a86f30dae1a7c01b86270c7a1904227804d04a6306400f81e31cd607340568032803f00ec00f4037814e008c34e869f00a2006c02294550166015437a86f3183231ac01b8719119a01dc5d1803b030a078a01bc2b500ca00dc63484df015e035c62581a9067e2f5a01bd0550df6438461082d31a0100ce36386d50dae3df408490828047006c02a8257014e015405980450066008c01b4039817e29ca011c023017e1b4436b815f28b60ca201bc01b28aa2f9401b80770e3e1df43b28c0f067e052c5e240378da61b5436b8037007600fc01c803d175630445c98bfb0272060c0cf861121f100ce00d805504a6014402a86d30daa00cc60c806904fa067c039945b175501a602a80331832006c0229455016601cca2d8bab030a2e4c02fc0391eca2332019c01b008a515405980a7056a00cc174811b0ef100ce05382b500a21b4436b815f008a02cc36986d50d8a09f401988af00be00840398b0b034a516c5db892d016e2ecc034865d19b608a2034c6270c5a31bc5de405f8da61b5c13e88af00661b440af81f90dea1b5437986c500be507c5808931034a049c0f1405f8da21b5c0af86d316ba017c00f803b23fd017e36986d11d5a2d72028c01b00aa095a022c0c116ce025c02f8b7b014e01545b882b500d22e0407880b30daa1b5c7438045170a03645c484e100a212d425b84bd16fe2d949e384eb257a06142cc8b6b020204246498ce081b3025c36a86d101b225ac5c140d981662e0402a8b7100d2029c15a805f16f6025c0608b670daa01145c28b7700361b4c36882530b26067c2ec85e904fa2db439f86fb16f101465bb80c116ce025c053805516e20ad45c080f101661b4c36a8e2b0a2609f43d4819f20fa16f45b7404589be061c5b6818516ca12f402280508183025c05f945a812f029c04b8b808133075c03486d50dae02644df812102450266093811f0355017e5c080a700be025e34f8b8680bf029c038805f01822d9406c805516e20ad45c080f10da61b5417487770e4a02641048097096a12e487c886316fd025e37a801b0de603040598b81014e03c40388b6500be)))) (q (q (ReplayFast.packedGroup 6 0x624038813f229d01ce006929b145e04ac03089ec801b06244ca807514d6003496e8b5c801b4a6c5178189001a17542e9893508bd017e1cb812b13da4a6c517807514d60c341df907b078207041b4856d04fe0e544ca402f872a017c01787dd00fd00be2c380a11652148401f8add005e00f45ae850715ba16645ad84911f8606e4260402f95ba02842cc8935014600bc11180910fba2d7424887d4805f00bc278405f926a017c2a3807300620d3403e81a280bf047403f803d00bd01fe03480c7145d01f613882090559019609589ed03922c0a006c07500ca29ac1b0812b13da2ca40068ad080ef1fcc5814075926a0e42039c523263a229a038c52300e215748a785b90602125c3e083f50a9201a608e813500d101c62918547278a0474034cff913d9019e1cb8add132a29ac63b81c10dfe19e495985090a0e2d2c0c480a1001e17ca032cb03025624b44f6405f9ff228ba02dc5bb0ad6409c4a6838f14d5015665d8700801b15740068a2f1ff2047474d88a70b76004a029c0bf161501468d780bf14bd013e00880128003000413d404d80022282025c00106a901260008fcc808b00040cb404180020fba01fc00119a900f600092228077000437c403780021b3a018c0bf083600dc9c983910836473c20d803727261bac0f88031007e204c009812b007a2674096854502d20d34364811d045607dc0fc8329007500fe0968210806300dc20d90332726148c44787ef0062160c11783b706a2103c3df403d800200dc49e403b93b603944d685bb205500de09586eb0cea19b40f880bf006e00ec8868391007a255c072815f25ba26b201ed10d0722486c08e8ff9146a01644fe92dd12b500ee01b811d02561bac05f8671007627b45ad83251ff21af46838a2e807702fc3758037023a04ac33a81f10cda19c401d812b007a388c020803f01c901061928ff904021af44cc8d0712b500fe00986f70256276c4ab879b214217e42028d07135a26847cb836301c500f637b812b0652255c3cd88310bf2101468389ad13e63ec201dc11702bd00de37581f1017e106c2a58e8b025900c622081430a4e1522012c001240e07a2011c64f0141004e8d78012803f08cca14401b8e4a03d2009c0bf00b6008c00f8b3f168a195400d8ad507f6004a011d45d243604ac4ef801f037e2cfa00fc01f13ae2d145a1801b15aa016c28381790105007e5a1898d2436289c0138b45003e299c00d8ad500b6141c00e92bb249d007e1c7812b13be263490d8a27004e2d140ba8b428037006c011801f1689008e09589df144e016c0118b3f0caa00944c6802b03f244dc5a1402b810e3fe2012c05b00462cfc32a812b06be277a011c0231672038402d895304621d2c4c68fb714cd008e0008a2701c2246466a898d00462d1401284270ce21d2c1d1862314ce07e40e740258002289c0118b45025633544c689df00b62cfc32a91c51685008e000812b19aa26344ef808b02b1007e000812b13be4bc41688a27131a0c340138130803b214405c401b80021f4200bc5070141004e8ba8b428013275c00b4007a5761bfa001c7870003001c00480030aba1bd436886d50dae39ac2468001089e00c4328858d04d1000600480030aba001c36a8001091a1b5c74386d111f609a2000c01f000e000400d86d10daa1bcc357800312d605b4a1d855d04d217ac685807b00121b4c24684f501b600c400a8c6b004630ca004c01f000e000424391c100361bcc35680030da21b544b58569009e09140c58c42800f001c000801f0d86004c00482450c79004e000801b0de61abc05080030da61b448e0800518b2119463040078142000c0038c3b08d6310a003c0a1000602ac61c84771885000e000801b0de61ab40018001003e1b4c36186d10daa004c00e8c65000e31045dc82450c7a005200ec01f004a092c00e40258002007c24491c10da61bd436886d50de6310c00a80070291007600f84890916116c0008025003a31aa012c001003e12248e0848b00361b4c36886d5002a0914003804f02da2ea48788bb0803b007c62c8c53181209140f58c1880271b4436a85950002007c36986c30da20072001c001003e1b4c36186d10026000c015801d98ca001431e82451881000e000801b0de61ab4009800118ce1b44632801d0006004c0128bf50366007c07c86d118ca008403a86d309ea036c01d803180021b0c9d440258002004c633801b185e319434d845b17aa019c15c801f033600c42438c5118be13840b984bd004a2e82018cc650002319c368801d98ae470402040138006000400f80132382007422d848b011a17642f4803f007a011434d8031006e2fb2022c01b0da230a4020c0730c5602e2018c03d003e00c45e58bcf17a6091405b8bc480631b440398031017218ac626403f8002006c6358bd71866318462c8bf700ce066c15c842b01e213743d6810c807b000400f801b186a318c5ec8c4517f2316c07884dd03360914a028c1a806f007c5f98bef17d613741ed862b049603ac32d403180ce1a6c15c801f0dea1b54076819b033a3154270802502ed007600091c100361bcc356801f0da61b4436a80a1000a31ac5eb8c3318c2316415c84e100ce1a74078845d18a610bc7ee84b517ee066c2c7812e8027007c36886d509121652004c0ab0142000400d86f30d5e1b4c36886d5000a) (ReplayFast.packedGroup 6 0x4009803d004201b401581330006517400c801101024b4435f87c7001e311c3eb4011807a04cc001945d001200443e3800e8023004401581330006517400c80010026452404a849f1f6a03aa00cc001002604aca2e803d020e04cc0158003004201b42fd80090cca370433c849f0152003a004c133235e0bec0048029004a0c1c00c4025800600ac095803d0022030404d800b020e418465c800e803300f40138003005600440008013004a0574016805900fa031c93f85bb001e19b400c402da292019485080948053002400080f7007a0bec01380030056004c09d9299225619b42dc8fcb001d009600080f7007a00ac008801309c64a6435583310cf21c0402a85b9001e006412e809910c2018a00cc10300c601f2007c12b12e6020c8a480b280130bec004803d235e009c09580010022093410987a3001e01e43c64009a35e00840088009000200840078737137644aa004c129014100063d98019221a00b4061800910fa00643ee803d235e000c010806d0032443401687c702561f14291804b00224f5c00080f301f201ec050864b0a4606541e385972442363c4b9921502c1000608c8253000200dc11583e7041900663d98019005200b4061887d0d6200648d78029005a1bdc008812b0b26009407980f90ae900b63d988c900d100a6335866f007a46bc013c12b0006023403b914901c100663d986b30032009c2ea887c804f1ecc359801909de1c0200cc92f004e1acc35587b3004200640168089011e11642698437041a090c014939122a61b3437d84fc807b00f490d402580421a3439b879f0141008634891af05b640e41cb802107520efc0654021804201bc39e887c804301bc8bc8021004a174c43e4025804201bc43e92fd22f24bcc95b866f20724e9c05082db072e16e4008812b09ea02f418280a5002600ac0858003093e03148f092590a0a00cc0608065004a080476540218d121aac010812b0cde19ac052802b0006039c89b401189da51748d7808b0006004409580b312e6033c8a48082819f5174464838104c6229412093d68023004400991af0056127c06780f706b646bc00880130056127c045853b0005033e0088013235e022c00180cf0cf20fdc01540cfa35e022c0018011002612d409586ab0cde00ac2fc80ef103616e47e5851b0d7e1484067832700c903be35591af0116000c05083fb0dfa16e437f84b50022247c41280130056127c33786f701de3d4c7248f59014246bc337808b000604ac1d888c1021e110c03640efa35e00ac00880130116000c09580ef21d6043e06080c722920192086c0b3040225ca085c3bf015d02de05b80b3125a02aa062c0c521d602aa05fc1710025000e05f800280af02fc02b4109817e05d2067c0bf019d003e05f800e820f02fc4f94105817e4c7a081c0bf072503fe05f813681fb02fc1e440f7817e47a207ac0bf1a8903b605f8b5881d702fc3a240e7817e388a071c0bf118d038605f883081bf02fc41540db817e248a06cc0bf1251035e05f890281ab02fc47040d1817e2542065c0bf1109032605f8b32818f02fc51140c5817e2c82060c0bf13b502ee05f89fc817302fc53440b7817e2b32059c0bf138902c605f8ad2815f02fc52540ad817e2b92055c0bf15ad029e05f88c4814702fc4d6409f817e268204dc0bf1399026605f897c812f02fc4cd4095817e2642046c0bf1001021e05f8b52810702fc5094081817e256a03fc0bf146901f605f8a1680ef02fc42a4065817e2622024c0bf12ad00ae05f812b0f3601fc519830d00920194538802b00fa000c968899905a21f745718b09166220fc830402b817e00ac4cc806514e204ac3cd807f14660c34191820100fa000a015c0bf009201945388b5102561e6c03f8a33061a0c8c03b81f9161201f4015800301022b8a03bc0bf16620e545b1804900ca29c45a8812b0f3601fc519830d00ee0c8c192839703f204740158ae30a12037c2dc85bb0e0a004c068885e80cb02fc4a48390809302fc041808714e21d2c0248065002201fc0468605101a17441c2855901363bea046c0bf010e0ea4538408780fa020e05f807f146604ac3cd8065133245240014065817e0044009812b0f3601fc519830d129201944a980030d0e2cc40db80b881034b9c598407d80fe254c05f8a3300fa2d444cc802725ba2d8a03ec0bf02561e6c00889530116004c4cc8b6305c63e5c7fc8397023a31dc03e81c102ba0d94921818c80ff4a6c0098389247605741d8807d817e1c043e98b3080ef02fc5198b631f2e0f044cc81c1072a15b203ad347002501ce291801280e31d7406a401b80360252034c3310196036a033ce8b0025019606180c480bf16bc009405b98fe004a017c2df191d00763868b13073e0044343858d00d100361fc80a080070074517921b001a004c03a8a6b00062d2c0e192d71651000e00e8a2f001a004c09589ed000600bc248929100ed00760068013025627b402d801d005e019200ec05f16ba016c032899506c2003449a8b5b073e019c00e870d0d0e0734034c09f160a2c52033c07514d626541718067077d017e006801300b62ca4290893516b615fc1cf88c9104a16e406d8fcb02f62b7202dc12b13da00340098b4b22262c0c594806900b50036006805f0e010036006807128ba2d72038c07315ba16e494d8a2f0022)) (q (ReplayFast.packedGroup 6 0x1c004893901aa0e42009c0130011003e004800f0027035c1c8400f801e038c1c88008801f003c004838f0ad6176400380010256002c7fc907b023a007c4a683f500c6165c21080030026206408240138a124b8c26281c10379002e007856b00120004095815f18e6453a004c015001e002c0048013000e00647fc811d004a14240288e450aba152c1fa8016803300540078013001604ac01280c0802b003c00580090026001c0958073002a125c02f85b9229e157402a811d0ad63fe406040158012003c00580130256001c03985090f820fd40338545023a15747228ff90145002e004800f0bb2000400580fd015e04ac0598007016200f465980732442004c00a82e312e60e542f381c1077a15b200ac015001e0024058800b007a176400080fd00260064036932b0086165c7cd401983f21a9c209808a8017001c09580b3061a0c8c00c800302560434003800f001202cc00583f501620e542b58f49003f253403340198012038c210801503f20a5200ac007025641ec059400b8006003c00980af016200ac2b5928722ea1a7c72240098012003c2ec812b016d0026005800f002614240038009061a0c9408e801f002a00cc850834702ba070400c4015800e003c004907b03f2002c00985090029007e003800f001241ec0fc800b0026142402e801580564b2c24f83f507fe459404780028017001c004800f0016017483d81f900a24b9c2af80148017003c00985d9001616e4134914e8033003c009844b01260262005c00f002614240038009061a0c9408e800b02ba00b424b8dd5012206340e081fb0781002e003800f0012004c0fd90da801304ac00785d90166028c04d8009001614740604009801204ac00c800e801304ac059849700f2002200bd2cb0055002600785d90256028c05980090016146c02f4013801e17640958007000202b40af830d064607e40098053019233c48308015a00e000c1fa92310056033403640138026003c095800102be001c1868325023a00e402a80150b7221a200ac013025600040af8007061a0c9408e806700e6016c02f815d24a2436c2798f2a8027003c2ec8016801f00040098015012e021c027812b02be001c00f802b024e014c08e80c90a420c340689149001e000c03688c3038d007e0008013000e04ac7fc815e802b000400980070256057c7fc80010026021c0158953000617e4095815f015a034408e801f024e014c34380150c1e0fd445c82be802700a440c80290056001c00989530006008c01780510056254c001804f0a42008c027849f188e411a017c04f093e04ac8238679252e0e5c37e85b921d603041ca8320804702bc003812b016641ec7fc820303fa0474017801f000e029c09580b301c6013c343806d01f619ec6db91651aae1a8c1ee84a101e2115c86d83970e021f4c058401f839a0272009c12b000e00a413e802b01ca02ac06d80d91ff241ec02381f9003e004c001867323be01b4939802300ae4592009c01f02560394003907b1ff202ac01580010bf203d407d860d00b2004c49c806a8027047406c807300aa019c2428411084608b400980bf0069016624f86632595007e09580e5000e41ec0fc8ff9008e047406c80ab005200ac000801f22ea034c1fa80ff27820afc33c806d00ce03142dc82330e7a1c1417c8330803f07e406c80db015609f4001867323be01b433d927322ca007c02bc265093a087c102810100e100a6015800706c204ac02c806901ca02e404a802905c6000c02b81f904c249cc084821b00d901a6015804f00d202344b9849f22ca01b40328fb30b72219a034c069009e00ac0038261211a4d741cb92971f8a199c05380af09420e644788c7703fe41ca034c12b0146013c01580b3093e001c1b081070092199c7368f9680b301bc06c8390805303948a48094803f03f401186a0800f01ec0034017800202b403c8068800f001c03b8390800f007c000800700fe020402c92dd0175001e095809f0106007c040800100fe01bc05d8f97072e31dc06381c1000e0bf4413807c800f005c003401f803e020c40c8001005602ec014805900fe14240fd90228053000403f804f093e459403693ad0006411c33c86fd0a56031a012c56b05cd007e1c39237076209bc01283b1070e007a009c029253a004a047d23100d9022e01b80028097025c0258094802300041008010811317dc3098db7020901d68a48096801f1b742fd86c0801b01241b08011001a01b4070801c801b0d840af802b020e49ca005c00d013612d4000800902be003c03a800b206a000c04480491f2e41e4959408981c2087a006c09b12120034299400f81ca003c0af407ba43609b412d83b100f6000c01593350dfd01ee1c4877480f3127c015406f86ae44bc3ac4069810e3ed40644063823a015603985468013013c072800102be16e4004404b8a1a0282021c443014100f62b380a0806f195405040138b62004a016c5b3002500a62da8012804b00046804021800220b200dc00111bd00667da80c08023004433c8e4f0022057c015867f0cfa09f4083809f01ca12d406f80a305c60a1c14480431f2e31dc1cd81c50035004613e81070056057c04f80e525aa000c0088f2900da099c72985b90142242481b4011a5aa000c01880a10a1a1a849209270801f142405940098016453a000d1af0012) (q (ReplayFast.packedGroup 4 0x125c9478fb2800b0b8c0018009084e19c426a8091016a0a32001c007007e000c00880010012001c0188005001e002c009835f0101004e001812b0002003c008806d0016004c36e830d0bee00240448b550d81004e06493bd00c9004600780010256000c006801100a2030406380c90026019443f802a8027031c003812b00c20302008c011007e001a008c00f0012001c01880010006002c01580110026471404a804b007a32cc004807324420fd48ba401381da00dc03a4011801e001c013801c8017001c000812b0016027a007c00f00420c4c1d8804d0035003e189823307620d4407483ad0dfe1fd4022400d8012003c00380412482486c000800700120104095803100060044076803700ea0032008c12b000e010400880e70721004600191370055003e12f806f0012001c0188597078e05ac1ab89b68013001c03d812b001e002404f400f8002003c33a80090015003e000800900160e5401d400b82560032004c0090066001c01f921b1272031a004c00700020024005882700d6014c4a9874b01324b7402e400b8006209c0048007025601ec03e8ff920f604740fc8011010a0262004c007001200fc90d84170006209c04c914900f900269b58001104e014c0e0800700de017401f8c770131001e0958013000e002c0594007801e) (ReplayFast.packedGroup 2 0x235e000c4a9812b000600340008007000a02ba003c4b5000d0006003800100060024039939b0062165c000804e800b0374004400180f600040408049000a001a000c00700160004002c30d00060024192889520f500060638001000e01fc7cb8397000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33750 : (runProg 6 (evenMask 217) (s33750,get4 s33750 0) p33750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3433 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,Z5522,Z882,Z882⟩,⟨Z1730,(R Z6362 u28 28),Z1730,Z1730⟩,⟨(R u121 Z2541 121),(R Z7147 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4462,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5659 u117 117),Z1079,Z1079⟩,⟨Z1837,Z6730,Z1837,Z1837⟩,⟨Z2832,(R Z7383 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z387,(R Z4615 u107 107),Z387,Z387⟩,⟨Z1224,Z5776,Z1224,Z1224⟩,⟨Z2036,Z6832,Z2036,Z2036⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7634,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z5278 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1499 u125 125),(R Z6010 u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2260 12),Z6926,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3608,Z7784,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4296,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R Z5556 u107 107),Z915,Z915⟩,⟨Z1752,(R Z6486 u116 116),Z1752,Z1752⟩,⟨(R Z2610 u116 116),Z7196,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z289,(R Z4500 u117 117),Z289,Z289⟩,⟨Z1119,(R Z5677 u107 107),Z1119,Z1119⟩,⟨Z1885,Z6757,Z1885,Z1885⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7455,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z444 12),Z4662,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5800 u107 107),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u57 Z2095 57),Z6852,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R Z7671 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z5338,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6086,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6978,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R Z7833 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4386 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z5593,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,(R Z6554 u28 28),Z1771,Z1771⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7253 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4543,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5699,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6782,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7518,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u91 Z531 91),Z4704,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1375 91),Z5830,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2171,Z6873,Z2171,Z2171⟩,⟨Z3427,Z7712,Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z5364 u107 107),Z758,Z758⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6174,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2412,Z7024,Z2412,Z2412⟩,Z3823⟩⟩,⟨⟨⟨Z87,Z4428,Z87,Z87⟩,⟨Z1032,Z5625,Z1032,Z1032⟩,⟨Z1821,(R (R Z6682 u104 104) u116 116),Z1821,Z1821⟩,⟨Z2735,Z7301,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,Z5745,Z1196,Z1196⟩,⟨(R u7 Z1987 7),Z6806,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3079,(R Z7588 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z618,Z5242,Z618,Z618⟩,⟨Z1447,Z5866,Z1447,Z1447⟩,⟨Z2244,Z6893,Z2244,Z2244⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),Z5397,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R Z6286 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7080 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4266,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z5526,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1735,(R Z6394 u116 116),Z1735,Z1735⟩,⟨(R Z2556 u117 117),(R Z7156 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4476,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5664,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1853,Z6742,Z1853,Z1853⟩,⟨(R u127 Z2856 127),Z7399,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R Z5784 u117 117),Z1232,Z1232⟩,⟨Z2044,(R Z6837 u116 116),Z2044,Z2044⟩,⟨Z3318,Z7639,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z692 78),(R Z5283 u107 107),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6026,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2280,Z6942,Z2280,Z2280⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5566,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1756,Z6506,Z1756,Z1756⟩,⟨Z2618,Z7209,Z2618,Z2618⟩⟩,⟨⟨Z296,Z4504,Z296,Z296⟩,⟨Z1125,Z5682,Z1125,Z1125⟩,⟨Z1902,Z6761,Z1902,Z1902⟩,⟨Z2908,Z7476,Z2908,Z2908⟩⟩,⟨⟨(R Z465 u14 14),Z4668,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5805 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6859,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7675,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z5346,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z6114,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2332,Z6988,Z2332,Z2332⟩,⟨Z3691,(R (R Z7844 u104 104) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4400,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z5603,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1790,(R Z6582 u104 104),Z1790,Z1790⟩,⟨Z2668,Z7266,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5705,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z6787,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7533,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4716 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5839 u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2187 u110 110),(R Z6879 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3443,Z7720,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z787 78),Z5374,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1638,Z6190,Z1638,Z1638⟩,⟨(R Z2426 u63 63),(R Z7034 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4438,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5636,Z1046,Z1046⟩,⟨Z1825,(R Z6702 u116 116),Z1825,Z1825⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7326,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4596 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5755 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6813 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7592 u28 28) u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z625,Z5250,Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5962,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2248,Z6897,Z2248,Z2248⟩,⟨Z3506,(R (R Z7757 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),Z5403,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R Z7105 u116 116),Z2487,Z2487⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4277 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5530,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1740,Z6418,Z1740,Z1740⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7162,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4486,Z247,Z247⟩,⟨Z1105,(R Z5668 u117 117),Z1105,Z1105⟩,⟨(R Z1868 u116 116),(R Z6746 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 Z2868 127),Z7417,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4635 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5791 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,(R Z6842 u28 28),Z2052,Z2052⟩,⟨Z3325,(R Z7646 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5296,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 Z1544 126),Z6046,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6961 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3641,(R (R Z7810 u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5579,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1760,Z6522,Z1760,Z1760⟩,⟨Z2623,Z7223,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z306 7),Z4516,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5687,Z1129,Z1129⟩,⟨(R Z1922 u117 117),Z6767,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7495,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z483 78),Z4684,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1337,(R (R Z5812 u107 107) u117 117),Z1337,Z1337⟩,⟨Z2151,Z6865,Z2151,Z2151⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z5353,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z6138,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6997 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4414,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5612,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1813 u107 107),Z6614,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2674,Z7274,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z328 71),Z4564,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5722 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6791 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7567,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4724,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5848 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,⟨Z3449,(R (R Z7739 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z804,(R Z5383 u107 107),Z804,Z804⟩,⟨(R Z1654 u128 128),Z6210,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 Z2437 127),Z7049,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4448,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5648 u117 117),Z1054,Z1054⟩,⟨Z1829,Z6717,Z1829,Z1829⟩,⟨(R u126 Z2815 126),(R Z7338 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4603 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R Z5759 u107 107),Z1212,Z1212⟩,⟨(R u71 Z2018 71),Z6818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7596 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z5256,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1475,Z5978,Z1475,Z1475⟩,⟨(R u12 Z2252 12),(R Z6907 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3522,(R (R Z7762 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),Z5410,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7130 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4288,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R Z5551 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R Z6442 u116 116),Z1746,Z1746⟩,⟨Z2596,Z7188,Z2596,Z2596⟩⟩,⟨⟨(R Z271 u14 14),Z4492,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1109,(R Z5673 u107 107),Z1109,Z1109⟩,⟨Z1873,Z6752,Z1873,Z1873⟩,⟨Z2884,(R Z7445 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5796 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,(R (R Z6846 u28 28) u116 116),Z2056,Z2056⟩,⟨Z3351,Z7660,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z5308 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,(R Z6062 u28 28),Z1555,Z1555⟩,⟨Z2295,Z6974,Z2295,Z2295⟩,⟨Z3647,(R Z7821 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4376,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z961 91),Z5588,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1764,(R Z6538 u28 28),Z1764,Z1764⟩,⟨Z2658,Z7244,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5694 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z6772,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7507 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4696 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1369 91),Z5821,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6869 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z5358,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z6154,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2401,Z7016,Z2401,Z2401⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4423,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5620 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1817 u107 107),(R Z6646 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2683,Z7280,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5738,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z6802,Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7577,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),Z5223,(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨(R u91 Z1427 91),(R Z5857 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2210 u171 171),Z6889,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3489,(R Z7748 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),(R Z5387 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6230,Z1659,Z1659⟩,⟨Z2454,(R Z7072 u28 28),Z2454,Z2454⟩,Z4200⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4455 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u117 117),Z5655,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1833,Z6725,Z1833,Z1833⟩,⟨Z2825,(R Z7356 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R Z4610 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),Z5769,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2023 71),Z6823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7620,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z644,Z5270,Z644,Z644⟩,⟨(R Z1495 u125 125),Z5994,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2256,Z6917,Z2256,Z2256⟩,⟨Z3547,Z7770,Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z5512 u107 107),Z864,Z864⟩,⟨Z1723,Z6346,Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R Z7134 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4260,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R Z5523 u107 107),Z884,Z884⟩,⟨Z1731,Z6366,Z1731,Z1731⟩,⟨(R u121 Z2542 121),(R Z7150 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4463,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5660,Z1082,Z1082⟩,⟨Z1838,Z6737,Z1838,Z1838⟩,⟨Z2848,Z7384,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R Z4616 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),Z5777,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2038,Z6833,Z2038,Z2038⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7636,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5279 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1530 126),Z6014,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u12 Z2261 12),Z6931,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3609,(R Z7785 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4299 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5557 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1753,(R Z6494 u28 28),Z1753,Z1753⟩,⟨Z2611,Z7198,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z290 78),Z4501,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1121,(R Z5678 u107 107),Z1121,Z1121⟩,⟨Z1893,Z6758,Z1893,Z1893⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7457,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z450,Z4665,Z450,Z450⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5802 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),Z6856,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7672,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z5340,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1580 91),(R Z6094 u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6980 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3670,(R Z7838 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5595,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,(R (R Z6562 u28 28) u116 116),Z1773,Z1773⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7255 u28 28) u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z4544,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6783 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R Z7525 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4711 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1378 91),(R Z5833 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2177,(R Z6874 u104 104),Z2177,Z2177⟩,⟨Z3428,Z7717,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z777 12),Z5365,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6178,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2422 u63 63),(R Z7025 u116 116),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3824⟩⟩,⟨⟨⟨Z88,Z4430,Z88,Z88⟩,⟨Z1038,Z5626,Z1038,Z1038⟩,⟨Z1822,(R Z6686 u104 104),Z1822,Z1822⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7308,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4590 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R Z5748 u117 117),Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7589 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z620 u14 14),Z5245,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1459,(R Z5869 u117 117),Z1459,Z1459⟩,⟨Z2245,Z6894,Z2245,Z2245⟩,⟨Z3501,(R (R Z7754 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),Z5398,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7089,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4268,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z5527,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1736,Z6406,Z1736,Z1736⟩,⟨Z2560,(R Z7158 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5665,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1859,(R Z6743 u104 104),Z1859,Z1859⟩,⟨Z2857,Z7405,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5786,Z1235,Z1235⟩,⟨Z2046,Z6838,Z2046,Z2046⟩,⟨Z3319,Z7640,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z695 78),Z5287,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1539 126),Z6030,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2282,Z6947,Z2282,Z2282⟩,⟨Z3632,(R Z7801 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4305,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5567,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1757,Z6510,Z1757,Z1757⟩,⟨Z2619,Z7211,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),Z4505,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R Z5683 u117 117),Z1126,Z1126⟩,⟨Z1919,(R Z6762 u116 116),Z1919,Z1919⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7477 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4675,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R Z5808 u107 107),Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z6861 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z7676 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z5347,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1588 127),Z6118,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2334,Z6991,Z2334,Z2334⟩,⟨Z3692,(R (R Z7846 u104 104) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4403,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z5606,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R Z6594 u116 116),Z1791,Z1791⟩,⟨Z2669,(R Z7270 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),(R Z4556 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5714,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1960,(R Z6788 u104 104),Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R Z7552 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4721,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5841,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2188 u110 110),Z6880,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3445,(R Z7721 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z788 78),Z5375,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1640,(R Z6194 u28 28),Z1640,Z1640⟩,⟨(R Z2427 u63 63),Z7042,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4440,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,Z5641,Z1047,Z1047⟩,⟨Z1826,(R Z6710 u116 116),Z1826,Z1826⟩,⟨(R u126 Z2809 126),Z7335,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4598 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R Z5756 u107 107),Z1206,Z1206⟩,⟨(R u7 Z1996 7),Z6814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7593 u28 28),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z628 78),Z5251,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5966,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2249 12),Z6898,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3517,(R Z7758 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),Z5405,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z6310 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7112,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4278 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5540,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1741,Z6422,Z1741,Z1741⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7165 u104 104) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z268 u14 14),Z4489,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1106,Z5669,Z1106,Z1106⟩,⟨(R (R Z1869 u104 104) u116 116),Z6749,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2869 127),Z7428,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4640,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5792 u107 107) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2053,(R (R Z6843 u28 28) u104 104),Z2053,Z2053⟩,⟨Z3326,(R Z7648 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5298,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6050,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6965,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3642,(R Z7813 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4370,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5582 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1761,(R Z6526 u116 116),Z1761,Z1761⟩,⟨Z2632,Z7227,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),(R Z4518 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5690,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1923 u117 117),Z6768,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7502 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z484 78),Z4687,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1338,(R Z5814 u107 107),Z1338,Z1338⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6866,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3385,(R (R Z7692 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z5354 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1594 127),Z6142,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4415,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5615,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1814,(R Z6622 u116 116),Z1814,Z1814⟩,⟨Z2677,(R Z7276 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z4567,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5723 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6794,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z559 12),Z5196,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1421 91),Z5850,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2202,Z6886,Z2202,Z2202⟩,⟨Z3469,(R Z7742 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z809 u76 76),(R Z5384 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1655 u128 128),(R Z6214 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u127 Z2441 127),(R Z7051 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z5650,Z1070,Z1070⟩,⟨Z1830,Z6719,Z1830,Z1830⟩,⟨(R u126 Z2816 126),(R Z7341 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4604 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),Z5765,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2019 71),(R Z6819 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z7599,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5259 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,Z5982,Z1484,Z1484⟩,⟨Z2253,Z6911,Z2253,Z2253⟩,⟨Z3524,(R (R Z7764 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R Z5413 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6330 u104 104),Z1706,Z1706⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7131 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5552 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1749,Z6446,Z1749,Z1749⟩,⟨Z2605,Z7191,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z284 78),Z4494,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1112,(R Z5674 u107 107),Z1112,Z1112⟩,⟨Z1876,Z6753,Z1876,Z1876⟩,⟨Z2885,(R Z7447 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z436,Z4651,Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5797 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,⟨Z3352,Z7661,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1556,Z6070,Z1556,Z1556⟩,⟨Z2308,Z6975,Z2308,Z2308⟩,⟨Z3649,(R Z7823 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R Z5589 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,(R Z6542 u28 28),Z1765,Z1765⟩,⟨(R (R Z2660 u116 116) u123 123),Z7247,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z4535,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5695,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z6773,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7508,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨(R u91 Z1370 91),Z5823,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6870,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z7698,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),Z5360,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z6162 u116 116),Z1606,Z1606⟩,⟨Z2402,(R Z7020 u116 116),Z2402,Z2402⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5621 u107 107) u117 117),Z1023,Z1023⟩,⟨Z1818,Z6650,Z1818,Z1818⟩,⟨(R Z2689 u20 20),(R Z7281 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4576 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z5740,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6803,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7578 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z5233,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5858 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2212 u171 171),Z6890,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3491,(R (R Z7749 u28 28) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z819 1),(R Z5388 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z6234,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7076,Z2459,Z2459⟩,Z4202⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4456 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1075 u117 117),Z5656,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1834,Z6727,Z1834,Z1834⟩,⟨Z2826,(R Z7358 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R Z4611 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),Z5771,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2031,Z6826,Z2031,Z2031⟩,⟨(R u127 Z3257 127),(R Z7621 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z651,Z5272,Z651,Z651⟩,⟨(R Z1496 u125 125),Z5998,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u12 Z2257 12),Z6919,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3548,Z7776,Z3548,Z3548⟩⟩,⟨⟨Z869,Z5516,Z869,Z869⟩,⟨Z1724,Z6350,Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4262,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z5524,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1732,(R Z6382 u104 104),Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z7152,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4464,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5661,Z1088,Z1088⟩,⟨Z1846,(R Z6738 u28 28),Z1846,Z1846⟩,⟨(R Z2849 u63 63),Z7385,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4625,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),Z5780,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2041,Z6835,Z2041,Z2041⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7637,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5280 u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1533 126),Z6018,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u12 Z2262 12),Z6934,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3610,Z7786,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4300 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5560,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1754,Z6498,Z1754,Z1754⟩,⟨(R Z2612 u116 116),Z7199,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4502,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1123,Z5680,Z1123,Z1123⟩,⟨Z1898,(R Z6759 u104 104),Z1898,Z1898⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7470,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z454 12),Z4666,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5803 u107 107) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z6857,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7673 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z5343 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1583 127),Z6102,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6981,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3689,Z7839,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4396,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z5596,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,(R Z6566 u28 28),Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z7259,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z4545,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5702 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6784,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),(R Z7527 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4712 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1379 91),Z5835,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2183 u110 110),(R Z6875 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3430,(R Z7718 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z778,Z5371,Z778,Z778⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6182,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2423,Z7026,Z2423,Z2423⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4432,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z5629,Z1041,Z1041⟩,⟨Z1823,(R Z6694 u116 116),Z1823,Z1823⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7314,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4592 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,Z5750,Z1202,Z1202⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7590 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z621 u14 14),Z5248,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1461,Z5954,Z1461,Z1461⟩,⟨(R u12 Z2246 12),Z6895,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3503,(R Z7755 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),Z5400,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z6298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7097 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4271,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R Z5528 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1738,(R Z6410 u28 28),Z1738,Z1738⟩,⟨Z2576,Z7159,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5666,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6744,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2859 127),Z7407,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5789 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,(R Z6840 u28 28),Z2047,Z2047⟩,⟨Z3322,(R Z7641 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5290,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 Z1541 126),Z6034,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2285,Z6953,Z2285,Z2285⟩,⟨Z3633,(R Z7806 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z947 84),Z5570,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1758,(R Z6514 u104 104),Z1758,Z1758⟩,⟨Z2620,(R Z7217 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z4506,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,Z5684,Z1127,Z1127⟩,⟨(R Z1920 u117 117),Z6765,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7478,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4679 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1328,(R Z5809 u107 107),Z1328,Z1328⟩,⟨(R Z2131 u107 107),Z6863,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,Z7677,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),Z5350,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1589 127),Z6126,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2336,(R Z6995 u28 28),Z2336,Z2336⟩,⟨Z3696,(R Z7851 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4404,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z5608 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1794,Z6602,Z1794,Z1794⟩,⟨Z2671,Z7272,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),Z4560,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z6789,Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z7555 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4722,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5844,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2194,(R Z6881 u116 116),Z2194,Z2194⟩,⟨Z3446,Z7722,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z799 78),Z5380,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1646,Z6202,Z1646,Z1646⟩,⟨(R u127 Z2430 127),(R Z7043 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z5643 u117 117),Z1049,Z1049⟩,⟨Z1827,Z6713,Z1827,Z1827⟩,⟨(R u126 Z2812 126),Z7336,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4600 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),(R (R Z5757 u107 107) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1997 7),Z6815,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7594 u28 28),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z629 78),(R Z5254 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5970,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2250,(R Z6899 u116 116),Z2250,Z2250⟩,⟨Z3519,(R (R Z7759 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z5406,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z6318,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7116 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4280 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5544,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,(R Z6430 u104 104),Z1743,Z1743⟩,⟨Z2592,(R Z7170 u116 116),Z2592,Z2592⟩⟩,⟨⟨(R Z269 u14 14),Z4490,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1107,Z5670,Z1107,Z1107⟩,⟨(R (R Z1870 u104 104) u116 116),Z6750,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2874 u117 117),Z7438,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4641,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5793 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2054,(R Z6844 u28 28),Z2054,Z2054⟩,⟨Z3327,(R (R Z7650 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5301,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6054,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6971,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3644,(R Z7815 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z954 91),Z5584,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1762,Z6530,Z1762,Z1762⟩,⟨Z2651,Z7232,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),(R Z4520 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5691,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z6769 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7505,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4688,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1339,Z5817,Z1339,Z1339⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6867 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3386,(R Z7693 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z5355,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1595 127),Z6146,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7003,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4416,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5617 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1815 u107 107),(R Z6634 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2678,(R Z7278 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),Z4568,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5730,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u110 110),Z6795,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7570,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5199 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5854,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,⟨Z3472,(R Z7744 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z811,(R Z5385 u107 107),Z811,Z811⟩,⟨(R Z1656 u128 128),Z6218,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u127 Z2443 127),Z7062,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4191⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨(R Z1072 u117 117),Z5653,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1831,Z6720,Z1831,Z1831⟩,⟨(R u126 Z2818 126),Z7347,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4607 u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),Z5766,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2021 71),Z6820,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),(R Z7618 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z638,Z5266,Z638,Z638⟩,⟨Z1487,Z5986,Z1487,Z1487⟩,⟨Z2254,Z6913,Z2254,Z2254⟩,⟨Z3545,(R (R Z7766 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),Z5415,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,⟨Z2507,(R (R Z7132 u28 28) u104 104),Z2507,Z2507⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R Z5553 u107 107),Z908,Z908⟩,⟨Z1750,Z6450,Z1750,Z1750⟩,⟨(R Z2607 u116 116),(R Z7192 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z4496,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1114,(R Z5675 u107 107),Z1114,Z1114⟩,⟨Z1877,(R Z6754 u28 28),Z1877,Z1877⟩,⟨Z2888,(R Z7449 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z440,Z4655,Z440,Z440⟩,⟨Z1288,(R (R Z5798 u107 107) u117 117),Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z6849,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7667,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z5328,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u27 27),Z6074,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,⟨Z3651,(R (R Z7825 u104 104) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5590,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1766,(R Z6546 u28 28),Z1766,Z1766⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7249 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z4536,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5696,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z6776,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7509,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4699,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1372 91),(R Z5824 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2164,Z6871,Z2164,Z2164⟩,⟨Z3422,Z7699,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),Z5361,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,Z6166,Z1614,Z1614⟩,⟨Z2403,(R Z7022 u104 104),Z2403,Z2403⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4425,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R Z5622 u107 107),Z1027,Z1027⟩,⟨Z1819,(R Z6666 u116 116),Z1819,Z1819⟩,⟨(R Z2691 u20 20),Z7282,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z334,Z4580,Z334,Z334⟩,⟨Z1184,Z5741,Z1184,Z1184⟩,⟨(R u7 Z1984 7),(R Z6804 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z7582,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z5235,Z599,Z599⟩,⟨(R u84 Z1431 84),Z5860,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2242,(R Z6891 u28 28),Z2242,Z2242⟩,⟨Z3495,(R Z7750 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z821 1),Z5394,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1666 1),(R Z6254 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7078,Z2463,Z2463⟩,Z4203⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4458,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,Z5657,Z1076,Z1076⟩,⟨Z1835,Z6728,Z1835,Z1835⟩,⟨Z2828,(R (R Z7360 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),(R Z4612 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5772,Z1222,Z1222⟩,⟨Z2033,(R Z6827 u116 116),Z2033,Z2033⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7628 u116 116),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z5275,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1497 u125 125),Z6002,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u12 Z2258 12),Z6920,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3550,(R Z7782 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z873,Z5519,Z873,Z873⟩,⟨Z1726,Z6354,Z1726,Z1726⟩,⟨(R u57 Z2524 57),Z7139,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4264,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),Z5525,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1734,Z6386,Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z7153 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5663 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1848,Z6741,Z1848,Z1848⟩,⟨(R Z2850 u63 63),(R Z7386 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4626,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),Z5781,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2042,Z6836,Z2042,Z2042⟩,⟨Z3317,(R Z7638 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z690 78),(R Z5282 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 Z1535 126),(R Z6022 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2279,Z6940,Z2279,Z2279⟩,⟨Z3611,(R Z7798 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5564,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1755,Z6502,Z1755,Z1755⟩,⟨Z2613,(R Z7200 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z293 78),Z4503,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1124,Z5681,Z1124,Z1124⟩,⟨Z1899,Z6760,Z1899,Z1899⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7474 u104 104),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z456 12),Z4667,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5804 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),(R Z6858 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7674,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z5344,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1584 91),Z6110,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6986,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3690,(R Z7840 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4399,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),Z5600,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,Z6578,Z1788,Z1788⟩,⟨Z2667,Z7261,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4548,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5703 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z6786,Z1956,Z1956⟩,⟨(R u121 Z2953 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4715 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1384 91),Z5838,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2185 u110 110),(R (R Z6876 u104 104) u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3441,Z7719,Z3441,Z3441⟩⟩,⟨⟨(R Z782 u14 14),(R Z5373 u107 107),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1637,Z6186,Z1637,Z1637⟩,⟨(R Z2425 u63 63),(R Z7032 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5630,Z1044,Z1044⟩,⟨Z1824,Z6698,Z1824,Z1824⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7322 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4594 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z5754 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7591 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z623 u14 14),(R Z5249 u107 107),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1464,Z5958,Z1464,Z1464⟩,⟨Z2247,(R Z6896 u104 104),Z2247,Z2247⟩,⟨Z3505,(R Z7756 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),Z5401,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z6302,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7101,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4272,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5529,Z897,Z897⟩,⟨Z1739,Z6414,Z1739,Z1739⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7160,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4484,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5667,Z1103,Z1103⟩,⟨(R (R Z1867 u104 104) u116 116),Z6745,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2860 127),(R Z7413 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5790 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2051,(R Z6841 u28 28),Z2051,Z2051⟩,⟨Z3323,Z7642,Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5293,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6042,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2289 u107 107),Z6955,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3635,(R Z7808 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5575,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1759,Z6518,Z1759,Z1759⟩,⟨Z2622,Z7221,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z305 7),Z4508,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,Z5685,Z1128,Z1128⟩,⟨(R Z1921 u117 117),Z6766,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7491 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z476,Z4683,Z476,Z476⟩,⟨Z1336,(R (R Z5811 u107 107) u117 117),Z1336,Z1336⟩,⟨Z2136,(R Z6864 u104 104),Z2136,Z2136⟩,⟨Z3382,(R Z7683 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),Z5352,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1591 91),(R Z6130 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6996 u28 28) u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),Z5609,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1797,(R Z6610 u104 104),Z1797,Z1797⟩,⟨Z2672,(R Z7273 u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z327 71),Z4563,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5719 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6790,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7562 u116 116),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u12 Z555 12),Z4723,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5845,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2196,Z6884,Z2196,Z2196⟩,⟨Z3447,(R Z7735 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z800 78),(R Z5382 u107 107),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1649,Z6206,Z1649,Z1649⟩,⟨(R u127 Z2435 127),Z7047,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z5645,Z1051,Z1051⟩,⟨Z1828,Z6715,Z1828,Z1828⟩,⟨(R u126 Z2813 126),Z7337,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4602 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5758 u107 107),Z1210,Z1210⟩,⟨(R u71 Z2016 71),(R Z6816 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3120 u123 123) u128 128),(R (R Z7595 u28 28) u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z5255,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5974,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2251 12),Z6900,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3521,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),Z5409,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7122,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4284,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5549,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,Z6434,Z1744,Z1744⟩,⟨Z2593,Z7182,Z2593,Z2593⟩⟩,⟨⟨Z270,Z4491,Z270,Z270⟩,⟨Z1108,(R Z5672 u107 107),Z1108,Z1108⟩,⟨Z1871,Z6751,Z1871,Z1871⟩,⟨Z2878,Z7440,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4643,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5794 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2055,(R Z6845 u28 28),Z2055,Z2055⟩,⟨Z3328,Z7654,Z3328,Z3328⟩⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6972 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3645,(R Z7818 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4374,Z35,Z35⟩,⟨(R u91 Z958 91),Z5587,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1763,(R Z6534 u28 28),Z1763,Z1763⟩,⟨Z2655,Z7242,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),Z4524,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),Z5693,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z6771,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7506,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,(R Z4695 u117 117),Z486,Z486⟩,⟨(R u91 Z1368 91),Z5820,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6868,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3388,(R (R Z7695 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z5356,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6150 u104 104),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2347 u125 125),Z7010,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5619 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1816 u107 107),Z6638,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2680,Z7279,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z4570,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5736,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6800,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7572,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),Z5206,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5855,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,⟨Z3488,(R (R Z7746 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5386 u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),(R Z6226 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2449 u107 107),Z7071,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4192⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4454 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u117 117),(R Z5654 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1832,Z6724,Z1832,Z1832⟩,⟨(R Z2821 u117 117),Z7352,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4609 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5768,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2022 71),Z6822,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z7619,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z641,(R Z5268 u107 107),Z641,Z641⟩,⟨Z1490,(R Z5990 u28 28),Z1490,Z1490⟩,⟨(R u12 Z2255 12),(R Z6915 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3546,(R (R Z7768 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z859,Z5509,Z859,Z859⟩,⟨Z1718,(R Z6342 u116 116),Z1718,Z1718⟩,⟨(R u57 Z2509 57),(R Z7133 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R Z5554 u107 107),Z909,Z909⟩,⟨Z1751,Z6470,Z1751,Z1751⟩,⟨(R Z2608 u116 116),Z7193,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4499 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1118,(R (R Z5676 u107 107) u117 117),Z1118,Z1118⟩,⟨Z1879,Z6755,Z1879,Z1879⟩,⟨Z2897,(R (R Z7451 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u12 Z443 12),(R Z4659 u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1296,(R Z5799 u107 107),Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z6850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7668 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R Z5331 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6082 u104 104),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2313,(R Z6977 u104 104),Z2313,Z2313⟩,⟨Z3661,(R Z7828 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5592,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1770,(R (R Z6550 u28 28) u104 104),Z1770,Z1770⟩,⟨(R Z2662 u116 116),(R Z7251 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4539 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5698 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6779,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),Z7516,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4702,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1373 91),Z5826,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2166,(R Z6872 u116 116),Z2166,Z2166⟩,⟨Z3425,Z7706,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z5363,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6170,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2406,Z7023,Z2406,Z2406⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4427,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5623 u107 107),Z1030,Z1030⟩,⟨Z1820,(R Z6674 u104 104),Z1820,Z1820⟩,⟨(R Z2692 u20 20),(R (R Z7285 u104 104) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1191,Z5744,Z1191,Z1191⟩,⟨(R u7 Z1986 7),Z6805,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7587,Z3071,Z3071⟩⟩,⟨⟨Z615,(R Z5238 u107 107),Z615,Z615⟩,⟨(R u84 Z1435 84),(R Z5864 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2243,Z6892,Z2243,Z2243⟩,⟨Z3498,(R (R Z7752 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),Z5395,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z6270,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7079,Z2472,Z2472⟩,Z4204⟩⟩,⟨⟨⟨Z194,Z4460,Z194,Z194⟩,⟨Z1077,Z5658,Z1077,Z1077⟩,⟨Z1836,(R Z6729 u116 116),Z1836,Z1836⟩,⟨Z2829,Z7364,Z2829,Z2829⟩⟩,⟨⟨(R Z386 u104 104),(R Z4614 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1223,Z5774,Z1223,Z1223⟩,⟨Z2035,Z6828,Z2035,Z2035⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7633 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5277 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1498 u125 125),Z6006,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2259,Z6925,Z2259,Z2259⟩,⟨Z3551,Z7783,Z3551,Z3551⟩⟩,⟨⟨Z881,Z5521,Z881,Z881⟩,⟨Z1729,Z6358,Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z7146,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33750 ok33750)
