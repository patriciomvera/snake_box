import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32362 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961818288139) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 12080300084) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372719) (lf 1103458883646619656) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 7969714097152671875092) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 1080989262411497483) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 954865381221662778) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878448541828) (lf 134702523793446) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17248952559) (lf 855771897110446112) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161240211) (lf 1026906483659030556) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 14227767368) (lf 11879702699) (lf 11879702699)) (node (lf 16174915729) (lf 828744803935240200) (lf 16174915729) (lf 16174915729)) (node (lf 17248821441) (lf 909831590682116158) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404098780955983101962) (lf 94565114232876) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 531458844581576742) (lf 8486529211176512684116) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122060556353690) (lf 972852293282758664) (lf 122060556353690) (lf 122060556353690)) (lf 3309873))) (node (node (node (lf 1204359) (lf 102261695397899) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691389105) (lf 1103512759717183496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071983720075411622) (lf 720658410730946582) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828891648401540) (lf 8412490002516081475612) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275464) (lf 8412724206189379584058) (lf 101166882275464) (lf 101166882275464)) (node (lf 126457193447558) (lf 1103503966308384816) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219))) (node (node (lf 12147990677) (lf 9150620974244193681436) (lf 12147990677) (lf 12147990677)) (node (lf 11216124835161333678096) (lf 1080989262411497544) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 8191075019440519381000) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 122058139566174) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 11543593004) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 123152416637014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393488019486) (lf 8191020978444014092300) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 126452897726536) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 7822338321638029361206) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 1103472078591655956) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 7969885235038023893014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 8486322014807327686684) (lf 1433759) (lf 1433759)) (node (lf 102266259726498) (lf 12885491776) (lf 102266259726498) (lf 102266259726498)) (node (lf 12175328513094859710474) (lf 1103500669249847366) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7986798679) (lf 7969885243834116915238) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671546515) (lf 819749695013699628) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 9150539935839179931724) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 765686710423339016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326229) (lf 1071964470836527172) (lf 3326229) (lf 3326229))) (node (node (lf 2214846491) (lf 8412580087702768582708) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 1026943867457142880) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 8191075021639542636556) (lf 141302345490593) (lf 141302345490593)) (lf 3162487))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 12214517814) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 1103469879971020826) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503521126143666995246) (lf 999900282681540634) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1319057) (lf 85769021095964) (lf 1319057) (lf 1319057)) (node (lf 792728653582860428) (lf 9150620994035402981440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 7231754255613330292744) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153058410315284664) (lf 891806191687614506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14563942549) (lf 1116987273641525292) (lf 14563942549) (lf 14563942549)) (node (lf 1482805) (lf 8855473095452583051340) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438565960) (lf 7969849198544423469064) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178789)) (node (node (lf 14966579355) (lf 8265060178308352278580) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 1080989262411546724) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 7231979437793722482700) (lf 15504007363) (lf 15504007363)) (lf 85770967531548)))) (node (node (node (node (lf 155655) (lf 1116991671687872519) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 9150593965840568942644) (lf 15100813471) (lf 15100813471)) (node (lf 7084410014100092207262) (lf 1103472077786349576) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 101165002719252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 1117019160485757030) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 1080966172667084858) (lf 11208532105) (lf 11208532105)) (node (lf 47833655337027) (lf 1103503965637296166) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248952497) (lf 891800694129475616) (lf 17248952497) (lf 17248952497))) (node (node (lf 46732801187861) (lf 10469687324) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 7114244168) (lf 11745452199) (lf 11745452199)) (node (lf 16107798672) (lf 8191029983444245594120) (lf 16107798672) (lf 16107798672)) (node (lf 3195139) (lf 891820490707484740) (lf 3195139) (lf 3195139))) (node (node (lf 10671595675) (lf 8412724198492798189612) (lf 10671595675) (lf 10671595675)) (node (lf 101717107957927) (lf 125358553464916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 5682263784414951669772) (lf 1843421) (lf 1843421)) (lf 3178821))) (node (node (node (lf 1597587) (lf 1026926277217255488) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 864791188845625398) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744801) (lf 1103469879031496716) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243941) (lf 747680008495218710) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745223) (lf 134703463465030) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795))) (node (node (lf 14295670933) (lf 10469851164) (lf 14295670933) (lf 14295670933)) (node (lf 16174686383) (lf 1080990361923141704) (lf 16174686383) (lf 16174686383)) (node (lf 48384216547396) (lf 7453223270889304653832) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293453) (lf 7969885257028256448574) (lf 3293453) (lf 3293453))) (node (node (lf 17594132365324) (lf 819754093060210740) (lf 17594132365324) (lf 17594132365324)) (node (lf 9076653868811560468630) (lf 1035953265466703958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 675616916899020812) (lf 1843297) (lf 1843297)) (lf 3178841))) (node (node (node (lf 11074084997) (lf 1026932874287022156) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 918834386655871030) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 1103486372243030036) (lf 15235326147) (lf 15235326147)) (node (lf 58830449360938) (lf 999881587628425238) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 2214731789) (lf 8264979100320919928860) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8265096213702441074752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 134703731245130) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 8781623047872106397734) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764245) (lf 8855256905078282829868) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 112157300277324) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 7969786148149640167432) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 972886378143219782) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 918833285130944564) (lf 2080595991) (lf 2080595991)) (node (lf 1581241) (lf 9150621011627589025888) (lf 1581241) (lf 1581241)) (node (lf 15101272225) (lf 7010510422517748121612) (lf 15101272225) (lf 15101272225)) (lf 112159246352395))) (node (node (node (lf 1368199) (lf 131950455947350) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 8486529194683838267446) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 134702523744288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16108085478) (lf 7305658338692754096160) (lf 16108085478) (lf 16108085478))) (node (node (lf 1812111379) (lf 7822338307344378200092) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 9150666030031676768320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832738445) (lf 8190984947447971807240) (lf 14832738445) (lf 14832738445)) (node (lf 2105589) (lf 909828291610361904) (lf 2105589) (lf 2105589))) (node (node (lf 12416458889) (lf 918828889097732140) (lf 12416458889) (lf 12416458889)) (node (lf 29140413874196) (lf 9150666036628746534988) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101272277) (lf 7969876220142187741192) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 131956697071716) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731139018789) (lf 882782499758440460) (lf 57731139018789) (lf 57731139018789)) (lf 1026915279751708683)))) (node (node (node (node (lf 286739) (lf 12080701492) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 9150611980239078457396) (lf 15100813469) (lf 15100813469)) (node (lf 864796144030826654) (lf 134702523547656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526567) (lf 7969885233938512265236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 868363) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 8412670162993851039802) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 134702523826218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 7969786163542802956324) (lf 974899) (lf 974899))) (node (node (lf 10182981059645553156100) (lf 9150593952646429409308) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16040452263) (lf 1026943867054456904) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 6125039683181291503624) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 972886383511928902) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776339) (lf 123156845821996) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (lf 3342661))) (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 100061330079798) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 1103478675124649996) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243913) (lf 7453277321781414592534) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647199) (lf 8264952078723155656732) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 9150666026733141884986) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933166948361) (lf 1103500668712976446) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040053) (lf 972878685722574886) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 7084360466799689891884) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 136347495776328) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 7231871349203642138632) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 7453376426261984362564) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 9150404814656219037748) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297269) (lf 15301640278) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510329888) (lf 828747003226963980) (lf 6510329888) (lf 6510329888)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 116557292945492) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 8265096208204882935862) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1103503964429336596) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 7969714100451206758426) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 864776895194464284) (lf 3288604689) (lf 3288604689)) (node (lf 24741830492172) (lf 116561118134336) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336164282380) (lf 134706147213416) (lf 42336164282380) (lf 42336164282380)) (node (lf 2039929) (lf 909828291207708714) (lf 2039929) (lf 2039929))) (node (node (lf 10805764233) (lf 864785693569187884) (lf 10805764233) (lf 10805764233)) (node (lf 12148170915) (lf 8486511192379956658252) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 891813890416492552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 999917871512141912) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1026919677798449204) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 15033253984) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 747674510937079820) (lf 1859683) (lf 1859683)) (lf 819740903148535836))) (node (node (node (lf 9740205138888510980100) (lf 1026943869403299936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 8855473083357955145782) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311491) (lf 134700912672800) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 765699904562872352) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 954848888681562140) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 13690830920) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 828743704423596040) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 882802290967740464) (lf 2007261) (lf 2007261))) (node (node (lf 828750302433935496) (lf 8265096202707324796972) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1098979476296319124) (lf 116555346788436) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967087259) (lf 7453376393276635529224) (lf 14967087259) (lf 14967087259)) (lf 3326247)) (node (node (lf 53328528777233) (lf 8486457135990288580660) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 15435907174) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383196708) (lf 891789699013197836) (lf 57181383196708) (lf 57181383196708)) (lf 819754097288069172)))) (node (node (node (node (lf 1106053) (lf 954863185621057590) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 1080962874132480052) (lf 12953329809) (lf 12953329809)) (node (lf 4362584112) (lf 1103492968507588616) (lf 4362584112) (lf 4362584112)) (node (lf 131407143297191) (lf 999880488116797460) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 6641602571436743295004) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 1008908577555529786) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 134701583761450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 64877763379250) (lf 7231979450987862016036) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 99516339626131) (lf 9150611967044938924060) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 1117015860944044104) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 7010483398720960593928) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 111063023288394) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 9150666041026793046100) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 7231790286609372577804) (lf 14832803997) (lf 14832803997)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 116557292929096) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 100062672257078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027619828400288) (lf 1103490769752735756) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500738633) (lf 999900282413105174) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 9150395794262824747036) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 1008911876090298432) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 468422744657674248) (lf 1103500669115629636) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 2023543) (lf 7231979452087373643814) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 8412526040109193527340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174817457) (lf 16643981384) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406084) (lf 747672311913824264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 909834883848290372) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 102266661453876) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515703) (lf 868438) (lf 1515703) (lf 1515703)) (node (lf 15101321433) (lf 6493974566855176880140) (lf 15101321433) (lf 15101321433)) (lf 3309929))) (node (node (node (lf 7231862348606289805445) (lf 116557293109332) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 116560447045686) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 1103489670912180246) (lf 42336097181763) (lf 42336097181763)) (node (lf 1957999) (lf 7969786158045244817434) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 85767678918684) (lf 1187981) (lf 1187981)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480331) (lf 5903588682303826657288) (lf 15906480331) (lf 15906480331)) (node (lf 8121139288) (lf 7231979454286396899370) (lf 8121139288) (lf 8121139288))) (node (node (lf 14563860617) (lf 1008900880974020652) (lf 14563860617) (lf 14563860617)) (node (lf 12282388627) (lf 8486529206778466173004) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 101164197412872) (lf 53332287332425) (lf 53332287332425)) (lf 3178785)) (node (node (lf 12819112095) (lf 1116991671688036404) (lf 12819112095) (lf 12819112095)) (node (lf 34088820228122) (lf 1035953265735155812) (lf 34088820228122) (lf 34088820228122)) (node (lf 106993846205060452603936802) (lf 7969786150348663422988) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 954848888546885643))) (node (node (node (lf 1122437) (lf 15033491552) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 131953610063926) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 1103490771363348516) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584202800) (lf 909828290536620064) (lf 7584202800) (lf 7584202800))) (node (node (lf 10403111059) (lf 8855392004271011168284) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 1035944469373550664) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8191020976244990836744) (lf 7449731143) (lf 7449731143)) (node (lf 17249018081) (lf 972874283515314224) (lf 17249018081) (lf 17249018081))) (node (node (lf 972878685320429704) (lf 9150539918246993887276) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1499191) (lf 8486511196778003169364) (lf 1499191) (lf 1499191)) (node (lf 14967005339) (lf 8781541966586139164680) (lf 14967005339) (lf 14967005339)) (lf 3178801)) (node (node (lf 10625756950164884652048) (lf 116560312827956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732412989545260630046) (lf 1117024657037197418) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099008066820260004) (lf 8781650055176219508748) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 918833285130780683))))) (node (node (node (node (node (lf 155653) (lf 1008905281637974068) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 8412724202890844700724) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 1103463281693196296) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616135) (lf 828753600833699860) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 1117018060974129252) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 1008908577555415098) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 1103489671985922086) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141303419363505) (lf 7305793446681575456800) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 85769021210652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 123151745466440) (lf 11879702695) (lf 11879702695)) (node (lf 16175079569) (lf 7231799291609604079624) (lf 16175079569) (lf 16175079569)) (node (lf 1157561459784024256) (lf 972881985465417790) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10404224882845061103626) (lf 1080958476085805100) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 531458844581576726) (lf 1026937270387376212) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122060556288154) (lf 999873891047030792) (lf 122060556288154) (lf 122060556288154)) (lf 3162431))) (node (node (node (lf 1335431) (lf 12482723851) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 1103463281961631756) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 6494001593950499291158) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918828892453707908) (lf 8486276978811053899804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882259080) (lf 1008908578226700346) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 134701986414640) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 828759099599880230) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 126454307012636) (lf 14295474325) (lf 14295474325)) (node (lf 11879702701) (lf 1117018059967332424) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 720650714149552136) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 130854232637544) (lf 3195149) (lf 3195149))) (node (node (lf 17594132414484) (lf 9150666019036560490540) (lf 17594132414484) (lf 17594132414484)) (node (lf 9076653869361651925142) (lf 1080987063388209238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393488019486) (lf 666609717644263436) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 136348502523976) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 918834385313693750) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 1103473178103300116) (lf 13356277955) (lf 13356277955)) (node (lf 60480320979018) (lf 8191246163922941165590) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 95668115996806) (lf 819740901202378780) (lf 95668115996806) (lf 95668115996806)) (node (lf 1417261) (lf 8412634137495366893632) (lf 1417261) (lf 1417261)) (node (lf 12175328513094792527882) (lf 1103503967784779846) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798647) (lf 891803992664358950) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 819749695953223724) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7231916385199915925512) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 7969903275824812474438) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 864790091615698996) (lf 2214846487) (lf 2214846487)) (node (lf 1515701) (lf 9150612004428334268512) (lf 1515701) (lf 1515701)) (node (lf 15101305049) (lf 720652913172807692) (lf 15101305049) (lf 15101305049)) (lf 3252619))) (node (node (node (lf 581639) (lf 14227767307) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 1008906379203444790) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 1103489671180615706) (lf 55531042054213) (lf 55531042054213)) (node (lf 110620845065368920025317422) (lf 7305649331493499338784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1450129) (lf 1080949679992668188) (lf 1450129) (lf 1450129)) (node (lf 1062946280693907620) (lf 126456722931776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832738501) (lf 7305541231908302716936) (lf 14832738501) (lf 14832738501)) (node (lf 9445854497302812229816) (lf 1071950177185366058) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416360585) (lf 11543314476) (lf 12416360585) (lf 12416360585)) (node (lf 29140480991253) (lf 126457528238156) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498056) (lf 855758702970912776) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3195173)) (node (node (lf 12819095703) (lf 8412634130898297126964) (lf 12819095703) (lf 12819095703)) (node (lf 102816351084699) (lf 1117018059967381604) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 7305766414088694906892) (lf 15504007331) (lf 15504007331)) (lf 1116978477548142603)))) (node (node (node (node (lf 155659) (lf 1116991672695062580) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (node (lf 864796144299327662) (lf 1103473177297993736) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 4058752127208773959718) (lf 7305793440084505690132) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 1116994970222919738) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 134701315325990) (lf 56629748359235) (lf 56629748359235)) (node (lf 1153054011731837104) (lf 972865487422292000) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182836931262867980292) (lf 8412724189696705167388) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 131948912230472) (lf 12819226795) (lf 12819226795)) (node (lf 131956429389968) (lf 675614717875765256) (lf 131956429389968) (lf 131956429389968)) (node (lf 3227907) (lf 972885284000301124) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 8486511174787770613804) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957911) (lf 1035944469642133588) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810645) (lf 5903624713299868942348) (lf 1810645) (lf 1810645)) (lf 3195205))) (node (node (node (lf 1597603) (lf 1026926274868150283) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 1103472078054785036) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755045) (lf 8781397859094644441110) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 6715425576528734748700) (lf 253963) (lf 253963)) (node (lf 90067113590792198824411146) (lf 8855473085556978401338) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 134704671424600) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 9150666010240467468316) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 1117019159478976584) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216547348) (lf 738665112659066888) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326221) (lf 891817186803892286) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 8412535051706494795828) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288719541) (lf 125351439925334) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018337) (lf 8781325796003048243212) (lf 53332690018337) (lf 53332690018337)) (lf 3227993))) (node (node (node (lf 13221568645) (lf 112157300195339) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 8855355989767643299894) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1103489670777962516) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 1071939182069088278) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 8412553052910864777244) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 8412670166292385923136) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1103503968992739416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 999890383721447462) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 9150404810258172526636) (lf 10134659209) (lf 10134659209)) (node (lf 3691405331) (lf 1080976068271849548) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 792708308187611144) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 999907975907491910) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 954862082686779444) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 126458870415456) (lf 16711688377) (lf 16711688377)) (node (lf 141302345441441) (lf 7231871351402665394188) (lf 141302345441441) (lf 141302345441441)) (lf 116557292929035))) (node (node (node (lf 1630343) (lf 136348502523990) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 1026920777712959542) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 1103489671583268896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16108085422) (lf 747685506053357600) (lf 16108085422) (lf 16108085422))) (node (node (lf 3422724115) (lf 918820093004709916) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 630578721601978376) (lf 15906480269) (lf 15906480269)) (node (lf 2105581) (lf 972878686393663536) (lf 2105581) (lf 2105581))) (node (node (lf 14563942537) (lf 9150503889449974857772) (lf 14563942537) (lf 14563942537)) (node (lf 3557064724) (lf 136353133035596) (lf 3557064724) (lf 3557064724)) (node (lf 16711885013) (lf 8191237149027105013768) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 35736342749213) (lf 954862082821095476) (lf 35736342749213) (lf 35736342749213)) (node (lf 102816283967642) (lf 136354743648356) (lf 102816283967642) (lf 102816283967642)) (node (lf 57181383442500) (lf 7453376395475658784780) (lf 57181383442500) (lf 57181383442500)) (lf 94565113888779)))) (node (node (node (node (lf 548883) (lf 12080021515) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (node (lf 860289795624386718) (lf 1103486371437723656) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127008828350631) (lf 8191246162823429537812) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 1117024658043895920) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879620745) (lf 8486457139288823463994) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 1103489672254357546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 972878685588357156) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 1035951066443415624) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 6272613635771236352008) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 12550660251) (lf 8486529189186280128556) (lf 12550660251) (lf 12550660251)) (node (lf 135802102669479) (lf 1080980466318524500) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 1008906378532159542) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231119024) (lf 134702523580428) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755017) (lf 7969786155846221561878) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 8412526031313100505116) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 134702925938750) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007269) (lf 999900283486847014) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 810742495758942252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 868424) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 7305658325498614562824) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 7969885260326791331908) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 100067638165556) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526455) (lf 1080990361923141718) (lf 12953526455) (lf 12953526455)) (node (lf 53332622901280) (lf 7305604284502109274124) (lf 53332622901280) (lf 53332622901280)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1008922873824018516) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 8412670160794827784246) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 134700107366420) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 720660609754202138) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 7822284264148849655836) (lf 9731940489) (lf 9731940489)) (node (lf 26391299260428) (lf 1008911876090413120) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167939596) (lf 5460866824533992112136) (lf 5167939596) (lf 5167939596)) (node (lf 66528440295513) (lf 972878685991010346) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416458903) (lf 9150449846254446313516) (lf 12416458903) (lf 12416458903)) (node (lf 12148170899) (lf 1008918473831350348) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 909828288926007304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 1071975465952804952) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 1035926877187407924) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 9150666047623862812768) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483)) (lf 85770967253020))) (node (node (node (lf 9740205138888510980100) (lf 123154362876000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 1103475378200330276) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913457) (lf 7305703374689027883040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 8265096193911231774748) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 116554004594760) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 7969885249331675054128) (lf 1941725) (lf 1941725))) (node (node (lf 972865490509791368) (lf 8412670155297269645356) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9002839869819446395028) (lf 1117009263874195540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832787659) (lf 7969885227341442498568) (lf 14832787659) (lf 14832787659)) (lf 3162411)) (node (node (lf 53330676293661) (lf 954862084163272756) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211759) (lf 9150666050922397696102) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909316706469) (lf 8781541968785162420236) (lf 125909316706469) (lf 125909316706469)) (lf 864790088797028363)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 1116991671688314932) (lf 15100813457) (lf 15100813457)) (node (lf 4362584096) (lf 1103500665089097736) (lf 4362584096) (lf 4362584096)) (node (lf 135805189808295) (lf 6493947550754970746902) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 774704902646890524) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 1026922976333447226) (lf 101166882275492) (lf 101166882275492)) (node (lf 13356253318) (lf 1103489672657010736) (lf 13356253318) (lf 13356253318)) (node (lf 2023669) (lf 7969885242734605287460) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 125354795368476) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446929) (lf 15033172040) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 999917876880851032) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 8855473077860397006892) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 9060401224) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1080963973643829302) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1103500665357533196) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 101165136936982) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 98966515908636) (lf 1433745) (lf 1433745)) (node (lf 95669055742114) (lf 1035933474257174592) (lf 95669055742114) (lf 95669055742114)) (node (lf 1663051) (lf 1103503967650562116) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7305793449980110340134) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044238822162438) (lf 810742498040643628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16174686353) (lf 954875276960628812) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 8191327254005001420868) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 864790089333997620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16711622839) (lf 16107044950) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179297) (lf 828750301761896460) (lf 123710025179297) (lf 123710025179297)) (lf 3285391))) (node (node (node (lf 1105927) (lf 1117009264881107028) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1008906378532274230) (lf 15369412773) (lf 15369412773)) (node (lf 46734412128323) (lf 1103490770423824406) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856929895) (lf 855785094605422618) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 1008892084880998428) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 1026926275271098432) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980237) (lf 6124949611188743929864) (lf 13758980237) (lf 13758980237)) (node (lf 8121024600) (lf 7969849217236121141290) (lf 8121024600) (lf 8121024600))) (node (node (lf 14564139159) (lf 1026915279751938092) (lf 14564139159) (lf 14564139159)) (node (lf 12550824099) (lf 1026932872340865100) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1071957875511640072) (lf 66526963769429) (lf 66526963769429)) (lf 3211553)) (node (node (lf 14966595743) (lf 12080185396) (lf 14966595743) (lf 14966595743)) (node (lf 32438948806682) (lf 8855473108646722584676) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504023779) (lf 891813890684928012) (lf 15504023779) (lf 15504023779)) (lf 85767678558219))) (node (node (node (lf 1187977) (lf 15033171979) (lf 1187977) (lf 1187977)) (node (lf 12282355879) (lf 136351656640566) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 1103500666968145956) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584153648) (lf 972878685319921696) (lf 7584153648) (lf 7584153648))) (node (node (lf 12013723795) (lf 9150539909450900865052) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 116555346772040) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 666607518621007880) (lf 7449862223) (lf 7449862223)) (node (lf 17249018049) (lf 8781623053369664536624) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878685320413320) (lf 116559775957036) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638307581975) (lf 1008922871877861460) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966939803) (lf 7969903241739952013320) (lf 14966939803) (lf 14966939803)) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 1008905279020646452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405495) (lf 16107044970) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099004218327990436) (lf 828747003763834900) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 954862086109429812))))) (node (node (node (node (node (lf 286725) (lf 1026919680147488820) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 8486511179185817124916) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309487) (lf 1103464381204840456) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616103) (lf 891813891221798932) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 1026922976333332538) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276964839556) (lf 1103490771497566246) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194289) (lf 882793494874718240) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 1080949679992782876) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 125351037157448) (lf 12819243183) (lf 12819243183)) (node (lf 16107962572) (lf 7305586267904576503816) (lf 16107962572) (lf 16107962572)) (node (lf 3162371) (lf 104465953521726) (lf 3162371) (lf 3162371))) (node (node (lf 87421711769747) (lf 1116987273641639980) (lf 87421711769747) (lf 87421711769747)) (node (lf 531454995955236886) (lf 8855464092651374805076) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 120960373571738) (lf 1071931485487693832) (lf 120960373571738) (lf 120960373571738)) (lf 3309887))) (node (node (node (lf 1597575) (lf 105562176667712) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 837769591081353270) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744825) (lf 1103464381473275916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720617126) (lf 828753600967917590) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 774704904928591900) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 134702926594110) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 7969786164642314584102) (lf 2023635) (lf 2023635))) (node (node (lf 12147925125) (lf 1080949679992946716) (lf 12147925125) (lf 12147925125)) (node (lf 132503030849709) (lf 15301640264) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 8781370829800298774536) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 7969876249829001691198) (lf 3244301) (lf 3244301))) (node (node (lf 17594132414476) (lf 131952938975276) (lf 17594132414476) (lf 17594132414476)) (node (lf 9076626847213796245654) (lf 1117015860944044118) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 8781316788803793485836) (lf 15101321375) (lf 15101321375)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 1105992) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 8412634131997808754742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 1103478675661520916) (lf 13624713411) (lf 13624713411)) (node (lf 60480320978986) (lf 891795196571336726) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187857) (lf 9150404801462079504412) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 9150503900445091135552) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 134703462809670) (lf 13758980291) (lf 13758980291)) (node (lf 7986667575) (lf 909818391173873702) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282224791) (lf 8486322023603420708908) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 1008918473160179788) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 7305703361494888349704) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 909835983359918150) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 9150449850652492824628) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 125359358771296) (lf 16711622837) (lf 16711622837)) (node (lf 15101304993) (lf 7969732107153134878732) (lf 15101304993) (lf 15101304993)) (lf 3187075))) (node (node (node (lf 1122439) (lf 123154362794070) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 9150593966940080570422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 134700510019610) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503521126143398363182) (lf 738678306798600224) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 1116978477548503068) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 1116998268758081600) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906480325) (lf 7453115184498247565320) (lf 15906480325) (lf 15906480325)) (node (lf 1121531563521802424) (lf 882806693846089776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 7822338316140471222316) (lf 14563844233) (lf 14563844233)) (node (lf 3557179428) (lf 1117004865827848268) (lf 3557179428) (lf 3557179428)) (node (lf 12691900407449987481672) (lf 7305793433487435923464) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3227941)) (node (node (lf 14966579351) (lf 918833287144243252) (lf 14966579351) (lf 14966579351)) (node (lf 104466155454634) (lf 15301689444) (lf 104466155454634) (lf 104466155454634)) (node (lf 1035953273856082082) (lf 8781505939988143390732) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 1116991671687872523) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 8486529193584326639668) (lf 10805813393) (lf 10805813393)) (node (lf 864796144299327646) (lf 1103475376321282056) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 4353927054535982366758) (lf 7969876226739257507860) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 12482838586) (lf 11879637129) (lf 11879637129)) (node (lf 47834058006599) (lf 1103512761730449446) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 8486511165991677591580) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 136347495612488) (lf 16040452267) (lf 16040452267)) (node (lf 16107962512) (lf 5903651732698609958920) (lf 16107962512) (lf 16107962512)) (node (lf 3252619) (lf 107764488405060) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 1008900881645305900) (lf 10537361555) (lf 10537361555)) (node (lf 105015777091751) (lf 8855473099850629562452) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810637) (lf 6051198665889813790732) (lf 1810637) (lf 1810637)) (lf 3227973))) (node (node (node (lf 873787397950718084) (lf 105562176831552) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 918834384642572342) (lf 11476967587) (lf 11476967587)) (node (lf 141300197695665) (lf 1103473177566429196) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498697) (lf 6494019608349008805910) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385031) (lf 810733699665920028) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 126456320278586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 16443179112) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460909) (lf 15435874376) (lf 12953460909) (lf 12953460909)) (node (lf 46734747664404) (lf 6494001586253917896712) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162383) (lf 972881980096708670) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 8486322028001467220020) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639157) (lf 1080989262411497558) (lf 12416639157) (lf 12416639157)) (node (lf 6510329944) (lf 6125012663782550487052) (lf 6510329944) (lf 6510329944)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 1080976069815566412) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 9150503894947532996662) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 1103490770289606676) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 828750302701420570) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731785) (lf 9150422815860589019164) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309604) (lf 8486457142587358347328) (lf 26391299309604) (lf 26391299309604)) (node (lf 5167988804) (lf 134704670769240) (lf 5167988804) (lf 5167988804)) (node (lf 16577781943) (lf 828759099868315690) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 100067101294636) (lf 12416376981) (lf 12416376981)) (node (lf 12282405043) (lf 13690912844) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 855785093397463048) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 1071965570348154950) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 98961818452020) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 1080987063388291168) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 7305658327697637818380) (lf 17248821409) (lf 17248821409)) (lf 9060401163))) (node (node (node (lf 1122313) (lf 1106006) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 9150611981338590085174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904068) (lf 1103490771094913056) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131957436235950) (lf 7305676353091263610912) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5570207763) (lf 9150503880653881835548) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 1035940071326974024) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 5534689829625983565832) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105565) (lf 101166881767472) (lf 2105565) (lf 2105565))) (node (node (lf 14564139169) (lf 112161729380396) (lf 14564139169) (lf 14564139169)) (node (lf 99517816152213) (lf 1008922871206690900) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950553) (lf 882780300735184904) (lf 16711950553) (lf 16711950553)) (lf 3260711)) (node (node (lf 53330676293663) (lf 8265096207105371308084) (lf 53330676293663) (lf 53330676293663)) (node (lf 855786745484361882) (lf 1080990361923174502) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57181383442468) (lf 7969885229540465754124) (lf 57181383442468) (lf 57181383442468)) (lf 1116987274648551468)))) (node (node (node (node (lf 548899) (lf 864791193073483830) (lf 548899) (lf 548899)) (node (lf 123705863938193) (lf 8855473082258443518004) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 1103489669972656136) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 891794097059708948) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 16107044875) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416491657) (lf 9150539925943575281722) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 1103490771766001706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 101166076461092) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 8486529180390187106332) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 123152416637000) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 6493974564656153624584) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 108864000032838) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 1026915280154820652) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669463) (lf 1117009263874359380) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 112159246352456) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 1026920777310076982) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119008) (lf 1103486371706159116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642341) (lf 8781442895090918227990) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 8486313007608072929308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 954868679756546112) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745161) (lf 1103490773510832196) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007253) (lf 101166210678822) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 1117024657037197384) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 7453232278088559411208) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 891820485338775620) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 8264979113515059462196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526455) (lf 15435874390) (lf 12953526455) (lf 12953526455)) (node (lf 6510280736) (lf 7969687071156861091852) (lf 6510280736) (lf 6510280736)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 1026937272333533268) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 8486457137089800208438) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1103478675795738646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 6494001596149522546714) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 9150449837458353291292) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 12885606464) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 5534653800828964536328) (lf 13758980293) (lf 13758980293)) (node (lf 66528373178456) (lf 101166479114282) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14563942551) (lf 105564659515436) (lf 14563942551) (lf 14563942551)) (node (lf 12550856883) (lf 9150593979034708475980) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 972878683709308936) (lf 66526963769431) (lf 66526963769431)) (lf 3277083)) (node (node (lf 10805829787) (lf 98963160629300) (lf 10805829787) (lf 10805829787)) (node (lf 34088820293674) (lf 131956428636256) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181475939) (lf 7969759128750899150860) (lf 7181475939) (lf 7181475939)) (lf 85766739034123))) (node (node (node (lf 1188989884648439812) (lf 1117015861950873696) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745419427) (lf 12214681654) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 1103478676735262756) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584202856) (lf 792721502327144480) (lf 7584202856) (lf 7584202856))) (node (node (lf 12013707411) (lf 8412670146501176623132) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 1008922871206674504) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 140753864851676) (lf 891809490222497840) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 972878685320429716) (lf 8486457131592242069548) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1098977826827436180) (lf 14227783764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832722075) (lf 8191246156226359771144) (lf 14832722075) (lf 14832722075)) (lf 3195179)) (node (node (lf 53330676293649) (lf 8855392017465150701620) (lf 53330676293649) (lf 53330676293649)) (node (lf 96111964126363120197550110) (lf 131956831289446) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497435301) (lf 972854492306014220) (lf 130307497435301) (lf 130307497435301)) (lf 98965106786356)))) (node (node (node (node (lf 1335429) (lf 12214255627) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 12080463924) (lf 15101075617) (lf 15101075617)) (node (lf 35738289045536) (lf 1103503963624030216) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720846534) (lf 828747003898052630) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774704907479523460) (lf 7527046286976412385308) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768164659336) (lf 1116994970223034426) (lf 96768164659336) (lf 96768164659336)) (node (lf 126457193447558) (lf 1103490772168654896) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007267) (lf 891802893152731172) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 1035913683316555804) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 1035953265466703944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 7305631303900850290696) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 118759604682840) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 126455380754476) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 136353669906516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 123154362794056) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 1116992771199664182) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1103503963892465676) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960349040712) (lf 7305793441184017317910) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1302663) (lf 819740898920677404) (lf 1302663) (lf 1302663)) (node (lf 102266259734699) (lf 1080969471201968192) (lf 102266259734699) (lf 102266259734699)) (node (lf 12175202411205714526218) (lf 134703328591940) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147479) (lf 8191237165519779430438) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044239291965446) (lf 9150395803058917769260) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132504104607889) (lf 8486457149184428113996) (lf 132504104607889) (lf 132504104607889)) (node (lf 9002984002601856041108) (lf 7305676339897124077576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 972885278631592004) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489035404) (lf 7527136372163099492404) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622839) (lf 16643981398) (lf 16711622839) (lf 16711622839)) (node (lf 17248821471) (lf 7305631306099873546252) (lf 17248821471) (lf 17248821471)) (lf 3309935))) (node (node (node (lf 73735) (lf 1117009263874179083) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 1026920777310191670) (lf 15369281669) (lf 15369281669)) (node (lf 55531042021443) (lf 1103500666028621846) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856929871) (lf 909828290133966874) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187977) (lf 1026906483658915868) (lf 1187977) (lf 1187977)) (node (lf 97318390243469) (lf 9150611986836148224064) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 6493884492663606050824) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956054201) (lf 8781505956480817807402) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805747849) (lf 1035922479140896812) (lf 10805747849) (lf 10805747849)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 7231979435594699227144) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 10671579287) (lf 7822338320538517733428) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 9150621013826612281444) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 909828289194442764) (lf 15369789635) (lf 15369789635)) (lf 1026906486007955484))) (node (node (node (lf 106507) (lf 1035953267681312868) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 864793387868880954) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839618) (lf 1103503965503078436) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175194349) (lf 101165808025632) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 1080980466318344264) (lf 7449468967) (lf 7449468967)) (node (lf 16175079629) (lf 5903633718300100444168) (lf 16175079629) (lf 16175079629)) (node (lf 17248952545) (lf 882809992917844030) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 1008900880974135340) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 9150593983432754987092) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161633435) (lf 909801898499457032) (lf 14161633435) (lf 14161633435)) (lf 3244337)) (node (node (lf 10625756967207516225552) (lf 1080962874132316212) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405487) (lf 16643981418) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074083391570215076) (lf 7969687075554907602964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954862082686615563))))) (node (node (node (node (node (lf 548869) (lf 98965107064884) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 1008905279691817012) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 1103469878763061256) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 972878684514615316) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42333143932933) (lf 15301640203) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508069) (lf 1035930175722291258) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 1103500667102363686) (lf 1630279) (lf 1630279)) (node (lf 16175177905) (lf 7969885240535582031904) (lf 16175177905) (lf 16175177905))) (node (node (lf 46732801122323) (lf 1116978477548617756) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 126450683002952) (lf 16040468655) (lf 16040468655)) (node (lf 15034056848) (lf 7969669054559328321544) (lf 15034056848) (lf 15034056848)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 11543429164) (lf 102815008792731) (lf 102815008792731)) (node (lf 531458844581478422) (lf 9150611997831264501844) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 122059885199514) (lf 5534689831825006821388) (lf 122059885199514) (lf 122059885199514)) (lf 3350935))) (node (node (node (lf 1335443) (lf 1008911878707740736) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 9150422830154240180278) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 1103466580496564236) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7305658333195195957270) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 9150359765465805717532) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 9150611983537613340730) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 134703329247300) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 8781442903887011250214) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 1116978477548781596) (lf 14295408773) (lf 14295408773)) (node (lf 12953460911) (lf 126450951569480) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 7231862342004387381256) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 882809987549134910) (lf 3260685) (lf 3260685))) (node (node (lf 15944663597068) (lf 136350985551916) (lf 15944663597068) (lf 15944663597068)) (node (lf 9076653869361651826838) (lf 15033172054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034212510) (lf 7305586270103599759372) (lf 15034212510) (lf 15034212510)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 954875280248963148) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 8486421108292781178934) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161584323) (lf 134702523645972) (lf 14161584323) (lf 14161584323)) (node (lf 60480320782378) (lf 972859989864153110) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 112163071557696) (lf 26941055131661) (lf 26941055131661)) (node (lf 13691871426) (lf 1103512763877933126) (lf 13691871426) (lf 13691871426)) (node (lf 13798705064517816729654) (lf 972868785957175334) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 819742003734659206) (lf 819749697295401004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187619) (lf 1026932871938097228) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 7453277314084833198088) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 105565196386356) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 8855473106447699329120) (lf 16711622837) (lf 16711622837)) (node (lf 17248821465) (lf 828753600296828940) (lf 17248821465) (lf 17248821465)) (lf 3219847))) (node (node (node (lf 1237127) (lf 126452897726550) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 1103472079396962336) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192058031) (lf 828753601639006240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 12885770304) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758931085) (lf 7969624018563054534664) (lf 13758931085) (lf 13758931085)) (node (lf 1153058410180837560) (lf 891813893100847152) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14564139157) (lf 8412634126500250615852) (lf 14564139157) (lf 14564139157)) (node (lf 3557179412) (lf 13691076684) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930389) (lf 7453367386077380771848) (lf 136904298930389) (lf 136904298930389)) (lf 3162407)) (node (node (lf 14966841503) (lf 9150503893848021368884) (lf 14966841503) (lf 14966841503)) (node (lf 104466155454618) (lf 9150666049822886068324) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 12080021511) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 1026919678201331764) (lf 12953329821) (lf 12953329821)) (node (lf 864796144299262110) (lf 1103478674856214536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526599) (lf 882786897804951572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 1106026) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 8265096210403906191418) (lf 12416508041) (lf 12416508041)) (node (lf 56630687899719) (lf 1103478677137915946) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 7969759141945038684196) (lf 974931) (lf 974931))) (node (node (lf 10182981059645083369476) (lf 1008892085552283676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819226791) (lf 704584) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 909835988728627270) (lf 3260675) (lf 3260675))) (node (node (lf 12550643867) (lf 9150593961442522431532) (lf 12550643867) (lf 12550643867)) (node (lf 105015777091735) (lf 9150621005030519259220) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810589) (lf 6124985642184786214924) (lf 1810589) (lf 1810589)) (lf 3260741))) (node (node (node (lf 1089541) (lf 1116998268757737483) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 954863182198407222) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695649) (lf 1103475376589717516) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642343) (lf 7305703369191469744150) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 7527082315773431414812) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 12483117114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 1103489673596534846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108019663920054450) (lf 909828290939273254) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136348821) (lf 136349911810076) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 131948912394312) (lf 11879686289) (lf 11879686289)) (node (lf 48384216432660) (lf 828753600028393480) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211535) (lf 8781623061066245931070) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 8855256909476329340980) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639157) (lf 1117018059967332438) (lf 12416639157) (lf 12416639157)) (node (lf 53332622901280) (lf 6272586616372495335436) (lf 53332622901280) (lf 53332622901280)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 112162400469046) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1103500665894404116) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 7305631313796454940698) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309580) (lf 9150539929242110165056) (lf 26391299309580) (lf 26391299309580)) (node (lf 5167988748) (lf 134705073422430) (lf 5167988748) (lf 5167988748)) (node (lf 136356019617974) (lf 7969786166841337839658) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14563860629) (lf 8412580083304722071596) (lf 14563860629) (lf 14563860629)) (node (lf 12550840499) (lf 8412724216084984234060) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 882806691161735176) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 972888577166475338) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1008905279020531764) (lf 4228112407) (lf 4228112407)) (node (lf 2039993) (lf 1117015860944126048) (lf 2039993) (lf 2039993)) (node (lf 9445746397716005191840) (lf 8191102043237306908684) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 126452897726475))) (node (node (node (lf 1188959098322862084) (lf 704523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 125356540198966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289283) (lf 1103500666699710496) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040902830) (lf 7969759139746015428640) (lf 16040902830) (lf 16040902830))) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1117004865827602504) (lf 3288719399) (lf 3288719399)) (node (lf 8707854107422429315212) (lf 5903624711100845686792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 1071957878195994672) (lf 2007277) (lf 2007277))) (node (node (lf 14564139145) (lf 954857684774584364) (lf 14564139145) (lf 14564139145)) (node (lf 1098979476296319140) (lf 1026937269984608340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354476007636) (lf 8781532959386884407304) (lf 136354476007636) (lf 136354476007636)) (lf 3309863)) (node (node (lf 35736342732817) (lf 8412670159695316156468) (lf 35736342732817) (lf 35736342732817)) (node (lf 1564735) (lf 1117019159479009382) (lf 1564735) (lf 1564735)) (node (lf 55531914428452) (lf 8191246158425383026700) (lf 55531914428452) (lf 55531914428452)) (lf 11543085067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618414134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1103490769484300296) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 972858890352525332) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 16643981323) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589961) (lf 116560715481146) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768226848774) (lf 1103500667370799146) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 1071957877390688292) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 1026906484061798428) (lf 14295408787) (lf 14295408787)) (node (lf 35737416622125) (lf 1080987063388209224) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 828750301493461000) (lf 1745107) (lf 1745107)) (node (lf 3211529) (lf 1071965575314260038) (lf 3211529) (lf 3211529))) (node (node (lf 837756402579759250) (lf 9150611975841031946284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642841239) (lf 14227947604) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 7010429357724455305228) (lf 14832804045) (lf 14832804045)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 116553870278663) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 1035927976699035702) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231053472) (lf 1103489670241091596) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129454227529) (lf 972878684648833046) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187975) (lf 810733701947621404) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 105558888218688) (lf 102816082649251) (lf 102816082649251)) (node (lf 468422744657674308) (lf 1103492972534120516) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 2007221) (lf 1071957877524906022) (lf 2007221) (lf 2007221))) (node (node (lf 10256632915856606773254) (lf 8264952087519248678956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460881) (lf 16107044936) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 7969741112153366380552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 8781541999571487998020) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084564) (lf 8412553066105004310580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 136902151184567) (lf 136347495776342) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321437) (lf 8781343810401557757964) (lf 15101321437) (lf 15101321437)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 1035944471588290644) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 9150539923744552026166) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 134702523662358) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 828753601236353050) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879456909) (lf 954848888547246108) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 9150593972437638709312) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738507) (lf 5682227753418909384712) (lf 14832738507) (lf 14832738507)) (node (lf 8121139304) (lf 1071957877793341482) (lf 8121139304) (lf 8121139304))) (node (node (lf 12416376969) (lf 954857684640268332) (lf 12416376969) (lf 12416376969)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 999900281473581064) (lf 66526426882121) (lf 66526426882121)) (lf 3293467)) (node (node (lf 10805829783) (lf 1080962874132201524) (lf 10805829783) (lf 10805829783)) (node (lf 34088820293658) (lf 136354475212896) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181492323) (lf 7305703363693911605260) (lf 7181492323) (lf 7181492323)) (lf 918820090991050763))) (node (node (node (lf 1188989885118226438) (lf 1117015860944044043) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12282290339) (lf 9150666024534118629430) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289221) (lf 1103489671851704356) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129789796400) (lf 891813892027105312) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14161191059) (lf 8486457122796149047324) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 1026937269984591944) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7969660047360073564168) (lf 6375989319) (lf 6375989319)) (node (lf 17249018097) (lf 7969903263730184568880) (lf 17249018097) (lf 17249018097))) (node (node (lf 972878684649324680) (lf 954857686116761644) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1098979476296204436) (lf 8412724220483030745172) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967005387) (lf 891787499989942280) (lf 14967005387) (lf 14967005387)) (lf 3244331)) (node (node (lf 10625612834976808796176) (lf 9150539922645040398388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893935505438) (lf 136354877866086) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820260036) (lf 999876090070286348) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 98960878764043)))) (node (node (node (node (lf 1597573) (lf 864793387331960843) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 9150666023434607001652) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362469408) (lf 134699302060040) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720846502) (lf 7305631311597431685142) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918820095555379332) (lf 7822194192156302082076) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 12482953274) (lf 101166211170440) (lf 101166211170440)) (node (lf 15436669062) (lf 1103500667773452336) (lf 15436669062) (lf 15436669062)) (node (lf 2007251) (lf 972867686445547556) (lf 2007251) (lf 2007251))) (node (node (lf 10537312389) (lf 8855473069064303984668) (lf 10537312389) (lf 10537312389)) (node (lf 11216124826914795126800) (lf 125351439925320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 7453205256490795139080) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 1071975470918910040) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 1026943867054456918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001999) (lf 7969660049559096819724) (lf 53332690001999) (lf 53332690001999)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 125353386082376) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 12214403126) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 134699570495500) (lf 5033730115) (lf 5033730115)) (node (lf 13282196226605860028488) (lf 882787997316579350) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1433735) (lf 819740899860201500) (lf 1433735) (lf 1433735)) (node (lf 102266125508770) (lf 1116998268757803072) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291179273090748661770) (lf 1103512763743715396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 882796793409601574) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 954875278302806092) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002017000365523092) (lf 7453250292487068925960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 999906876395864132) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 864790090273521716) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 8486529217773582450784) (lf 12953526453) (lf 12953526453)) (node (lf 15101321377) (lf 7969714092754625363980) (lf 15101321377) (lf 15101321377)) (lf 3342703))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 100062672371766) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 134700241584150) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929839) (lf 972878684917268506) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 1035913683047874588) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577741) (lf 125357211287616) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 828739306377019400) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315284696) (lf 882798992432857130) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12416458901) (lf 1080958476085690412) (lf 12416458901) (lf 12416458901)) (node (lf 6863008549520194945170) (lf 125358016593996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 7305766411889671651336) (lf 66526963769417) (lf 66526963769417)) (lf 3277089)) (node (node (lf 12819095707) (lf 918833285802065972) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 101164465848332) (lf 15369789603) (lf 15369789603)) (lf 1035913685262712860))) (node (node (node (lf 221195) (lf 1080989263955099748) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 9150449853951027707962) (lf 15503646887) (lf 15503646887)) (node (lf 954875284410613892) (lf 134701181108260) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192107185) (lf 7305766425083811184672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 1008892084881113116) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 1117009263874179144) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 6124994647185017716744) (lf 15101173905) (lf 15101173905)) (node (lf 17248952513) (lf 891817192172601406) (lf 17248952513) (lf 17248952513))) (node (node (lf 85231410240267290920763402) (lf 1026915279752052780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 279253416822489110) (lf 123159530176596) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 122060556353738) (lf 8191327221019652587528) (lf 122060556353738) (lf 122060556353738)) (lf 3260721)) (node (node (lf 10625756967207516209168) (lf 1116991671688151092) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691405471) (lf 136355548954736) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099008066820014244) (lf 828750302298767380) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 98965106901044))))))
set_option maxRecDepth 524288 in
private def p32362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee23d6c7bb0f611e2e3dd87ac8ebf1eec3af47098f8e1c223b1c7c70f151c3e3e387628d8f1f0436345d98f6e176200bc70f002d1c2e38580168e131c2400b47058e0a005a037c0cd00ba01ba83ec06120f93fb6077805f1fd93ebe2cc8fae8dcf1ac43734f7f8d623dfa7c0c6b11f01427e06e850c9eef03847bb45f98d6617e21b9c6b706e50dd635b83749ec701a47b1428380d20a0a29dc6b50a75051e03381468bef1acc2fb45ff8d6617fa2fdc6b30bf517f635985fc8a831ad42a0453d8d6a14f229cc6b50a7114fe35a853e86e31adc1b843778d6e0dda1b7c6b706dd1b8635886e08dcb1ac437246e38d621b8a24fc06b093d427636486de9f071adc7c1509b8896126a569c06915a5426618980c28ee71dcc156504b8ca21bd2037d04b00dd40660679018a12f1954171477b85e2034420b831c8eeb1dec3ba5045839601841bd9044894301ac2504fd18b761e160ed85a68edf1ecc3c247578eae1dba3d3c7870f4d1d3e3e2874e9f173f441538f8a8e23005c388876ea12b039c09b509383c241fa848c0290036120a847c0f300591cce186866e84db018413640b58e6602d2806d00d011d423619480c28e7f1eec39f508b882e07da844c37b1fed421e3c98714a10b000c841c05d00dd420638a8076a0bf110482f507f81c6030a7fccff9016941f617a8fd0a0f7038c83b5039860e40e283cc7950f431f1c3d050778602030a19ac33501853fee05a8ffb027141c60349070a0a70c4482948d1882e234283ac37b1fc941ce1bd901ca0e30c0c061506f818a030a836c023018541ae018808ea0d31c643bb5067819e13c482e5065819e13dc303905ca0c716a428347378e6e02d2830c05d0271417e32084c2a0bb12b4386c05d0e191cb639680b49fab3f541364fff86f63ffa82cc05d20b1416e38c877c80ef017403b5059806a01ba82bc0cd05de3f9282ac05d1fe1414e30c866e80e701740395051882e0c827ffc2fb1fcb01747ff87b30ede09ac00880051fc93ffe02e871d0e963ffa7fccff904e1413e0f183a08f1b1f0c3c6504d845a0b923cec7870f391d5e3d98756a01b403405a472f8e5e02d2825d02103ed412602e80c7011601c4823c7190e4941160778136a0870c1420742ab81020aaa820c2e905ce0c04160503f80ba03340e181f7026e1d1c3ae503d8a96173a80ac0d705ba405281dc23306120b02388c7b30e213f2e05a8fcb00e140e6342866aa06f196431347358e6a02d27c4c34506cd1dce3b98f89063940d613d903387720e82818c1df082540be1e4843280e712cc01b8072a05b18ac36b473b8e761f1c38b502b868a0f5a814c31505411d9e0698766a04f0d141b250258f8a1dca811c2290c1209ca3b5c7c30ed540863ae87198f861c6280fc19b03ed40660309018a03b017c05a8ffb027d406e3ba877b063d4066019806e8e471f1c3914fcd9f9a0c7a80bc0d9202b013c04e50138f8e1dd27fccff90ed5404610b8438a00b0184802500f88c217c2806c72d0f8a1c827fac0d909ce228e02880a08ecf011404e4713914622d41208914808f011402381ba8e0f1d9c3b787070e261c543cd8ff48f2f078c03380c28e631cc405a470d816a1cb439887070e1a1c543cb8ff59fea01ca805c0b509261cc4804c7c30f2d401e3b787b30f354016114826ca0070a9c55550018882152424c4fff80de000c09b4ffd8e461dee3e3877a9fef3fdc05a47478f861d1a7fdc7471ff31f0c3984ff78e663e1409b47818e261e027fac00709251d0e3e287429fe7017c01a80cd1fe301bc7f7c0b51f973f2c38a47558f761d527c5cf8b06393f867f087669fdb072409b4feb8f8a1d9a3a8c7c70ea11e4e3e287929fd31d640fc4fe788260c1421c47498e921eec3b64fe5826e01bc7f1c7431fc31f1438a4fdf8eb63f763e3873a9fb703840614fd98e261dba7ebc5d50c853f563b780b50e261cd27e9c30b05793f46114826a9f9f0c747e6c0b50ef23f2e3e2872c9f93013404e440d84b63e3a205c40d0182102a7e3c3130cdd3f162af863b0da93f0e35d86330da93f0608281729f731adc7dc4fbf862a10627dec5550db13eee288852a9f730d341b84fb78d621bdc37046df8d621bdc36f4fb58d620ef43724fb3845e00b27d8c1210d620d3c1e383709f5f083409181b69f5b07cc20d4fab87863ea635a834f02520dc27d3c58d0de93e9607f86ae9f471ac436f433d87ce0fa41ad82ba86570cf419580c2842b166c049821503713e8618582b89f3f0c2415d4f9d8d6617dc37985389f37153c7ccc5110a513e5e00d802908fd3e561f383eb1f2708b47c8c30b05753e3e35b83bf06dd1b9e37c86e69f1b0c7c7c5c7671f131f143bc47838f8a1e0a7c3c7991f0b1eec3a44f83869e0dba117c22f04621aba24dc06b09353e0637d86e69eff1b243724f7d8052111c224813306da1aba7bdc0b7017a08827bcc6b10dcd3dde2df850c9eeb037c19f4f738b9a171437a4f718b7a16dc37a4f6f8d6e096c2ff449d80d6110c24e4f6d8caa1a7c7b5c59b0de93da618682bc9ecf08cc15c4f658b261bd27b1c61915a53d862a88ba29ebf1afc36c4f5d8a32146c0164f5b8db23d6634883649eaf0d241f883d495a708cc1848282956f2adc2aa855715712ade55b855f15a5296e7ab8a310abe296a7abc5550aae28ca7aac3190599) (ReplayFast.packedGroup 6 0x3bb2901c56d232d480612082cca3ff1b0c2eb8698a3fb1b2437051fb879247e637d86e0a3ef15b437151f5843a10e28f9c21d086947c623285289bff192c37a4dfb9bfe37ec0ce8d94a3df1afc36b51ed86860d9a332c4f50cca1ecc39a51eb8482409a8f4c5d50bd9479e2ad9148a22b13c488a51e58d6e1bd28f1c03100e2411c3db51e1842206e28efc55b1ebd36fe0cf8dbea3bb0a9c1ea51db846a08dc35744c389e2110424c90790985142e071850aa3b301841128704a3af03bc7fd51d5810613cc39651d385f6074c39851d18196034466c51cf824a0dda8e6c0d705ae02828e5c1df07c2065a8e4c0df238f076406151c583b6030a16ac30105aa08b415c4b298c7218d45944b218c5e18cc3158b20909317542f7483f80ae433241ac83f106a118c424483f88ca117c41f4387863210621bfc37f0d220e1a8e1c619050547063aa8727011946fe0e480ef02fd38ae1458e2aa1cb031c01890e10b7e141c0cc90e4a16b010485a51bd8616030a39dc4b10a4e1cec03851bb81ce03bc6c4473b8e7604328dcc7090e2d3fee02f8ffaa36f0b1c11482aaa36b015c01651b3844e0b2415551b18bc246be36686ae8eeb0bb418e8775055546b627c860309253ff67fe831ea357077407c81468813077c1f0830b08113e861f08fa0a353022426942df85be035c05051a787f60d541f251a58b36026c0de51a3a1b610e28d0c56d0dcd45f610e859122f9467e288854d0a5546762e985eca3370cb421c5199878a0dc28cbc3cb1f0146561e3919382420dc28c8c25306dd463e09483c106e1463637d86f4a317164437a51898b2214e28c3c0f3032d461635485f6a3070c2c20851818a2e14e28bfc44b094145f62e7843921b610d28bdc5110a9e14aa8bcc6f70de945de03e808104820b42242c6950bdd11f623e801f090945d606c80a0a2e7014426f9171888a11fa8b7c6ab0bf945b62c585170a7545ae28b853ea2d3163404d818f0375459e37f83390d1545962ad86d8a2c7096c1bb51618dfa1bd28afc6a90bf217dc02b844708fd45761a68372a2b711d42fe51598b3a16028abc5510a55455610b8434a2a7163c8a7515188ae14e28a7c18f0b0145362ef802ca2971bfc19c8438a29314ac34786d8a28f1a342f5412d825a14fa8a2c5df0bba00b28a1c5170afd0cd61928334a07b07a481e51418d7a1b6289fc54b0db144f60978374a277048c29d513986320b3a89bc109034d44d62a886d8a2670d141ed5131845a0aea897c08300fa133a896c08301024482895c3bf06ed44a60f48436a24f01fc03e912583e60692891c503018544862ea8648a0630c2c1f09030a23f01843cd90091fb24476398800d04d9446e04184f50e5944662c68584a22f014404f50e181c2438288ac441095a440a889c1db1fb544463a18720a21f068404543f585e2105c1fa510d806e033c2598070a2170bc420b91098e6a1dbc1fa51078b2a06f2882c037094e440e249908700e14406022809ea1ff077407c8196a1fb195427750fb817619aa87cc08b219e07e287bc0ff069e065a117c6af045e00b42ee8264a1eb105c0e2806ea1e70ee40a3501b839e0dec09b4615858a089c80d460f8c1e185435750f18b321bd2227c44f089a1aba822c37b208a1d2413550efa0ce11fa858c2df216143b61a6836ea1d7139c23f50e9a08e02327f4c7431fd1439e342833ea1cb132404650e38d121a1c37a50c5818e4312870c5bf0441437e1bc8410a1bb0ffc06150db860a079c83f50d983ce42623b2c227055a1d9412250d7887a124286ac0f1028d434e0f18067213143460fc808d219f1c8c3ad50cda0ce120a865c0150921432639e8724a18f40840fc50a18e321cf43a390a100e143160189082802f04e47c28016a1870d141ea50c18e2a406285fc443093542f6221847ea17700ac24043d786920f5a7c6c2ef0c0a19cc7c6826ca173152409f50b78e5a3fa285ac527021942ce1178264a16313ac050501b85da406c15650afa0fa1d247f650ad8e863fb2855c08b21531c94853c7192105429606c809ca147110c2415069a0d2420a3b9c081058a089c3b950a1821a153c09c50959fc6420a835c5930441419e22484470d5d41968418fe31fd941861898410a0bf0d0c1b250578dee3de23bbc2430ecb1d943bb505181c2141a1d3c45f0a510e7e1cf86a7074d401e80384929f1701847c5477385da1dca806c07d20193f560308fd49ff301847fc4f7d80aa3df2824c08320cd408e17790648e0f018c3834ff383863fca800c2f120a11f1e041905e8f8b018c81147c389e640023e0c07d20911efe0e190948f7b01ac83f47bb838641823dcc1c320ad1ede03e906a80eb017403a407180ba01c20bfc07f02fd09ae030826a811f01f404742ad81020ab20c0c07f0301060e03f8182892b018c24a449380c6124a045c07d011512fe04184be8923018c248449980c6126224bc063092d09be030826e84e70184139427180c209c209fc05f027d04e602f81388277017c09d413d80be04f209bc05f026d12f604184bc8983020c260408d80fa0232157c081055d130e04184c28e171f0c38547ab8f861eaa3b2c7c30ec91cf63e1873c8d8f1f1436345d98f8a1762396c7c50e591c163e287048f3f1f143cf47878f0e1efa3dac7870f691e463c387908f671ecc3de47b18f66)) (q (ReplayFast.packedGroup 6 0x1bd434086f91e6921a629b927724ce3a7493b926d00d6019c0328d051aee1bd42a286f90dfa21a274dc4a9095e359270bc06b00ca3a6a216c06b00ca10b470b8e9b99ea33dc2548cfa9c2f10b474d84ad0956385a74dc06b1c2212d470a4e8b9a0a34742a285ab10c9211e0328543095221942d58d228b9b35446aa84a91ab110b605b806b00ce0194216927b1aa2355460884a321c6353c28692671ee605e2216c537108e10b437480bf016e438c286850905220cfc37c85cd09920b0c74d8f3510a612b425584e71d163a7c7998df49e6b14dc03380651d3a341c6c0854910d13a7629b854310d93a6e05b850900d6019c0328e9b1ae634146bb854510d321a431d886a9d3713240358d8309ce3a7425a8e9b1d0e3ccc6f64e9d80d63a2474e8df11e67033401a9059208e023a6c1cd831e6612d479a4d8389624a02423c06b108e49b49418ced90a633042588cb490a7129c25684ab1e79211e2ce86f502be173c92c45bd8a92219229bcced10a6211c6c18f49094e12ac2de85370b6e3cea94ec2291fa916f642988471b0616f47a4529b84820daa2dec4a709564a742de929aa53b49b465c529b895612b425386f524ce3cf27a4c853108e360c94d85bd00d616dc94f8cc11e9212cc94e8f32a00b0bd4802529f9b0612d42588853108e4a6c2db85bd00d63cd4662929d8dea499e05b84e524ce142242dc5570a9e216a94dc06b253916f6035929b0b7a4a767a384b51e954a6e25684ab0b7a3d4294bc1cf20e914de01280190a6e49be2c9847e9b07214c4238d83016e01ac032926f0a124a5c94d84a9095e305c94e8d64a5374a5c94d926d016e142494ed2671ee14a6e0358065253335dc2518d6ca52f02dc28485b70b7a019460d806b1ae61bd46c09267094a35a294ac01922ea4a3e32786f4a4df211c035806524de4a3c949cd73252335a42528d80a51f49bc93bc06b00ca49dc6b284af1aed49de0329276a50701ac0328c1b182e128c60a5277894612a46b6526f90a6211c6c184e51ee249b601280190d6a1acc2414d8380d601946bf8d750952360a684c0250032138c29b847e908f214c67680651a1216e40b38d56906b20d4423846110a934264298d09094e12cc03585b91e9534264298ced0b723422709c0250032120c328847e9a1301ac68481671e25342625685c30b8e342429a8f3e9a133cfc0128019090611fc359904a90a733b44298d091c263c6c032926f02ce497e6ac84a51a9d384e78d806b02ce49da684c8531a1212b49414d09a4da02f443285a71a11214e9368f1b10ea01ac0328e1324be214c2ae92691ae63ccc940c4b31e91497e9408ced24be384c035816724e94a06676925f00d601940b38d50a4bf384c05b85070b2e4602709d26d1e3621d470988530aba15bc9404e13a4da33b478d887519f201ac29a847510e218e47098f489c331a441b34e13a4da3c6c709887499f302dc2834ced99da33e2709c55710c933e6032806b19ea384c05e8e15096a3844677c5b90b4d33b667684ad0956385c70c85b924bd33b60328cf900ce33b4678926d251e33bc0b68cf70a8e16fc432528f80ca33e403381e902e616e4032925f19f14a36303887d111149b62d48f1b24da16b26b7cd85094a35ba945c5db0bf121f6319863910f94a2635b8f6aa50f446c38a52858f421da2941c4ab24be3d42940c0bd00d6169c7a3527f878604ca312c6ff0de9188631286a30c4149f60188ff0a4f701ac93cd279096a12ac78a52799e2212b478e52778ade14d493ad2750966129c78a52759e1212b47865273801e1262938d0e3054149be29a856ea15300c4854808ca19306848644e4fa4de393c0cf8dbca4df06840cd8db2909b1acc37a86510c962132936c55f0aa621aa935c225249d49a678d856ea4cf009400c864d0c961202931c02524c5475e22084bc9a1b07248eb47ed8fda202c120888299af335c66c819f1a19335e0d0819b19ad499612085f0a1930234864810ca4c719342635261a37201c2881c015000a440a92bc34323fd441632585f6876f1b2c1db91f89e43194c37a483d887a441241dc83d0a9a156441d483d907a153c4324d0980d6019c0328d7f1a12151c6ba4f1b879e495c92f806700d601a478d8f131c723acc2a386e50d92219c3038f20a4bf02f42d3525d84e61d2409f525b816e141c7d39259816e14343268506a4af0f3c92d80bd0b4e152c92b888b108a123c92c525b817e01ac03486c90dc2189437b866aa4b316b4432525780d63c4a40ac41706f6205292ac58f0de945be8b7836ea4a7176c31143f5838a0fd2928c2ef223d493e1778fd48e0f1c1c136524d86aa0f9a925c43d09461242924c9010aaa242a923c225248b0bf41365243803e00940158f5d0a79490605d866ea47f114c357523d85ea09ca91dc30305ae48e611982baa46f03f40a3523588a6131a919c089035148c638086f4a45f1b2c1dd86e2a45b118c915c5d50bd548a6347852aa44f0ebc7dc522588c218e42f5522383b246f2292c6930a4a17ba910c6f3037206dc02680a0a43f176c2fb521d8c5a486e2e985eaa2e317e42fb805722e148661a9811d06e9485e32a809b05c948562b4916ca42734bc75584a71d5948467508eaf0c823ada907c6c923f148360828368a417094c1bb52098abe1b62903c59d0b61481676a8ddf058e) (ReplayFast.packedGroup 6 0x1ac27384db09d2205435a86b1196a12c42b78cc0902b0334019806b00b61bd48718681102a0bf468e84b31e624a1c8414d1d85fa0334035805b1e8a3bd488d90c08dbb02dc28383cd00d60df40348ead0dba37342738ebb09663b0a36ec06700d601a471380e7190a02dc28384c9019a00cc0d0883b21921c9429090a11d8215bc36e925a902b3cdc2598f4c885f0f341be80cd006620542174d058b86381a40ad0a70eb910be2d483cd019a07e4035837d079a10bc2c481a1020a20549338de7096637c240ac06700d630e403286f50b8e05ca217c19900d6019408280b700ce006404f859309ce205465a842e902b02dc00c809f09b6164c03584b1102a1a7c6608ce38b7215fa40ac0b70032027c2c9810500ce0194217ce0702e50f36035806506fa019c60b8d511a0a039c40a83cd1ae610bc68e81c302721d1c3ae8d330b8634f40648ce29a7b170c2d4806500d6019c68281c3182e07e40d08ce39c0e338a699c06500d6019c682837d1aa220542178d1d0386039c09c874b0f021d14032806b1a3a02dc283850d0ce2357c69980390082338c2738d649a671324391806500d6019c68280e700d234cc02d883b19c6139c6b284db1a8a35c469e843f19e9351605b8019013a0b0c034806b00ca34cc16b8d4505de034418f483b834220ea6afc4c90e46019403580671a0a347407380691a66041405f805b004606648d2885119c6139c26d8d651ae2010421f8cf5057634f267ac08104521c22428c03910770324046442f80d601941e6816d1ae50f36032806b017a02dc012801910a214842ac85270aba359423f883b19ea10bc2c98221079a21d2217ce1300ca01ac60b86f5085e3dec37c886a907721442908025003201ac03285271aca11fc2cd8d5f107604140de483b842220ea6afc025003243aa428c10510a133d603280670a963f02428c54b22da2142449c039033e043243fc73d0ea5213601280190b2249ba418c1a121a1205640a85a900ca01ac0338d05182e0df40828025003220c468e81c319ea170c2e385690ada213427e847f252a35946718041034203240fc875b098e1c8c6b884cb0119213603580651aee02dc28484c9112618e431d884d10fd224e03580651aee305c44986372096220a67ac83100ca019c0b948898072216e06490c89063019403580671a0a16fc2e48d750a8a35ca40ad259016e1434283806500d60df46a880671a0a216c6b9816d1a3a01a469981051aee0f3c2b7859707720f2441888151af218144448cf510f92056032806b1aa2019c682885b1ae605b468e80b70a1a0ee41e480691a6602f43428d4520c220546af4831817e02f4035806900ca188434284111a8a357c20b88309c17165c67ac47519e7461429f485b8a8a154c2ab8f1b10e914ce30382ef01a2447c24c800f002a493a1bec85b0a6601ac032837d24be35421bec85b06fa01ac0328cf302ce33d2703c5c70dea1bac05b84eb252a142269dc1e900ca016c69d873723a2032466e4d3b85de34ea6c0c4f7017e01943ce84990c0218243368d849ad302dc284864b106933ce299885b19e60df269dc2f51a75340e033806519f7340c2528d0a99e733ec03284a502ce33ca67dc06502ce33ea3dcc37b0f713556863908290b736042598d551ad2216c0358e149ad314cc6b44df58b9249626c0c06b0a663554784837d02ce382a6bdc64b243d35a603592749aab14cc035927506fa14cc25384ad02ce383a684c025003211fc05b85690a0d33de3d084bc90d305b40de485b82ce0df229bc2a71ead14ce1be85330b8649b493385cc8a670df429b859d0a6602dc28384d510b6138c298857e90b70f3c2b74533a4da0df405b806900ca14cc93385cd0f9b49c428645cd8b8e1bd2299c37d004a006429984e308fd0df605b802500320df42e687cd10b6138c23f85910a0d216e035806510b635442588f0890b712ac2518d4e8f9b17341be806b00ca381c6aa8f111a12129c78545cd86fa009401080190b9a164c2ca859108fe216c93f87cc90b7008400c886902660f1c42d88510aba21aa434c06b00ca21a467a84b11c1521a625584a319e51f36035806519ee38442538e0c8b9b0df437686f124b510b60f985b486fb019c2e6837d095a12ac7238537085a17341be84ad095621a43e68ef890d301a4763437d8b9a01ac034837d1d8212d4761437d8b9a01ac033837d108f390425a8e4486fb10b42e6806b06fa1f0e77984b51de90df617785cd019e14dc0e8842d0f86211c7f2907506f20df443484b50a8a0f3c36b886a90d301ac6608f2910d21bd46a4d2671b0521a605f80bd0e0210423e6c4f700b607442a487cd10cf033c177872d1ff61c548424847908e02dc283806900ce016c43484ad10a63be47638e4709aa139c06782ef03a23d3c4338df490d3211c05b850700d601a4033805b1de639047608d83019e074417784d509ce3d0c6f68867a3aa00c4432c7152105211e03584b50956211c43285ab1c2a057c74448478aa6155c1e788748f8749ec2e6c06b00ca173470b842d0a6e219c3e1815f108e01ac03380651d151f0e05b850700d601a4033806500b635246b98d071a6e13dc0e88d81094a181c6b484d509ce35ec67387c301964942433c53700d601944348d7300ce341c2a480691a6e306c6c084a50c0e35a443392670c42))) (q (q (ReplayFast.packedGroup 6 0x23c06380cf1b71023e68484c902da039c05b887520321c543a1842f011e211c6e086710fe316e4286408fa0321c5c39180330fe2023a43ac4ad1ce9211e256901905de1c743c0831f1b861fc616180e720321c543a1901b0e2e1c8c256803300460234163819f1ca63a047d08e708f771ed41e684ad094e16cc2e2816d1d091ed61e684ad094e0df42d980b70f6a170c28384c909c613a443a47b5879a12b4253837d0b6602dc02d87f10f6a211c92c850d0f761f0c62d8689197a1bd262dc7c31de121d60668de9034242a23ddc0cd0066425405b85070992016c25680e7017a10bc3dd8489091a09a42d38df6908f070c066803301ce009400c85a90b7215a462d884708fe13244188875085e37da423c1c301ce211c3a3875d03f206846f44c5b819a1f0c84a8847885e3cfa3e1d26d0f851fc606683cd095a129c1be80330b66039c03487f10b7215a44238875085e32243e18ebc90eb033484a48478b6616e42d481c306fa039c1e68069108e372c75e81a11fd210ba423c5b30b720df41e68069004a006423f84c901ce3744765883b222210ba3f8c033016e01a428384c90fe2211c26a8dd11d8a21b641d84f1088221ae390884d8f3e12f2423c0691d7d1fc605b850700d2139c75f47b583860334073901905de1c5438c87431fd61eec247848d2239122e03e82250916416424491b88917089403e80c720b21c543a18feb23b204e424580af04d916ce1be8065020a019c2d981728b7b06840cd8db48b6716cc2df83cd0f6a12ac25685c50fe21b6c2de47f1879a12b42558f508b670f342e288470b6616f62a487f08b670f3442385bd0f6a12ac1be810500ce01940b981e90b6516f643a85bd1e35211e1e687b5095612b436d47b58f6a0f342a3886c8fe30f3c43547b586fa0414033806502e6019460d80691a6e17141e6837d016e1ed428392590a1a211c37f84231ac21bd41bd83b50782083c2cb88190fa204243f8484780ca0f3405e80b706fa1ed41108507108e339c0cc84c903d221342d38d7e909b0df401c80e7079a152421788250e8a1c8c04680cb083d211e0328c1b0f864a423dac0e700ca16a42df8d7f03a213dc2a4842f0e9a1ed42d045c580ca17141e6925f00ca17140348c11016e213427188470f9909a601c807d01ce070c41d80c90e4a1c843a3870b0e5a09a409b484798b60df4082806700ca211a426c37d020a02dc03380650a0e316c423c5c902ed1f0e93380b709ce141c28486fd109a1bd22e2c3cd016e01ac25685c5018e033493a92791bbe39f427385c90a0d17161be803321060f34256837d006602fc05b806b00d2019c02d80230e2e1c8c93a92791d6a38ec62d85c901ce141c26484d509ce3c646ef8441011e33d416182bb1da910be0e8842b8a9204e21e6c06b079a10ac93a85c5079a0df4035842b195210bc01980b724ce1724283850d0992138c2738ddb018e420c38b8723011a06643128f7a8b8b0f340359279085710bc1e6837d00d610ac6b287c31aca34f4936842f06fa0f34423806b016e34cc2e28f730a0d211e42380e7019e041405e80b700d601a402d8d731aee347425a8ec31e8a0bbc80c87150e2e1d0c391901b1e56108c8728d711e95347606780bd016e01ac034805b1d8234747a182ef2032108c38a87170e4643946b88f469aef009400c8d7589aa45b423f4d739be212d46f64d7183a24752423c06b00ce211a6b2c16d085d3526165808a9a8b074409b4d3d885e0f34035816d1b053476067806b00d2019c7208ec11e520bbc94b442b9a7a34742154d3d9bea17160358d48885701ac08280b7004a0064215816d1b06141c23f84810b8a14ec35482910bf110ae2158d3d016e3dcc871850c9a7b02f405b859b20d534ce2738d829a3b01ac9368cc508b312cc65a442f879a0df4035842f1cee347473984591a663a240358c6d016e12d47438d050a0d34ce0358d3d1d11116603580671c3e039c0348e690066016c01280191b7a01f40638d451a661c9404684c90522398c82c82250e2e1c247ee8459021a3a0c290847e9a6701ac6de80c71a6535160358dbd018e019c70f80691cd200cc0cc8e4f1a8a39fc6afc1cf1ffd351601080bd032e0f4403591cb1cda351416482911cc53516034806b1cd208a417a80c720d20aaa68ec37d00d6019c2178e1f01ce01a473483cd017a008480c82ef0e2a40943a1901b1cfe34740cc8d451b7a393c8e581971cda0f448db4d4586fa0f34217806b1a3a06640338e1f01ce01a473490190e2a1d0c80d871d0f020bbc06780b700320274161841b063934f625984e71d05347603580671c3e039c0348e6920321c5c7ee8723019e00cc08685211a3a3a0c2598e889a3b01ac012801908fe1324273808d1b79316e1be810500ce01940b846dd838603346aa442f885e070c033806b038e390c1e6837d00ca041436e88158b7205ca36ec06700d6033401980b70a0e132472284b31c7a420c27387171b4e1c8c41d442f879a0df40668033016e10bc28392590a1a132436e881518b6163468e4d338066429a68ec4c9019a00cc035805b0dea438c3408d1d0966420c38a87170e4620ec6eb8df31bce0bbc26a911b1bd534760198df11dea20ec823901898b7041403580670d661bc49368c5b196a30e40de80e70342432423187dc902b02dc28692590a0e) (ReplayFast.packedGroup 6 0x1fac32a884a99fb0d541d04cfb879e3de23f5d12d0fd533e60f483150871212e896884a99d71b24674c3cf0dc1339e36491fa99cb1aac3114ce18d5a0e9266ec43d0929336e86a817a99b30b143bd4707a2061c1a66bc229247933560298132991311944244c5b9eb622ea2dec5bd1b7e3942595c5910a752c8631b86310c762f7258ecb2d0cb62cca450c5db0c39227e4e88af70212237243ec6290c6e18d4595486d96462c8458e47c980621f2242dc0d32201214644e88a108ca227a41ac5170b0120c635790670fbf178c01647cb84663e7a3e4c0c721550f1e1e386e08f8716543dac6fd251d1c460f184108b8b08ac14145338d761b5a1e6c3430d310df63049244811f019c1e6808f06fa14cc25584ad1c8d14ce03380651a0e12a4685437d80ce019404785c5079a0df4299816d19f914ce256806702da38821bec533011e0f341be810503d21ed425384ad0e2233e43e187c90f96019c05b806b00d2496428686f50d0236a47148e4b0c42068430487de8f97019c2718e3e8f87129c25680670f8638fa3dac533016e141c1be808f00ce01943da8cd5034207a429983cd020a02dc3e492590a1a1f2c2718cfa8f970194033806919fe301403586f50d02342c31086070fbd1f262cd81bc8f6b023c1e6806500ce1f0c67d45b383423522299c08f079a0df42d985328e23019c9368c588b6712b42dc85c900ce16cc38881c71c911c460338e208b6712b42e480671c4212b425380670b6638fc03387c31b5116ce06680330b5206846aa453380ce019404783cd180a17349338d02891b06b404f448b807220c2244c76904d9023e1e6837d0b8a16cc047848b0a6605b438880250032120c2b4856b0912123424084c901ce019402d87c319ca1ed466c448d80d201943e18cda8913006401284810992120c29080e700d2019401c848910b63442244c0850032009424084c9017a02dc032805b0912347c28684f108821f243e58d1523a212340e885a71a411f2e035806900ca1a14691862125191f2617782fd1a2a1a1469247118f9249b40b68d090992138c23a8711007201a403287cb1a2221b469a47cb810a019402d84891a2a347c8e882ef09e2110424681d11a4216e4934448d80b6122401c808500fa039c03280211fee12341bd872319ea34640468d130332472c66b4489807201f407381c30192122441d47c982da039c034806500b61f0c6848ce519b2336c26487b5810613c422081c30f6a337406882ef10f91ed668484e324da1c4687187b48a67122c29985b289131c943918747091a04e4059848904d114ce26a8d088917023c2d985c502da0df407383cd016e01a4032805b0e221f24299848b03861f2c28384c909b620d46988d4319c20bbc06881a110a21c8c2464835816e141c26d84c90386039c032805b087a01042528835016602a42468723107633aa41ac0b70a0e136c0328ceb016e141c264806900ca016c1348d388f9705b43e4848b01ce16a42dc85690f9610f40208c5b106a1acc6b485cc98b7070c03284c909b6316c05484f7106233a262dc06900ca016c62d8d2d04d2337262dc1c301ce01a403280d11062336c62d8ce88f97070c03480651a62350c6b582ef01a2152427b8ffa8b9b170c2e64533879a16cc04787c90e2217140b6837d01ce01a4032805b0a661f2c2788c891a62346c6a18d5d05de070c0689088991301942528d23094a01946a584a500d2019469c80d10386039c032805b05de3fdc1bd8d628f9701943e54533879a16cc04787c90e2217140b6837d01ce02fc034806500b6008c2998d1f1a6a359c6a381c3087a010406882ef091a1d44391870919ea089469f8d2919123e8415c8d0f07a2066c8df4c8985860b648878ce48f77070c0688ffa8a670f342e285b3011e1f24388816d06fa02dc3dd85330a0e49642c684ee8a671f240b680650b8616e42e385690a66070c0e88d208a67322437a844109e202fc03280230a66132487e84fd0576339c2528d2300d2019469c844109e2019402d82691a7633a42a48d8099cf01a4032805b1a62346c1348ce08a6701a40328d691a62346c6a18d6b1ada15242994c8980ca1bbc3598c1509de20d23ddc4f101ce01a403287bb0b72341460e8c071816303c62dc1d10a9203441778ffa8f7713c405b80650a0e496427487bb1912070c6738c5b01a2352a673c06900ca352c1778d38991301946914c5b816e141c264844109e2016c43eccf709191eee05f80bd00d2019425287bb1a62346c6a186f50c0e070c06882ef084a437c7fc48758d6a1fb6358856e8f931fb404180650f92136c3e5cd67094a35f23e4c0b700ca141c3e485691a0a1f2c22f8c148fdb01f40328ce1094a33aa246c745091a1cba3e7c3790811123624681388e23023c2d985c5079a0df403287bb0f6a1a146b7806900d6188434383cf00ca039c034805b06620a441e185ff0fda34e46b68d2b0c1210f402082250f9e1c4492347ed80ca129443e87ed1a4d1ed605b85090a1a1ed42e185c7108f195437a47bb983e129460a47b5817e02dc1e4833e8917019468d84a51a45023e2d985c502da0f3425384ad0f6a023c3e18e84811f1ed41e684ad0b6617140b680691cd61ed41e6837d006616cc2e280e7011e12b40b6805b1b86031c24582911cc9023e3da85b30b8a05b41e6837d0f76)) (q (ReplayFast.packedGroup 6 0x63c15a91690372160408280f703d2052428786a50d521ab47b683e707de076421487e500d201ac108815f074a418431387ff0ff6216440c925710ad1ffe3ff8dbf05d20c5420e8827233e20923ffc803233e1ffa3f2c02d1a8e0f6e02982e88033163400c85810d3e1a94354851f0fca0f6c4478b971ad240ec26282a50976126c3138b9b0c8e232632d8b90911f131415284bb172e3e9c37e86f7119244844478b8716ee36f635e8fbc911f44845b743db80321f9481d858d0b02147c35486a5098a12ec44783db1b7a35a46f882a50c3e44845f48bdf0cb6191a6dec4c51b7a23264648deb111536f615284bb09fa36f26f6c6bd14010f6e26282a50976233c46483db1bd708b46f54de988c63e6a447c0190b1a16042878a1d1bda37a437c888e9bd337a450e4df1919220444454ded8d3e3e9a6f5c4d50bf937a65dc8bd112523706084919e91170b0405f802c90c304248f34811845a17e23f2c58d0b02147c35686a90d4a1a7c28784c5054a12ec15a83e70dea204444586f910c2131425d888f0fca00b44648dc11bae379e2a891409baf44845f54d6f8212455a447c88f021224a2447cbb922ae2ff2445c2b505660a946b78d69098a12ec4458861972e360446488610059222e26284bb111e36f4464802d00d201ac31386490bae222a6ded1211b7a37048cf8109123537068908bb0911f223c01680991bae243c6e081090186101c8f68a629baf24a4084852b1ba315642a68b089b9b467c52fd1ed14bd372e08491ec9adf1bdc26285010976211401680c31192101c6b7912117122fac5e291df14dd35be6b78b969b7304242954d6f97fa2f448ef8a74908b023c42248118b1a160415a851f0d520a9426284bb102200b446489b9943a233e8908a12919311e43f0c2610bf90f6e3fa802c80330a9425d817d00321f841ed88c91ade26d446748c9854a2aba1edc4bb054a0f6a3f0c8c909761f8415287e5911e1f9443089b58212192434a8366919320443f048738d2614a2438caaf224244cc55447dd8fba223a1edca1d0c921a541ed89b890ab075406147e189fe35ca00cc17d054a12ec26d801910aa21c43f088c9226619244398a8e90e312ec15289b5140e192434a83da90ab1314438887910a921c615284bb1b7221c46b98dbd1b832dec48781091b81370e02b82e89b83016c6dfc23b06d536f68908bc49b730a9425d8a029ae344843248b77121621ce34a8aa290e321cc8908870954704241b34aa18cb21a2a3f0d133154509a68998aa08033136c13480188fa304241b542698fa209a425d817d054a35c40be82a5136e36e40be82a522421f840848dbd22662a9c2ad89d593aa14aa6dec2a502fa1bec4148da89b7305f4557d133155d1fd604787f490ab0ad40ca8d73005a038c13082e884d309a43e8c4d50753095c2ff4269856a065426282a5097609a442a87d084d30ad40ca84c504d2143405b83a89b6b15642ad8b229b53448456f47dda2422212134c2a509761bfc28086f71ae62c343ee842d04d130ee23188489433095c2fc49d58d261922465c6b9143227547e28a1a8fc344cc46547dd8fba44843f04839811e20e242ac85922422152416c637245920a60f981a284d320a4890882c803300641348c3a9b072e5c6c0d1211711332e2a98b70987705f41528d6f13f109a600c84d509b6163426284c91af214346bf8d7713e643fc6c188071b022c3481d86f5093615bc65c8c4f187633046438ccb18ba31bc031843d09ee09a26d3c30d0d15360e199902e9b031ac437a4d7f803a006c16080c1032d35e605d80b90582009c0cb4d7781e604ca586c5590ab615345864c35821214ba616c54b0a5d309625d89b6900f0754110401989b6163426282a5058606541f183e1056a1bd400c87d19ae60ea601680e304aa0ba202dc32f05d10066359869b0976132400c806700d204cc1d484d5100e2184035806900ca016c3e88c250212023c6bb4c2598a231246258c43189a300c0e9803d05f613dc063900c8fa301a40338c3518463094616810906f61f426bbc06900ce01943e087d11826302c1bd8c04919344cc4644a03940644845034d738566064c0614d7193de35be8998a9693e70c2c8e581df0042030a4f7c9ef224227ca6b6c52b1ad71a5c1b348cfa266233a6b4c30d0cd526de50e86490d2a17541ed89b69acf1afc35c83a9136535967af89b29ac715642ad89d8900f201489088069ac3032487c45338c5614ca2d9c0d10b65122e064848a9aab01848e94d4b819a07e26a4c2fb2089224e074889299eb018467a485390a6360a594c62b1651351e18291c89a8700e48874d3f81a240023e3c4f10f8d1f1617c87c48f8300c43e04d1d8b1e3472425c58b109520ee01c883a9a7b18a48ce4d3b8622470a69cc1e720c134de0ed90e09a6b0efc8b14d3381b242c23dfc05f0f7d1ede06387b69a630d3c1f24d2d8242489a695c3091ecd34a627082db1a4f343c68d80a09a4b013c1324d23898e145c222853e9a43131c0158451229e0afa68fc6090e0d34760c785829a37007c2634d198de634560c78d138b021ab41f54d1180fe02048994d0f81760aec01584c69a170c340614d0985760c0414e4d078bae1922682c1230a7d1fae3f588129a0708742e74cff820a0daa425c18f10691fae89787eb0ca2213a3f5c88722ee) (q (ReplayFast.packedGroup 6 0x283e3238649224219642e888b31216163c0c789b98c4e1a942c041a9803235c46fa82a5097626e40d48ae522422b720d4c019137235c47348d1b033204cc6fa82a51ce212ec50781a90ae535c637b84c7005627566d382ba8ae7267c5b282d117c506a60cc82a5097606a42b985891ae115ce08482a50976037c8908bc31d8e1bf481e89d4835312ec1529121021207cc73186f10ae63b1c7658d0713aa152c84e81a90112264a765d12123da291432483550d9617443574ec7932e48cc5ae4e6383e616a425d82a5224204240cc8d271a1e398c40380df1b16265c0448b5c941f286c49d91210c8e192448586590ba22162168c24101120b424dccdf5137204248a489e58aba154415284bb1c1e4484582493b9276283c4f28465011213426facdf5098d3b1649d89e50112069275ec04f013d3a1675e8e8508213b0e1a18e82943307cc74e841f06820c5450c83649d830cc41714ebf9c1a4522743c55b0fbb1aec36c4019803239943ee8e869d7b02ec19284c705ca007c04f4e8586663a1275dc23b0bfd3a7e1988dd69d3b07cc1f583e502fa0fbc892841d010a0c541724e8b88ca3a2608489029d0f0cc4742c2e305ca095406c809e9d0311942664dc18db21a3c36d8f5b0a5217a448d4b8f8d7a2b5252fc331143308ec17145e588a617923eec0190fba297c50c86b31ae60a946e08b8f172a2dec5c58afb0abe3f0a5c7c4bb1d02341c5c74e818976341c3248b790d1a482457c4a5f8dee297a50cc0190fba286452fcdc10662297a50cc0190fba286450e8e651d0224a2741c23b06c93a0637686ff0d6635cc731817d15ce04244148bd09cd70a8c42d82e89cd300a42634dc18bb617dc6c1c445098d35ce37e8d6b8b121bd250cc7dd054a12ec32485d114312efe28f81950b012d2625d912094d747b45354a5f8e661a2a485ca0f1a0e2832481cd6b0a5920665b2855b16a51f7615284bb1b0626e415280191cca12ec3ee80df0b1220642a5909d121644845a484650dbe243c2a689028dbf152c0848d730dbe1b2c52f4b49969215345a9490b9216341c5d5854d1781242e5df854d17512066152890b224220644818e7511d52066890810910322d9a485cbe5054a246c08489d48fbb26e415280191cca12ec3ee91211216383c4938b65176e04242328d738a2214b2485d121125204248a48b651033119429747dd93720a9400c8e650976206437e85891b82242c2a585cf01c21f746b9490b9216042448c8e29a2822402485d1491f762eba40cc819054a242c7348dbf9c522f0a40ccbe31756206448b490b854a36fc4854dc19cd639b26dfce7f178637045d7490b9b7e242a73fc109229139d628891f09ce70d548d84e718896131a736c5810d5a0f9a735c01907c2398a734c55b0aa22e848908b9e9ccb163c0c78e638b0211442634dd784ae0b8a00cc01909b6375a729c355080e0f926ebc33105c935fe26d90e305c935e603f807d226d359e2cb84d5230130961e4829a955f046c0164a038daa27ce35e86bf14c126de3658fb4919f14e429d8445211d222e2cb84d50a7121c631a863716611fee05c850c87b718dc2f842b1888a392a134c5970a2e13142c083db0ffe09a404d818d031204b4445822d056241fc174412d8b2e11dc09642698a2e165c2c083db098a35fc13484750a7e03cc44587fb046e17f2134c2690a2e165c2c083db10e1232e2b5853a90e305f415284bb10e109a613485170b2e16041ed8d7913e605f426282a509762abc61288cb136e11d42b48538919735fc87f903b0b2e12ec465888b01fe03cc29d854b1446359c36c48cb8d6a0a9411b822d23b6456c50188cf1195309637c8c24955f09a428b85970b020f6c5578dd7004e065c0ea85690b9d375e28b85970b0235fc262888b01e64852612c5170b2e1604557cd790a1909a628b85970b0209a407984d50a7d09a62cb86b50a2e16041ed8d7f02fa131415284bb111608dc11691db22b61ae454286fd0dee09a46124a858b2e1ad437a4269955e44846eb8a85241209a2542d1331509393e2af855717410f6e26282a509760f841ed85171c9e01a403385970fba11d429c853f0a96059c1cf8e53011e3d7c40b4e53811e210a727c5970fba11d4725c56b0a710f6e0ca82b50a2e165c6b9802d012a11dc29f80e307b5392610791a49c8f0c2c722c1df081d38860828f889437388450d4e438aa2156c5cf4e4186860da271fc6b10df21bd271ec2a5224138ee2a88b9e9c5315345d74e2781be2ff2710d1211421387e10080c29c2f09fc3104e15841a06e2709c187037138460c58113037526e615284bb137137d62298df49b4f0c046d34811846e2042707c5510aba2c22706c55b0aa22e82703c55b1ec137de070850c9beb11142fb4df18aa2240a6f5d121123536fe890864912321a348b24d6f8c6a1b6a6b4ce190dad336e0be88289157477c4554b7783e606a2447c40707452166364861c90af15542af8af2904f07cc2d74825821206a240cc5111add037e35891788033037c00c47fb845a0984445415f8ab614ba06fc4c50b1a026c0af87fb037606e42c0851f01be0ba411680531115037e3ff80df040241da3fdc15f098a06340c487fa9007336c0bc47fb81361fec17487ff065e41da3ffc023017e0b023fdc22d04aa222a3f2c6b12319057e04d858d098a) (ReplayFast.packedGroup 6 0x8ba4dfc41f137e0b4a4f5c5ff0bf211e48a6489d82be13f4195815f0b1a006444e49bf83420daa4dcc339086523d62aa89ea913b27e45cb897b17122dfc12091e9109222745ce86b10c4a2c0456884af0859227631c8b00908707cc20f432b82be13f447a801902be0cac4598843113a239c48488191f36231c22b8ebb20bd227600c815f065622cc421889c928f156c46d489d9226239c4978559113a4a2c11d8c5a91eb00640af832b1166210c45d48b38b1a063c4c085810d521ab47ca83e70bfa0c2c26f82bb0372107401192229087057c27e884291630d54441c6cd0749210e0af858d06561acc31288430212220c56c919f15a9220e421801902be163425d810911062f444c891ed14ce0d544df4883910622ae2ac854d161d220e0f98109034623d4295484382be163419586b30c4a271c50589db03e615642da47778aa21574581432b8eee057c2c68e270eee0cac0af858d003212ec42188ab117622a412088830482417c424846311ca214445e48838dee212423188e49087037c5f547778656057c00c8777108613f42c68883031e26042c086ad07ce0c2c15d8023083a488c0db81051d7d220e487855b1b81210e3bb832b02be006427e84bb1086220c455ce3d1301220e6e085510ab623fa421c58d1236063c4c085810d5a390c1f3830b0576008c20e92231cc606da3bbca1d0656057c25d8777142613f42ea8649054a260445588b08eef1ddc2ea8649054a27bc4c088ac8eef0d542c688b3100a063c4c083e70616101c061841d81263852195c15f0032107419587771086042453589bb23da251a421c8430dfa220c4dc89bb84821f424dcc851133d220e37e885117c5210e0848819179e467c5db48198dee21423bbc10910c245242a884fd17410cae00c815f083a04243bb832b10324a6c08491ed12992066195810923da29ba195c10909760cac89082a5234e2064421929b10a2254a421c355021226fc428896108c614bc2ac84fd131d20661aa81090b1a1bdc40c8e5307ca0904202884908c6140442180c2865704242c689b91376292462483fb01be05f40c9888303460cac8944a4990a22b724ddc10913720d5425d89bb137f04241b583670d2a192415282c9058a44dc20c817d07de0fb24ddc851132d26e637e86f71786467c5d747778032057c20e81090eee0dac1b386970d2214b42f486d68eef00640af841d09fa1dda20ec41d1439202e0f4841e883b12ec20e89b91492284c2c684bb167e44847eb82a50cb226ec06f8d131016064c195868a937726ec2318f9b137d2cfe4f789a91ebe156c4f149ad9ebe26b2524ca131fae13f45244a638d5a0fb2524c6590d160c5420f81f3141527962ae8f5e93731bf437b89b893830cec84649b99446282c2ad8d64883b163420e89b91382279425d9121054a469c4dd89ef8c7248b24e0c9c1234e0fec31287cb0d360ed467e49b99372279651188518d9621424dcc9b913c713f450549b98ab610b2428c3bb0dc115ce13f9032883b1bfc4e384bb14264484152857302fa0d5415283e507de1bf449f8a0b03e64494163841c85a31b0c816415f82be260416888fd05a2006425d8b43141e25ea168c15f1302006416888bb10a223ac452891d1bea245a48ec24108ca26e449385ef0d26174c294891d0a9642724dcc5ef0d2637c429448519bea214244ec9231d0e244a428c01902be26041688851097623bc4ca891a90a312ec44e8851099926d6120905e932b119489084d1059232224c0c58f1a2925de228923e921725a44ca84650a5a14444c042d19bea0b422b9c6ed1a250b4616880190ae523d6287817d0b01206637e86ff0dee344c4c78cdb12a515ce25d85730976042450786de8eef21845e246dfa5362d7a2b9c9991d0225b2168cdf5003212ec1688e8113d10b4625d82d0810f44842328fd705f213446448089010e089c3bb91b285a3278c507893883531a7c37a415f803237d40af81a9172e0a9425d912111ea163c69041a982be00646fa82a50ae60b443e582a51ce212ec0d4457389760a946fa815f13dd0b464bb8b3f05a22e0a0d4d1211a0e191c5c086590c41057e0d486ff0dbe057c00c8df50f9639c425d857311d63a0448b46df8b1e15d60c786f50d3e16022b9c2a5097615cc2c78dea8ae71bd434f869b0d3a16040c791211a0e191c81b891482bf06a400c8e691bea346c15281990266057c40c89b5021212ec2b98b5b0fca15d4624890b08ca1b7c297490b92d2242c52449b5854a12ec4da490b8482390240cc4bb127639c425d86470c92448432c85d112162164508415f8dfe1f2c1528e71097626e44f281091a4e1f2c73884bb16b62f742c48575103211948f68c4902be298a624c35507f60f9a40cc6d110324522621c6cd19f92f7620a83d10dea1a7c6268c4318a2308c2c0806309ee01f40be83e1034631248f681c701920bec8844b5b932a2d6c507c089099d279608482a50dfe448432486930a56152c2ad8e3b0b12340a4dcc93b0c8e448432c8621121506a600c8df51a4e1f2c1528e71097635c40d489e51372249c5b28be30b1e063c0dd84650b020414287852c937344843248647123217442eb86590b1e063c4dc8bdc93cb06a400c8df50f960a945078e6513c9398e082914893cb27946e04a0f9ce212ec5078e65116d369e082850f0a55))))) (q (q (q (ReplayFast.packedGroup 6 0x192c327884b097614cc45389190482175489084d1054a0d0c8d388c48a670cac00c858b03461ad4312864f134e00640d1832b0b161ad4312864d0976283c5b544d186d220e42f7432b8032212c19588bb0656068c00c858b0d6a189425d864d0c9e27a4507893e8657068c00c832b0b161ad4312864b0c9e212c48d893b0c72239a195c1a30032145c2c585810d6a1894326864b24c6193c0be8bbf09762214299832b0baa12ec2688a0f244a258a299c6b50c4a193432788b5141e14cc4ce48b596c629244b6488596be28ac4cc48058b16145c29c916d088a015424044d196be2bc4527863923dd068e00c85170b1616040be884b09a2068c4f0892f17ae221457541a3803213440d1884b15d624bc2c584750a2e14fc27e81050b0205f44148bd68fa7177c12685f889a3068c00c87d3100a11d46bd85170b16134429c48058032145c2c584750a7e041429c854b100a222e70c86d8900b006423a8d7b0a2e162c29f81050a72152c425858102fa13f44028829115a3f0c45a4805940a3f0c4e747d384d2068a268cae30d7644fa134c64b1be906962ef824f0bf1068e00c884b04d2145c2c585810fa6068c25d81a509a2201445388e5048226547eb862d0cb2248482f88c504fe426c310480595d6162c28b858109fa05f450c898f0482162c28b880489a3069400c884b04d2145c2c585810fa6068c26888ed114e0904424846111c913460d282690fa612ec4458ac512a602242688461157d222e00c85170b1616044f081a504d21f4c25d888b131e2d5404484d108c22c62445c5170b1616040be8a18834b1f4c5f541a382fa12ec49e888b09fa22e450889c51412286c0f981a3034a0414164853f1153115c424488b917227140be89e113ce2824044912490630ee449a4805909220e41b547d384d2006440288311116006442585170b16160425d87d3126222a489085330a960a9429c845708ee2124467823b0e260d6c13c85e3047124c6714854b1acd222e4458adf12aa242c31c8ac09117145c25d8931126e152c44549379eb61b6c120863912c524c627e85170b1616040be8937020a14ec2a58930926f069c414836b06ce262434a82c90c9124c636c8999178a1a340f991250c920b1c20f48318032212c13488050a2e162c2c089e1106224c4454854b126d22a67ad8241115124c69248e28906309a440284bb0032145c2c5858102fa278441889310baa2b1c9128ac092632b0c515894e9063006428b858b0b0205f44188885126e152c49849378b16145c6c1853892633d6c12089909063145c2c5858102fa12ec4188b4f14562622418c5170b1616040be81f3224a20a420f81050a76152c7ad82cb1331201600c884b117609a400c85170b16160449889c713c6145c2c5858102fa2efc35a8829020a14ec29f854b08ae11dc7af8805245618e44ed4805900a27444d58fc306aa20c4506493182fa12ec4f08937126222164428828926326f4515893093c3131c0158025003e15a44674937926e2784515c08909a2069c41cc457020a14fa3e9c08f0fa509a641c864f003209a45154b3f86aa10141f24a2b8c9e162c35a8d7e9073193c00c858b0d6a35cc28b858102fa212c41c8a2b15d5297e1a1920c9457162c28b8bd7125e286641481050a76231e2a5842c90732cfc00c8839118e12ec3278a2b1b520d0c1528a5f06c9231e738864f0032162c35a8d730a2e16040c9884b097631447eb91210a6619641528e8507ca1a9c35588c70c3a2f2a463ca19118e3d7c2aa890898a329bc621d1ed18863d7a41cc4bb1ce220e43278adf1fae448432c82a514be47a43158e1715c520e6327858b0d6a35cc28b858102fa2efc425883890631b344184c43820a2f762a5853a90730d5425d883922420a941f283ef08320c54171823b06d622160828d2290731ad41aa84bb110a2f1448d8a19105244940f982a5020a021420f88390a7e0c543668dc310612cfe00c884b0d6a193c6b98b3e96b7162c5a1c51700ae014c29f4b3f9ce2193c25d8a23138e22ec5098a0b1fae448432c82a51d3a1a9c35583550c3a26cc1688a1696072e24485897a94d71bdc6744a498c56242a405c31510151ece3d9879a890b12141b24995914e242c48c493b9236242c454493980ae120a49ac27f188524761208f5a921709048f44839a242341c5ef46df8d361a7430e40878d4e1aac30e40198032193c3268839010e1b7c47e48998a92368236fc0870032193425d86df141e2d0a36fc64f12f5021e00c864d0c96193c25d8839010e1b7c48b88b7114a247447546df8c9a192c3278b5b1276042494d81091215021e25d8899010e265400c864b0c9e193441c891b010e226404484bb099d021e00c864f0c9a20e4043864d11dd021e04388990032193432586de913b1a5c1b446df82121b7a44cc0190c9e193441c88a9113222747458086913b227400c48999132006244ec64d0c9e25b244cc64b0c9e2662195c6cd1892469c2be8d1b23b639cc016408786560064327864d1072006432784bb07a2192c32688991272021c49a48398de6348468c432b89760064326864b13d22654509415f8aae1b6200cc15f00320cac41c889d116623f244ec32b172e12ec195883911fa26041528d8090730cac0af858d113a00645df86b3098a20e44f584d50bee1aa435586a304ba) (ReplayFast.packedGroup 6 0x119c2d789a11c76247450e45af9b0207b42ad818f07d60a942c791210976161468e850f0b3a16ba233c18f07ce163c682898103b2454c6d381b683db063c1f582a507ce0fbc7ca8ad110c625ec42f8b9708ce296471d89f904823d5448591210836106431581f503da0c5c3328df488cf2e5c0c783eb054a163c1bc84671a09360620e88391b022faa721c3fb076a1b343854e418792452a6c0c41d1b02269a70cc9b514f5360620e8bfd083a38646c08a23048221242318b389c7b1ab470a4e3b875a3e0a714c6ff09b9386620e8b9c99fb1af435f8a5c95eb450452e4a198f960a724d9c68d0bd919de8f48677058a37d249dc12b04b20dd2407c2411092149c1b544dd8c9a3daa20ec41d09ba20e45e2441d89ba10745e8470b86aa24ec67e44e1804e286220ec58f031e385427086a90d5a0fac4988f950f96107457a818f1c2a1ab41f582a50b1e119e4c08e1886970d2c4d9445d82fa06da1a5ca010d8a28742ea8813101e063c70a850f0d5a145c1f5893113f20a94111854d0a52448434c846508ba119c1a58df50e1613d43d184bc9c4f0d7449849c78b36271a690c4570bdd232e09188ca938f193406f44dd89ba13860c78e150d5a0fac4e384e089bb063c4e3818f1c2a1ab449885170b1e3ec420e83e707d60a94011850f1072160c91181b7020a13747138d21171215642a68b049c4f163c0c78e199692160a690c52b1711137626e8a1c9a1f24c41f583e7003a008c1858d0f09c3163c0c78d210b0508062c7818f1a0a08044c084e09c2b063c4e3915289c3160c27081b89beb17543224df180d6030a6f5c62d2339373622784a09b8711949154d0fa2ea444c0dc44258b1e063c1ff842508461bd49108d0f0b4e34726e0c25b1b530f0c7c14d81869e35fe1e191929ae30f048c94d6388ae349e12d85fa9a333f743ca4a1b805a286c05f84111a613456095826306e9344e1e5914a9a0f2df448bc051037520e60c788388b5f14ac48b85ae9a0b0fac8c183e699e70c6433b4839938e20e219ec4110679336e22f8f9a9073063c2c788390b0526be7af89ae98b716742d64c5184f2188a5f0c64b25152f3e32585fe979b0f240bd4bc188be2d8a5bec1b7037603540504b73803a00ac23f4b6d80960a725b3c63b17352d8e36c868f0a512d3e35985db235d2c3612e85fe94cb2d5c22f8b1a9413157c5bc49ed94ca156451e49d9961a2b2247ac8f513b228242ac89f691eb27b46b188f493db273c2ae89ec961b157c55a4a5194a215745194a4f949e2c3442b8b4e96a728141f24af5804608e415b80c2949f2bd43bb8b529437293c50d4af596da2df42ab8af496bf126c3104b539632153c5d24b4f96e6154c57f4b1f8d7e1aec539409381261432578c08509a52b9e2cc81231f5e228c0dd4adb8aaa2732563c5d70cb61912561c6230c3a09f43354a4f817e0aea524c63b13a528ae50283e6943728140168a19831624c2503c6eb0bf128161ad835d0059279e06c850c93c70c0415d49e1821a3f7c0fc484b9096063c4e3c9810b4d270e23a8d82937f0a1c370499f8aaa157c587499d8d9a09fc2ed861e9333152c2a0498d8c96037a2b9c6cd0ae5262624d8622930303040f3833c92a31b2c1aa83e50f962622494c65108ea487a492c319137d245e08281e9036d23ae29386da89bb23ac2cd8bd109ba2e5c0c789810b021ab41f389310616008c20e9223018606dc20381051b99204640882ba91d7163c690898090870c6442148e1847617ea459c3190cf122962ed85fa9073163c4c08d210ca222ca26ec84b0b16145c2c0817d0d6a006425d8839125226344e1845709ba195c45284cd122e2d92452c4cd11d5137622b858b0d6a137445288e1122f46344a848e197f2267c5f1887124c922964528925122e2674470498d925220e400c8bcd131a2f3c5e08b150c6e266422b92649253212c4e1845708ea2d9c4d091a91251270e2c58517107214e42b58bfc937b0b2c1b548398032162c28b89bd1072115c4ca8be524ca26824dec4bb137a270c22b84cd16cd270e2c58517107126f62c5851708ea20e24cec24107b526564ca86350c762c7a4cacbe10c722cba487c6bd0dad230e23a81a38ca217da00cc0190b16068c28b858109fa27820d1c019133a068c45bc56b232d068e00c86b50b16267437b928f0a2e26542c0817d1096068c25d82691186270c45b8a0703e63b12461c6f70b16145c2c0817d121e254448b88a50482417c42888c292a3271c2c5851715b626f44a8824106d21a542f7856b22a1271e41489bd820a15ac8b6499d83462654134899d17a1243e5a9890f145626324d5c5550abe2c224cecbfd17ca2ccc31c855f0db5265600c858b0a2e16040d188bb1096135429f810502fa2f44573882912510ac619482988347006428b858b0346265415884c6932b00640d1858b0a2e26524ccc5170b16392a4cac4d51c9526261de8cfc92db090442449558d9a178c357494f8482269a49fc5991a0924ee3e583e4926f177c2fb493187d63e441f349219ebe26a2467cf5f14dd22ee35a864d0b2e189245ac12319e5222e35d86bd176922162a586d4907314e429f854b0a670414445432b8aae2e7a0d1c0190d6a12ec28b858b109616040be81a30c4a193c326832b0a6622e44f38a2b127914ce19580190a2e162c0d186b50c4a)) (q (ReplayFast.packedGroup 6 0x17fc148828506520ce42fb86a30d56205c6b7864b041a2c342ff85f70bba08ec49b808e9e3306d48d58170811f023c731802c957f38a455f4f0b8aba3c162a88b0e8c2f185c3574f03842e441a106c6b30c9633fc1064ef982ce05941504ef584f619ba6b8c64b2516176c13f8ef104ba42f2134c1e7081d08362c7864b22be08342f991711ae209a2106c6b30c9617e435586a321de014402a81bd041a141a778c6cd0c45205e32586b30feb33fc0f6408f8fea023c82f8816947b1a0437a49ed947a27b26b2c47b1ac93bae33382c09dab1acc8714e659cca2baa765c0bb0a0d3b1e016818b14553b161a691b09d230d041b84e8f942e18cc4ed4dd98c9617e26eac1e707cd09a6325915f04d229e26e2cdc51d9e37641648e909b8b371416282cb1ba937166e282c71d1d3afe2d385829d771a944c449a5831a269274ec30105790ae618082b89d1702e42834e878a0e3a16920868a9d0349042834e7d845a0afa73dc34f06e139d615382cc951f0a9c8994a83888a00b2540ca81150615745474a818ab62a02734c0e30a0d29460738138855b19041564a3d94a2157c51e4e5989fa45d2728ce59082e3942714ce29134d34362a48d0c9ccb2acc1f88a7a9cc7163c28f818d0b95394e2d38580947b28bc519855b1479392e3668a750d5d390e181861e9c7b293c36c4a818abe2a0271dc3a501fa1aba714cbfd054e2aca70fc5f90d560dba70cc5f90d5617742ef8375023304640164e1592b2156c4ab4e0f86a20d4c0164d6588e635926c0cb1f0db129d61ab8d80817f01a405f8a7492c325844c7855912f1369e0f281789b030d640164d718b1e16140c485a690cf01844334d65825e35926b7c3a1074a078c2074d65a4320dd41a8802c9a4316647ae802d023614ea67fc59522c12afe559913314452ae6090837693db27b452b49d993b22afc567855915ad27664ec855d0ab62ae207bcf031dd6105c73d40f581ea03dc35748698b3221a429d4bf3841a387a5b8c59b21f929e62c7857e94eb019c05e840f073d286e04881b8934b147c2c0494f91161b5a42fc3fd21b919f62ca92308a6708145fe44e1921e2dd226ec1ed042207b42ca818f037213ac26d867d1a3a1a7c7b842059c1e2bec2ab8b70840344c46984025804a07b42ca82010d6a1c0437a82050cae085c281818f2441081642f81ed0b2a1ad438086f509ca4602012c201040a13740f685950d5a138429d853309ba0d5410280251ac9137610086b503da137410286db040a18d462886d892931b6449dc6bf14f122a68d581b68aeb39f477684171e09081610081ed0b2a13842ba82048cfb063c2c2420584021ad40f6820509bb1bf426e867c840b08145fe8201040a009427081ed0b2a288c4a788a9004a0814511894f19fd19f60f68517031e24c4015867c923b08ec424420589c208040f685951c7e195c10286ad09ca14e2102c1ed0df2138491781ed04021be42ca8e3f0cae1ad40c7820490bf15a40f6467d8b2a172e26385848b5f02ec05c8410840b07b42ca8d05040a217a2bac6ad227513860f6856904010096100834f025e0dc41df8024842b18b45f94025840200941a7812f06e20eb40f685950d6a1bf437a834f025e0dd47ca818706e213841e282870b5e146429f906708861b3c33e8620804b0d3c100812f06e20eb410a857503da0d3c09783751f2a061c2ca85cb004a06f4027824b014202ec20882bb1a6115d61a7812f06ea3e540f6818706e2138453a8b2a842b07b435a85950dea195c012c34f025e0dd47ca818706e213840f685951276085401285ae842b092c50d84248403085410081ed042e390219ec3bf2295085610a820103da165435086fd0dea137419e4201842a0d541a782010aea24747af8d6f129115d66b789ae842b269410a8574934b08046bf89a51ade08024d9c9b30da92696510891d1349343e212836e98a31af45dd4aef819a01c242fcc51037120e6232883884030804577885e98a3165427586f490bf0d541a7885e867b0d5435681ed031e454c2d2833d017608449104aef83da1a9c37c856d1f45287e4d18241143d0f6e23183da92a32edc73a8b64840308042bac1ed0b2a063c687420183da080427e8bfd173a2ffc4168b38842b19340f686fd031e08540118930842b16540c7857507ce0fac10a85a523790806100818f07ce0ff41ff8aee840308044a88405080e2bba100c1ed0b2a080471f4aef83da063c498821520d920e62318aee8cef17541e644ff8c52196c33b441d89fe030a0f6c1ed107210745e246658bae191220ec66503da20e46de8bb083db38f420e81ed174e1af436b863916351f7e2f087de915322a42a0441d883a07b45eb4b03848217b22f1c5e318a129d628c85ae94373d744dcc46f0a7d26861d983fb0e1526061d9884b8dfe26e20f6c84b03d925361b58365020a1a54690853e90bf288c70c89a68ccb212c6c045af849609641d68a1a884b092c12c802c869726d451f41ed8cca16bc0f6818f18920f9c1f58f950696268453a89b514390d2e70a869f031e31246c0855b084a217c485834a90bf3d7c4a64425831e31246c08635084a288453c89b5134910963e58e290672109414d46659ae207b22d7c1ed1b0220e44bd8b971ae227e458189b50c5629647218b9088cf3d7c51f41ed9b02063c7ca81ed0ab6) (ReplayFast.packedGroup 6 0x27128e9ccd1198a182464551d1818e478a8e4c04d0265470e02a8132998f07243aa8180991b077c0814c85990a18143038cc6990b32343018c84a37f014486f51b9802612428dbc3eb03be0f928d9c2090b9d46c606c84e90a0d46be23091a8a33b03fc0cb518d8bd22bda54bca59152e0fc45684a9f953e29841f88ad4a3071bdc67d5181884a0dca8b8d17108f945f600e90f38056120a0b9c17b21e605ca741ce83251545e613f82a0a2ef0ebc8ae4dbb87e24772412c089104916f62de8dbaa2e70cc43454f6b8caa3daa8b4c5d70cb60a9c322466f8c9619ba8b1c43102a20e7a672c6a719c945866c685e91b31456e2c48584a2af06740fc49eb8ca227aa8a8c6a706dd453e1298ab8a29b193c06f47ff85ce0ba43ff9076a28300a428e9119205b40b42bf513b841e048c8d247e18ca611ec3f0512f85ce035e06b809ea25b094c171504785ae1d9a3dbd0470f6d44a635986b72252274431589d2a2531acc35b86390c66283209dc0e7027509be112826e8d2b1a541b2512580ea421e8438f66a23b136c06c8508a22f085c2e75111896232f2887c7231075442e273847ca2130364273911694231acc35886b71422042448c5103839e2942880c21d1c8143f600c857ea1f31ba4377868aa1e31ac435a8bbd1e162dd2877c3b9195943ae189868aa1cb1ac435a8a4e9b7f1adc35886b511ea1acc4b082411b7e2e1a870caf70c562be286fc6b30d6a428a86ec6b30d621ad45c38b990c6e2bfa5e6c20f1799435611d9026a1a3199c34550cf8cb237d2864c09105d1431e35a90f0a1830ad41f550bb803a42ea85ec2572173194c2fc50b18b2e11d429c4dd583c23752753c2f905ea0bb4753505ba0b64162855c6b50b161bd2854c5690a81278607381c313c10e8e02283a2a11f013c8ba4e4d80aa14e26b7c6531add36c68478e4d1b61429e32885fea143166429f509d875a43b284ac30d1fb5423e0d08db0a11b0bec1384d1f89f2347a844c0c700e1380618682c09bfb0ecc630c27f053530a62cb8540984f30a463081a1184d30a60cf819b185136ee6cf8dfd033a38026d8cdbb033636c2726c19f1c9907fe06481a11076433c0ff5085862619aa0fdc1fb0ebe1dfa836c3390a1141ae018808aa05f03bc09c500789e21cb20a6c1e9205e14d40a690071e8d41a60778180829b40bc0a6853500ce3cc2830c41500dd416e82d831ca08b038c284503d85f61cb281bc6bf0d7a28c281ac0b90a1140be0f490070e0216442b4817b0b9e05cc29d83b503ca48da816c1e1032d36be040807f1b5d40663a8875a8be717cc7e04775844e0b143ba448985ea12223b9cd931b1a1dcc6c8500780ca15a41e48f30a003139c42d4ff78ca617da7efd11f0926003e0078fcb802a3f523d9c7b30cc533d63259166891333d42444fc582520dda7e1c20f1c813f0602b82649f7b1bac90f4a07878a096c1b786a70d56281c3704449878611227dace0f005a04541b84ec584fa104a4d9c63513651126325825b0fa63dbc2fc83730892015408a802c87030e041c281cf02711ebe35b8ec48b4316840c087510f5d3ec60b582a2984b081c20184308cdf0ce437f8be10d1619bc1888c249f5f0ce437f902e87570eac7dc4fa7875643b27d2c067145603e40164fa383aa3f6a7cfc05d1f953e6e3738f790dee14327c8c03301d2066c06681811e3601c27c5c1d10a8a29427bdc4f72495043e3a28fdd021d3db618480c29ecf13c422084909ec303a40e081809ea316ac0e38d4a8e7700cc39d442988521bd27a7c1d121713d2e06e85b90a0d20d62c588349e5313e41128f289e93166489d4f47879205e27a1c5491d653cfe1a483f107010cce32786ff06661a2a2d9c0390b652dc604d8b70919716644654f3d8ca60ea279dc65122b5350e0648d42934b163c4d241a58ca6069279bc58b23013cd636586f9077a47da799c05f1fed3cc6380917c9e57071488542a985523e2a794c609200e0df276ac1c314a13a1e27e84c69c1b01247d949bd937a107a6b7c2572515348602a847e9a070acc1f44b0d8ad22caa55fc5691a0522d67068afb0abe2dea0a0c0c10cd5023e325808f04b60f0c70f408f811e13f40a0486990a64a4a0a0c08f0b36192c0a0847511690506422808f08f2192c3e988690bee1aa435585dd005a166c08989a5031a040c0a085a6926f050c1d24869811e11e432587d308e200b4089859b0a3e063488c91730375205e35286a7020511e632584791619023e32586b3011e095c19882e9012233fc28346b98bb614c6366827f13110e8e06980a0845f177423985f6830b05ac0de411b977a2ce42a78b9c817f17fc2fc85dd08fd023e32587d30d66192c0478599108a08347ae80bf0bfe17dc29f86ab0d46046c11740bf811e211410684731a4206140478473102e1acc2cc820d22ea152c298853516fa06f40be816b10d20a8415180690be602fc35c86d9157d0836325847b1619061604785991da902fe573802d1eba3e92047c64b041a24dc5868d7b0bfe17dc35586a30bba35bc04780bf0dfa1a2c3378fc7206902fe325820d1af635bc40b8e870d66457c49b8b0d0bfe17dc2ee808f1e521a8c35583b9017e0614089802c830b0ee405f86ed16fa08bc0a18185074a0e8c13d840e811f08ec0474f298dfe33fc7434f1b8ea21c5a6b7c64b041a))) (q (q (ReplayFast.packedGroup 6 0x30414a8d8d044a09b4300866c827b49a46c580d10046363c17781bf01721db43af924503fa367c20b8d951b2e055c0f38d871b42151409e48998ce210ae0118d8f05ea334c6d1923d1b1a089418a829b24d2362c06882ef00c206fc05c816f02ae367c6c3842b0efa34fc6cb81df03ce36246d0807f0a8a1cc409e8cd909e609b46cd8d9d0c0245fa215c0231b1e0bbc3b5826d0c02181c24f8d9a85eb368c0118d8f05ea03346c581d703aa07646c38d891b2e0dec9568d490e963e140028fd90e364ac4300908c863b1a1428642f5863a008c6c781bf05ea366c30384ad1fbe0bec6cb842b1fc601da17ad09b1b3a020c0118d8f20ca368418e81bf1132369417a8d5580e6493a17ac0830046363c03081bf01721c5438d87190e861d3c8ea875f1aaa0bd41778d971b2607640f181df256a1a146c58d871b1214348dd85a903063d5c0fe4e87a3b60b0218ec0b9015241946d084f709e6366c6ce844b063a12cc6cc84d51d163a1c284431d815241946d084f71b360c7484050658046363c0df81e503ce361c7ff8d9699b302cc0118d8f0c0e13dc1388da103ca079c6c3837b1b2d0c767f5874f0166008c6c7831d0c02401413682711b22088c0088cd91b0e0dec6cb81e71b4213cc8f14cd9837e03040ee8d8905821eb61e88182863b02a40118d8f037e1eb46cb831d1b4207947ff8d868f5b079c6d0831d89e645fc6ce40239a1a008c05ec0d1019e362c9348cd2804703046ca828f050e334c6c692b70e3a1e040118d97017a361c0eb8d8b19b21dec6c882c3247102f66ca828f0046365c1788cd3256e1c743c087ad1b4241941438d8d25661d3c3a180bd255636946c581d5257246ec18e842f058a366c7b18d9080474acc3a19065037e078c0ef842b1b0e46ec6cd80bd027236940118d3aa57306fc0eb81d503b24ab46c38d892376365c1f88182885706fc0f181df03ce361c8dd842b1b414ace38a92b725654976179925ca56f368c68680cf221a01dc6cc84ad217e366a832d22520c94ac603a84b3095a366424e8d9aa0cb36348328d0ca55b075c0ea92aca0cb4a74669803506f2033c84187150e864ad46ca83911b0e419495852b583c6077c956d2ad1b0d4abe92d8d968f5b079c0ed92ae8b47150c7bd85a30f5a1e628f1d09b1b39125e2a48496817b478c0ec80bd1b154ace94e8cd2a3c74a748f1807f256336240ea92afa556362a8f1ccd31b2e0bfc9558d8b03aa076c6c48da109f64abc01a8d8d050a478c0678d92a55f076c6d084fb05fe017c0df8ff1019e34369538d92817b4a740f38da109f6077c6c4807f037e334c06680bd1a194aae95392aaa55b3fb46c452ab81824aa66c98cd31b2e105c17880cd244a363482d82c3058a48e46c852a78516365292ec6730641478e03f81bf23c64152686cd0d24ba366a05ec0b9017a0be417f82f31b22365c6c9922303c60a2c0b8525d80fe415401b924fa17e366244cc05d05fa1814432cfd50cc31cb40028864848b01ac06191bd061e0c146c88d8f1b260204114925d019e19849274023846636441158d8d00464a9c30c82451132366a953c02b0942366c2a485471b42367c0f38ceea54b186425052a381c6364a88ac4ad0166029c1758069088244543008ad3050617146c880271b1a0bb401a8d9300e21c543c984912542361c2a480e321b23682950c1e3028d4456053911523c700d48f1529f887e12fa94ec28f1b294a5e1c5860ea52b12cc949c4a10886366292ec605213342646d24273839e017c1bd925d0e6240743b5801104e54976005800d24b90916122916181ba334a122c227047618646cd8da30c02031401a84ad00e2445438b8d9d01c61c3c6c982c5048a48dc8b04fe19fc201c2948cd9d22fe366a210c4211a714a362568da2a3c736541438d8c827b01943b4876d20261c3c7c2813d02720dec00180ef237636546cb829503be46f46c680c31b220c148f18d92a50f48f46c652838026005409c874904d91e6e3cc879b1f0a3f6409c801104d94a061e88199032d49fe0e282f10e5949ee04082f70e6105ce8fb817324ef054c6ca51f782b6365283dc2ef05ea364c83d8d9082e7050c0a291f701ba05ca8fbc14500ce0de46cf8c2323ee334c0bd8391072a0e2c6c792771b3649e6227849aa4ef02a405984ab09f23694061830d1b2208a4919826aa4eb36541c88d8ea36b419c8da526f8c0e368a44cd0d9113149b6008826aa4d305a46ca52679b26499614b8d94a4c70b1418f525f8722365292dc38d1b29496684d8d9aa4af020494e525184e23fe47f5800110c9492630484f920121dac249801506f949160b78d94a47f366491bc4d51b0519860528605200a1dc43c386610c8248dc6ce46618ce618141778660a46f06fc91f80e11b1607040e39236a47f01ac30291bd1b2208a48028f8d1fd60b1438a8d8d1ce213546cc910d19a648f614a8d94a46f36842bd8d88a4673fac840522f8b7e169a916c07719a541d683a8d86a44b0a1c6ca52219b2a48660ab815b19a612ac6cf520d89f2369486c92350a0243ea904c37d1b3547de0ab8d94a3c7089c162824320560aaa896c77b03f7105c0e281fa9cdf02440de4dfb8c9e0cc48964db19b6237ea556c4171cdd29ce5718aad07e229ca554ca6f15be0fc455451df8b8a0a8a8ecc0cd03ed235656788d50212) (ReplayFast.packedGroup 6 0x1f1c6ce43d3801e36846a480b51b12183c6cd813d1b0e017c30b80210046444c6c580c3038615ec6ce80830e5a1c547ab8da28643020c17ac57b1b39003e0078d8f05ea02f46c983031a910bd63078d9b01ca04f46c382f503a2152430b886f20390bd60078d8f027a361c0e8860f1b36152430b8379254e364c6ca80bd051e0a1c17a8cd31b1a00d4038871f0eaa3e7c3ce860124e50bd61478da3095a334a007c2f51b26183c6cd83211b4a18241e98d49001d0f4e3078d9b027a361c0728301060a36446cb837b0e1a3d3a190c2f51b2604f46c381d10c1e366c2a4861701ca0c1c6a48ffb030702d46c480270102060c6c842f5817a003e09e8d8703a2183c6cd85490c2e49bc0074183832a0b02007d11f001e126205ac60f1b3604f46c3805f0c2e01fc0e480b51b1e0bd46c983d3017a18040c18da10a9213dc39b879d1f95060e1908d9700420f4c05a813d02fa205c3078d9b030613c46ce920d0c45060e1908d9705ea364c0c18023017a04f46c381c900fe017c30b80e50e5e1d4433083790f5a104a330c07f016a363c09e8d8703920bd46c980bd07a6180430b8ff886430bd41908d9285eb0bd46d280210c37008c308c30720fd0f4e0c182f51b4a0084011924101850c860c180b51b1e04f46c380210046030c06e80e119a61ee46c5418385ea369405a8d8f027a361c0e4861701ca0c4c1868d971b220f4c190818285eb02d46c7813d1b0e07243078d9b0c2e182427c861b0c22364c05e82f506f633bc6cb46118c36183c6cd80b51b1e04f46c381c901ca0c041828d911b2e0f4c1bd86110f89186e6a4860f1b3613e405a8d8f027a361c0e4807f00be185c39a8fd91fbe364c30d837d0cc2334a7efc13d1b0e02d46c78d950c1e366c27c81c90c2e01fc02f87351fb2182414892471b190bd63078d9b09f204f46c381c90c2e01fc05a8d8f0c123fe205ac023016a031405e90711b2502d60be82f51fbe04f46c381c900fe183c6cd8617016a36946ca828f1b46334c301905c816b01fc09e8d870392185c02f817d05ea3f7c05a8f8501ca009c188828306f204da7efc60f1b3604f401384f91b4a0c4414183591a3f147c08142f59a3e0c3c6a4813d1b0e07243078d9b01ca00840118da301863d5c38a874305e9347e0be860f027a00840118d1f0622030c07080e301ba4aa46c54d1f902e021c30e86a9020533be182830b1b26364405e92568eff4a746c74757827a361c010802321b6038c6cb907106f6363a3aac61715a636440408f9e8e1b1d2466b442ba54e363a190c7530ed608a4122c37b04d504f6014870d064204f42158da50622363c1868d910452185c122926f04d9091609e842b1b4a03e46c483131b2e0c346c883d3048a0394308c6110ed11c3609e842b1b4a0c446c7830d1b2208a41898d9701f2362430b86010efe1d5c136442b827a10ac6c98301060636446c7870d0ed21d5430090048eab1c343b4813d0856364c1818d8f06023644114920900521282386c0f91b1204f42158d93060a365c1808d9107a6091407286118ea2060a215c42b1b3618446c7813d005209f4250442b8c22363c3868cd300ba03e46c4813d061e365c05e824500fe185c27c87350f021d5420b842a8eab02f492e8da28e1b03e46c4813d0c22363c1878d97061236441e98d9724d2362c20b80bd0eea0a246c6461b817a182493592868c2300a438680bd048a018407c8d8900fe185c39880290936366c9109248848b04f405d80f91b12185c01080a5016207340e081cb1b42362c6cb90d924d20c3c6d28cd31b1e09146cd928d1a3d091601182451b4504f609e8d9b0c1f00a424d413d827a36940108023018603143088d8f01f2362430b860909f2186a09ec0210046030c09e8d9701fa03ec0148c231f8e19ac300860f1b361d546ce8501098d1d560108023018603143088d8f01f2362430b84f10c3733bc9108fde827b04f43aa80f91b120fbc07d80270c361dfe0e580e507a6060a190c4a11b3504f607d813d01f2185c3088d8f1a92008401180c30efe1db41f7802701c241fc6c58d93082e0c84338866d0c02401430dc61b1b213526010802320dd04f6010802320de36946a4813c9f973f2c24c413d9fc600a42508d9b1b2a18446c7860900c203e46c4807f0c2e072c39887192012055c90c813d19a53f8e27c84f5252135266d2860101f236240e583ef0c22363c07d8617004e186c6c8925700521c3627c849b1b35186e1f382c08c23497c07e80fb004e308c14186111b36184e309861b0d5d184601080230186458401080230186031461180fd01f6009c14186111b4a13e430080f91b1201fc30b8d49251a1c326a4c0210046030c677c1c119b303846c54617804e308c1758cd90c2e36946a4828319de361c07d80fd0c2133be6778d9b015e03947f182f5804610bc09c8da10a8e0bd27f1c2eb0042008c0618da319de366c0538f850e363d5e06e8cd3095a01da6a4ccd9254e364c17892ae99df336467786171b4933be01492a48c2f33641798d0c8c23184430b4cd98042363c44cc02320f510ae93b8d8a800f1dc47f5879d0e2a124c0038074855b0be415642f599de367a0fec1571b0d04f603880070925008e0118d9305ea4994669402385ea334c6d180b9113214342d4842b0ce6369409e80231b1e0bbc6ca80231b1e)) (q (ReplayFast.packedGroup 6 0x363409ec22b000e02ec05b81fd19a6003c1418601005a2a0c2218d9d1b3641246d140bd802a361c6cb81cf03fa334c02e8007018a00347f8402383fa334c01b80bc801b365c00a8d87000200340118d8d017a1c547f58245244a363a05ec007018a07f48418cd28047001c6cb8cd903fa334c03f8d89000200546c381cf000e03140078023082e43d482c81990e2a065c3c183d107ed002e6cb8007254602f403f8d8900160de400a8d87039e001c0fe8cd3001e008c0708d8b082e04dc81f874b03321dbc13940bd86f200546c381cf000e03140fe8cd300ba1cb439887590e8e00546c381cf000e03140fe8cd300ba003c01180e101c6362c6c98fed082e3cac6c4928123b100560078023028e49d400a8d9b24de01ac6c982ef03fa334c00a8d9b001e008c0a38173000e0314910870680d7038c0034015a3ee003c011814702e60de400380c503fa334c61180e101c6362c0bd8d9307220e3c1ca838b1b1e365c6e682ef038a18049284007827e04f46cd806b000e00546c782ef03fa334c05e805d004608946d180c3061a3644040826f0e62495c38c8601221a4a4a137c225027a366c035802301860c4c1374225827a366c16a82251b3a369409e8d9b004601ac138826f237a364432080151b1e04fc00382ef200a1da43b887a10f0e198c338850909921302138c2251b3a020c138813d05eb366c16ac601093d09c609f8007002a363c17781fd19a602f402e886484df365c01181d3038a36849178d8a844b04f492c413f827a366c09f8da509ea478a09fc2251b42001c00a8d8f05de02f40fe8cd3027e09c46cb813d1b3601ac86c4225800e00546c782ef017a07f4669813f04e2365c09e8d9b00d6008c27d9098827f003c0118224827b003c011813f016204f4112c173028d04fe0fe8cd3000e02f400a8d8f05de49bc17a8da2827b001c00a8d8f05de07f466980bd0046361c09e86011b460bd427b8da1245e008209ec007002a363c17781fd19a602f402e813d1b4a182427c888d10c904f66c38007002a363c0fe8cd3017a008c6d18607095a22348118da1004204f46c89233200904f64209094802b04f41848d910622369400380bd03fa334c6d18673244a363430a80150c821df46ce8719246e44346cc413d80d2008c061401585da498a003cd931b4610ac00380230c0a181c6d28d9b060e37c2003c1fd19a6001c033806900d6361c09f8d8f1b3612b409e826f10360dec6cb8d9505223634112803500e21c543c98feb002a09b46d280b30842125c6d0426f800e07f4669806b1b3612b40348d8f00ce04fc1bc826f1b1a0a446ca413d83fa334c003806b1b3612b40348d8f00ce04fc672813d06f21b341d282911b1a09be13780351fc104f66ca800705aa01ac034862103fa334c6cd84ad00ce361c2108da109ee04f424b42d583fa334c0348d8f00ce04fc6cb82fb04e1001e30d81fd19a6008c16a82fd1b1e188483b80c31b22001c8028feb0e2a355217ec02320e10b56215861b1b4a07f4669802305fa41dc0618d91000e40147f5871505aa366c27c82f485ab07f4669929505a90bd6256870685ab07f491642a985e61cc20fed267247a07f46d2806501ba008c0618d8d0efe368c33982eb017a49a46c58605044a09b47c6876b058a1df46c88d3f0616365a0fec06501ba008c06180bd062a49a46c58311061a0c4c6c78d911b2e105c91e8d8d05361dcc3ba82a906f607f2139c19707a20fd200acfeb0f260df400a91ac84e3361c0e79074830714242c9850c827f02f46c9802300da001c3de8d9b019a362c6c3813f0a8e367c0b68d94827f361c05e8d93004601b400387bd1b3612b405480a5014e41fc0348d8f0c0e4a0c3cd8492827b12b43cc879d1f0a1c7c217800300e9001e66980bd1b2602a41838303060236946c78d910c0a401409e8d9b095a001a09eccd3019a362c93b8d87017a364c1818d8f060a365c1bd83071b4a18141808d91200a3fac38a876d1f0a029409b800300ea12cc9274135895a46b2072c1c723a902d67ff8d8e8043008c2d381351029003e3078d9b016a362400784f709e20bd46d0400f816a362409e8d870c2e03940108023001e3684138813f0306030c07090931b161eec6c9413f84e20f4c6c7800f1b4202d46c4813d1b0e185c072857b1b3a020c09f82731b4a0c4c6cb81cf20e509ce09f80b51b12003c6d0857b1b3a09c41e98d8f0c1e366c09e8d870c2e182413984c31b2e19041858d90827f09c40078da1027a361c07280a5017a364c3ab8307060204fc6d28d910e8a1e8424c427187a6363c0078da10c1e366c13880bd1a92364c3ab8307060236946c8860919ae4a1424c42718c1e366c09e8d870a8e367c0078da104e2070c7e88d8a84e30c841e98d8f04e20de43308d970c1e366c93783d31b1e02d46c4813d1b0e017c30b802724ae3f546c8822507c23e842048d8d05aa0b0c20a8fcf1b2509c63078d9b07a609c46c746618c1e366c09e8d8707a6363c1bd827184e2060c937861707a63fe46c74321801e368405a83211b1109c60078da1016a362419083d31b1e04f46c3805f0c2e1cc43b582711b4a0c3483e8d9084e3183c6cd86170c1209c21e9c00f1b420f4c1848d910622369404086170606364c05e813d1b0e017c1878d97039e1cdc3d38499816a36243078d9b0af6) (q (ReplayFast.packedGroup 6 0x3d3e1a8918e9c1719447054f498b32150279dc65b0ce93ce67658282932b2ac431b8a8a90e326545f1887117f13cce35a8a4f19993cc62b78a4f1e393cae328928a87330e6475d4f218b22150278dcf5d0a7d1df603184f920150ebe3be83ae9dbf40ec1724ebb8d5e1ebe28f87ae9d3f0844737c595036d1ebe28e802c8efb11443d7476b878210c21bdc37b0ef60bc43b5877c9c772abc78d8da09c4302e42d34e0d80e22c8401980009a3f065468f4e018a8a20521efc1df07be46726ffcaed167a118c5ac4df1803225526ebcf411dbe190479c4daf8aba156c4ac496f8aae15744b7439b8736186a6d2c54f1779368e2058a051a09368601980cd2105367e59490791ecd367635685190a36109489e4d9b8d4e1aac30f4d998ad238845954d97a1621aa479d4d9587de3eb26c9c10505c202140d34d9184ae0cc45e78d8fa2120ba26c6c8fd0aba239a6c5c029003e04ca6c3cd870eb936260058f1c84ab092412a802c9b0f1d1c40a4d719f2e470a6aac8e70c72246a6a4c3f107ad343622f85590a5e16d40d084d299df0bec17b8ea099c3095c5e74cd982fa45623a4c6a70d421ab474343d587ae0f5440a87492009335e07d92a099a71aac35386ad23b640ec700861e984b40b42c246c58d8a29ea611c117024e00b240bc1c1102d2f9e0e08f9087a700dc1e94b35898a4502436c6a910d900962f38024965313c48eb45678b22159a18ec0e306391d5638087548edf1c043b745b78b6e46c2007c0e3001d26e62cb89b88be70f0c8a74231846217ca590c03121112afe2a18f7a955f066c7b0406980d23db24dfc3b5184925562c59142915301f46d7406580ca383244cc3591c75223e364861e90df15a4798486d8a3a3aea433c6531d3d0d5e1ab895490cb110c226853e9083477c150448d81aa123240dc0531f65205e0649156902b0724817476b8e8e1dac936901a89030b1c8354447809640042738ff504ae120423e84471e911f3e0ef91bc8f8f0c3489847c581963ff404547b98d4a33823d6c5511f311eae32790c68f533dac0f6412d8ca211d411791050d52177c850812d155d1a0e19b821308710cce34183328f371acc6ff47878d924a2c14392528eff1be437045678ace14ea0b9c701234605ca3bac5691e911176082845c8ee7176c79d47718d92176c94589bf13111dbe2ca91168edb15b41e786e68ed31acc79043a78a220e9a3abcd711af51d562c88abe84e71ad413941fb81a207ea3a5c653065a375a39bc61b15a60f92386c05721e60992383cbf717fe196c5fe469580fa0174063927c875f0ebc7da81251f710b4e04482d28d07212c8a5802381c2008a33fc70123c9198e2cb85388cc31724828461b861e0a0a244c1df08210ec61d890ec845308a4244461786de1a9c3714615874605c210cc219098117b634a85ec8c1f118c29744f59672137e58d8555161d07ee0fd8d3e898718dc31a8b3889830cdc21c4499838607e224bc6830cfe1bd2215c02700562dcc4f584828843015486640a98ac21ea43d587930eba124405880a903f10fd61f88ac087a712c47a8902115dd0e56074873a871f13cc25e438b837201340db437d80a6013c0dd432187861644094853b0d5a146428d918086131ccc7e383e485fb013404f421587623ee2005c00b1642085431c863317b508565908be70bce2c8410a42f580560afa0cec03d019206748e0818085ab0f0c55c42a98c9a1bf47b242738dfa462a138c5190a6109be0a28355111d09162fd86ab06e908ae1a683af024a0dca112c253213907f6375843282e71c048aa413f8c9e1954284413d8c5219d2062c0e30a1902f61aa80b2816f194c2fe40b5915205c2059d153015737542d3407783ce169a035c6ed0dd64294277402f8d561a8c1d040238626471a010c0d1055100561bd87bf0e924232007c30721cd003626d8d1b22e9002e4368b2910fa2cd2003c0511505001626f88a2800300040068d8f000a365c1788d0c800b00346c792a7000a0de40068d8f03fa334c00080b3000e03146c982f305da002c6d28d911b36368c56991150c02367441e923e800b00346c780151b0e07f466980050002001c062800f00d6364c17682f1001636446cb8d9b1b4608cc256807700421c548568d888043472c7d0858f1cdd00360008007016e2262005c00105e2365c1768d9105e636941778d8f24b63d8a000c00701c200040058d9d001a4962005c0151b0e07f4279800a801b00546c3800703fa13dc070800b80423682000c0ab0001001607080068003002c0008d8f000a01ac6c980151b0e001c06281fd19a601747f8802f000600dc01a8f331b3236341bc813c800b020403f8d911b120f8481d4001801600546c38007018a07f4669805d001a105400087150e36008c3af8d8b03864764396807f034d000600380c503fa334c84180ab00020012011c4231b29003600580151b0e001c0068023000902ae00380151b0e008e0e18cd8800b01ac6c980151b0e001c06281fd19a6017439687311fe2219c38a876b000a01dc136848f05e9003600a8d87000e03140fe8cd3010201fc0558d911b121f3c7f2400b802a361c00380c503fa334c6cb81cf016a343400380c503fa334c00a8d871b2e073c05a800b002a361c6cb81cf03fa334c02e8007018a003439687150046366405e802f006a) (ReplayFast.packedGroup 6 0xe240bb505d8cce35ec2ed84710a61199e82e866720dd4176333905c96472c8c57c507191161b624c0c3fb130141be59290658c662f7a82ec62b0c722cb2824c6ff03fa1a2a4d5c9ab16293efe28b858b1da7309407985849cdf1ad47ae8e4a9cbf15fc37886ae9c9b0ad41714131880a101c061411d8262047271bc5971c6e14ec29c846f184538de2cb85191eba308c23b854096db169c0f08584937f393429d48bf8de61bb4345481b903614fa3cbc05716d9199e71b88bf137e417433388bf137e3b4c2a587971aab3c2c8324797877209fc36683592091199e45f89bf1da609fc36683b91cbe0fbc3cb8fbf0ad205ac0ac816511620e946cd86671c8a41948a481091cde35524dfc3b3067245e472f89bf00f610040614e379c6e41ae4ed863914254196580863917113b4e769905d958218e456f4b5b8a2e2d6a769c8bf0da23b4c27a903f8abe18e41954ed39cbe0fbc1dc86d10d9a09fc3cb8fbf0ade05940ac8079074a339453a858b10c9397e1dc827f0d9a40cc1cf8d9b028a199c06189c100f645e271bc3b904fe1b341ac903e8f2f0ee4655827f1d621b341ac837907de3efc03d80790fbe14c4778861f089e199c3cb83550e92391471b8ed3215e397a7dfcfbf22f141660f380c2a07f1adc1a690230fbe40fa824c271161a462409387df0a62110c778493781c60cfa08ec11d00590d661ac893696b71ad45ad90b2926b0fec1d98934a07f3bc42278530a05f09dc125829ea047096411544c18de614e210fc21f098138f61e4817295170f24808486f879221ba4a3c59b15150f5e1688b388643459c326905085a328fc7f682d1164a0c8403283c913b60ccc4da896286431afc8808e3c85a30b441fa9023147e2a344738ac106423eb458d43219582239c7af854b08360f5c190819b23da276a46bc94711ad2c165828af6a0473c1423342d185a23f0c7f642a98422441c3e182a9211d0b467f68a3f05a2236427a8f5ea03b193c76042d1947e2a345928b0105a22b0280dc09b0b3606e2168c2d107a9236637e88d89b3b367429d50118e0247d27f6cb390987130c7f64f059e0a2c023b7c54b13da05ce10b81730edd130e59284c3166d211642288d687eb40441fa8a2894fb27cc36c43f5a0220fd453e5011951a0fc451f500fa3b60afa805c35503c20f9a800c9b512b93ffe4e78dbd13993ff65898dbd160d3fc62b483209333115c082899880cb04a40324feda06e1b5a7f2c12922ed3f8e191832f01850b7e0de805105bd3f8622b8f489fbf21244384b1195b6273a472cf5d04f22622138c6a904e123662cc8775024615a410885cf0af206da44fcb11113e479a422c8e50aa223621ccc84507313c6e4228f1a9a1721146854855908a215275dc8451d751ebe42287ae875f21141d7481b908a206a6cec8451b3909564228254984721146114da3908a368a011c84500451f3e42287ce82e721140b9412d908a04b2199c8450665270642289c0864321141904fdb908a4712215c84508551f7e42287de800f21140034fd9908a46d2308c8450c21392e4228e4a9fab21148a24b53908a2d4a7e7c8451fb5112642284489f6b21147da4ec7908a3b1a5f9c84517e538664228e1895072114541485f908a217a707c8451c1d35964228d64883b211420e4a75908a29d2212c845084928164228a049457211451549eb908a27aa7e5c84524453f1e42290769f6721148de4d47908a351a437c84510dd0cd642283349f4721148914fa1908a43627cfc84521b53e46422907e81872114061402d908a00b27aec8451eb93e3635b82a89ef70d3c1e191909edb417c8f6823b020a202e48b880b23493d860848fba9517211404d91a51f4606ea540ca81151536d66da8b109e9f05f415291329e7f09042f642e78caa026c1734f39a28e1b5a1eac34907e21afc79f8de707aa0e0a591cde7160d2c162a88b048f5b1eb4585483995fe20e45914ec5915a090446e4af39462273446c8dcb15e5390608a8d0f908a343a331c46f0cc50466422812b02312da621e846884bf097c3298e1e94bb0f04521c70123e519fe2c9867e94371c04808497d8d5a2caa4a1c58b22d5246637e879a922f026c32a82e8910b02940384879824239ea425c1c703f1185609790a10d5a0dc2109c2131435019e02a891680cb0f2435a918f225625f435686a706a6152c2b48615084a0194033887902e207a42da461592fa15ac2b4918f0d5a0f247dc8f4f13722214720884b0c2a22fe45f86350c762c9245fcbe90c722cda30ac88507923d3c7dc897d0ad615a48c786ad13723904425912b04b2482c30a8919117e18dc5b484611285212e4be83c91f723ea419c914b1096081c0b58ec50541250e2b589a7235224ba48cc3c9241625f42b5912b04b2463c35689b90c2a2462442c3c9241644ac12c918f0d5a26e430a897d0ad622144a1891996ba265c48c91a908ae3d824a1c97d0ad644ac8c786ad137208ec45f900f16d522fe4be856b1671221689582590792482c8c786ad137218547dc88850d7a1afc52e8a311486250c8d788be910b22144be421987920862720c00b1e720ce4720816b054125f6094918f0d5a14ec2cb8b0d1ed925664be855712b11d2618587489edb14147b2d0511c813d862c5853e9eaf07a4720461582520f047dc859916fa083c0de91ab0c29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6436c808907de152c0a082cf08f611cc15282a716a628923abc89d06e6040c3688905098624a43ab896f928222f44b78a2c950b250451d8387145128be6b288a48aab2c5c7af8555161526be1b9889d02061b4448284c313d6252644e8905145e0dcc4d786bf02061b4426188e58db2152c47281418b220502472c89d06e616444ed8373113a040c3688905098611cc23d85db11c91d5e44e8373120a252408186d1098624a42ed88a52516115c23d84730de623943ab4a2f935e1afc36c8a2f113a252611d8948945f22741b981030da2241426185db114a4a2c23d84730de62c44472c8e5188526be44e89ae92df022426791a90976115c4a185170b161614082817d034d24164828be104b622741b9890517c208ec4d7896f129126be0818a3e93073efc8b64949a0be3ffa482c90506e63fc444e8b25020622744c18a3e920b227408186d105a20dcc4828949164a3eac44e898392c626d483549498206296a482c467113b18e431d889d120a25242ab8d6f1759248632a8a84920b26bc1b98921113a0dcc31c863b1292155c5d68929095e2d2c4c191a91209239635288e4924315a409189211e9126be44e863b135e252631d889d12910b5612d82d493d709c469a840d08e60d4408e4949820625224d7c5570abe2e8a47fc25b1f8922761b986b5113a23fc2c887b491ff22746b788f0913b0dcc47f889d12df35ec23d864b120308bc3e988ac91ff22741b985db118627ac2af85570da235ec22b808f12b223fc8d48b4491e340fc1ea489d86e60f5444e88d9207d227631c83d50aae12bc81f897f09fa18e45a391a912010f567af863902062bd21b9ca891ade0f54580837316ce0f5654483d504b6227416a83d4913b0f54544825b07aa0f0c54488a5251619447cb8b730de63e0c1b783770d5a01545418ed28edf096c79543d592de23c42a889cd11e21544544876f12de2274081860107aa28c41a1905f06ce08ec08288a5124308447fa910687ab1b444f689d903da0f5454048f192de040c4788920913b040c44e855115e525be4b7810306e618ec2ae89ae92df1574478ca8911e23d6a44ec921113a23c611d88f08edf25bc2a58a890da228bc3b78aab1c7a23d2555cec315551dbe081876e9557229494586f30ca2115c2ae8903020a341c0be8aad15563852556cff51e052aae36888b503da2a3c540476f8da20f243b74a2f92de1574544810313b61574517823b14971f4482f88bc945f229422b8e891b1925be4b784678206119a44ecf5f117a042444e8db892df0dcc31d8a890bb6040c5b1845708be068c7af8a4a91e32aac4524373951235bc5448be104b60dcc3688a89155a2f8411d8d7b08ae023c0818a4f09fa28bc2ab896f11e246a459d437395122f8412d8a8917c22ab411d8372955b3c2c5448d7b1557115c5b14a2f945e417c4e5420181820ffc1004a899aaa27aa524c64f236e0b8c17286a10f863af250ac5570aba2dba154c6b702420aa416a49eb820629f24ebc6fd0d15203e2ae8b251666203c4b14957935226d44ab8dcb113526a64d488bd146a28bc4dd894092eb2aac3198a8892bf18cc317895e908b255c31989748d7311c40d14667809e014c0de45318bb6494c22189888a373b6c5568ece871b0a8c1c6829c898319444f5435786ae18bc524435793ae18cc50a427184b621120a0c4c10a3614e2081cc510c7618bc5958667020611cc35c8b2c8207199c0818b2b18a218bc31d8b2d0d66176c4ce82710a623e742fb90fb02820d5c00f86f301863c6c183816702ca45e228dc5190a362722628c10318a218cc59b4c51820631445fa45fb8bf617fc35485dd0bbe1bcc611853e98a32cac08186670bb609c4628853108e644fc7ce4b2b965639bc31d8b00965739bc3178b2b111644d45da4b2b8206199c36685db04fe267492990fb165614c2737c1031736040c6f38bba9ae329e487f4b4f8f5e15fa595c4430346142253ac25b2139272612e824d005924ce94587d304ba00b2456cf5d067513062fd85ff0d521302422c5fb048a17742ef811c903743ec286433b98462c320bbc01b08f60cec83941038cce040c0bb864b045e08343e98f5d0d72222c611913f16551d5e49989c9235222b219dc22f0d6617dc35486a3103505de33381030da2023c3ab84fd0676192c11d817714ea211474787d1160218cc5c848458da22114319855d11ed29d6333875720e10cee33381030eae13f437e864b0bfe02fc025833b0d163bd414e433b8cce192c194833b0bfe040c368808f09fa02fc02581771ae2030c1dc8857828a215a3abc6cd1af6176c13f875708e2262242bc20902e10dce7ad89f88503215c5bf41778fa60eb41a6825b1ede17e41b985dd023a3482081c6670c961f4c73786d1011e0ee47b28b4f045e08347ae8c2314ea00b40a1810302ee152c140417782ea05dc03d880685030a048384b4f8da22d3a83acb1311be2be443089d29413157450442639d7a0b92115c263045541ce2ff85f908f63f5282ec475230a42c27bec02d1faa11c488249eb8bfe11c44f54e6f8cce1b443258399169f0a045279070873308bc23a8e0b0bee177c61143898a02030a140c6d10cce023c3258d7b17c2417402b85db0d9a0e241178989050239ba1c4c0570bb61b343598b7308fe457c2b7844324a60a245a78f7d0732) (ReplayFast.packedGroup 6 0x115c74443d58ca241721d4c21d02f50e661968a8a86e72e142a88bac85030a042ad877686c7064c1ab85830d5a37521abc1930b090646014801b16a628ac159819101850cee5488a53170625cc29b8aca85a30654713427186ba347a12fc33905460a842e28311061e4122122c3df03be05de8c38370825f04bc6ce4141914606f208cc14104b2092c08c414186de0ddc0958e0e823304647078370822f0d3c7c1808909123e52044c34f1f0644c41f240258da202240128117001605dc0448117004a1b4400582d5022e0914317895f022e05040448025165e1d5c368800b04b6097c55e85371b5222d212fc141004a02243688117001610344f586ab117a358c3d642458112050408b85d10da2002c012895d04be2bb412d8a0f078646a425d8f8308ae3dbc69382450de61aa4769425f8282045c04480250da2002c12d90a708ea2c8a0a0c089022e1b440058025028205de1e1825e8283022408b80250da2002c16a863b022e18cc044899b0da2002c012891f02ee2f1c0a08ff11719050631d81170c66022401286d1001605045b0855d178105de31d863302822d8468691a9171a115c13841418c76040c3198a7104b6429c23a89e51719045e0128141022e05da106cdfb04a60cc456983c30535045e10681171fe20092106c117004a23c4325822f041a383c2244117804a045c0a0c25b1bb21aac2244117822e18cc31c808917022d642ae845f0a5214445d4411789fa1934478802508f21f4c7be83530891009601282d10b22045c044814106ae1d5c28b8c4285a3045c04481410eae3ff43178554859f19441cc41418282045c012808913a618ac4e8820d0c961f4c7ae822f0676050408b8ffe82ef0224596862b164905060a08343004a05dc7af4141804a0504325822f041a1f4c7ae833b0206045c1674141828218ac044906e8283045c0128089020628dc1a1814102ef152c1b3810522d9050608b808902063d7c51b412d88ae08ec2fd41178c6618ec0448103022e29c435f86d90aae2eca08bc025022e2364012811711e2192c096859902ee08bc3e98e630059045e08b83a90281045e0128141022e192c2c881771201045e0a0863301120b4408b84af0abe24344c591a916a1045e012814101123d7c08b42d18c960e6401241178c9608bc31981031182251410687d3005a045c1cc8a472352115c4a14141811218e4832402586c600940a0862f166d05060448b2c804b0d8c01280890da20504168837315f218ac0478af685a3193c04481030da21bf404782d119fe0cc435083090d150dce368808f0112040c3688b1f06e618ac51a8db51ebd0dce8b28b12828300941b1808902822be431583a915ed0506012837302810ea63278d9086e71bf43278089066213f434592410e66098e13182e2828300943278363011241d431583310282227a1b1c025011218e431d863306c62f6c5c6865304ae15742ff8457171a14a42888bb286c7009404486d107520d8c1b943a98c9e18cc31c83d5075236445c043d58c9e18cc31c8d9114190ea63278d910aba18cc31c8e7f12290dce32786330c722e041988257122e0ba404b80be86c7023c2ae83d482830ea412b8d8e804b0224233814106c607b4012912906ae274c67f862b0c962742012c025028202241b988bd0aa22c1c3178b0a86e7119c1b181ed0b2a050404486fd0f364384233836303da165437e879b101e00921b1c025028222740a0808906c61d5c45e8dcb0ba10d8e0a080250da6040c58083631352255c6e588dc804b050404480250fba274a012c141011200947af8756804b119c044837303da165401286fd0f3641ba1b9c1410112040c3ee8a3715f2372c46f414188ce022431c863b0c6605042ae84af0abe2e044228b8d16f21acc32584fd0fea2cf48d488f6828318cc0448103135a02240a0863b020618cc7af8a70828318cc31c80890206050437e83730b2a1e6c26f44f588be37fa0a0c63308ce022408181411ebe29520a0cf5f03da0502233c64509ea119c291889d939615444e645238a9602242918757116a0d0c45e8aa30ba238f446b862f12be2cbc44e8abc91af2c9c4ae889d1575174646f862f11c5148e36981030da20b440478b0106c7292c11d8bcf1bb2115c2e889030a460d8c34c446789ea119a45ac9750c5e2a1a3abc103146e18bc51d44f58c8a0224081863b0c6613d42ae84af13e221145498a55171a2e2c27e8b3d235223dc44e8fc315990dce0448f5f0c66040c1b946458112040c368875705a2239470a88f513da2a0445a8645113a27647e188bd1c0e156c3178b12913b0d0c6dd4645854e1b4447a810313da0d0c46b907523ba2a8c31785d707e22bf4322889d13b123963ab8466917b2be43178afc913b196467a4757811218cc50484f58c66022408184f5135a18cc31d808902063d7c52a8a711eb62d8c11d8457179d13d631986390206137e7af8a6886e729540a0ce7f118102260448d6f02810b3e5198dbd146105060818373113a022451f86bf0da2130c327827309ea1b62044c89d06e6040c3688905098602244a4825b145d02261b980891fe2227448286d106e6040c261892912de1afc26f86d88113022444e810306e6241436884c30eae40dc4724089913a040c1b989050da2130c49489af0eae40dc51c8941147628a445e8a2d150a)) (q (ReplayFast.packedGroup 6 0x43c528406586e60db41df83730306019450d8293157101960c1806502420efc1b9818307560ddc1b8829306a6083c21892a102e90dce0c184130df60dca209c41303060194380837280cb01942b7412f878204bc23e44138826060a299c2bd0471024e282909b012613ba209c12117990f062cc859b08f90dce10781210a65060e0328182867b165c2774321864218143038f1686433ab43018eb684330dcc52242078c96387a0c1c1830782081c20983c10dfe0a4c80884390866008c190420783063ebc1e0833905420c3c19e82070dfe08640614533878225d421a44c389ae141a209c37702ba452a182c4e308f909167468dc705923a82100c4d7098d060e100824507820db4182853320220a4c1b7837706a604140b28f1d030621c42608b31081a130a182c20106da0f0412289150ade104c7c7837702ba186c70f86eb086a10e4182828d0306266c78e8bf9166218c45f7461b87820914100891506da15bc3684413848a08041b6825b116a2f8c5db8b951bd22cc2206cb9508be2d921b6c3c11f0247e40b286a7233108061df82450826250452e821d12ea041429982011f4e3e3c14f83510ed6186a100c2450826250429983bf14ba08744ba9011064e0e6411d825b050a0db443888e3081a08041eb88f70db62e5247bc8710a661b6c5db8de917c5080635b820112dd238e43881051e3a053c1d286cd120a24ec47188f7166124165fc88f71725238e49d88f71209104e1df8245122a238c2098fa71f1e0ddc151829f06a2041419382830ed708143b54413848a2454471856f04b621c420948e3877e091437d91f9241e0edc50386a706de092c4b88315166624345fd476b923e2eda368c8711e39130e2978b9488270efc78e4245848a0f0426188b506de43b41bb835102ba08140c1876b0c360a6a0c1c3c1116a0ddc8768f8302ba25fc0b280250da20c9c78e8a4f0e0229740c18412916b0f0401286d105264044798467f8ca211c48b744c3848a0f0426190ed0cfe10342a588b48cff0f0487680250da2293c50144c384b60f0412280250da2130c10e8f308987091411d83c1004a130c78e91e911c5130e129824507821b442b78a5d12ea3e4c1b684c308fa139433f44c387821b442b79011064e087c10280250d6e26a44af84c292df173420e865692bf1b3c33492790b9a195c26c896f1bae129c4af49a98da215bc52e84030185060e0f381832365266e3358d9a93171b34819497f817602e406d84130ed525d61b8839702e125ce58e8b3692e30a8430d843292df35f46a086411b092586429929892bf3d347a286411dc1087e380821e92bb1aac22a4959a006266a4abca370c5228d245eca91054e25ca122c8bd12822ce44a082451b4a2e72122c94114ba0f04808821d173a24bc12281050a5714ac2888bbc9293002c7914945854e25e24a0c3c120221c0479a856d0c2e0a4c20648bd928222f459c8bff0a0a1dbc5ce882d17d522f61e0856f149e22f24a0c3c11f021bec1e089410d4e0dc40b080c50871250637d83c10dc124ee5c58d3d170522f638388bc923f3eec5ca4915922a2c2457d854d1629245648a8dd10a9e2e8248acccb16f5091673d8377048a40546d84905920a2f8a486c67b0c6e18c45ec490588c621ce43985ea878f1b241e34901882e1efc71148d78a2e235c222858491ff1f7c72548f7a4521b5247ac56907a923c62b78eb082ef43dc0bb4335866a432406148e581d208a2413c82719b220a2471ca1516092376015833104aa193c72648d78a2e172a460c6bd0a4522f63348f1e913f096c32985f90d56227a45ac2051b01228e18182829143192c7b7489f9a2a386244ec475214d2116250844d0a71203e2b48e3c88930d3c2244407880e402a261c6d109851f761d6902e8d8b1af436247ad8d42334a240c0c709011d262c68b348d73177435c43dd87ba1d221cbc39719ad1dde28c89b88eaf017493046d381de331a2d0c1cd0b411a4622f84cc88570074215464581a249fa2d1c4f70b4518ee068912c8c5f033c82d462b92c238546d7855f12e101961df88ff00c917ee32885f884e7193c139405b8caa025402d45c588aa1a94311455b85ce245c19182c089db131c7df4205840a08942a84205840a176c12d8d27251619441e18fc522a20ddc690844324a609f44508be10cd5081610285510d9a0d3413f83ad074a13b41d58149067913b62e2855086e7118c5204205804a13b41e1855b0d9a0d3413f83a506e60eac032814f1e3a3e9c11d820486e717142ad4205804a0dcc8f482048ab713b449d852289db13b4366834d04fe0eb41d083ef0b8a3e9c49a8065047615542ad45c5869a1b341d6827f07420e940f185c51f0645dc82185d182960a622e2c3ad04960d34366827f06b2408c35b87df1d7515562e28f0489db1b4426189f3004a155427680650b8a1b522aacfab0aaa17162ab855d16e913b64f986d90aae15742768ff116e9156e01289b30daa1a4435e8a9b12fe47745d544ed956e296c2ab855f1c9e256429b8a98884b13b4883411d823a10941bb44898786383c2444555804a1b522a8c02513e61b5a291c0250dad137e05a859b09bd02d61e4820f0169137e1078f1902e202848d582190dda2df2244cfb5004e343a233c6eb05c511261e18e411cf510361e1821d14ba200c0f18f4687bf) (ReplayFast.packedGroup 6 0xbd65398aa9067618b41fa4253877e2fa20bdc1170a0a035c0bd809300ca102c35c825317d20efc78342538c2a00ac12982f500ca102c1bb897306a6118c7938ed90c5a18dc4ac8bec86ef019416ac40b1e0d05ee06b86150a0a1ae404980650aa239945398aa9152e174c54f86c102f614447dd82d50d310dbe2f8823b15710d265ca89451529094e129855a86772aa490d8a728127045c282876f01ae01942a8840b01260f5c732830308861854527856f17fe2fac31b8f2c8607021c8c940938bc2166c42c83c708861bac04942d5820a3a420c2c6ad12b905ee2a581850dc9045e06b811901ae045c226817b0487112c08c411781ae045c121864d0d024a22160c52f0a4a14a2121c0d70cd2464c35386ab1585086e7db81858d4e46520bdc58f025f2db453c4117822e035c8c982d50d5a1aac0bd812f030905ee06b81170a0a464c35585f30d5a048416a86b7030a11f41e08ae7092e46ac0bd82a102e20c445f9418588aa04620bdc3a3030905e62f085c4823b0c1c19f411781ae464c35381171f6e48d433486a71585045e06b8121022e141c828807b02f5045e06b8119088a18542b740d7917a035c7bd8fa9089237047c1823b023a090c0bc844300d6045c7c68551093e0f1c18141798486047406b844900520d3c03281170b263e3416081470a3a15fc19d81790186086c373834886a72e6c4648b96869315446e08449069e1adc1a486cf1fda002c38390671e9a3d4c2518f40869309f4310421b9a72342c1f2417980f6086c0bc433b823a045c2c9824301ae112428e8ce286072ffc5f58b3907b62e7208bc243023a035c2248f7b00ca045c2c6851d05c3169c2bf42c181ae3dec03281168487047406b84c50891081e31986391701047606b8dc11f5204748d08206822f030408b42079f0608ec2a88412823b035c7bd80651d96045a06bc11d23221aac85e811d0486464412980d7040e016c3538fb70a19090e08e825301ae46441a8920b117a090c30b86eb04320b0405d80c105fa1ffa121c11d04a6482c8c880d7117a1ddc12983c70dd61eb410c42078ada21a206bc0d7117a1d2424440d7823a094c482811d241604141298fc500ca102c23e83d7040e15440bb80d700161c1c3348f4081af46441a886a70d5a094c45e86b706c2180412180d71d31090e735824306060b82121c0bb027d035e161832301ae0b046f08ed90076089c12187610e1e3fac38b9005218a3ae41468d5c8607216c1514219a25e0b8a103caa9152e20b43074177922a247c5c3411d823a08648d082070432047427e8065023a05dc19d847d06060f5a19dc5511cca0d22181c0650aa2399445e811d02ee102c48a848900560afc76c85511c51086645e82190606096c33f8488860704748d080650aa20474732834902ee154473283d7060608ec19d8b951bd22eda19dd1e9187618dc5cd430386ee0dbc082834106a6118c29686930bd621c44ca91dd0755086608e817700ca102c10c8a0704b60ddc1b786a70d560d442a882bf1cca18ac4528d2108862b0a10cc11d23420f5c10c811d02ee2e2418188cf17d50c0e2a7855d175d0866181811d0dce04740bb833b00160f5c2ac823b043120b6732855d152d156619d836f06a2228c295c07b0a110cee18188bd014604740bb80651efe1544732840b07ae11f448a8de1067608ec206cfdf0be10cee35b837706de3a6408286ad06821a9c80783531db214b41648693075617aa181c11d02ee01942a5856d07ae154448a852b245618dc4ca83ab15d214dc53b41778ad205da10cc5f1043217c48f7891482ef04a4429411d881a05dc08e864d0b1a037a08ec40d140e20b4592811d081a281c4168be900ca2aa41818f7f0cd2102c5e2833b0ab20efc797482d881a22f40bb83031efe20b44b988e304762ccc4248fd708ae12ec0358f78905b047420683031efe238c11d882c917b09648e743bf877e2f92416cdeb17222fc44168bf486070c0c0bb477782ca0d4445143038606130e125825911790c0e032837702ca0a8c14f8303126d05de2068a070a0a3edc36486a30d4a1ddc12c824b023a11f4745849f02ee3ed422a8e530986270492088be91470a8c451829e91c70dbc35386e48eef10341b786a71f6e1412295c95117290d265538a6d17c60d243bb440d8a560964125840d117b1d247da440d8a56092c15f855100ca399408e825b07ae102c23e88e3149e3c9476d840d122a247c45e462b8e0e19a47148edc8a5714ac1b783510d560d041bb8125022a019408e840b121a37641eb85511cca0afc1a9861b08fa028c48f8e991bc23c943158ed8923f117c2318b5c922b11842318b40921b0dbc1a88377024a045430d85048c570b24315452b86de0ddc082811d0a960d0453e80651cca14ac1a948e3823a15ba3bbcaa723ba265a1a9c8e312f104760948fc506e2092c3568353023a1ddc2c58d231849081e12d8206840316041008586920b0cc43278e6a91ef190443848e3972a477454a48b59cca1c1c78348698df2185a429c97d06e1086623082188ed7030405c833e8da3278c3e582a08c371d24016460597fe2ff45f5887d23d116660e88e6088272ff45b58b9d19122faa1dfc65b17bd0b8674382e08757265c31b89a286e71734282436d8d16140418990d3191a030a0c1c86910a63a6c4b0410f81ce))) (q (q (ReplayFast.packedGroup 6 0x171632782e28807100c4e9862913a1100e31b8631141910062438401051a0a4c1908e951d6a3ca479144019ab6180c6ac4239949e15bc6c4421f8472100c20083b3043e030a1fac3f5127916ee36b86bd161d166611d85739eb21b5a12fc25f1f0205ac689455b8bb617ec06d45598d9229aa1e1c3cf078514f64ed8533a04e2a32296c6d70d762cb2130c261049e00b2292c0e71a8914662a58f9889ff28141f644f580c6020c278873084373ce410d86da857b07b415e44ed89c2165437e879b09be084433344e183da39f226fc22d005e0992261c3c92335046e2aa811a892f1d0c3c9854909ee46e421743b5876a0a8a244cead09ee3aca22ec53908e6308a22ac1a5005a098426044498d521f847ae4439854a2b1a21ac5910ad222b47ae84730a7110965fe8e290cca2fda193c64b0fa611e435c802c83fb26740fe83270cd507f613f85db0d9a1acc4ce88991de231844e484430bee42140fe44218d961b84375921f2516176c358827f24a6226422189c88827246c50981091711103e287810516190fd64bc8109114d0e7e375843884d322c4441839f0f7209a46cd43db92c609044ed43d7a13642fc27743c791ba00b21e2d0a506790f0e2b58f7e877f15ac4db43b580a609921d8d1e914390ebe171903b0531062e0c583ea875b35640958dde86e30a2c30f436f9fce10d21a6c34d0b3238721a6c1c9039a38e2199cf8908ba40aa0afd0bb1f81051606d814502be040c4878bb082bf036c0a2833319fa057c592433381b62ec40a2c02f028a0ccc5ab8dbd16990cce0a283330b221544081834d0db63ce44cc8d68869b040c48789de866700bc0a2855102063ce4199834d1ad2042436b86bd16750d364ee8de713bd0cce45788e911d635a20a2c02f066615440a281031e7235a422b8105069a1b5c36d86bd0a96150429e85910d5a2e9c44589091b2a15ca1a6c1031e72119427043338aa2040c6f686d6828b05142a88103171e1b5a181c5d316050aa61e48332828b05141e4834d0a0d05162a882a9208a0512154c55101b60d644c083030ad20aa21acc3391bf90d3e1e4821d0ad21d542958116869b01ec19b82a28693162c46b4207879e081a19dc5190cc50cd61e484de85c302e452442d5805e42ca158c6b11e6506760e0819c8437152c7f040db84b635bc2a8821b04b60ee45f08c6104fe267414f80db023909de5418b4e8487293c2b7824284c7393c4d5425b804a253a125c58b0495096661189428497065446b424387723c7211cc701076a47ca112c98322da3cdc22284ec8437086c2a88025076631844a7421b81c641b2102c569130505ee02880be82f30a8c05f804b0bfd05161da9010825f0ed48b14125824a157c56d412b8f6e4312092c9fb0aae273a08ccfd51d7504564c28fbb12f1024e32783348113193c05d83250616098c27482e4805f1adc0178089069e090c1d686cd04fe220c7dc909d01e2092c7ec8d0f075e113c0bc4089805e01941e18243069a1b3413f88831316408c1ac8145081e1f7c189861e805f00bc1e2836f0112090c91383b10256092c1d281250231022601783c5140e0dbc35b8243044a0d3436580890252408c08a88510dca059421087dd02f502260178215048500be12183ad005e0894044836f1f1a427412c824b1f720d3c7ca82530b1a1ebc0798d0f098a0b82044c02f069e35fc102802f048629d4112909d04760eb47dc8105069e01947ca817d1f560224049821a811300bc121909d049608941a7836f04a60224202841c811300bc12183ad1f72089484e824b011234c413d839f02961b42049c33b077e20a45e98d3d179100be049802e824b166c3d784c5025d00be12183ad06de130c1a4802f048608941a683ad06de0454092861b04ee0b54351823906e20ac2017c20504b60f1c1218205044a01941a683ad005e0afc3838669001638a477143719fa60dc21e3ca750485096e11d825b0c090f064bb84ee877f23ec483919f122105ee0bd806a81270f0c0494269862609a2049cd2d01250e96365877e86e3052c1cf436f8786024c1b788191e6a14121b7c20506de0dc411d825b08250dde0bb883886e30f0c84e809286df04a41a4c3c31f72024a19dcbaf170e467c5e1421b95d22b7410d8ae085630ac429943039116040c2aa86d485ab0d341d2904f05a909a672282690b010bd627e856e840b081417a42d5869a0e84032915d1f06410c16a402f84ee0a6c3b58e9d208600bc11c42f58486040c4a742d58ba20e92154c8051305094e06082bb236d090e1e1809284372b9427f8952841b153c47d42078ad6415a0c2c177040e18cc27a417b92ee00b2090cf5d1619045e6d3880281af051c0b8409381ae024c1548117069e464c06b411781ae046408b809301ae1adc0bd8a070df214746b5849f0242482c1b886570d4e13143718a79030a16ec21241218242035a0bdc1170cd201942a8840b1169045e06b91930126035c2ca86ad02422ae410881b7235605c40ba828919ca090c2dc8a788127035c43c80d70232024c08b91911bf61eb4106411781ae024c10d808f07ae045c2a8817b08ae110c1818beb243a2fda0bdc02b057e01942a8840b0c2a228410d83d71cca2fac527856f1e4a3b6c23183488127045c03280d70a0a024c35c817b08ae0bd416a825312e60dbc31b862d17e9) (ReplayFast.packedGroup 6 0x380c2d480e9039a067c08b8eb10b92399c40b815d8eb61d440c041178006380c07484f70a861682078cabf1a3242d2077c6171f423acc0018e030046399c3e780d1038e395c0cd81f920322aba026c5430a92198c758400381e23ab424d80f11d5a045c0268003067611348c480ee82973ac40a4c4af1d6903ce01b8aee81e303c408b804d1e6d03c600180f11b8e03cc3bb8e2481e7013475881171d56128c36b40f1809a3ac408b8eab09460574079833b022e13f40268eb11d56128c0a580f11a5e3abc06384f1107a18043aa40f3809a3ac408b8eab0946000c30b82fd1b8e03cc75784cb029238940a58d2f16421c543cf8b28829303cc757861700060bf46e381171d56132c0268eb10946151c6cf40f38c2e000c17e8dc7090e0134758833b0b5203c4712854701e612242df8e670c36361c40b40f1809a3ac408b8eab0946052c6978b210e2a1e4c55f8eb30af603c2079c003009a3ac408b8eab09460cec2d4854721ae1e647c2878b102a158c72b814501e61eb208bc04d1d62000c19d85a90c2e42fc75680632212371c03e92371d5e13c40a481ab1a5e2c8406386d10e2a1c6c2a185470ebe3acc71285bf03ca399c08b88171cae461c061813105d6183c75441ab829242fc756804d1d62052c0aec6d71c49052685f8ead009a04e63728eb081df00bc6c54055a212371a026c33b009a03bc09c8eab00aa14d422190a31a42164c32883d682730cec0b28d2f01de371c2dc8eb302723abc279843f099605740a487a282bb12f475741498e32431209cd09b009903be19d861700060bf47e4865519021732026cead0676059469785b91d66053c3b08e24800704e475580031b8e06c473381af1cae070419d81990b52013469780cd029101360018dc7035e395c02681990676185c64081651d62052c71280ef01421f0c28440ef81de16a464084db09d63abc7b88eb30a8a13cc2d041398006174c6e3403d9a661732001c15d1cae04e473380031a5e00f4755833b0b2a185c64081ab1d6214d42e385cd09ca11f43cd85088357031c0cc85a90c2e42fc75684ab16421c5c38d87230ebe07e47a881c51d663aa43e78f9f02e73a842408ea282bb04e473380031a5e00c4063803d1d560cec0cc85a9102e1d743ad87190e8e1c8c590808d099205743108eb082bb0cec29a85b91a423acc0a784431c4a3ab4077842e8273066419d81ab1cae11fc0e485bf0b923acc7588e010e8a1d448344003807a3aac001811fa17e3ab2001c03d1d56052c7128199067616a408f815d1cce12643ad87230eba1d1c0e181230c2e059475885950a8e04e4001808d099211f448c8508807b0cec01e811f8192124201ec33b007a3ac40b98e2502ca06642d48d2f0b92399c08f849882e700f43bf414983f2047e039875c807b05cc712803d023e03c672b833b0b5212c4590871b0ebe205c0a48e66807b05cc71281990356399c0788ead094600f42658eaf029634bc1e983978af63aca01ec03d0f6e047e0a58d2e81e306ac73381731c4a03c401e8199067616a4640849509920234393875f03f2071c0e28eb31d5246ac1cb839d023e3734227857911fd12560d58e67007a066419d85a90c2e13e404687210e4e1e7c3af81f90162071c0e28eb31d5215ec3e78fa11d5e484494f417382e6151c756833b007a06642d487b9011a1c9c3af84990923084473341738676152c0b9803d033212543cc87270922023475687b9899213e62658e711d5d12560cc833b0b523e143af88150932395c0d58e66892310f4251803d0b522afc24a84911d66180405884f90b7e3adc7338d610586003c75182c70e663a823dbcb21018e43a23d6c02f19a91dfe0a78eb08eef03c401791c88e931e4c3a18491002604e223fc1491c490cee19d847f02c2399a23fc33b02ca34bc23f8eab0eee18ac587847f1d561dfc21e87488eff0cec0b28d2f08fe3aac01b80cd00e21c5c3b1854b020a3eec23440738e3201cc75a47778c2e1a923b7c4bd0d4b1324283447f88fe0cee19d8eb1149e185c8c1850c88ff0cec30b856f0df2135423f850d0dee1b84352877688ff053c71281651a5e11fc3b78eac8eef169c0f091188edf3acc3b0ceb50a9212b4587475592e619a475b447f80aa0cec64090a308fe1d5424e85db01ea1b2452788f08eab00bc8e1447f82260cec02a90a3088611fc328893309411d26756843f21363aba19dc33b0df3185c28346e3859604aa368c4ab0da11b5625585470da3421c590433b89920cec0b086d11ccd0cee19d85970daa052c24d8eb11d5a1b8c372c4a91d691b8e7128eb11d5a1b5e2a38b0e8dab185c64087cc8da314840b285351a5e3aac31580cd006e01c438b876316d211a4756843b09351b3e16182c705963a842768e8c8d833a8c7338ea90862234235ecbe71cad1a4e0d08fe91da919fe0e1866382b2389232bcd2f1d5a18ce2568eb48c5712cc75a4621896a3ad230dc57b1cad185e06e80e30541185662986f483fb0ecc0fe45dd8cd23c8a0ddcf4f0375115635c89c9098106962ee809b0b36194c12b81a508aa384482045dd88e217747fb460f838a1cb2302c59121510cce199841a8bf7409c11d841921860c5415285c4866707a419945f385660b922f8c5511cc917860ba85d380a2139c8848ff50226048c23e8fd52179174628387c32069)) (q (ReplayFast.packedGroup 6 0xaaa07cce2502a234ba054c0b11b8e185c26d80a90332113a054c6170162371c26d844f0162371c2bd8eb309b63ac40d68e67098e16ac0018e03087611142258eab1d5a149c2518543015102c60588e6702023acc30d80b11cce000c70181a105561cf40e640b19d6202c4697909b1d5a12ac59080f902e6395a07cc0b1097603e41cb40b1a136000c1ce8ead1d62054471284a31d6a3ab421e80031c06149c03181e9007201f430b80e70a8e04d475981db029a492c66e80b10642043c00b8d0b068e3a841138364829b149c3cc878b0b62158209acf8b1f0e2afa080c4bb01f2000c7018eb10192071c0d085ab03f207543ae8eab20122afc0d840f99a5e031c07c8eae81ff000c70181d703ba1af473340f99d6234bc30b80f90a0e000c70180330c2e320426484db09ae135426c8dc71d5612c403887b70e2a06640d0819f0f061d0c7338e571f1621544038e2505d6105421490ff1d520f440e983f681f33ac40018e031a5e00cc2d480f90992136c26a8c2909fa371c75584b10a4e01c459b91d10e2e1c6c1d487630f162ad42368565063218d433d40f99d62000c7018d2f0066420c38a8793246e3aac55f8e711d5902be75a80af1a5e03e414f40af858602140018617009602bc122829b060203fc19f821d1cce053421589e281ff0c0427e8687102211f485d8120815f02bc8d0804b1d6a0b0c1498ea3058e3a8426f85f513ae3adc33985a91f263aa401281fb092224aa057c2c301fe0a4c0578ea281ff16a416180850006380c30b824505363f1c342800f206a082420a84c903fe399a07cc08b017f12b408f408d817e023475a40bf9d1a0b2c7518085048a000c30b830101f21a1c27e80ff053e236402580bf08f903e618082c3067e3c0c473408d8006380c01c808b1d1a3adc0468ea3010a03e412280c506020b0c7468687057a03fe161802f10223b1207cc0031c0600e40458e8d1d6e023475180ff06620ca407c889b05f20af475040ff8006380c01c808b1d1a3adc04680c51d4503e60178e8d0006380c01c83310652226c15e8ea101f2179c3b29237242103e61ed895a811b0b2c17986730f89022e0018e03007204d469782931d46022c75b82f30ce61f1459b86cf11cd022e09a8d2f05263a8c06580031c0600e4046872101160b0c057c2c70f8e3a82046c1351a5e0a4c75180cb00fa000c30b8793011a02bc2fa825702be14342838681064e135423880f9020203fc7578e2506da017c24d8ea91d5a0bc40e7900682bf3a8c30b815f018621540ef81890d81057e2d4830d06263a8475482c7113618ec24840af80ae185c640817f015e11f485184e509aa3ab40af8eaf1ece1a04026850d1ee23aca057c003015d05fe27185070b2211f20afcc810de902be85f8b0f1d5a013475981e1242a169a046c74f026a34bc1498ea3019608ec0018e030072395c074808d05860924045872904161e04338831f015e0bb40bf8ea107a23bac399408d8006380c3a781351a5e0a4c75180cb047600e4640815f0992138c272808d147a082e0018e030072395c07487250e7a042c393875f0c2e14342d488171cce3ddc0a89027069a05fa0afc02f0462015c30b852b02be141c325824d086a457c8b8915a826b000c70180390c2e01b406387b716421f0426487150e360b0c3c9875f20523a8c09a86110d0a047428581bf082a082c0fb8e66826b3adc91b8eaf026a3ab42218b5f093904d6220813489f30544712449589aa045c23fc6611ccd05ce0018e03033e03a40b941cb8006380c72b819f1a5e03a484d9213164205ce38a87170e9e1c8c0c080031c06067c30b81cb1d523f2c6a381728383000c70181a10072389407381c3033a070439e810d0a4211fc264883b09161c842d4854d0f3e3ac42b78b291d5a427c24f84818dee47f223fce25033a070c0018e0303d20cec75584cb091616a437c433b9c4a000c85f81751d5a3d2c7a141c18006380c0d080c90c2e1c943ae883b09321324831419d8386000c70180c90c2e3b5434987450b521c8c352883a832f132426a84db06763aac6e387250e4601f40648747033a395c84d8196833b000c70180e90339065e2bd8ead00c6000c70186171d6612240e3804d0e5e29441758e2503ba030a08bcead0c2e320408b81c11a5e3d2c28485071d66065c6e3804501421f0c42d41c1822e000c7018617019a057438d875f038206640d08dc7089f346c04f43d38b5216e40fc81c71d65070630b857b0a0e3acc2d4884a82bb000c6d08e02822f000c7018e5701d2066c0e0815d03d23ab408b8d2f019a000c7018e570382066c30b906303f1045e72b80030c2e3d2c2838eb30b86045c6e38045036e027a0e6c0031c06066c0748eb1039a42d4697839d83aa3aaa19dc0031c06132426d82fd9076371a155c0031c0603a40e0875303010756222804b1ae907360018e03019a0e5475590bf1d5a12ac5f341b1a1363ab20d5c0d12115065e27b85a90006380c30b8085007206ac73385c903aa215475882eb0a86073405281d303a23aa4712830b1a8e03e47508ea3058e06c40458199032e0f440a88d2f0956383438a90250f26432c15541b19d621c948048abf0361073675885a3036348dc75541ab80fa13dc03180031c06185c0e380c9034242dc0fc82eb0eba030c3a381dd1c4a152452841178006) (q (ReplayFast.packedGroup 6 0x7a430b80c301fe05c200bc0551d56005c697862b161d005e00b8e25011a3a8c17580551d56000c701808b01d2395c0ee87bd1d5a2c3c25180ae8117005c712861701523a8467782f9011502a600b8e25011a3a8c17580551d5600240018e0301523adc17f8ea903c61ef475680ad01e202be0ac8eb0815b000c70181990342411c6e340a9814a3abc00484f30006380c308831d03ba16a472b819b0b41023630b82f105e6022e75490d31d6d005e05682eb014a3abc02a8eab087e000c70180410012071c04180e71daa005c0458d2f033a371c0548ea305da0234750829b05b213b43b340a984460a4c74682271d420b5c15d408d8c2e0bc417682f31d523a8475b80ef0b521432045cf850e36057202ac08b1c4a000c7018009011a3b543a3875d00aa02a405384990b52185c0ce8dc709ce141a054c0090116389404680031c06039c0528eaf09e6071c0f4808319023fec3dd80c9019a3a8c6e38d2f008a139c7fa85e11a660cc41b9408d8a92047a045c08b011a34bc05f8eb4811b047c0ac8eb10dca022e0458eb1011a395c05481dd026a029475780090006380c30b805d00660334038871501ca0bac06140a98012000c7018e25015234bc01980cd00e21c5424b811e815307a40528eaf0382371c273833b161d02360458eb10012000c70180e917ce2abc69787530e8e0564712842f023d022e02a8009038e000c70186171902152c2d580a91a5e022c0fc80c91b8e442427384471fea1744046408b8eb61c8c04591090c2e320427380031c0600240e380550b5602a46978ff50ba2152c223808d9fc60a6a045c1e90006152c701800900aa16ac0ba8dc71a8602bc0da81dd0116000c7018d4300aa3a3404685b30c223a8a057c0af11b502a60198aef2042352a02ac0031c0606640d0805480133acc05480a51d5e00242788ead01e63ac40018e03217e3aac293810103ca127c24d8f7f0052490c75a8aff0206051a080c00303d205d2079ceb1217e0524755400981523ac400480f302963aaa079c0a91d620524004c0091d6e040475481c501523ac475980a51d5e020c0018e030c2e057c6978033019a2bbc08787170e360bc467787230ebe3a8c68580f303c2371c72b82d703360e547fa8eaa82bf002475b81011d5202a475981e90006185c0bf818102be33bc0b98d0a830302a40318ead1d62000c70190bf09363aac9218527106d05fe75980a903d2000c0688ea30c2205ce0f2817482bf3acc0048eb702023aa40e280a51d5e020c0018e030c2e1cbc39a872d0e461e043ac80f31b8e01140af81990336027472b82c303c2030c183877b1d45057e0e280a51d5e020c3968759216e06ac2d4831d1d4503ce0e280031c0606846a181ab03ee0b0c7518415001d00260808ea9038a029475780830006380c32c82ff00123aac0798dc7007203240d0815f021e42fc756806308821df488d84010eb206ac751410f80ba043a0afc0091d5602a4758814ba17e1b94756410f9fde2bba079c0091d563acc30b8c811fea139c09f8f710a0d00260808ea905fe07140548eb1014a3abc04180031c06115c29380f31a5e043c00481371b8e052c0af84c910b63d2441b415f814a3abc21f80031c060104234884d0f11052e054814a826f132c444410f81523ac40a4810e822f443c397410f814a3abc04180a91d62040475481c505fe03cc69780031c06149c22b8eb3021e03240688dc71d4601146998eb5052616dc74685ff0a824632087c0a51d5e020c0e282ff01e634bc21f80031c06149c02087310e5e446c39e878d20261d6423484c90996371c022885b0746066416181ab216a3a8c00891cd055a3a82079c05d096203347f780f282033acc30b81011f423ada080c1011d66079c30b8fb301523e7c7518ea1014a3abc32086590006380c7588eab0a4e3ad42578673166e22fc2a08afa82033acc0f386171f663a840548eb1014a3abc85f8ead08823ad42548fa11f3e3adc9088ea706423a8c8d686730f65022e0458eb481f334fc32287788153040475980a91d5a043c07c8eaa821f3acc2dc86170a0e04040528eaf01523ab42738dc7021e05640e0410f8c6634ba080ceb30006380c30b8101021e34bc01980cd00e21c5c39185b90a0e132427382fc821f185c0808159014a3abc2dc850709ce07046e34101814a3abc0548ead088213c408784930b72040406680d11d460c742004101814a3abc0548ead09e2110475585b902021d6c3a287170006380c02080630106185c0388d2f0cfe1cbc17581591c4a039c09b80c320b207847548e5707e6407a087c0a51d5e02a4756844109e21e542dc81018f42029475786170edd02a600186170b72141c286849b093e163443284810add029684d810f1b8e040473380031c0606840548eab0082029408b84c9032e34bc90987b6821f136c087414d80be0174712813582b234ba087c1011cce029484d8116820302940808dc709b61982080c0a5015204040b581ca820302a475580a50006380c0aa8e2501ce15ec759909b1d5a122421785490e9a1e7486b80f9894a3ad2058c42f0a921d343ce90d68153029484d8494814b02c46e384db1a36360c75580031c0602a472b80e90162371c7588617013e066485a87390e9e04047338181014a072439d80f88203000c7018eb10152395c07490b50e7a) (ReplayFast.packedGroup 6 0x96402c856f149e04146e28114814f19341c489c121a1025635083ea811b17942c6864d23ca00642bb86af06aa33a426a84fd0aa216742628259149e029c2d68b1880e719342c68073012a0232053ca4f0b5a2dfc5d28de9178502562bd86f50d6e0062046c05f00e6163432684c5011a275415b82351baa0e22046c1a9040101d62d688da80e719342c686f50d3e16342bf835700e313f42d3405f80ea19342c680710dea0d8c02f807306621a8432682e507ca02547d0868a80e31ba403a858d0dfa01c402f8099011a15e45b640a595d62f5c0f9892e811b446435690c10f5d01d602f864d0b1a15ec04680750de902363508dd507ce0fac2808fb280eb0cc403a84c50c9a0954045c2e908ce026415a802c80eb017c2bd835d1baa0fac039c2b30711017e02f858d177e15fc34f851d00e202641e340718b1a0d8c32690e30be60e2202fc02f0031015638190c680a30acc1fe83e8809b05f41f7924c807b166c04d81bb05cd00ce015801f04c9005e1e58ce704bd00262f683b08007002473380170006015200bc04d1d5600f43158d2e8007000c701803d1a5e00cc03a80a51d5e13cc00b804d1d5610fc4268714802f005c24d801f009a3aac0528eaf0c2e320426484cb0152371a026d0bf002d00f60048e6702d6005c85f80091cce13e401e80031c063ac47558527014a3abc21f80410012399c30b8eb51f3612bc0288dc7099611a43c4878f0e861cfc7c588931d66395c0268f770c9a15c4277405190b630a40128afe807b000c7018eb11d56149c0528eaf087e01040048e670c2e06640a882111c4a141c07384c9021a1d043c88eb5095e11a200bc0091cce005c0a88ead1a5e18cc0018e03006600f40528eaf224a3ab201ec0091cce005c0eb8ead00a23ac42a18eb30b4e3ab40288eb10a8600f475940518012399c0aa8016807b00242df8e66802f3ab40048e671c4a00f400b854702d63ac200bc03d002e38940528eaf1d5a01447b380091cce05ac09c40518006380c07380a51d5e110427886170f2a1e643d08f85097e04ec217881522060de47598e571d523e848189210807b389475680a51d5e000c7018d2f006600f432b80511ecd00f67128ead0a92151c7598eb100123f4473340178006380c71280e7014a3abc75684f10012399c26480171d56132c6e3803d242602c402aceb303b648ba028c7990f3a3e1438f888514a100f60018e0301ce029475784f10012399c022885b091a05ac0cc8e571d6207242518547216a1d2439c40179c4a132475680091cce185c00b8dc7009a3acc0e8803c809b16fc283403d8012399c01e8d2f02d63ac42a380031c0602947578a510e9a1e743728f66807b0294757803d0daa3ac201ec00908fd005e71284c9014a3abc75684f10012399c0018e03190244240d681b31cae072400b8ea3007a34bc01980cf009a3ac42e492710a090136255854700e21d2438a403d82d6111c14d4017a21206cc0288d3321c63dcc2824009807a14840468017014a3abc02a8eab087e000c7018041001213cc0e380a71b8e022c756807309ea017c80487190f4212f422f80711ece0134697408b8c2e320404540a7887e132c435883a8117126c00f80a7015213a404540a9814e141c2848cff013d029e275813f22e9022e2e686f50a1a1bdc2b7405f802e0294757800909e6071c041806300e61cba01ec0031c0601547558041007a395c074819b0116043201ec08d00aa3aac00481c7014a3abc0018e031902017c2d480ad1b8e029c06680d11a5e3a8c022803c814f017c04680a71c4a056405440ad8996122a054c08d0b86005c0018e0300aa3aac02080a51d5e002427981c70b3a020c697805d0e621c64038857f2426147424d40a7811a017c2e185c70b52005c0018e0300aa3aac02080a51d5e002427981c70106185c64080e713c204dc7fd81991b8e1524756849b003e027c423809c80bf185c02f850c80e7023402a8eab014a3abc00484f30006380c0668d2f02b2389475a80e7094a02c202fc0551d56029475780031c06320403981dd1d16389407381371b8e13a402f80d121c63a8a02fc05f0992005c0528eaf00aa3aac21f800909e6071c0418cf70e5d01ce00b80551d560294757800909e6071c04180a7015202bc05f80ad1a5e01740398730815b02b46e38671011a005c0528eaf001213cc0e3808310b605643b383891c4a0b0c191805f1f9a3a8a05fc0d103de07c47518339159102be0538055015223cc05780d103ea3a8c19c88d2815f0154046814d002e02947578eab087e002427981c70106185c39787a10edd02b6046801700aa3aac0528eaf001213cc0e380830006380c06484cb029a045a054c0031285029e02a80031286023430b8507138e15ba046c0551d5600240018e031d62023472b8101014e052458740a78b3a0294640854323563ab424d849f089a39cc6b8408d81d2066c85a808b90fe2aba00bc0090b3a029430b82eb002e022c697804d1d5a126c22680c3011a04040ee8586811b022c69780170c2e0134756849b003e0bac06180a51d5e32040ac808d1cae07040ef8dc71d520bc417f8ea31d6e00f418e408d811634bc00481591c4a029c0528eaf00aa3aac21f80031c06066c3698aaf0f4a1d3c1c7875909920f4c37c404d809a0022045c0551d5618ac03682eb0006))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc1e78e5a800b001403f808107b2208a002c005001a02ec0d7883310460fc440e8215026902ee0a680de800b003409f86b100fa34ac7b48e47057a03040c6857d201e1b2c364814722fe2234002813b0176037c6e486091bc5037e419882307e2207205dcde51be636ac2a48a9e800b04fc15e82bf046e163c05d84e10106020469481af000a037c09c85fd026e44840a5400d827e05447b4813f02a234ac03f807d057a138415f80bb046e223c446917f0292050c304800d1b59052615f823700fe01f46db8d29000a17f40a44143857e08dc03f808300fa02046d98d29000a17f40a141519152136c06c8506829b01f404083bd1ba504fe09f81a50291052e03f8081104244cc50e4149810602040a1c8872242224209fc08300fa133c427413b9b9e37e43048dee827339f415f835106e904de03e80810fd220ac89c88808253225c01786fb0d6204dc09487e524aa163409c87d70fb6336c3ea41398b1e162c3ec41378df61fac3f290ab0b1a04dc6bc8862826f1ff43fc880119b61fda09acd11102504a601787ea824f00bc406412599f219ea090c8ed158a07cc5aa411fa09a0ba208cc02d140a430208bc6ff0f5504567738eff082e39da087cc470de904063628bbc81ff217c1f340f381761432030c061207903c64918109172103be314862d166d02fe40780bf1ace0892068c5510aaa03bc2a58025118203c4068823b0ae62804094822b04a20482078c55501de152c0128bb9176248ac8f4845704763c847f281051ad22802077c28101de041401780251ad20492077c54b004a267c07980ff0476098c077922b08ae086c07840ff805e267c07f8a0a81e700bc4cf8a0b0a96009407940ff804a15ca079c59901a103c6614814481df0cac59240dba04e2a92010c1c709f60082068cd9701b503362ed90b8817f203c10240b18bce1032057c6bf0a4501ce5928a3f017e02bc42886eb016217fc0399073113a092a039c07310a21bac05885f90d5217fc40c83bb0dda1b2c79a8361019a006c7cb81a501a235dc1378e5281a302c479a8819019a050c13840cd89821412039c8510dd602c42fc85ff10320eec21087d30d960edc79a836103da1c2c20280cd00e63f548e184c1009605e414f8f75073605c2066c07320e502c640c83bb166e0edc36582570e160fbc560838712c502be05883b710a21bac1dd80af166e2b042108b2d077e2a341a287d316022ccc5638aa306ce409c15388e7020a08ec4b1880b0bfe05ec82040bf9672040c2dd40b19672040c54690270476156c29640af815e02c45e740af815e02c611d8532815f20640478049015e11d459c8b1b11ce218458040af81b62ce2054c64b0fa6095c67091092081029e481845711c20daa04ac3bb0841023619285f280f309044924071865a10541db8c49234e24d44c083fb07660ad421984310e0201c403c8025048501e633482c30e0e3a5c7778f07032a0bc43178d5b00f208e403acfd5217101c62828fb11c6d01ae36486f70dc2192c6bd878708861dc202fcc1f00b333142538cbc80a726f45bb404f8b26211a024c6b30c9635ca00ec05f005e0164029801d06aa24c4024857b0031012602c801d0092017c029835504a6163437e807103da1934277868907121d9c0278a19167d014e03a80490dee00bc02f86fd03da01c42c6864d0aa20164035836309de1a241c48767009e0a743e5830f00a60f92035c0490dfa016402f807300ea00bc0f683270dfa00642bd86f70dfe154400e8931068212ec5eb806b07de0fa4152855117d64484057406b8aa224bc7d68aea80b300bc038805f00921bf40f6805900d501d601780711286049c02486fd00e2017c0f6864d00b20f12038c0490dfa01c42378477140a00bc0558df080e3012437b802f0dfa1634374923706c601d4046801d21c60e243cb8b3f04fa154439b80538d5a01c42ce8052811b163402492370dfa017c0398327090600ac28e8b6d04ed01d62c6923700be01cc193808d09be10ac03a8276811b1f2c00e80570096342203ac58d00920d8c37e85a680e7009c168405980921bf400c84c50af601dc51540538b1a43f2024c05f0c9a0164024858d031e1bd43508f94809302a4053857700b2017c2c6864d23ca01cc2bd80b1012a18940468b5b05aa014c0278057009233a427e8d370b3a426c2b78a4f030616f403a40b1845a2752053c0a900be01cc02c858d0c9a479401984fd014e145c5b640a980b2017c2c6864d23ca01cc01980191be2029e3268939202e13ba039c58d00e62efc19340738c9a017c02c824d13aa1ae402c825d0c9a2814193819507da079c4e090eb0711016602c86b31bb22f3c23c86a90d561a8c2ef8119032a48dc88c405980b201cc27e858d014e0ca41c48193016201dc2c140a780be193403980a70b1a016427e868b015202c475f8389032a0c4414d829d02c61d9c277804b079e0ee40b7855122da10ac038859d04ed02c60c98a6306ad02a6280858d1f420c4c2c181930711029e0c780950fe901c65eb8a4f0b590166039858d0c9a479426280190af6023402c801d00e213fa046c0190d4e0fb4038c1e700e101662c6864d00e6479400c857b012a131402f808d014e16940f3840707da13fc02c85a5015102be4938a1d15462e52054c49b063a021a02cc551098a136c26a8ce900f2) (ReplayFast.packedGroup 6 0x2c042888b0e8223239c0778a3f02222c940928b37001a00bc4ed8dcb040e2c02092cb330c523cea088c0831666003403580ef147e1b0c47385d7068647b434c8aa3020a143c5808e0b0ace1412077c379005e276c0398601001a206459b80ef12e619d2041c02f13b5019601789db00ca2b04379800d01062c944c68b370dd61da44b18b330222049c47381250a6e2a32093c00d10861db458d412581062c9400686eb0de61da43b681ec822301cc041c08312c60d2c37581108107195400686f3229a020c282411190a20032041c76d001901960888065001a049467383cb024e2cdc04181290ca22c944ab840301de4002094c111024e00341e591a10a0904960888125166e049e00b800c824b19c400683cb19ce25cc2ee4111876e0032057c3db0a79003659c800d167202bc51f410d831e040e28b810282170ad41278218820f0d141b38a8f204e04140be823b22d22fdc94588a50de619446834093805e024a081c349127d03b62ae80ec8103419c1e0406b80d61bdc35980810dee012432585071cd23a12054c52f15a1024e00c808f0151006608180190ca6375467088670662095c15982e901264422081c6ab2179006685e86a90032040c376857e8207176c35583090ca645ca07cc1250b690036081800c81db157c5bf40eb99e62b3a002c00501f1037e00290548193001438440bb800a1cb2030c0051ff100e60028ff28043112422e853a802747f4375928a8023004416482cb191d004663982c718e9003e008800f0042071c0d080c91b421c6c3af81f90b521c5c391883b09923d443e4803900de1a5418b841901be02ec2d480128023368438b8723038e0684064871b0ebe07e441d87c9007201bc008800f004216a42648f511fba1c543a1805d0b3e13cc76a869102220184009805d03421f240e3803900de368438a87171fba1c8c41d80c90e361d7c0fc801109e61a440888061001e00842d484c9017739a477740139cd20432008c0050042071c0d080c91b421c6c3af81f90e2e1c8c41d8f510e3a1ec43878fdd0e2a3fac3e4803900de1c6405d810b0222004c00880e701da03ac29491f11166132c123810708320b1c18b864720aa13dc2cf812707060dfc361826c824f3fac1358126820f071c03788b31fd61e0c812805d21ea0b3493d84f70b3e041c1f882a720fa049e09381290db218fc30641298d1a1aec31f860a824f18f42ec86db0d8e1a62083c2f7055e0fe48ff864304da1a341c240bb838e06840648da10e361d7c05d800f00421c5c391883b1ea23f743b187150f061f2401c806f00ba018420c80df024e041c16482f7204e417c1fc4107a4020b3411e8106824f133407282fb021a38ac0ad828b1d91043677d815b1c69041e0868013020e11aa086c005024e0432030c0050192068401c82cb062e01841b280e5020e0d1c266812788b61c12007c0050042071c0d080c91b421c5c391883b1fba1c543e4803900de017400782cb058e0c5c07280610d22191c266845b024e042c3ab834706c9049e083802f14390186086811101d60d92007c1c703421f2401c806f082a0b0c03080bb001e3bb425684b31dce42fc7724061807206840e3806f0f92106420a82c3001e018206fc1c7034203246d0871b0ebe07e438a8743007201bc76a87bf0b3e0fcc34a40619c76071c0d080c91b421c6c3af81f90e2e1c8c41d84c91ea21c543a1803900de1c640f4806101be13dc2cf84f31daa04d40938c9f1de638cc77b857d23564a5c8bf412782b6049a06fc3ef0e86017434a927b07e6146c292815b1c59018600281a11b421c5c391883b09921c6c3af8f51038e032438a805d01be0bec0308d5f01ca13dc093815b1de639c477b41279c6239c471740df838e06840648da10e361d7c0fc8f510e2a1d0c3e482c3007201bc09484f70b3e3b5406f812706f23d8c72a91ab1c4504a60e381a11b421c6c3af8f510e2a1d0c3e4803900de07a434a83f30a4a04d40948ea51c660e448d5412982520b0c3e541359c36056c7284127826a049c8298e54826b3a947198233072234ea093c1270253056c4804127846634ac69d861907c60e441c98c551b99037e779815b1c5d008600281c70342368401c806f0e32017427d8021024e1a5205dc1c703421f2401c806f01760c5c06f812785fe106206fc2c3062e037c20c82fb05ee000c3e58ecc81bf0c5c20a82c3001e106417d82f700061f2c76b40bb800a071c0d080c91b421c6c3af81f9007241542cf8b0e81071bec8cd919702d60edc90786fb065a21044b88275054102062c6904a80ff2a8c34b8db8807b041401e407184ae01c2002c00500fb0094006c0d10db5001603f8005025220cc893887b06c200343f5807c800b00143f3407f805e204a03ec5891c7d0036094882f000a1f8c03f807d034e449c0828877242a217489b8126800b225c094876d000a04fc0f6400581760eec04080bb000a01fc041807d1bba39740d782150019020605d86cb000a04fc041807d0102037c1f781350776377476881ad1a5639e41d08417046a0ae4774413580fe020c09a40df80fe020c06f8135877a397206fc0830102037c72383bb1da1037e04183bd1e0102ee411883300fe352440e400d903e34443f94005827e00142bd88330fde003403e8081103244e444a400d904620cc205881d07e2)) (q (ReplayFast.packedGroup 6 0xbc403184a3182a11f426a84e70992306460084f10076032c165900d038a074c6038f77183902be00680430d661ad425884ab196a327423e84e709921b8c61c40ad981231e42558c7a813b003435a80ed1b7d01ce60f8ccd00bf003485f813880af09044e24015802a015c86f8073050e1ac434d869d0c46017c5fb8669010732148e9405f80e60054143869b0d3a015c86f862304b50056006805f00e600340418015183e04e409b869d0d360a1c04e861f093d027601b815b18be02160218ca319160bbc067805d077205b41e48d5f210631c46598715038634e405d8ccf09e6426c6644015810601cc00680430d661ac4259800b095e021414386011836302c0ad8c0507723be40b683c91806301c07380150386304c189809d0ff6104204ec0410d661adc2d4849b213610ec0198c19045202b460682d91801020e0398c15197a02141e48082810b1acc34e869b0d62002c143861e8107003409c8cb9050e056c62c80431936320c177800d027232e402e80cf07723be40b68d5f189631ac6578da11a721c5465d909b01ca32da039c0731822329c02b8cad21be32a403fc4ad001901ce6088cad00db12cc0064065812a0032021c6f10d661bbc35b806d060e01cc041849b015e1ef4342903507ae010c14f82dd0065010e03280af001a01fc041806d217e30542578c1b0de21bbc34283070f7a40d41eb80e300e6302c24d843b093e180414881670792056c6048c03023a301402182d701ce08a4606408380e601fc03686b30d3a1a6c35886230d0a002a039c06500e501fe032812480db01940368073851a0a2c608406d80da127c036807f001a1acc3588073001632141988bf70c72264a039c0ef00e601940128c1e80e701b403286b117ee127c039406d8d3a1a6c30f86df0dde019437886b30d621ad414682851842307c604802500da0f5c23e8377182901b601280652136306435986b1237e48ec60a8c0d0bd219045f140658d3a1a6c093849f013a0dc409386f10dde020c1eb91bf213602145b886b7065a3f8c35082d7236e126c01486b5003e04cc19880c500da1ac442b840b00c90276006809d0966049c377909b0de2020c1eb91bf093600a434f808516e23f8c35082d7236e40b416e81290d6a007c35b81330876127c30086e90c32322c30a8c6511ca326204ec1270dde426c378808307ae46fc24d80290d3e02145b88fe30d420b5c8db902d05ba04a435a801f0d6e04cc21d849f0c0204fc6498c4b18c6186407482291905021609386ef0de2020c1eb849b010a1acc35b8033013904fe09386f10dde020c1eb91bf213632dc04286b30d6232fc09f8285247632f404e8c93066223da09fc127093e1a7434d861e8107411400686b30d6a11f409c807f0d620cc409f808312f20e9c4c2413f80fe003435986b10d6a25944b5896713de25a209dcca709ce30ca093c07f001a1acc35a809508fa132409384e7025630fa093c6b30d6a11f4264807f001a12b4273812b1871025603680598222016203fc00d0d661a7434d86b50d6e0b0c03f8033052624e414289890942017a03fc2c3012a02bc093849b217e127c00f809d1802305400686b10d6a307c2578c1b0ade396403f83c918210276093849b003e127c85f80e3001a1ac435a8129027204dc2b785b90b9204ec2598c3f199e0274638413b8d6a1ac40068139026e15bc2e485b901c630dc6358cbb013b027472c81c70332418403f4139896a444209bccb9026b12cc6664129806e00d463b4127815e003405e8ff500bf017c088c11108b2305a088c4a5095a305205ecc3f187212b460040af851a0a5c057869b0d3a188c35986b1022232b2057c28d0d3a1a6c24f90390c3d025604a82c3017a04a400686b30d3a1a6c35886b5024e02bc65a84b3095e305c660828d0ade188c00584fd030904a605e8cc5024f0c0424d802b057502f600680bd095a129c0578cbc817b02f4092cc1f01df0a5c65640bd801a12a42528487010a1bc4359869d0d361ac435a86b7015e305463b8cb9051a15bc0b285c90c46320c62581bd18d6181c0d08712815f0c0435a842b05750256042800d0de21acc34e869b0d621ad4377809508fa0f5c05780bd095a03bc14686230223002c0128bf70d0a3212077cc0d0592302204ac085001a1bc4377809501de0f5c05784a5017903be35986b10d6a0ddc01280bd98fe0b2464c40af98f20b2464a409598ee0b2464940838aa20094877407f8ed61a7434d80e30c22390c19f40739816305c3048c2080cb17c4652400d801a1db40888065077e0032032c111001a0eec00680650222025403285e7022200bc1bc80ef00e6274a032c0ef165a019400680831efe152c057807f16fd02be006811100ca02bc041827f1efe152c42886ed10da2b045808109104d02be032802f001a465c2a580ef19ce274c03f8af880cb03bc032800d0d6202bc37d8ce724aa237a057cb250222003401780ef165a239c13f8f7f0b1e21b4134814f02aa056405e81bd22f20a7c16e80ae822300340888ce7158200bc0068125166e1564088412593b628fc1a183650222276c09288e70252049c5928a3f1eda0f6a094c6710a09049e51f8343022201947414125947e0d0c0068aa307862c02088c0ef165900862c8802081df03bc51f86c302222ccc2eb802f13b600341e6850f1196) (ReplayFast.packedGroup 6 0x279c1eb404580923d92021c63100190106230800c8077061c5f9901a8073080c7094037a3da103c33b402b87be3cf2012c463001900562a985b4802307cc2d84005809e00060088001000a1acc35886b5004a0054015804b21461b7c14780d101062fda015c02500020014359869d0d361ac401b802b001500de0128005001a0044000869d0d3632f42518cc5093e00ae147861e804b00340088025195212a46564025801a004401c8ca7095e32b2008c00100861ba4377868b002200140ac8001000a1acc34e869b0d620092008c001000a1acc34e869b0d62004400a8025999a002c30f828f19550056000801480230044000800500861ba4377868b01ba1fc2008c0110002010c37786e90d160014378816f02d2173c84f4011804a001400881750002010c37786e90d16001406e86b30d3a1a6c3588cad001618740318508804b00140b28caa802305ac6554001804a1ac435a8b9d0076001400886ef0086000417483c907720a3c06982e30586055c0b7805d001a1bc434f80bd18de327c62e8c8706f632c47d084090b01004614a80048003001401d816f001a009435986b10d6a0004008899712f2118c05e80411971004602e80050076058c37880010ece06dc1e483b9008a034c050816f001a009432c86b10d6a00440158037013a02f427e90dd01d62e6201bc043193e01641628409192d00460068c7b006e31fc87884fd0a9e4372000c0050076058c0b7805d001a009437886b10d6a06f402f80110002015c6338c2b18f6068410690f080af001401d816300ba1bc40de802500ae05bc02f800d0d621ad435b824107720f244fb88b9138a309c20480bd00b100060218c41188a0b2c000405f801a1ac435a86b712f20fd4627854f1309017601d8169000901660218cb1193e105c6374025804a003402c803b000a05bc66640598aae43c2020c6b30d6a442a01dccad00761ac400686b5008232a425480ac808300ec358800d0d6a00e465384af015900ee35986ef0de2001406e803b0a12132400685a90d3a1a6c37486b1195a002c0208ca70276012c86f8ca90c4612a41888cab0186059403981bf021e122c63440418d6200ec3598cad0016180400280dd0a12003402186f10dd21bbc35b84a5095e32a4655861902ca000c14d810f02b2010424d83d718ae10ec01982d901ce08a4648403b8d661ac435a84fd001a32b423e8ca7004a05da00ac04321f10016002805d00b2005427e803a800b001402f805880bb43940024059800a152c0068059182a02bc60f4059800a005435986b10d6a11f427e8a4e800b00140378c1a800b0164002806f217e32e2002c00d002a001427e887502690016002805900ba1bc434f909b0b722db202cc0590077003435986b508fa00ec676405980ca0164006406f8d6a00ee00286b10075019626480430d661ad435b8065193a139c61c812b05860b2c3868c7880cb005427e86b5001a12b43f68ccc800b005435986b10d6a01bc006800500ca33b423e84fd149e330425682b080bb1acc35a847d00ba0032032c005001a01bc85f805d827204da01bd0e518f5001635a86b3000a1ac400a82f508f9001604a816d017600340378015000a12cc43a8c710d6a1acc358800d09fa05dc2d484b3094e00dc02186e90dde1a2c662815b18be1b740cc8145050e0212002c6b10d6a0bd435886b50ade019400284f31ce232da002c16d18d6140c0218c9b00ba19c40658cbf000a32bc18980c303be318c71d81671895032e02186e90dde2a8205dc06f199e010c650800d0d661ad425684b3198632ec8df844308fa30f449c84c9017502f62a790f081771b8c63e409580de005435886b5012a293c00a806f012a1ac435a80ad8ade32aa04ac6b30d6a13f423e800d194e12cc656406f983a01bc60280951836151487840958d621ad42b780950d6a0054358856f09fa1acc23e8c1506ee00342a58487004a12e204ac0150d661ad427e800d08fa044460f406f98221bc437486b10d6a056c0a98c1b0b9e293a01cc6b50d6611f437886ef0071015e35986b10d6a28445c34039a37e0f5a015c6b30d621adc02b8adc802b00e401580150086003414e8095015e02b4273806e815f12bc2598c1a815b305425a8cb8812b00ac00a8043053a003428480d900df1bbc02182e90d661ac401287cb00dd00e6015801500860034151829d0072044435986b100e6003402186f10dde059c031850901b20ba40de87cb028a01be00883aa80c71a7434d86a10d3e018c06c911d0a1a16e472f40638de21bbc1eb40398d661ad423e84e7099200ac039801500861ac4151829d001609f40068167217e02f42b785a9083a06fc01c848b180e12b46364039989a12b46014011808600446188c2b058a30ba01ac3110cd900ae00a802b183e31fc666805f015d00ae0158063183e01cc00a8043194631fc63882a319a2056c17984fb0072317a015c035183e0054021838d001a010c35986b5194631fc14e802b012a11f427384c90dc630fa015c6191a7600ac25040638d621ad4667803b8b7215ba01acc1f00c600ec00a8043054605b40218ca3196600d42a586f10dd21ac435a86ef0d6e10dc63881c5082e059c037861503321b6c46a40738d621ad42e4856e80c7005463f403b80e6005400680ad199a003402186b30d6a02bc6078c13182e))) (q (q (ReplayFast.packedGroup 6 0x106420d8315014a16444a68b0d0476364a049c3b9000500ae017802100fa00e4073813f023200944814021810600ac2908093004100ae01c8129005604fa086c10d027d008609f80390b16145c0108768821b00e4073810d025104ce8f68140821f47b41b081188197043c0ae813302de16340654133826a3d5c412413184760904795807c823306a409f40b186860502056cefd02f23bfa051c0412435024642480ee811f063c0db408d8266042409b4089811e014601780e700fa01441208067029601042424087822e17b203bc5170ee9019e01c84dc80bb063c1f34051807203a2027c03903d9011e0618fdb03b239b2000c59b0136195415a901b0cce0f8c0008ec68077000412a4039831e00ec2ca91e10076165404b8091008e00e42d280b0807300ec2ca8063012e011c04881e7007204c40d78da2808f26942c0851d023100e601d80630072011c056807d098e42140f38e710262114c0618d05061e1a9c0a6862710fa060c33a4047814600ee01d803900fa063c2c780668077163c023870300ba063c01d814b02860514027858100ee1e141f482db0371013e01c807d0a1e145c09f854d23e1011e2c7818f0076022402786ad0a3a147c1f3811906fa0e2c0238423084e0a8a027c58f00a216142c08e710cd6021c055403b813a00ec381913b009d02262c7818f033200e403e8067029a060c09e4067800a0fa41f382a50d5a03bc5a4858480cb03bc0cc81830cc900e60328039031e163c03387690e0616942e0838b0372024406182b301120fac7ea86ad06b616145418ff68073019c031858f031e014410980c301fe217c3c280390d5a1aac1ae835b07d20e2c16c8585150602da033c58f031e34744d285810d521144329811904c2019c2fe403b8136023401d83888147063c108901a8143028c34180a0836300bc07380af00fa0e6494d80e8835f14742c241ab804a01f205ac0e701d209040d540afa40602d4057802f035106b60128f988353039c0848128816b06a409f40af843e0414781859500c602bc27583a3016906ae07780e91cea05220d4c1052429069e2ea85ef2456045c0c341258b1615fa08ec125235204720cfc17d0b0906762d7850c83170664076807c801b12dc0064179894e00320b3c4a900190596252800c8273123c00641218aa6003208bc6370019024e0358092811b193c04640558ca6023c02a4111801a18dc461807c821b372c0a0404d905201347d6410b820a489a07ac92900f9020e01780e6804737d403e401d8a7214fc0b28167053100661a283430271001600c8005005e0aa400881508033008c3278ec1000a0aa411d802f003a008c1f780ef0032020c0c783eb06820d94073408986ba062a041c07d0112322404140238662008a041cb7f15a23eb407a402387c2001401183ef0552042c80d80828217052c006802f003201f423080ef15e2193c48e82e88113048420d816c8107050c0a88fad02510016002864f010602ec0448fa2800b0cc4024807d01761bf400282e1054a03bc86788be80470cc40114065913e0062011c02303b20aa4070822101860c2c90b8eca80471bf432780230d1500460a18065082a042c00680110aa616b2085c59d1be1004656a817900220442032c065003a01940a480d3807a039a032c11700ca04340a881170be2039c2fd814880cb039c032805702920d941b3823b020a0cc42e282a501a644ca032c35500c9008638186530ad20f5401089bf0215022e32a82551fc6022a029c1f300a501f603e8bea809f01f4027405780fa015a083c07d020d040603e8100824301f4090419b80fa0fd2052c07d0149066603e8bf6832f01f4212418780fa287a0c2c07d1329060e03e8706830301f446a417f80fa20220bdc07d153905e603e8ba482ef01f44ff417580fa29fa0b9c07d15ad05be03e8a4c82db01f4562416b80fa24420b4c07d1389058e03e89b082bf01f44fb415d80fa295a0adc07d12f1055e03e898e82a701f44a9415180fa2baa0a6c07d17fd052e03e8b6a829301f4559414580fa2ef20a1c07d17ad050603e8a7a827f01f45ce413b80fa2ac209cc07d144d04de03e8a94826b01f44a5413380fa2332094c07d125d049e03e8984824b01f449e411d80fa22e2088c07d120d043e03e88c481eb01f447d40ef80fa2ff2076c62d0019005600a800c81d70d0c1b38105118e45b2058cd030185029e03e802f0672039c19680e9014e2fac1208b9d001a118c05840e980fa269a053c07d06722e7407487070bb600bc05380e681d301f419c87070cb2267401780e7065a0cdc0828109125e083c074825d05260cd2074d28b114a1bcc328814081cf01f451140e5922e016c198850c81a705f406940b387660392032c5170165017e19e8d6700ca038c02f850c81cb0fec52140d988be0032069c349128503462a7800c819f45ec00640cb8c9a1bfc02e40638e02085c261404f809e2e74031810502123924497406380c62e745eb919f1779018e32a859300c5020637982e8807b409c7c4823b007900060008080817b000441f40bb80021ed2057c0010cf902b600087c2813b00043d440958002184a042c0011ed5020e0008cfe80e7000407a406f80024a3a032c0010b99018e000923080bf0004871405d80021bd202cc0010d5d015e51183451565013e0178a228097) (ReplayFast.packedGroup 6 0x3bc32a802d007207f403e8117245601040a5403f80720532010c02d007207f403e802f004228840c390270275008601c8009005e00b40fe807d0766045c0108177007e282a010c117004200fc79f812680430084552403f8dd6048407c400980721414016803903fa00b401c827f076600fc017832d01ce01f4004823b212e0ebc152812f07de430c0a4403f80fa03a401c802f01ce0904004c009204e061201cc0391176007201ccfc3005e0aa4022807d0072052c02080910482047201cc2a901d100b601c82a901d2011c01f8039005a3a0467a4047805e01f40cc80e703160c0a01fc039003a0aa4167818b005e01f407780e7008e47a201cc3c90cd2060c01c8949007b0b3c00e40398a0a00b600e8569220200b41a780b3017d00c6710850c805b007447a81b0805700b40ca85ca803b0074041400786d208ec003401d803a04a41b08030803b00fc01c8149007e00f401f802b0ce200740318504807f007401f8a8b062a029c33c802a807f04fc0a1803f009e015c2ed801d115635b4082805b04ba01742fb84571f32051202ec20f07921bac3798651014206f202dc20f07924a2c45286f30ca20b7c1cf4057805619c40c18196807f012c015808700f900ae01583c9003900ae02d803f00ae020c11d802a80b7053400e82a900ae020c4c0810f0195015e00e8fc3029900fe00e814d220200740a6866f00fa00bc01f815f0552056c1208a4f0ade3a4a01fc14d003a19bc03e802500ae293c7cc803e80af0534880801c807f053400e866f00fa00941548fc3005e0ce4297819b058214a4439803f048208fc34786970a2614540c5817f01920a6c1ac874504ce0e040b140339156008e0128022803b00740198128809b039c03c80e8806700bc018c13f028a039c08d8f60803b00cc018804d02a204fc0a5801d01d20e1c1f7805702920d5402e405782a2007407480ef06320f4401780e7016a041c03e401d800a052401780e7204e08ec02d831501de015c03e86531ade0074171405b800a052401780e71f120414813823b02a2163c20f81e9037a06dc04b80ef031a015c03a807c80af045c6e140539ade01f201bc05300fa011c813803680a700bc0698036809b00bc01b80d301de00bc01b803101d20a9c073804d02a204c47aa404d81de45a40cc403780ce052201ac0431e2900c6018814c806700cc02780830b1e04cc1088105011d00ce0a885f10292020c2c78332806300cc018813f028a3e642a68142806704fc01780e7009201f401880331d123e248138129020a08ec12080e91d3e3d3c80e4033809200c40a48e8900a204a2018c02f006205a40198153000a05d401a81811f1100d601780310066054c002816915a20134029816c806700c4017816908ae00cc0448175006e409a019c02f00622b440c08ad5233e00cc0b94031827e020c0188089006a01340a580538c9e115c232807d0bfe43540a4404d834a06aa01ac02f006200d4044804d0066036a026c45704762f3c025c07d008f0904074403581d216a40278457006a00de11d8241179e01f201ac05706c900c601a813f008e115c074802f006e039c0188128808f00cc09f4037805e282c0b5815713761f4403e823b179d00d609f8005005e039c01a8037011a467c0bd4037805e039c7c4802f023100d6002802f01ce00d408c8f88806b2a94019c049035500c608480528057409c046836a801b04e4021800c8047045c4394021a3d6055a00fc4570c09003e082800e803b10e40cc400f801e041428b858b22da14fc2a5845709a613340d084bb02d6316c2bf400f803a16d2001c3bd1e6a1b2c1df88510dd61bdc0018d59001e3c540bc8f0d0a0a132427380c51dda007c74a80211dda007c74a82a104ae0eb413d913124090086273802f127202f401982a106aa3b7a00fcddf05960eb2007c8510dee1bb43758f350021000e42886f70dda1bac4db854b1e6a0efc1de83b70ff6169c00180111aa23c4c282806d1e12135478784f309ce376c0638031099237dc0628e771dce071c06f800f02560c5c054401180961412001cf3510a21bdc28284c9077a1fec2d389b702ca01fc6a78d5709ce135466f8d530022000c5da8549165234043d3814f02aa1cac678883b1a2d000e30186071ab600d40014011890e206c70b400b926a0edc15491a7030603bc15280710045001e0028039001602e41ff819301fe1ab419680070dda16340088437003e076c2638586800f00140058193017203fc356832d07fe0fa407782a506b61aac0c880c10b0a12ec02384370dd60ba400380b7224201f2008c6f30dda16340408219013e0f7406a8436801700140058011019a01f200ec5170b162f72008c0050552053407785d5065a045c2f58457008200940a5813f0b1a425c02d851700d20072005c2a9029a060c03282a50e96002c33a400580560134010807d01de1754002803902a2050c05280370a2e004469882a50c9212ec9038124809b162405d4037805e050c0868151007204a4026810b023100ae01b8101005500de1aa8060805700ac0778141005e00e40a88129004201f4073803701d6050a030c021007201f40a88129005605340778379005e039c09a82a51bea2b1c0c1865d0cbe09fc41883ef0832106c18d81eb00c2024a09ac02100fa00e40a8812907d60f9428b817d07de)) (q (ReplayFast.packedGroup 6 0x9f414485050ff611540398fcf02e1000601a8017000200240028bb101da002c020802b000f2dd453080250012152c4da8987000e021461a89088017152c0158b7500462eea002c009005600242a5800514de06b452c40058066005c09c8011006a002c0028b8901da26d44bd801503e623f40168b9b1a7a08ec0728504800b00d42888343002e00148ff8be4806b00242a5802f142600ac4fc81ad1401005e00080090a962f7c0158b91035a2ed2008c03f0012152c01a802b035a00f2002c0090a9606b2000c03300c2141400b8061006603cc002801100020cbc28640018136010c01b86ed0dd600240178917242e047c01c91a50002044c1af803a807305844a3401180c200cc07980210ff6010c01b86ed0dd6004402a80c3005e037407083b502e100860718038802f0184004854b005e013c00b8be900a6008200bc051009e00242a58017006a16d40f9891a80a700944968c351441005e004854b0046005c47e40518066002a027c02b0011012e7868f0900fe353a024c0ad1a9900ce023800980a6013c0248033009e00fc09c804b009e00fc024849f0012002a027c057009e014202bc049093e015c02d811501ee059c2ba405b81c6014202bc04b00b637da02ac0430bc5003602a802500ad0016006819c8007000c002406380d60012009c01300090186240800480bf0e94002405d9f6e001202dd0570009015e0068aa880ab003454b4053936e0012028cf9b0009013e00685ae809b0034388404b8dce0012024cf7f0009011e2b68004808b1b2c00240438d920012020c6f7000900fe0068ad4807b00345684039801a0cfa01bc6e1000900d60068ade80670034571402b8ad60012010c01711f100761e780048017001400586f700d62f1400e80ed19d62f2a00ec0050016081c002800b00d62f145bf8025005e282c37b881914ce26d44c8806f079e0c14786400b805e2f54005801d17aa2dfc010802b08ae29940d286511322487c5e58043001a2f5456c8cf30cb62f42015cb7f174e03447cc402196fe2f545e28025022e48ac5e8401d9416244c00e8017021235b40688ba6801700142b58ba707860f3c5e5800b027200d2005c00b093a211200ec00507862f2c5ea80431e762f4200bc00d16ea005c00e8b7e803f04e40768f14803b04842168ad0802f1db4002400d800a0f2c0068017004a036422b8033003a007c01780210826467c5d84021800a007c01591970a9600dc4778f611699005e00b801d007200845c8804306a619d2010c01700790036006801d0042005c5cd403d803a2e6a006c01d00422dd40028021003a00e48cb854b001a2e42010c03d003e24240108004807b001401591970a9630d2019c03f0066005c01e8457006e141201ec005006600745bf803d185a465a01fc005006600745bf803d232e152c01f4017802e001201fc0cf0a5e00945cf403d815e007c015801d16fe0424489403199e2381403f8e08803f083c7e1801f0066141200fc0051f86480c3fd80050df6480c04e801f06dd00ae015802f003a00c44fc402b805e007401580d913f100ae017802b13d100e66738004805700bc00e89f90062115c015802f142600de00291fb0d46068a019d203000900c600291970a9600bc7cc8a008057001401580179032005a016c0050902127c78a402b800a00bc00e9203141600ac01989f8805700bc00e89f5004a001400e802f13ea27f4010c519232d007e1db8004803b22dc0024019800a1b248fe85311f79003e3fd8df701ad002e00286ed19f500260908f10800f2ed45a680a3176100160048143005e002c0038005003100260058009000e00742d48055000e16a401581448017001c0a8800b00120084024801d003e052c0748129029a0c640074021803e05140a18129024210b200fc01f031200740108123003a250c004801d1386169c4aa402180ee007200fc00b02060072007c2d3025a46a2005c03d0013002c004807d003a052c02084cd0976003a005c01d001609cc07480ef0106002403e814b008225b2005c00700420014028800b003d0086017801981ce006400e4009800e00840048145028600ae05280148013002400e802f01ce001c00280198a2e00640a44009805e039c07784fd01d201f4120801d034e00241b54021806e020a00fc00702a100666cc801c801700bc094807d009a0532004c105003d001e00e886f000e002401c802d005e0074005802101de039c00c802b08ae11d40d3807c805700744a1810506d208ec3b9804a801f145c2c58b6d12a9002e01680530072002c0a58041029a045c91580ee80170074490802f01ce001c0048019003a145c2c580ef0baa134411d832d08ce0a9432481490976067c899400780720074003803112a9001e00384c50016001c00e800f140a2484055883503260654045400f8caa165c23b809900be2d0c1744007805e002c07380090286052c058804f003a003c003400b8042007400586a3007200b401780e7029a03a4088802b01e9002e0178039001601f4073814d01d2045c015c90b01dd008601c8504801700b400e85db001609741268021045e3d7450280588043002c126825d047600bc00486f30bea0074073814114be3c6a005c02d003a24a494588a50de611ec239853104f2145c0154009805a1b34004800b1341002601f80090042) (q (ReplayFast.packedGroup 3 0x2ec45ef84130272002c78a8d5100da012a005c0010012053c0aa91ab036a00140ac802b00c2018c017917d08fa228c8d28d24800b002402387fb01e6002c0028f910541002e000800b061e0132005c0090002053c0238005001e0004004800b008600ac0028027003600a407d80fd1f4a025402c85db2122012c00680488017002400080470016051c01380f30505002e00480470ff50016000815900110006008800100c600cc00580430bb6001400c400b801601ec000803300c61432005c0010022095c031803301e6002a008c0010022004c3e988a300c600cc84f4011800200cc03186510a09002e0108840800b) (ReplayFast.packedGroup 2 0x3a000402f8001008a017484f800300030014030806300820024017849f0056003400080ed003e001c5004001801a0014000800902b2053c030849f006200ac0178a17172203c4012800b009500360028001001205640a78061093e00c40158063005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32362 : (runProg 6 (evenMask 217) (s32362,get4 s32362 0) p32362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h100 h103 h104 h107 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32362 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4279 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1584,Z5954,Z1584,Z1584⟩,⟨Z2613,Z7078,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4683,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5522 u100 100),Z958,Z958⟩,⟨(R Z1761 u100 100),(R Z6410 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u104 Z2912 104),(R Z7459 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5023 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2072 104),(R Z6754 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3306 126),(R Z7735 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5281 u107 107) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5774,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6879 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4407 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R (R Z5416 u63 63) u127 127),Z808,Z808⟩,⟨Z1637,Z6026,Z1637,Z1637⟩,⟨(R Z2662 u116 116),(R Z7200 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4931,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5566,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6522,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z478 76),Z5049,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1207 u20 20),(R Z5695 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z6790,Z2136,Z2136⟩,⟨Z3372,(R (R Z7766 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z663,(R (R (R Z5309 u63 63) u117 117) u127 127),Z663,Z663⟩,⟨Z1389,(R (R Z5798 u107 107) u117 117),Z1389,Z1389⟩,⟨(R Z2423 u45 45),Z6898,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4494 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z5454,Z882,Z882⟩,⟨(R u1 Z1672 1),Z6114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7274,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4961,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5597 u63 63) u100 100) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1895 u45 45),Z6638,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z3032 57),Z7614,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z5210 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1235,Z5715,Z1235,Z1235⟩,⟨Z2188,(R Z6827 u116 116),Z2188,Z2188⟩,⟨Z3420,(R Z7817 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z707 7),Z5346,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1432 76),(R Z5839 u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2490,Z6943,Z2490,Z2490⟩,Z3850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4586 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R (R Z5480 u63 63) u107 107) u127 127),Z909,Z909⟩,⟨Z1724,Z6234,Z1724,Z1724⟩,⟨(R Z2847 u63 63),(R Z7359 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4998 u100 100) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1123 u94 94),Z5645,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1960,Z6723,Z1960,Z1960⟩,⟨(R Z3119 u116 116),(R Z7671 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5256 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1288,Z5744,Z1288,Z1288⟩,⟨(R Z2264 u12 12),Z6852,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3488⟩,⟨⟨(R u71 Z746 71),Z5366,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,(R Z5857 u117 117),Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z7001,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4305,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z791 76),Z5401,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1600,Z5974,Z1600,Z1600⟩,⟨Z2632,(R (R Z7135 u28 28) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z267,Z4702,Z267,Z267⟩,⟨(R u84 Z999 84),(R Z5529 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1767,Z6438,Z1767,Z1767⟩,⟨(R u104 Z2924 104),(R Z7472 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z459,(R (R (R Z5028 u63 63) u107 107) u127 127),Z459,Z459⟩,⟨(R u71 Z1167 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6761,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3319,(R Z7741 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u109 Z629 109),Z5292,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1369,(R (R Z5778 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6885,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z5431 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1642,Z6042,Z1642,Z1642⟩,⟨Z2667,(R Z7225 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4936 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,(R (R Z5576 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1826,(R Z6542 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1215 84),(R Z5699 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6800,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5315 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1393,(R Z5802 u107 107),Z1393,Z1393⟩,⟨Z2454,(R Z6915 u116 116),Z2454,Z2454⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z5460 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),Z6134,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7290 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),Z4972,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5610,Z1082,Z1082⟩,⟨Z1924,(R Z6666 u116 116),Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z7629,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z573 76),Z5219,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),(R (R Z5721 u107 107) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6835,Z2207,Z2207⟩,⟨Z3427,(R Z7828 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z5352 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5845,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2498 104),Z6962,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4610 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z5494,Z928,Z928⟩,⟨Z1734,(R Z6310 u28 28),Z1734,Z1734⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7416,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z5002,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),Z5650,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1965 104),Z6728,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3200 126),(R Z7691 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5264 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5750,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u76 Z2281 76),Z6859,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3500⟩,⟨⟨Z758,(R (R Z5372 u63 63) u127 127),Z758,Z758⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5861 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2576,(R Z7014 u116 116),Z2576,Z2576⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4310 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z5406,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1604 u127 127),(R Z5990 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2652,Z7154,Z2652,Z2652⟩⟩,⟨⟨Z287,(R (R (R Z4719 u63 63) u117 117) u127 127),Z287,Z287⟩,⟨(R u84 Z1007 84),Z5545,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,(R Z6454 u28 28),Z1787,Z1787⟩,⟨(R u57 Z2941 57),Z7518,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z466 u12 12),Z5040,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5687 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7750 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z637,(R (R Z5297 u63 63) u127 127),Z637,Z637⟩,⟨Z1375,(R (R Z5782 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4466 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R Z5445 u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1653 u94 94),Z6058,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2672,Z7242,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z315 7),Z4945,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1050,Z5584,Z1050,Z1050⟩,⟨Z1833,Z6586,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,Z5195,Z486,Z486⟩,⟨(R u84 Z1221 84),(R (R Z5703 u100 100) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2164,Z6810,Z2164,Z2164⟩,⟨Z3385,Z7797,Z3385,Z3385⟩⟩,⟨⟨Z689,Z5325,Z689,Z689⟩,⟨Z1424,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1424,Z1424⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6922 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4554 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z5466,Z899,Z899⟩,⟨(R u65 Z1703 65),Z6158,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z7303,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4979 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5616 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6710 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3071,(R Z7646 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z577 76),(R Z5243 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1270 121),Z5733,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z6841 u28 28),Z2245,Z2245⟩,⟨Z3443,(R Z7849 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z5357 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1447,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨Z2507,(R Z6969 u116 116),Z2507,Z2507⟩,Z4062⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4650,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z942 u20 20),Z5500,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1744,(R Z6342 u116 116),Z1744,Z1744⟩,⟨Z2878,(R Z7432 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z5012 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6738 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R Z7710 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z593 76),Z5270,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1337 u94 94),(R (R Z5757 u107 107) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u109 Z2325 109),Z6863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨Z773,Z5377,Z773,Z773⟩,⟨Z1554,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7020 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4330,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z801 76),(R Z5412 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6006,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,(R Z7170 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z292,Z4921,Z292,Z292⟩,⟨(R u84 Z1017 84),(R Z5552 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1791,(R Z6486 u116 116),Z1791,Z1791⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7531,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z472,Z5045,Z472,Z472⟩,⟨Z1197,(R Z5691 u100 100),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z6784,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7757 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R Z5302 u63 63) u127 127),Z652,Z652⟩,⟨Z1381,Z5786,Z1381,Z1381⟩,⟨(R u126 Z2393 126),Z6893,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4474 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R (R Z5450 u100 100) u117 117),Z859,Z859⟩,⟨(R Z1658 u94 94),Z6074,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2680,(R Z7254 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),Z4950,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1070 u69 69),(R Z5591 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1843 u40 40) u164 164),Z6614,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨Z3018,Z7597,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),Z5202,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1226 84),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2183,(R Z6816 u116 116),Z2183,Z2183⟩,⟨Z3412,(R Z7806 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5339 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2485 104),Z6935,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3799⟩⟩,⟨⟨⟨Z87,(R Z4574 u117 117),Z87,Z87⟩,⟨(R u84 Z904 84),(R (R Z5472 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,Z6202,Z1713,Z1713⟩,⟨Z2825,Z7349,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4993 u100 100) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1108,(R (R Z5637 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u104 Z1953 104),Z6716,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7652,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5251 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1277 121),Z5738,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,(R (R Z6846 u28 28) u116 116),Z2253,Z2253⟩,Z3469⟩,⟨⟨(R u71 Z739 71),(R Z5361 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5853 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2530,Z6988,Z2530,Z2530⟩,Z4083⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4670 u63 63) u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z947 84),(R (R Z5507 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1757,Z6374,Z1757,Z1757⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7447 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z424 65),Z5018,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),(R Z5667 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3302 126),(R Z7728 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z597 76),Z5275,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1341,Z5769,Z1341,Z1341⟩,⟨(R u109 Z2334 109),Z6868,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3545⟩,⟨⟨(R Z780 u12 12),(R (R Z5381 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1579 u63 63),(R Z5869 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2608 u116 116),Z7035,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4286,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z5397,Z787,Z787⟩,⟨Z1585,Z5958,Z1585,Z1585⟩,⟨Z2619,(R Z7097 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4686,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R Z5525 u100 100),Z969,Z969⟩,⟨(R Z1762 u100 100),Z6418,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2913,Z7461,Z2913,Z2913⟩⟩,⟨⟨Z436,(R (R Z5025 u107 107) u117 117),Z436,Z436⟩,⟨(R u71 Z1161 71),(R (R Z5673 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2076 104),Z6756,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3315 u127 127),(R Z7737 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z625 u45 45),(R Z5282 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5775 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6881 u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4419 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R (R Z5417 u63 63) u127 127),Z811,Z811⟩,⟨Z1638,Z6030,Z1638,Z1638⟩,⟨(R Z2663 u116 116),Z7216,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4932,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5568 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,(R Z6526 u116 116),Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R Z7578 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5050 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1209 84),(R Z5696 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2140,(R Z6791 u116 116),Z2140,Z2140⟩,⟨Z3373,(R (R Z7768 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5310,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1390,(R Z5799 u107 107),Z1390,Z1390⟩,⟨(R Z2426 u63 63),(R Z6899 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4506 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z5455 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7275,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4962 u117 117),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1076,Z5602,Z1076,Z1076⟩,⟨(R Z1897 u45 45),Z6642,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3033 57),(R Z7616 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5213 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1239 57),(R (R Z5716 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6831,Z2194,Z2194⟩,⟨Z3422,Z7819,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z5348 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5841,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2491 104),(R Z6944 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4587 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z5490 u117 117),Z910,Z910⟩,⟨Z1726,Z6262,Z1726,Z1726⟩,⟨Z2848,Z7404,Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4999 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1124 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1961 104),Z6724,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3120,(R Z7687 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1296,(R (R Z5746 u63 63) u127 127),Z1296,Z1296⟩,⟨(R Z2267 u12 12),(R Z6854 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3489⟩,⟨⟨(R u71 Z748 71),Z5367,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1490,(R Z5858 u117 117),Z1490,Z1490⟩,⟨(R u121 Z2548 121),Z7002,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4306,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R (R Z5402 u63 63) u127 127),Z794,Z794⟩,⟨(R Z1601 u127 127),Z5978,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2636 u179 179),Z7145,(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨Z268,(R (R Z4706 u63 63) u127 127),Z268,Z268⟩,⟨(R u84 Z1001 84),(R Z5530 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z6442 u116 116),Z1768,Z1768⟩,⟨(R Z2926 u116 116),(R Z7484 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),Z5036,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),(R (R Z5677 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6762 u116 116),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3321,(R Z7744 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z631,Z5293,Z631,Z631⟩,⟨Z1370,(R Z5779 u117 117),Z1370,Z1370⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6886,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4447,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z5442 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,Z6046,Z1649,Z1649⟩,⟨Z2668,Z7226,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),Z4937,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1044,Z5578,Z1044,Z1044⟩,⟨Z1827,(R Z6554 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z5054,Z483,Z483⟩,⟨Z1217,(R Z5700 u100 100),Z1217,Z1217⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6804 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R Z7780 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z679,Z5321,Z679,Z679⟩,⟨Z1421,(R (R Z5803 u107 107) u117 117),Z1421,Z1421⟩,⟨Z2461,Z6916,Z2461,Z2461⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4539 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z5461,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),Z6138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),(R Z7292 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4973,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5611,Z1088,Z1088⟩,⟨Z1931,Z6690,Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z7630 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5220,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1251 57),(R Z5722 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,(R Z6837 u116 116),Z2242,Z2242⟩,⟨Z3428,(R Z7830 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z5353 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1438 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2499,Z6963,Z2499,Z2499⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R Z5495 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1736,Z6318,Z1736,Z1736⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7421 u116 116),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z5008 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,(R (R Z5652 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u104 Z1966 104),(R Z6729 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3201 126),(R Z7693 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5266,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5752 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2284 76),Z6860,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3501⟩,⟨⟨Z761,(R Z5373 u107 107),Z761,Z761⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5862 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7016,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4311 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R (R Z5407 u63 63) u127 127),Z798,Z798⟩,⟨(R Z1605 u127 127),Z5994,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2655,Z7155,Z2655,Z2655⟩⟩,⟨⟨Z288,Z4722,Z288,Z288⟩,⟨(R u84 Z1008 84),Z5546,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z6462,Z1788,Z1788⟩,⟨(R u57 Z2945 57),(R Z7527 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5041 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1175 71),(R Z5688 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),Z6781,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u109 Z641 109),Z5298,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1376,(R Z5783 u117 117),Z1376,Z1376⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4467 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5447 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1654 u94 94),(R Z6062 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2674,Z7244,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z4946,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R (R Z5586 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1834,(R Z6594 u116 116),Z1834,Z1834⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,(R Z5196 u100 100),Z491,Z491⟩,⟨Z1223,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z1223,Z1223⟩,⟨Z2173,Z6811,Z2173,Z2173⟩,⟨Z3386,Z7799,Z3386,Z3386⟩⟩,⟨⟨Z693,(R (R Z5326 u63 63) u127 127),Z693,Z693⟩,⟨(R u84 Z1425 84),(R Z5808 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6925,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),Z5467,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R Z6162 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R Z7305 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4981,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5618 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6713,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3079,(R Z7648 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z578 76),Z5245,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1271 121),(R Z5734 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R Z6842 u28 28),Z2247,Z2247⟩,⟨Z3445,(R Z7851 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z5358 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,Z5850,Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4658 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z943,(R (R Z5502 u63 63) u127 127),Z943,Z943⟩,⟨Z1746,Z6354,Z1746,Z1746⟩,⟨Z2885,Z7437,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),Z5014,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R (R Z5663 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),Z7714,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z594 76),Z5271,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1338,(R Z5759 u107 107),Z1338,Z1338⟩,⟨(R u109 Z2326 109),Z6865,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨Z774,(R Z5378 u117 117),Z774,Z774⟩,⟨Z1558,Z5866,Z1558,Z1558⟩,⟨Z2596,Z7021,Z2596,Z2596⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R Z5413 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6014,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z7177,Z2659,Z2659⟩⟩,⟨⟨Z293,(R Z4925 u100 100),Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5553 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6502,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2949 121),Z7548,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R (R Z5046 u63 63) u127 127),Z473,Z473⟩,⟨Z1202,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1202,Z1202⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R Z7763 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z653,Z5304,Z653,Z653⟩,⟨Z1384,(R (R Z5787 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2394 126),Z6894,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4478 u100 100) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5451 u100 100),Z864,Z864⟩,⟨Z1659,Z6086,Z1659,Z1659⟩,⟨Z2683,(R (R Z7255 u28 28) u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4951 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5593 u100 100),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1871,Z6618,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7605,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5204 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5708 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,⟨Z3413,Z7812,Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),(R Z5340 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u84 Z1429 84),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2487,(R Z6936 u28 28),Z2487,Z2487⟩,Z3823⟩⟩,⟨⟨⟨Z88,Z4582,Z88,Z88⟩,⟨(R u84 Z905 84),(R Z5474 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1717,Z6206,Z1717,Z1717⟩,⟨Z2826,(R Z7353 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R Z4995 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R Z5639 u117 117),Z1112,Z1112⟩,⟨(R u104 Z1954 104),Z6718,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7656,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5252 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1279 121),(R Z5739 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6847 u28 28),Z2254,Z2254⟩,Z3470⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5854,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6994 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4671 u63 63) u127 127),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z948 84),(R (R Z5508 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1758,Z6386,Z1758,Z1758⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7449 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),Z5019,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6746 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3303 126),Z7729,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5276 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1358,(R Z5770 u117 117),Z1358,Z1358⟩,⟨(R u109 Z2336 109),Z6870,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3546⟩,⟨⟨Z782,(R Z5383 u107 107),Z782,Z782⟩,⟨Z1580,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1580,Z1580⟩,⟨(R Z2610 u116 116),(R Z7058 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4290,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,Z5398,Z788,Z788⟩,⟨Z1590,Z5962,Z1590,Z1590⟩,⟨Z2620,(R Z7130 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z247,(R (R Z4690 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z997 84),(R Z5526 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1764 u100 100),Z6422,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u104 Z2914 104),(R Z7466 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z440,(R Z5026 u107 107),Z440,Z440⟩,⟨(R u71 Z1163 71),(R (R Z5674 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6757,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3317,(R (R Z7739 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z626,(R Z5283 u107 107),Z626,Z626⟩,⟨(R (R Z1365 u28 28) u155 155),Z5776,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6883 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4434 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z5419 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1639,Z6034,Z1639,Z1639⟩,⟨(R Z2664 u116 116),(R Z7217 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4933 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R (R Z5571 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1821,(R Z6534 u28 28),Z1821,Z1821⟩,⟨(R u121 Z2956 121),Z7584,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5051 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1212,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1212,Z1212⟩,⟨Z2145,Z6792,Z2145,Z2145⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5311 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1391,(R Z5800 u107 107),Z1391,Z1391⟩,⟨(R u109 Z2431 109),Z6900,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),Z5458,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),Z6126,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7276 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,Z4964,Z334,Z334⟩,⟨Z1077,Z5606,Z1077,Z1077⟩,⟨(R u109 Z1902 109),(R Z6646 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3034 57),(R Z7621 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z525 76),Z5217,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1242 57),(R Z5718 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6832,Z2196,Z2196⟩,⟨Z3424,(R Z7821 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z5350,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2495 104),Z6955,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5492,Z915,Z915⟩,⟨Z1729,(R Z6286 u116 116),Z1729,Z1729⟩,⟨(R Z2850 u63 63),(R Z7409 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z387,(R Z5000 u100 100),Z387,Z387⟩,⟨(R Z1126 u94 94),(R Z5648 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1962 104),Z6725,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3121 u116 116),(R Z7689 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z587 76),Z5258,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5748 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2268 u12 12),Z6856,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3491⟩,⟨⟨(R u71 Z749 71),(R Z5369 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),Z7008,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4307,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z5403,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1602 u127 127),Z5982,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2638 u179 179),Z7148,(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨Z269,(R (R Z4707 u63 63) u127 127),Z269,Z269⟩,⟨(R u84 Z1002 84),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1770,Z6446,Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),Z5037,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5678 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6764,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3322,(R (R Z7746 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z632 109),(R Z5294 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1372,Z5780,Z1372,Z1372⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6887,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3635⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4454 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z843 65),(R Z5443 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1650,Z6050,Z1650,Z1650⟩,⟨Z2669,Z7227,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z312 7),(R Z4940 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,(R (R Z5580 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1828,(R (R Z6562 u28 28) u116 116),Z1828,Z1828⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,(R (R Z5055 u63 63) u127 127),Z484,Z484⟩,⟨(R u84 Z1219 84),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6807,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7792 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z680,Z5322,Z680,Z680⟩,⟨(R u84 Z1422 84),(R Z5804 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6919,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z5462,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),Z6142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),(R Z7297 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4977,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5612,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6694 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),(R Z7633 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5221 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1265 121),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R Z6839 u28 28),Z2243,Z2243⟩,⟨Z3430,(R Z7832 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5354 u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u76 Z1439 76),(R Z5847 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2500 104),Z6964,(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4618 u63 63) u107 107) u127 127),Z141,Z141⟩,⟨(R Z940 u20 20),Z5497,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1738,Z6322,Z1738,Z1738⟩,⟨(R (R Z2876 u103 103) u127 127),Z7427,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z5010,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),(R Z5658 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,Z6731,Z1969,Z1969⟩,⟨(R u126 Z3202 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5267 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1322,(R Z5754 u107 107),Z1322,Z1322⟩,⟨(R u76 Z2287 76),(R Z6861 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3503⟩,⟨⟨Z768,Z5375,Z768,Z768⟩,⟨(R Z1499 u125 125),(R Z5863 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7018,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z799,Z5409,Z799,Z799⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨Z2656,(R Z7156 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z289,(R (R Z4727 u63 63) u127 127),Z289,Z289⟩,⟨(R u84 Z1010 84),Z5549,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1789,Z6466,Z1789,Z1789⟩,⟨(R u57 Z2946 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z469 76),Z5042,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1182,(R (R Z5689 u100 100) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2093 57),Z6782,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R (R Z7752 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z644 109),(R Z5299 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1377,(R Z5784 u117 117),Z1377,Z1377⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4470 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5448 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1655 u94 94),Z6066,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2677,Z7247,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),Z4947,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5588 u100 100),Z1054,Z1054⟩,⟨Z1838,Z6602,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z5197,Z493,Z493⟩,⟨Z1224,(R Z5705 u100 100),Z1224,Z1224⟩,⟨Z2177,Z6812,Z2177,Z2177⟩,⟨Z3388,(R Z7801 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),Z5333,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u76 Z1426 76),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6928,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),Z5468,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z6190,Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z7321,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4989,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1103,Z1103⟩,⟨(R u104 Z1951 104),Z6714,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5246 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1274 121),Z5736,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z6844 u28 28),Z2248,Z2248⟩,Z3446⟩,⟨⟨(R u71 Z733 71),(R (R Z5359 u100 100) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5851 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4666,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z944 84),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1755,Z6358,Z1755,Z1755⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7442 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),Z5015,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R Z5665 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7716 u116 116),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u76 Z595 76),Z5272,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1339 u94 94),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u109 Z2330 109),Z6866,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3519⟩,⟨⟨Z778,Z5379,Z778,Z778⟩,⟨Z1574,(R (R Z5867 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2605,(R Z7032 u116 116),Z2605,Z2605⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4367 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z803 76),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6018,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),(R Z7178 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z4926,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5557 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6506,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2951 121),(R Z7550 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,(R Z5047 u117 117),Z476,Z476⟩,⟨(R Z1203 u20 20),(R Z5693 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6786,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3357,(R (R Z7764 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R Z5306 u63 63) u127 127),Z654,Z654⟩,⟨Z1386,(R (R Z5788 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4486 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,(R Z5452 u100 100),Z869,Z869⟩,⟨(R u1 Z1663 1),Z6090,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2689 u20 20),Z7265,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4954 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5595 u100 100),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z1893 u45 45),(R Z6622 u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z3021 57),Z7609,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z518 u12 12),Z5206,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1228,Z5712,Z1228,Z1228⟩,⟨Z2186,Z6822,Z2186,Z2186⟩,⟨Z3415,(R Z7813 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z704 u94 94),Z5341,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u76 Z1430 76),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2488 104),Z6939,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z5475 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1720,Z6218,Z1720,Z1720⟩,⟨Z2828,(R Z7356 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4996 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1114,Z5641,Z1114,Z1114⟩,⟨Z1956,Z6720,Z1956,Z1956⟩,⟨Z3116,Z7659,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z583 76),(R Z5253 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6848,Z2256,Z2256⟩,Z3471⟩,⟨⟨(R u71 Z742 71),Z5363,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,Z5855,Z1484,Z1484⟩,⟨(R u121 Z2541 121),(R Z6995 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z5509 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1759 u100 100),Z6390,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u104 Z2907 104),(R (R Z7451 u28 28) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5020 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R Z5669 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2070 104),Z6749,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3304 126),(R Z7733 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z599,(R Z5278 u107 107),Z599,Z599⟩,⟨Z1361,Z5772,Z1361,Z1361⟩,⟨(R u109 Z2339 109),(R Z6872 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3547⟩,⟨⟨(R Z783 u12 12),(R Z5387 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1581,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1581,Z1581⟩,⟨Z2611,Z7064,Z2611,Z2611⟩,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R Z5399 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1591,Z5970,Z1591,Z1591⟩,⟨Z2623,(R Z7133 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z265,(R (R Z4691 u63 63) u127 127),Z265,Z265⟩,⟨(R u84 Z998 84),(R Z5527 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z6434,Z1765,Z1765⟩,⟨(R u104 Z2920 104),Z7470,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z450,(R Z5027 u107 107),Z450,Z450⟩,⟨(R u71 Z1165 71),(R (R Z5675 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6760,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3318,(R Z7740 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z628,(R (R (R Z5284 u63 63) u107 107) u127 127),Z628,Z628⟩,⟨(R (R Z1366 u28 28) u155 155),Z5777,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6884,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4442,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z5429,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z6038,Z1640,Z1640⟩,⟨Z2665,Z7220,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),Z4935,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z5575,Z1032,Z1032⟩,⟨Z1822,(R Z6538 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z7587,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5052 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1213 84),(R (R Z5698 u100 100) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2151,Z6798,Z2151,Z2151⟩,⟨Z3376,(R Z7774 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5312 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1392,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6910,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4514,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),Z5459,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1694 65),(R Z6130 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7288 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4965 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,(R (R Z5607 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6650,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z3043 u63 63),(R Z7628 u116 116),(R Z3043 u63 63),(R Z3043 u63 63)⟩⟩,⟨⟨(R Z545 u107 107),(R Z5218 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1244 57),(R Z5719 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6833,Z2198,Z2198⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5351 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u76 Z1436 76),Z5844,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2497 104),(R Z6961 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R (R Z5493 u63 63) u127 127),Z917,Z917⟩,⟨Z1732,Z6294,Z1732,Z1732⟩,⟨Z2858,(R Z7413 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1963 104),Z6727,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3123 u116 116),(R Z7690 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z588 76),Z5262,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2280,Z6857,Z2280,Z2280⟩,Z3498⟩,⟨⟨(R u71 Z751 71),Z5371,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5860,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2560,Z7009,Z2560,Z2560⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4309 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z5404 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1603 u127 127),Z5986,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2651,(R Z7150 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z270,(R (R (R Z4718 u63 63) u117 117) u127 127),Z270,Z270⟩,⟨(R u84 Z1004 84),Z5544,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1773,Z6450,Z1773,Z1773⟩,⟨(R u57 Z2940 57),Z7508,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5038 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨Z3323,(R Z7748 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u109 Z635 109),Z5296,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1373,Z5781,Z1373,Z1373⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6888,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3637⟩⟩,⟨⟨⟨Z35,Z4463,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z5444 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1651,Z6054,Z1651,Z1651⟩,⟨Z2671,Z7241,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),Z4941,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1049,Z1049⟩,⟨Z1832,Z6570,Z1832,Z1832⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7591 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z485,(R (R Z5056 u63 63) u127 127),Z485,Z485⟩,⟨(R u84 Z1220 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6808 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3384,Z7793,Z3384,Z3384⟩⟩,⟨⟨Z683,Z5324,Z683,Z683⟩,⟨(R u76 Z1423 76),(R Z5805 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6920,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4551 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z5463 u63 63) u127 127),Z897,Z897⟩,⟨(R u65 Z1701 65),Z6154,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z7300,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4978 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5615,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6702 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7639,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),Z5241,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1268 121),Z5732,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,(R Z6840 u28 28),Z2244,Z2244⟩,⟨Z3441,(R Z7838 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z5356 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5848 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2503,Z6968,Z2503,Z2503⟩,Z3955⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z941 u20 20),(R (R Z5498 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1743,Z6334,Z1743,Z1743⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7430,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5011 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5661 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1975,Z6733,Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R Z7696 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5268 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1336 u94 94),(R Z5755 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6862,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3505⟩,⟨⟨Z772,Z5376,Z772,Z772⟩,⟨Z1553,(R Z5864 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7019,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4322 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,(R (R Z5411 u63 63) u127 127),Z800,Z800⟩,⟨Z1614,Z6002,Z1614,Z1614⟩,⟨Z2657,(R Z7168 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z290,(R (R Z4731 u63 63) u127 127),Z290,Z290⟩,⟨(R u84 Z1013 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1790,Z6478,Z1790,Z1790⟩,⟨(R u57 Z2947 57),(R Z7530 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5043 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1184,(R Z5690 u100 100),Z1184,Z1184⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6783 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3352,(R Z7753 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z646 u69 69),Z5301,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1379,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2391 126),Z6892,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4473 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z5449 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1656 u94 94),Z6070,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2678,(R Z7253 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z319 71),(R Z4948 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R Z5589 u100 100) u107 107),Z1060,Z1060⟩,⟨(R (R Z1839 u40 40) u164 164),Z6606,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z5201,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1225 84),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2180,Z6814,Z2180,Z2180⟩,⟨Z3390,Z7802,Z3390,Z3390⟩⟩,⟨⟨(R Z701 u94 94),Z5334,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1427,(R (R Z5812 u107 107) u117 117),Z1427,Z1427⟩,⟨(R u104 Z2482 104),Z6931,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),Z5471,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,(R Z6194 u28 28),Z1712,Z1712⟩,⟨(R Z2821 u117 117),(R Z7322 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4992 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z5636,Z1105,Z1105⟩,⟨(R u104 Z1952 104),Z6715,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7651 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5248 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1276 121),(R (R Z5737 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z6845 u28 28),Z2250,Z2250⟩,Z3447⟩,⟨⟨(R u71 Z736 71),(R Z5360 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5852 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6985,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4079⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4667,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z945 84),Z5506,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1756,Z6370,Z1756,Z1756⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7446 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z5016,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R Z5666 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3301 126),Z7719,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5273 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1340 u94 94),Z5768,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u109 Z2332 109),(R Z6867 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3521⟩,⟨⟨(R Z779 u12 12),Z5380,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1577 u63 63),(R (R Z5868 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2607 u116 116),(R Z7034 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z5415,Z804,Z804⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6022 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),Z7195,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z295 u69 69),Z4927,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6518,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2952 121),(R Z7562 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z477 76),Z5048,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1205 u20 20),(R (R Z5694 u100 100) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6787,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3359,(R Z7765 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨Z1388,(R Z5796 u107 107),Z1388,Z1388⟩,⟨Z2406,Z6897,Z2406,Z2406⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4490 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,(R (R (R Z5453 u63 63) u100 100) u127 127),Z871,Z871⟩,⟨(R u1 Z1666 1),(R Z6094 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2692 u20 20),(R Z7270 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4957 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5596 u100 100),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1894,Z6626,Z1894,Z1894⟩,⟨(R u57 Z3022 57),(R Z7610 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R (R Z5207 u63 63) u127 127),Z519,Z519⟩,⟨Z1232,(R Z5713 u117 117),Z1232,Z1232⟩,⟨Z2187,Z6823,Z2187,Z2187⟩,⟨Z3417,(R Z7815 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z5343 u107 107),Z705,Z705⟩,⟨(R u84 Z1431 84),Z5838,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2489 104),Z6942,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4585 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R (R Z5477 u107 107) u117 117),Z908,Z908⟩,⟨Z1723,(R Z6226 u116 116),Z1723,Z1723⟩,⟨Z2829,(R Z7358 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),(R Z4997 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1118,(R (R Z5642 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1957,(R Z6721 u28 28),Z1957,Z1957⟩,⟨(R Z3118 u116 116),(R Z7665 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5255 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1282,(R (R Z5742 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2259,Z6849,Z2259,Z2259⟩,Z3472⟩,⟨⟨(R u71 Z745 71),(R Z5364 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,(R (R Z5856 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2542 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4682,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5519,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1760 u100 100),(R Z6394 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2908,Z7454,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z5022 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5670 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),Z6751,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3305 126),(R Z7734 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z620,(R Z5279 u107 107),Z620,Z620⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R Z5773 u63 63) u127 127),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6878,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3548⟩,⟨⟨(R Z784 u12 12),(R Z5388 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1582,(R (R Z5872 u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2612 u116 116),(R Z7072 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4278 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32362 ok32362)
