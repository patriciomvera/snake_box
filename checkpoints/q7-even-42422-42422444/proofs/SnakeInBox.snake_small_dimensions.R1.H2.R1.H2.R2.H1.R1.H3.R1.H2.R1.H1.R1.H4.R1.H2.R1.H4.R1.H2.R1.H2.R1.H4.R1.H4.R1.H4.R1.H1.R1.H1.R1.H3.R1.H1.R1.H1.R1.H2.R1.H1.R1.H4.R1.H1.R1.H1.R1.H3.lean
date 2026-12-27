import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s18702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1103489670912180246) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 891820483325509700) (lf 15503515811) (lf 15503515811)) (lf 9003002018649834291348) (lf 3342703)) (node (node (lf 352267) (lf 5903633718300100444168) (lf 352267) (lf 352267)) (lf 16040583343) (lf 1859779) (lf 954848888681562140)) (node (node (lf 1204243) (lf 5534689831825006821388) (lf 1204243) (lf 1204243)) (lf 15235326147) (lf 62129386946608) (lf 125351036977206)) (node (node (lf 18143888236565) (lf 7305649328194964455450) (lf 18143888236565) (lf 18143888236565)) (lf 43985633099788) (lf 3211529) (lf 131948912230472))) (node (node (node (lf 1138823) (lf 134701315325990) (lf 1138823) (lf 1138823)) (node (lf 10994466657705893576714) (lf 1071965570348154950) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 8120901705) (lf 9328721974)) (node (node (lf 112711552966797) (lf 720650712136286216) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 61029808365607) (lf 94566053576748)) (node (node (lf 10182836931262867980292) (lf 7305586270103599759372) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 125908377182341) (lf 2023669) (lf 125351037157430)) (node (node (lf 6375612447) (lf 855771897110446112) (lf 6375612447) (lf 6375612447)) (lf 7449731147) (lf 3227925) (lf 1080976068808933452))) (node (node (node (lf 1409392645) (lf 134703328591940) (lf 1409392645) (lf 1409392645)) (lf 26391299260428) (lf 14832738461) (lf 9060679752)) (node (node (lf 1695889) (lf 7231916385199915925512) (lf 1695889) (lf 1695889)) (lf 105015911276715) (lf 57731273498697) (lf 102262634922036)) (node (node (lf 14563942551) (lf 891789699013197836) (lf 14563942551) (lf 14563942551)) (lf 113263053914246) (lf 8121147447) (lf 918836586618650682)) (node (node (lf 14966841503) (lf 891803990651093030) (lf 14966841503) (lf 14966841503)) (lf 7583965257) (lf 3309863) (lf 1035953266674679908))) (node (node (node (lf 188423) (lf 7305541231908302716936) (lf 188423) (lf 188423)) (lf 4228259887) (lf 6376071201) (lf 125353654681700)) (node (node (lf 3288473609) (lf 891787497976676360) (lf 3288473609) (lf 3288473609)) (lf 105015844126878) (lf 7584211047) (lf 1026940568519524404)) (node (node (lf 85231410240267290920763402) (lf 972858890352525332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 57729796874309) (lf 140753864720572) (lf 116556286296128)) (node (node (lf 15235113123) (lf 7305766433879904206896) (lf 15235113123) (lf 15235113123)) (lf 14295916739) (lf 3260743) (lf 134699302060040)))) (node (node (node (node (lf 155659) (lf 1103469879971020826) (lf 155659) (lf 155659)) (node (lf 1368229) (lf 107759119450180) (lf 1368229) (lf 1368229)) (lf 52232641470487) (lf 126452897726475)) (node (node (lf 1400971) (lf 7674521149379438624776) (lf 1400971) (lf 1400971)) (lf 11215908654132681342992) (lf 57731139018789) (lf 85769960734748)) (node (node (lf 1812127763) (lf 6124985642184786214924) (lf 1812127763) (lf 1812127763)) (lf 55530505150531) (lf 141303419117745) (lf 116553870278710)) (node (node (lf 17594132414476) (lf 891797393581326362) (lf 17594132414476) (lf 17594132414476)) (lf 121510062301325) (lf 3326217) (lf 1035953265466703944))) (node (node (node (lf 1204363) (lf 1103490772168654896) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 999917871512141912) (lf 102815948431523) (lf 102815948431523)) (lf 51683154083914) (lf 102262634921995)) (node (node (lf 7527046286980775231620) (lf 8781370829800298774536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 3557064724) (lf 127008828350631) (lf 918828887755554860)) (node (node (lf 117108525670547) (lf 7305631306099873546252) (lf 117108525670547) (lf 117108525670547)) (lf 1026937276495052932) (lf 2023651) (lf 1026940568519524406)) (node (node (lf 4228112407) (lf 7969885240535582031904) (lf 4228112407) (lf 4228112407)) (lf 14027448519) (lf 3277079) (lf 1026937271326900308))) (node (node (node (lf 4630814725) (lf 16442523722) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 778327) (lf 119855827861590)) (node (node (lf 1302663) (lf 792708308187611144) (lf 1302663) (lf 1302663)) (lf 855787295844155546) (lf 66528037642341) (lf 8053588020)) (node (node (lf 1319061) (lf 972854492306014220) (lf 1319061) (lf 1319061)) (lf 1035941177349128326) (lf 7986798679) (lf 1035930176930496570)) (node (node (lf 2214830097) (lf 8781541983078813581350) (lf 2214830097) (lf 2214830097)) (lf 131955422773452) (lf 3244331) (lf 1103463281693196296))) (node (node (node (lf 1237127) (lf 8190984947447971807240) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 6308954144) (lf 774704905868115996)) (node (node (lf 5436219409) (lf 891787499989942280) (lf 5436219409) (lf 5436219409)) (lf 12819218590) (lf 16175194343) (lf 126451891093556)) (node (node (lf 102815008792731) (lf 720658410730946582) (lf 102815008792731) (lf 102815008792731)) (lf 57729259970569) (lf 7919616062) (lf 1026940568519524416)) (node (node (lf 11611185315) (lf 7969885249331675054128) (lf 11611185315) (lf 11611185315)) (lf 1744981) (lf 3195211) (lf 1103469879031496716)))) (node (node (node (node (lf 548883) (lf 1103475378200330276) (lf 548883) (lf 548883)) (node (lf 1368201) (lf 1071964470836527172) (lf 1368201) (lf 1368201)) (lf 1777753) (lf 94567060668460)) (node (node (lf 81000833945388945089052676) (lf 7305604282303086018568) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 16174686381) (lf 57181383196708) (lf 1080949680529866780)) (node (node (lf 12013756563) (lf 7231790286609372577804) (lf 12013756563) (lf 12013756563)) (lf 55531042086981) (lf 140753663295664) (lf 126450682888246)) (node (node (lf 8117414157133615939732) (lf 738678306798600224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 990906280989720716) (lf 3162383) (lf 126451891093576))) (node (node (node (lf 1597587) (lf 1103489673596534846) (lf 1597587) (lf 1597587)) (lf 6862972516324592599178) (lf 999920078253867162) (lf 8053587979)) (node (node (lf 385055) (lf 738665112659066888) (lf 385055) (lf 385055)) (lf 531458844581576726) (lf 135805189808295) (lf 94566053756972)) (node (node (lf 954848892909928580) (lf 747674510937079820) (lf 954848892909928580) (lf 954848892909928580)) (lf 56629748359235) (lf 1859763) (lf 126451891093558)) (node (node (lf 10805829783) (lf 7674737337554715590692) (lf 10805829783) (lf 10805829783)) (lf 16040714439) (lf 3195163) (lf 125352379449430))) (node (node (node (lf 11074117765) (lf 134705073422430) (lf 11074117765) (lf 11074117765)) (lf 846773498580123812) (lf 6376087639) (lf 1026940570868416602)) (node (node (lf 1695903) (lf 855758702970912776) (lf 1695903) (lf 1695903)) (lf 12684992669) (lf 13282160193960349040712) (lf 8053653556)) (node (node (lf 1319049) (lf 792714905257377812) (lf 1319049) (lf 1319049)) (lf 40136939708425) (lf 8121139288) (lf 125351037042752)) (node (node (lf 88521290514576) (lf 936839988938145830) (lf 88521290514576) (lf 88521290514576)) (lf 131955422773392) (lf 3309873) (lf 1103473177297993736))) (node (node (node (lf 1188959098322862084) (lf 5682263782215928414216) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702695) (lf 6913040483) (lf 1080949679992520732)) (node (node (lf 14026940557) (lf 7969930263337716285448) (lf 14026940557) (lf 14026940557)) (lf 4362584096) (lf 1080995317645164718) (lf 102260353220662)) (node (node (lf 102815008776339) (lf 7674737329858134196246) (lf 102815008776339) (lf 102815008776339)) (lf 57730333745161) (lf 3187075) (lf 125352379449408)) (node (node (lf 15369281669) (lf 7305793463174249873470) (lf 15369281669) (lf 15369281669)) (lf 48384216547348) (lf 3244369) (lf 1103489670241091596)))) (node (node (node (node (lf 1138821) (lf 1103500666968145956) (lf 1138821) (lf 1138821)) (node (lf 1450121) (lf 936857581124190278) (lf 1450121) (lf 1450121)) (lf 8120901719) (lf 8053489675)) (node (node (lf 112711552868493) (lf 6493974564656153624584) (lf 112711552868493) (lf 112711552868493)) (lf 3959857203) (lf 1892455) (lf 94563771793452)) (node (node (lf 29139004465171) (lf 7969660049559096819724) (lf 29139004465171) (lf 29139004465171)) (lf 125908377182403) (lf 811091) (lf 112158239719478)) (node (node (lf 1302559) (lf 765699904562872352) (lf 1302559) (lf 1302559)) (lf 6376005711) (lf 3293455) (lf 112158239801420))) (node (node (node (lf 872488965) (lf 134703328346180) (lf 872488965) (lf 872488965)) (lf 24741897609229) (lf 14832853197) (lf 125353654517832)) (node (node (lf 1187979) (lf 7969741112153366380552) (lf 1187979) (lf 1187979)) (lf 34088820293658) (lf 1108012517094375590) (lf 1080958476622889004)) (node (node (lf 84023517546408279781031942) (lf 7305793435686459179020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 98531217785703672605851654) (lf 2007253) (lf 1026922976333267002)) (node (node (lf 12819095707) (lf 7305676356389798494246) (lf 12819095707) (lf 12819095707)) (lf 5436465225) (lf 3162407) (lf 1026940569861783642))) (node (node (node (lf 13221798021) (lf 5682227753418909384712) (lf 13221798021) (lf 13221798021)) (lf 846773498580074636) (lf 122610177917086) (lf 1035953267949748324)) (node (node (lf 1140957193) (lf 7969876220142187741192) (lf 1140957193) (lf 1140957193)) (lf 4362592311) (lf 1949866) (lf 116556286296116)) (node (node (lf 972865490509791368) (lf 7969885233938512265236) (lf 972865490509791368) (lf 972865490509791368)) (lf 57730333745223) (lf 2105533) (lf 112158239719488)) (node (node (lf 2886000675) (lf 891806189674348586) (lf 2886000675) (lf 2886000675)) (lf 6107603027) (lf 3195205) (lf 1103489669972656136))) (node (node (node (lf 1188989885118226438) (lf 666607516607741960) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 12819226795) (lf 1876195) (lf 837755300651417628)) (node (node (lf 11879587985) (lf 972852293282758664) (lf 11879587985) (lf 11879587985)) (lf 5033730115) (lf 62129856716849) (lf 4832362550)) (node (node (lf 8043492070650799079562) (lf 972859989864153110) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12175256455500754599946) (lf 3260675) (lf 116554004594760)) (node (node (lf 10846928735012479320070) (lf 7969885257028256448574) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 119311307415701) (lf 3309929) (lf 1103472078591655956))))) (node (node (node (node (node (lf 155653) (lf 1103490770423824406) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 7969885260326791331908) (lf 15503581351) (lf 15503581351)) (lf 52232775721031) (lf 3252619)) (node (node (lf 614411) (lf 7231799291609604079624) (lf 614411) (lf 614411)) (lf 1450033) (lf 1859747) (lf 8855392004271011168284)) (node (node (lf 1543675923) (lf 5682263784414951669772) (lf 1543675923) (lf 1543675923)) (lf 1017928977795809475) (lf 141303419363537) (lf 126450682822710)) (node (node (lf 15944730714125) (lf 7305658335394219212826) (lf 15944730714125) (lf 15944730714125)) (lf 43985633050636) (lf 3227913) (lf 8053768264))) (node (node (node (lf 1204359) (lf 1103478677137915946) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 114356189265994) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1777876) (lf 5771804683)) (node (node (lf 6346382602072256233604) (lf 7674566185375712411656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 3557179428) (lf 61029808136231) (lf 918828887084433452)) (node (node (lf 10182981046450943836164) (lf 675616916899020812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1026937276964839618) (lf 2007267) (lf 126450683002934)) (node (node (lf 2080595991) (lf 7305793446681575456800) (lf 2080595991) (lf 2080595991)) (lf 6375989319) (lf 3162391) (lf 116556286312532))) (node (node (node (lf 2483134469) (lf 1103496271203270726) (lf 2483134469) (lf 2483134469)) (lf 103915728511147) (lf 1826911) (lf 9329115208)) (node (node (lf 1302667) (lf 7305703361494888349704) (lf 1302667) (lf 1302667)) (lf 105015911211163) (lf 66528037642343) (lf 112155286831156)) (node (node (lf 1237129) (lf 8781541968785162420236) (lf 1237129) (lf 1237129)) (lf 1035941177349128326) (lf 974951) (lf 954865383637680186)) (node (node (lf 1318945) (lf 7674737338654227218470) (lf 1318945) (lf 1318945)) (lf 101553901283135817486237712) (lf 3326247) (lf 1080989262948466788))) (node (node (node (lf 319495) (lf 630578719588712456) (lf 319495) (lf 319495)) (lf 7449485359) (lf 6376005665) (lf 126452897874022)) (node (node (lf 5435957257) (lf 7674737322161552801800) (lf 5435957257) (lf 5435957257)) (lf 12819316910) (lf 7449927759) (lf 1080983764853276724)) (node (node (lf 85232590831888008332066826) (lf 1071938082557460500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 44535120437257) (lf 7449862207) (lf 125351037157440)) (node (node (lf 1351717) (lf 7305793455477668479024) (lf 1351717) (lf 1351717)) (lf 14295916691) (lf 3293511) (lf 1103512759717183496)))) (node (node (node (node (lf 286731) (lf 1103489671583268896) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 7969930296323065118788) (lf 11208532105) (lf 11208532105)) (lf 52232641372183) (lf 85770967367708)) (node (node (lf 1155085) (lf 7969669054559328321544) (lf 1155085) (lf 1155085)) (lf 11216124826914795126800) (lf 57181383442500) (lf 981870488727535644)) (node (node (lf 10403111059) (lf 6272559594774731063308) (lf 10403111059) (lf 10403111059)) (lf 46734412161093) (lf 140753663541424) (lf 5771952182)) (node (node (lf 17594132365324) (lf 7674737332057157451802) (lf 17594132365324) (lf 17594132365324)) (lf 120960239378628) (lf 3178765) (lf 1080989262411497544))) (node (node (node (lf 1335435) (lf 1103496269726875696) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1071975465952804952) (lf 12550774955) (lf 12550774955)) (lf 51683154083866) (lf 9060401216)) (node (node (lf 253969) (lf 7231862342004387381256) (lf 253969) (lf 253969)) (lf 30239992635415) (lf 135805726941383) (lf 918828890037256236)) (node (node (lf 14295474325) (lf 720652913172807692) (lf 14295474325) (lf 14295474325)) (lf 1026937276964839556) (lf 2023635) (lf 1080983764853276726)) (node (node (lf 6375596055) (lf 891800694129475616) (lf 6375596055) (lf 6375596055)) (lf 14966989007) (lf 3293463) (lf 1035944470581657684))) (node (node (node (lf 9463472261) (lf 134704133898320) (lf 9463472261) (lf 9463472261)) (lf 103915460059277) (lf 6376054815) (lf 126452897726550)) (node (node (lf 1433735) (lf 7231979435594699227144) (lf 1433735) (lf 1433735)) (lf 846779546229620890) (lf 62129454227529) (lf 5771952180)) (node (node (lf 1220745) (lf 999876090070286348) (lf 1220745) (lf 1220745)) (lf 44535120453701) (lf 2023654) (lf 1080966173204283450)) (node (node (lf 4362346525) (lf 936839987327483942) (lf 4362346525) (lf 4362346525)) (lf 114912791199888) (lf 3178801) (lf 1103464381204840456))) (node (node (node (lf 1368199) (lf 630578721601978376) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 6308888608) (lf 85769960456220)) (node (node (lf 9731940489) (lf 936823494653067272) (lf 9731940489) (lf 9731940489)) (lf 105015844126878) (lf 16175194319) (lf 131949449314356)) (node (node (lf 102814874558611) (lf 7305658333195195957270) (lf 102814874558611) (lf 102814874558611)) (lf 57730333810761) (lf 7382745150) (lf 1035947767908483136)) (node (node (lf 15369281699) (lf 891809490222497840) (lf 15369281699) (lf 15369281699)) (lf 48933972369429) (lf 3293515) (lf 1103472078054785036)))) (node (node (node (node (lf 548899) (lf 1103478676735262756) (lf 548899) (lf 548899)) (node (lf 1450149) (lf 972886377069363270) (lf 1450149) (lf 1450149)) (lf 5973401685) (lf 94566053412875)) (node (node (lf 81000834017446539126980612) (lf 7674539163777948139528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1080961229026328720) (lf 134155788370116) (lf 981879282806980652)) (node (node (lf 14161240211) (lf 7305577262904345001996) (lf 14161240211) (lf 14161240211)) (lf 97926681079912863791333380) (lf 974947) (lf 131948912115766)) (node (node (lf 8117414157133615939724) (lf 7305658338692754096160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1695823) (lf 3211535) (lf 131949449314376))) (node (node (node (lf 1597603) (lf 1103500668712976446) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 122060556427418) (lf 116557292929096)) (node (node (lf 647199) (lf 7231871349203642138632) (lf 647199) (lf 647199)) (lf 1531963) (lf 1108016365720846534) (lf 981879284820557868)) (node (node (lf 47832447049751) (lf 7305676342096147333132) (lf 47832447049751) (lf 47832447049751)) (lf 47834058006599) (lf 1728691) (lf 131949449314358)) (node (node (lf 12819112095) (lf 7969885242734605287460) (lf 12819112095) (lf 12819112095)) (lf 16040845519) (lf 3244315) (lf 126451891093590))) (node (node (node (lf 13221601413) (lf 134706147213416) (lf 13221601413) (lf 13221601413)) (lf 792728653582860428) (lf 14967062734) (lf 119855828107354)) (node (node (lf 1695919) (lf 7305793433487435923464) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 13282196226605860044872) (lf 112155958018100)) (node (node (lf 14563942537) (lf 7305793440084505690132) (lf 14563942537) (lf 14563942537)) (lf 48933703852103) (lf 8121024600) (lf 126450682888256)) (node (node (lf 1335331) (lf 972868785957175334) (lf 1335331) (lf 1335331)) (lf 131955422757008) (lf 3277119) (lf 1103475376321282056))) (node (node (node (lf 9740205138888510980100) (lf 6124985639985762959368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819243183) (lf 6778806339) (lf 85769960472604)) (node (node (lf 10805715081) (lf 8191291192222633558024) (lf 10805715081) (lf 10805715081)) (lf 4362469408) (lf 1974385) (lf 1026922976333217846)) (node (node (lf 120409073901723) (lf 7969885235038023893014) (lf 120409073901723) (lf 120409073901723)) (lf 99739700883462732043010058) (lf 3195139) (lf 126451891093568)) (node (node (lf 1026915284114751620) (lf 882809987549134910) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 46734747664404) (lf 3342673) (lf 1103490769752735756)))) (node (node (node (node (lf 1204357) (lf 134701181108260) (lf 1204357) (lf 1204357)) (node (lf 96768164659336) (lf 972886378143219782) (lf 96768164659336) (lf 96768164659336)) (lf 66526426882121) (lf 9329115188)) (node (node (lf 95118293049477) (lf 7010483398720960593928) (lf 95118293049477) (lf 95118293049477)) (lf 3557187603) (lf 61029942616135) (lf 94566053494828)) (node (node (lf 46732801122323) (lf 8191020978444014092300) (lf 46732801122323) (lf 46732801122323)) (lf 125908377247941) (lf 811059) (lf 1026937269984591926)) (node (node (lf 2214846491) (lf 7305703374689027883040) (lf 2214846491) (lf 2214846491)) (lf 7449747535) (lf 3326223) (lf 981896877006602316))) (node (node (node (lf 1409359877) (lf 1103496271069052996) (lf 1409359877) (lf 1409359877)) (lf 26941055082509) (lf 14832853149) (lf 126453166161992)) (node (node (lf 1187975) (lf 747672311913824264) (lf 1187975) (lf 1187975)) (lf 32438948806682) (lf 1108016365720617126) (lf 4832280628)) (node (node (lf 10671546515) (lf 891789696999931916) (lf 10671546515) (lf 10671546515)) (lf 98531217821735768226848774) (lf 991351) (lf 1035930175722225722)) (node (node (lf 14966579355) (lf 7305793449980110340134) (lf 14966579355) (lf 14966579355)) (lf 5436448841) (lf 3211559) (lf 1035947769116541018))) (node (node (node (lf 7231862348606289805445) (lf 5903588682303826657288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 14966964382) (lf 1080989264223535204)) (node (node (lf 2214731789) (lf 8191237149027105013768) (lf 2214731789) (lf 2214731789)) (lf 4362592287) (lf 1851562) (lf 126450683002932)) (node (node (lf 1269787) (lf 891794097059708948) (lf 1269787) (lf 1269787)) (lf 48933166964745) (lf 2007261) (lf 116554004594752)) (node (node (lf 11208532131) (lf 7674737340853250474026) (lf 11208532131) (lf 11208532131)) (lf 6107619411) (lf 3162439) (lf 1103490769484300296))) (node (node (node (lf 1187977) (lf 7674512142180183867400) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 15369789603) (lf 85769960554524)) (node (node (lf 14027071633) (lf 8781623031379431981064) (lf 14027071633) (lf 14027071633)) (lf 5033746499) (lf 62129454063665) (lf 112155286831158)) (node (node (lf 8043618172539944263818) (lf 7305631313796454940698) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1679437) (lf 3293443) (lf 116556286296136)) (node (node (lf 10847144907794593103878) (lf 8191246185913173721150) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9003002018649834406084) (lf 3162479) (lf 1103478675661520916))))) (node (node (node (node (node (lf 286725) (lf 1103500666028621846) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 891820485338775620) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 52232775720983) (lf 3187075)) (node (node (lf 1155211) (lf 7305586267904576503816) (lf 1155211) (lf 1155211)) (lf 62126769446957) (lf 1876069) (lf 954848890963263516)) (node (node (lf 1812111379) (lf 5903624713299868942348) (lf 1812111379) (lf 1812111379)) (lf 1613893) (lf 141303419363505) (lf 8053588022)) (node (node (lf 18143888187405) (lf 7305676349792728727578) (lf 18143888187405) (lf 18143888187405)) (lf 121510062301381) (lf 3260681) (lf 1035947767908483144))) (node (node (node (lf 1335431) (lf 1103500667370799146) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 118754235842634) (lf 102816082665643) (lf 102816082665643)) (lf 1794139) (lf 126452897726518)) (node (node (lf 7526974222789667537028) (lf 8191075019440519381000) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 3557179412) (lf 131407143526599) (lf 1035922479140896812)) (node (node (lf 10537312403) (lf 7305604284502109274124) (lf 10537312403) (lf 10537312403)) (lf 954875284410613892) (lf 2007251) (lf 131948912230454)) (node (node (lf 4228112411) (lf 882793494874718240) (lf 4228112411) (lf 4228112411)) (lf 7449731143) (lf 3211543) (lf 981901275053113428))) (node (node (node (lf 2483200005) (lf 1103500669249847366) (lf 2483200005) (lf 2483200005)) (lf 97318390292621) (lf 6376087639) (lf 116557292945492)) (node (node (lf 1433739) (lf 7674638242969750470664) (lf 1433739) (lf 1433739)) (lf 855787295844221098) (lf 62129454243913) (lf 5771886644)) (node (node (lf 14563860617) (lf 8191291194421656813580) (lf 14563860617) (lf 14563860617)) (lf 126457193447558) (lf 974935) (lf 102262635151418)) (node (node (lf 2214846493) (lf 7969885243834116915238) (lf 2214846493) (lf 2214846493)) (lf 132505178595533) (lf 3162411) (lf 1080990362460094566))) (node (node (node (lf 581639) (lf 7674476113383164837896) (lf 581639) (lf 581639)) (lf 3154468903) (lf 5973352481) (lf 126453166309478)) (node (node (lf 3288604689) (lf 7969885227341442498568) (lf 3288604689) (lf 3288604689)) (lf 12819316894) (lf 7449927727) (lf 119854821228596)) (node (node (lf 85232590957988797898440714) (lf 7305604289999667413014) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 57730333745221) (lf 7919747166) (lf 131948912230464)) (node (node (lf 55528894275619) (lf 882802290967740464) (lf 55528894275619) (lf 55528894275619)) (lf 14698569923) (lf 3342663) (lf 1103463281961631756)))) (node (node (node (node (lf 548875) (lf 1103500666699710496) (lf 548875) (lf 548875)) (node (lf 1450151) (lf 936856481612562500) (lf 1450151) (lf 1450151)) (lf 4353854988144777773126) (lf 1026906486007955484)) (node (node (lf 42334217805837) (lf 675614717875765256) (lf 42334217805837) (lf 42334217805837)) (lf 11216124835161333678096) (lf 57181383442468) (lf 1026906485001322524)) (node (node (lf 12013723795) (lf 6493920523659648335884) (lf 12013723795) (lf 12013723795)) (lf 55530505183301) (lf 132507124760752) (lf 119852807815222)) (node (node (lf 88521223397517) (lf 891797395594592282) (lf 88521223397517) (lf 88521223397517)) (lf 120960239378572) (lf 3195149) (lf 125352379449416))) (node (node (node (lf 1597579) (lf 1103500667773452336) (lf 1597579) (lf 1597579)) (lf 12550791339) (lf 122610245066907) (lf 5771886603)) (node (node (lf 385041) (lf 7305649318299359805448) (lf 385041) (lf 385041)) (lf 34638307581975) (lf 135805726941351) (lf 954857684774584364)) (node (node (lf 14295408773) (lf 7674584201973245181964) (lf 14295408773) (lf 14295408773)) (lf 1630279) (lf 2023603) (lf 119854821228598)) (node (node (lf 6375858207) (lf 936836690403262496) (lf 6375858207) (lf 6375858207)) (lf 16040730831) (lf 3326231) (lf 1080980466855444564))) (node (node (node (lf 13221568645) (lf 1103512764549021776) (lf 13221568645) (lf 13221568645)) (lf 97318390243469) (lf 778319) (lf 9060679766)) (node (node (lf 1695879) (lf 7305766411889671651336) (lf 1695879) (lf 1695879)) (lf 12685107373) (lf 66527500738633) (lf 126450682888244)) (node (node (lf 14563844233) (lf 675621314945531924) (lf 14563844233) (lf 14563844233)) (lf 48933166964805) (lf 66528373178456) (lf 116553870278720)) (node (node (lf 10805829789) (lf 91266445033510) (lf 10805829789) (lf 10805829789)) (lf 1080978823360118928) (lf 3211569) (lf 1103469878763061256))) (node (node (node (lf 1630343) (lf 8781280757807751200776) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 5906235424) (lf 85766739247132)) (node (node (lf 10805715085) (lf 972852292208902152) (lf 10805715085) (lf 10805715085)) (lf 35738356162593) (lf 16175194287) (lf 102259413696566)) (node (node (lf 120407060603027) (lf 7305793441184017317910) (lf 120407060603027) (lf 120407060603027)) (lf 48933703852041) (lf 2105584) (lf 1080983764853276736)) (node (node (lf 11611185285) (lf 936845486496284720) (lf 11611185285) (lf 11611185285)) (lf 46734814781461) (lf 3342667) (lf 1103475376589717516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103490771363348516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 108858631077958) (lf 11879620745) (lf 11879620745)) (lf 48934106603593) (lf 9060286516)) (node (node (lf 112709673787525) (lf 6125039683181291503624) (lf 112709673787525) (lf 112709673787525)) (lf 1466419) (lf 134155788370084) (lf 94566053478444)) (node (node (lf 7748434236364146507923) (lf 666609715630997516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117111747289283) (lf 974931) (lf 8053653558)) (node (node (lf 8117414155484147122316) (lf 747685506053357600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5436465227) (lf 3244303) (lf 954875279242330188))) (node (node (node (lf 7158066364012550996100) (lf 134702925938750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 26941055131685) (lf 120960977617050) (lf 9060401224)) (node (node (lf 647215) (lf 7305658325498614562824) (lf 647215) (lf 647215)) (lf 34638576050203) (lf 1108016365720846502) (lf 1026915281094344748)) (node (node (lf 10256632915856606773254) (lf 7305703363693911605260) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 56630687899719) (lf 1108019663920054450) (lf 102259413745722)) (node (node (lf 14966595743) (lf 891802893152731172) (lf 14966595743) (lf 14966595743)) (lf 1071978771065200838) (lf 3277083) (lf 131949449314390))) (node (node (node (lf 11074183301) (lf 5460866824533992112136) (lf 11074183301) (lf 11074183301)) (lf 846773498580123788) (lf 122610177917086) (lf 119854821228555)) (node (node (lf 7600842271574581133446) (lf 882780298721918984) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 35738356244535) (lf 1949922) (lf 112158239719476)) (node (node (lf 1777825) (lf 882786897804951572) (lf 1777825) (lf 1777825)) (lf 57729796874311) (lf 2105589) (lf 8053653568)) (node (node (lf 2617548835) (lf 7305703380186586021930) (lf 2617548835) (lf 2617548835)) (lf 1728595) (lf 3350935) (lf 1103478674856214536))) (node (node (node (lf 9740205138888510980100) (lf 7231790284410349322248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040468655) (lf 6778806307) (lf 837755297430192156)) (node (node (lf 11879456905) (lf 936823496263729160) (lf 11879456905) (lf 11879456905)) (lf 1597507) (lf 62129856913489) (lf 1035930175722176566)) (node (node (lf 120409073868947) (lf 891795196571336726) (lf 120409073868947) (lf 120409073868947)) (lf 12175202411205714526218) (lf 3227907) (lf 131949449314368)) (node (node (lf 30239724199971) (lf 891817184790626366) (lf 30239724199971) (lf 30239724199971)) (lf 48384216432660) (lf 3318163) (lf 1103496267310956556)))) (node (node (node (node (lf 1335429) (lf 1103489671985922086) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8781623065464292442182) (lf 1400875) (lf 1400875)) (lf 5973385289) (lf 4295409675)) (node (node (lf 112710479093893) (lf 7231844327605877866504) (lf 112710479093893) (lf 112710479093893)) (lf 3959873587) (lf 61029942616103) (lf 837764096744439852)) (node (node (lf 46732801187861) (lf 666609717644263436) (lf 46732801187861) (lf 46732801187861)) (lf 117111747289221) (lf 679987) (lf 1080980466318344246)) (node (node (lf 2214846487) (lf 792721502327144480) (lf 2214846487) (lf 2214846487)) (lf 5302214727) (lf 3178773) (lf 1026932873280389196))) (node (node (node (lf 2483101701) (lf 1103500669115629636) (lf 2483101701) (lf 2483101701)) (lf 26391299309604) (lf 14832804045) (lf 131950724382792)) (node (node (lf 1302673) (lf 7305676339897124077576) (lf 1302673) (lf 1302673)) (lf 103916399648939) (lf 62129454243941) (lf 5771804724)) (node (node (lf 86871553228934) (lf 7674737324360576057356) (lf 86871553228934) (lf 86871553228934)) (lf 98531217821735768159698950) (lf 8121147495) (lf 102262634971194)) (node (node (lf 12819095703) (lf 7674728331454972461094) (lf 12819095703) (lf 12819095703)) (lf 62127843418185) (lf 3227943) (lf 1080983765390327898))) (node (node (node (lf 1105927) (lf 6124949611188743929864) (lf 1105927) (lf 1105927)) (lf 3288719403) (lf 122610177917086) (lf 125353386246244)) (node (node (lf 3288473613) (lf 882780300735184904) (lf 3288473613) (lf 3288473613)) (lf 4228341815) (lf 15973761194) (lf 131948912230452)) (node (node (lf 50031738724379) (lf 81370840383508) (lf 50031738724379) (lf 50031738724379)) (lf 57729259986953) (lf 2007229) (lf 1035944469373550656)) (node (node (lf 11476967587) (lf 891806191687614506) (lf 11476967587) (lf 11476967587)) (lf 5839151171) (lf 3211591) (lf 1103496267042521096))) (node (node (node (lf 106507) (lf 7969660047360073564168) (lf 106507) (lf 106507)) (lf 12819226791) (lf 1892579) (lf 85769960620060)) (node (node (lf 14027202705) (lf 999873891047030792) (lf 14027202705) (lf 14027202705)) (lf 13356277955) (lf 62129789796432) (lf 5771886646)) (node (node (lf 8043618172539877081226) (lf 720660609754202138) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 44535388921925) (lf 3318163) (lf 119852807929928)) (node (node (lf 10847144912193109417990) (lf 891817186803892286) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9003002018649834406036) (lf 3285391) (lf 1103489670777962516))))) (node (node (node (node (node (lf 548869) (lf 134700241584150) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 8781541999571487998020) (lf 11879637157) (lf 11879637157)) (lf 48934106488855) (lf 3219847)) (node (node (lf 1269899) (lf 675614715862499336) (lf 1269899) (lf 1269899)) (lf 62126769446929) (lf 57731139264549) (lf 1026906483659030556)) (node (node (lf 5570207763) (lf 6051198665889813790732) (lf 5570207763) (lf 5570207763)) (lf 42336097181763) (lf 132507191877809) (lf 112155286896694)) (node (node (lf 17594132414484) (lf 7305793443383040573466) (lf 17594132414484) (lf 17594132414484)) (lf 114912724033677) (lf 3293449) (lf 119854821228616))) (node (node (node (lf 1597575) (lf 1103489672657010736) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 972891875701358672) (lf 11745468587) (lf 11745468587)) (lf 52232909840411) (lf 8053506059)) (node (node (lf 7527046280383705464964) (lf 720650714149552136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 29140413874196) (lf 131407143526567) (lf 94566053642284)) (node (node (lf 14295408787) (lf 6493974566855176880140) (lf 14295408787) (lf 14295408787)) (lf 1026932878448541828) (lf 2007219) (lf 8053768246)) (node (node (lf 6375596059) (lf 7674737335355692335136) (lf 6375596059) (lf 6375596059)) (lf 7449862223) (lf 3227927) (lf 8855464092651374805076))) (node (node (node (lf 4630683653) (lf 134703462809670) (lf 4630683653) (lf 4630683653)) (lf 103915460059301) (lf 778331) (lf 1080980466318344203)) (node (node (lf 1695883) (lf 7969786148149640167432) (lf 1695883) (lf 1695883)) (lf 855787295844221082) (lf 66527500755017) (lf 119852807749684)) (node (node (lf 1777815) (lf 936825695286984716) (lf 1777815) (lf 1777815)) (lf 126457663250566) (lf 974903) (lf 981886981401952314)) (node (node (lf 4362346527) (lf 891803992664358950) (lf 4362346527) (lf 4362346527)) (lf 132505178579089) (lf 3195179) (lf 1103458883646619656))) (node (node (node (lf 1122439) (lf 7969624018563054534664) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 6308954192) (lf 8855211860285916020764)) (node (node (lf 5436088337) (lf 8191246156226359771144) (lf 5436088337) (lf 5436088337)) (lf 105015844126878) (lf 13503521126143398363182) (lf 125352379449396)) (node (node (lf 85232590957989897410068490) (lf 7305631311597431685142) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 48933166948361) (lf 7919747134) (lf 8053768256)) (node (node (lf 55528894341157) (lf 7674737344151785357360) (lf 55528894341157) (lf 55528894341157)) (lf 14698569875) (lf 3162443) (lf 1103466580496564236)))) (node (node (node (node (lf 286739) (lf 134700912672800) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 972885278631592004) (lf 11879637129) (lf 11879637129)) (lf 4353854988144777773078) (lf 85769960259595)) (node (node (lf 80999653353768227677749252) (lf 5903651732698609958920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132503030849709) (lf 55531914428452) (lf 1035913684256079900)) (node (node (lf 14161207443) (lf 7010429357724455305228) (lf 14161207443) (lf 14161207443)) (lf 55531042054213) (lf 1153054011731607728) (lf 125351037042742)) (node (node (lf 103914654638235) (lf 7305649331493499338784) (lf 103914654638235) (lf 103914654638235)) (lf 120960037978252) (lf 3244301) (lf 1080990361923141704))) (node (node (node (lf 1335443) (lf 134701986414640) (lf 1335443) (lf 1335443)) (lf 12550758563) (lf 122060556427474) (lf 8053587975)) (node (node (lf 647185) (lf 7674584199774221926408) (lf 647185) (lf 647185)) (lf 531458844581576742) (lf 131407143297191) (lf 954857687056285740)) (node (node (lf 117108525670533) (lf 7305658327697637818380) (lf 117108525670533) (lf 117108525670533)) (lf 47833655337027) (lf 1859795) (lf 125352379449398)) (node (node (lf 10805829787) (lf 7305658340891777351716) (lf 10805829787) (lf 10805829787)) (lf 14966972615) (lf 3162395) (lf 119854821228630))) (node (node (node (lf 10000375941) (lf 134704670769240) (lf 10000375941) (lf 10000375941)) (lf 103915460010125) (lf 778271) (lf 8053768203)) (node (node (lf 1433759) (lf 7674701293364533772296) (lf 1433759) (lf 1433759)) (lf 12685107357) (lf 66528037642313) (lf 131948912115764)) (node (node (lf 1777813) (lf 747678908983590932) (lf 1777813) (lf 1777813)) (lf 57729259987013) (lf 8121139304) (lf 5771952192)) (node (node (lf 10805813393) (lf 8191291208715307974694) (lf 10805813393) (lf 10805813393)) (lf 1080978823360118928) (lf 3244337) (lf 1103472077786349576))) (node (node (node (lf 1122313) (lf 5534689829625983565832) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 1859683) (lf 85767678771228)) (node (node (lf 11879456909) (lf 74773770616840) (lf 11879456909) (lf 11879456909)) (lf 4362584112) (lf 16040911055) (lf 918836583665713206)) (node (node (lf 120409073885339) (lf 882787997316579350) (lf 120409073885339) (lf 120409073885339)) (lf 57729796874249) (lf 3162371) (lf 119854821228608)) (node (node (lf 15369347237) (lf 972874283515314224) (lf 15369347237) (lf 15369347237)) (lf 48384216547396) (lf 3178833) (lf 1103478675124649996)))) (node (node (node (node (lf 1106053) (lf 1103496268921569316) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 7969930297422576746566) (lf 1351817) (lf 1351817)) (lf 5973401673) (lf 9060679732)) (node (node (lf 112710479126669) (lf 6272613635771236352008) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 134155788124324) (lf 94562832269356)) (node (node (lf 1220629) (lf 7674512144379207122956) (lf 1220629) (lf 1220629)) (lf 125907840311491) (lf 974899) (lf 112155958018102)) (node (node (lf 8117414157133615890572) (lf 7305676353091263610912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 5436465223) (lf 3260687) (lf 1080976068271849548))) (node (node (node (lf 1089541) (lf 1103490773510832196) (lf 1089541) (lf 1089541)) (lf 26941055131661) (lf 14832853205) (lf 119855827861576)) (node (node (lf 81605370723245044590002182) (lf 7674593206973476683784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 34088820293674) (lf 1071983720075411622) (lf 1035922480349102124)) (node (node (lf 10256777031044682629126) (lf 855760901994168332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 98530627489893313900199942) (lf 2007269) (lf 918836583665762362)) (node (node (lf 10671579287) (lf 936838889426518052) (lf 10671579287) (lf 10671579287)) (lf 1712209) (lf 3326235) (lf 8855464095949909688410))) (node (node (node (lf 13221666949) (lf 5534653800828964536328) (lf 13221666949) (lf 13221666949)) (lf 846771849111306380) (lf 14967062686) (lf 1035953267681312868)) (node (node (lf 1187857) (lf 7674728314962298044424) (lf 1187857) (lf 1187857)) (lf 4362592315) (lf 15973761194) (lf 116554004594740)) (node (node (lf 1777801) (lf 7674737328758622568468) (lf 1777801) (lf 1777801)) (lf 44535120453641) (lf 2105565) (lf 112155958018112)) (node (node (lf 2885984291) (lf 7305793452179133595690) (lf 2885984291) (lf 2885984291)) (lf 5839167571) (lf 3178821) (lf 1103486371437723656))) (node (node (node (lf 1188989884648439812) (lf 7305577260705321746440) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 11745452199) (lf 15504023779) (lf 8855274910680699322396)) (node (node (lf 14026940553) (lf 8191327221019652587528) (lf 14026940553) (lf 14026940553)) (lf 4765294659) (lf 62129856913457) (lf 102262634922038)) (node (node (lf 6862900449933387776138) (lf 936831192845123606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12175256455500821782538) (lf 3252619) (lf 112158239719496)) (node (node (lf 56628540203047) (lf 7674737351848366751806) (lf 56628540203047) (lf 56628540203047)) (lf 119311307530437) (lf 3228009) (lf 134699570495500)))) (node (node (node (node (lf 1597573) (lf 1103500667102363686) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 999907975907491910) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120901717) (lf 9060286518)) (node (node (lf 112711552835717) (lf 7305631303900850290696) (lf 112711552835717) (lf 112711552835717)) (lf 12550824099) (lf 57731273252903) (lf 1035922479140831276)) (node (node (lf 46732801122309) (lf 8781316788803793485836) (lf 46732801122309) (lf 46732801122309)) (lf 125907840311429) (lf 64877763379250) (lf 116556286296118)) (node (node (lf 4228128799) (lf 7305766425083811184672) (lf 4228128799) (lf 4228128799)) (lf 6375989323) (lf 3195157) (lf 1035940072535146572))) (node (node (node (lf 4630585349) (lf 1103503967650562116) (lf 4630585349) (lf 4630585349)) (lf 24741830492172) (lf 14832803997) (lf 8053653511)) (node (node (lf 1433745) (lf 7674611221371986198536) (lf 1433745) (lf 1433745)) (lf 103916399583387) (lf 66527500755045) (lf 8053506100)) (node (node (lf 1319063) (lf 7969885229540465754124) (lf 1319063) (lf 1319063)) (lf 127007486173379) (lf 8121147479) (lf 102262635036730)) (node (node (lf 14966579351) (lf 882796793409601574) (lf 14966579351) (lf 14966579351)) (lf 7583965261) (lf 3260711) (lf 8855473108646722584676))) (node (node (node (lf 73735) (lf 6493884492663606050824) (lf 73735) (lf 73735)) (lf 3288719399) (lf 6376071249) (lf 125352379449355)) (node (node (lf 2214731785) (lf 8781532959386884407304) (lf 2214731785) (lf 2214731785)) (lf 96111964126363120197550110) (lf 1957999) (lf 8053768244)) (node (node (lf 50031738740763) (lf 936830093333495828) (lf 50031738740763) (lf 50031738740763)) (lf 48933703852101) (lf 1810621) (lf 1080980466318344256)) (node (node (lf 11476983971) (lf 8781541985277836836906) (lf 11476983971) (lf 11476983971)) (lf 14698586323) (lf 3227975) (lf 1103500665089097736))) (node (node (node (lf 221195) (lf 666607518621007880) (lf 221195) (lf 221195)) (lf 16040452263) (lf 15504007331) (lf 918820093944234012)) (node (node (lf 7674638256168252833928) (lf 1071931485487693832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 14161584323) (lf 62129789599792) (lf 119852807749686)) (node (node (lf 1286173) (lf 7231862351899992031258) (lf 1286173) (lf 1286173)) (lf 44535388921869) (lf 3178761) (lf 125351037157448)) (node (node (lf 88859811120685952352403462) (lf 936853183077679166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9003002017000365523092) (lf 3309935) (lf 1103500665894404116))))))
set_option maxRecDepth 524288 in
private def p18702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bbc0394b1787522c3258ac43d07f92c4e01c807096230a6415b4b0f8afe2a6a586c2fd0681296612f849d09ee29640fd4b0b826e168c2ce45ef8bf617ba584c3ab08b52c1e14084f0960b160c0394acd88762b32581c28116030ec406a4a9d84ba2a7411041618212066c2c585af02c22bfe15982e095fb163c57dc58300e12be60788387014d2bde17e832895eb172403845c5810208d40eb85c495df048c20a813695d329f40384ad986020bfc29a4ad185020ba2567c29705452b361f284348b8b09742e24a7980c629e22fec0630bf92b2e0418acc8ae301942b84a87833a2a1a549c26115252b0e0418ad8957f09a45684aa180ca2a8254ac39f152928be3a78a2e94a30674577460780da2ba2302c19d1585180e1cb8aca8c0301f456745ff86da294203bc05f00ed01ce02f807282c301fc0b041f980c607e2049c07d01250886040822082c701fc0b1416780fe059a19cc0650671023e03e808e86eb020c1ba433780ca0cda19ec06506790cee032833a83ff018c0ff41fd80c607f209cc061027104de0308136826b018409a437381060dca1bbc08306ed024603e809084470204111437981060de20b2c07f02c915d630185748bef180c2fb45a18c0616822fdc605157d15be302856e8bf318142fd45e78c0a179a2eac5d50c0117ce2ea85f28beb17d42ff45d98bea17e22b9c6070ae515e630385d8802b15e400a45758aea00522b9c573002915be2b78014950704240308a8295e7066c5794a6181122982123c089048d29160368a448153021405440a7810a029a24ac537092928fe0358a3e840b01ac1024231811208c21fec53907f904f6034813c814b021405240a3810a028a249c5370925125e29b8496880314e420043fb8a720fea1ffc53907fd28f60438a3c82f3021c0bc4177810e05da1a2c06d06890d1e0368346946701ac51945c58b8a0882579c07f020a06040b04af1890200d254dc0e11535173613080e505da0a222e3c5cd0b8d2ace0d28063055a2aca1a4c06d069117b60da845a8b8317542f645af8c0a16ba2bdc0150af61702577c10302692bb604381bb15cd165e2a3851e83f7018c0fd40b78b2e02da55bc063156d2bae03182ad0bf92ba607e83a901a92b9e07e8ae587560352571c081153d2b861568a8a95bf176c2bf4add8b62177256dc00300e3017c0384ad985f60de22fec5fd016d2b5e07e859095ab17742f4c6070bd11646044826f01a901d602f80b70b2218142bf8075000a29e2562c05f15892a3e05b8a8f026d2b16562833695a701ac13880d495a3069403f8ad094ff0ab453f4ad182120ab454f4acf8072024a2e4c5830b912b36070839d15812b261ca805f05f62b22565c05f15930d5c19c45ef8bde0f0a563c0ef0a212b1600380728b37166c05b4ac380be04da560c35d0aef017c2bb4abf8b2202da53cca7903f52a261568a889577017c55d4abd8b06173a03cc05f00f12aee01e80709573017c5424aa980be2aa2549c2ed05192a261348a7f80be2a242fa85c103f2003c0028a7e9513017c2c385ab152517f654481fc8ba717f42e94ab78212068c04082b5055a058455985a70b6517962ea85e48b27164c05b4ab58b06163a559c10902692ac61ed84450855087e040821e952f0b5c177424d810a03bc1268a968af717d42bd4a75816e29d403945998b3202da52bc299054917162e28a5705112abe16c82ee955b1514555c4490ad12aa61b4803f00e90ae614c82b8954f0eb406a457d81d615f2552c29905452a8e30285c49543076425181fe8b7b180c2de45838c06160a54dc06315352a7e03080b7151e04e254ec5c70b9a0a2a54dc03b00e11636303858c94ef29dc1454a9780a2028a546c6070b8d2a2654685bc8bbf018c54b45b981ba08ec145457d810a012c05145718b7217042b8857d0afe178c54445958b2a02da2bbc0b70b2216542b885770afe177c544ca8900e92a6630185de952f07640fd4a9585f6102c19e4a9380e2000c09a4a918b1a173630385cc95172a2c05b45a78c06169a547c5a7151b180c2ca4a8b8b2e293409a45d18afa1742544c0070671168e30285a2950f018401e80df150b01c405b8a7594ea15fa2dac5fd0b692a0e0d18134950318142dc45b18c0e16c22edc6050bb505ee043817a8b5316a42fe85be94ff04d40388a7d8b4618142bf459f8c0e167a53dc57d0b8129e62e080b70afa166253bc0b70b9629d6302859094e7150c2b3417d810e05f2172c53b0a9d0b8e17280cf05c529c608b815894df14ec2b44a6d85060bba535c4190aa129a607d81d094cf0f5c1f845498a920cd42064a6583960bc2531c5470ad1298613c823087a710e41c543c9879203041e94a5f8a8e0b641574a5d87ae0fba123c1dd048e08c252dca5b11e20d544724a5b94a223d41ac88e294b30a2c2dc8a578c0a172a52ac2cd0595294e05e80c108a929461b5835311d10d060368340949f1784526c5fd0b51292e06380cd006929261d980d4948f06d422a445787520d0e03682fd0685114e22b80d108a529161d4834094870b442b04a418882158251fc4af146528f60898178947715042a84a3987c20f8c01a4a378aa2145c1514501850a140251ac29d05aa0ada519c1df04ee0812214c44507b610a23a7c41908421d3a518c41908421c2a517c767082e1d52516c2850479) (ReplayFast.packedGroup 6 0x231c1ae8a5b13de274c4bc838701c2097c0d58a2500722522463c149019a02ec1e5806d00d601a402e89e912e6271450180e10356097c1c38a13127e00e65d08039117315fc038414980da0dc41ad846112b605244d5464b8c9614a45d188b9029230640368067183522e606680bb079601b4035806900ce017446388e5111622e41d181ab11f20d3c24f88d9070e23b44338a9501ba2fa243ec35906ca234a325c06d00ce21f2294c06d00ce14a4325887d90ee21f41ac887e8c9714a4325835d06b62582325c06d12b20dc44ad4529974617fc47d80cd017601b40358069042605241e88507096e14a41ae835b13a625e4515840b0946192a294c06d00d601a460f8371136626a44b989c5143a14a45094c1f80da01ac0348a21136a271c4ba89ab142a14a61d3826b0a5123ee06680bb00da019c0a483d10a0e23ec4728c1b88c2227a47dc06b00da12dc03480671832222c45c88fb0816192a60cc06706b211844534a1980da019c6108c18940b033405d850907a1280e50c8a0306e2281250cc3671431296e1a8835d06b6283a2ffc06d00ce296c2ff8c1f1836238a60fc35906b623d252dca5b183e306a52dc06d00ce296c47c4c2383b229e2610c35b183f0d741ab8a26983b09942ef4c1b80da285a60cca5b11f201b40338a5b06a623d2606c06b1819305e474834d11b930564728c1391b20d3c47c4c118fbe0d643ed4a1b804e005c29c8537065112ee1ae84ba94330da450d4a17942e0db41b78a1a942f285c1b88a18981f0dbc4ad4663893e195c3314ba39746303a47fc34f11ad237e47f834f11bd303e47e846688ef11dc24a4657898e133432b4c0d80ce086a605cb4b0afd28a62f485ba8a53020c54344bb86b62fcc51444b7897614a425b4c09801a0cf2603c12307d2108a58ec185163925ee603897b030624a2603c18503022492602c51d0a2e1032601c5370ac12f9e29d85649747108420b864c911f07545f3465d83462e8a30bc3d907dd1846308861703ce197242cc85910b6060c4474859830a060442c4c0183ce124258ec091163a048a5ffc06d00ce21fc1aa887695bf004c0028ade97fb01b40348067111a0d544424bfb80da019c4538355113d23f65f9806d00ce23f450f836f11cd23f61ab835511f907de55d857f03ee17ea5fcc413083a18d247dc06d00ce23ec25188e497ef2af41454bf589c215925f9c0cd0192116a5f8c1ff0b5204e25f7c2d914c52df61688b7c97db10ec2b04beb87ae1522562c5850bc20d5c5624be984be2d3a5f3c25f14f115c62b881fa97cb0754582c26b03f517c658285f097c70ec41a445eb86ea139c2fa85ea97c3028c0538a41859e29025efc42702cd04260d1810902712f7603081ab0b312f6e13281fe97b317542734bb19762139a5ebc15d08552f5618684cd09152f4e0d98b8e87db14641f6848e97a311dc2494bcf88e2122a5b7cb6f05492f362ab838c97970b44050825497930b641784bc780a602a2595c08916552f1621085509787079c11e4bc1877a13f25dfc3bf08cd2ef618883ee9777022458f4bb988820e325dbc4df0acd2ed616e856697670a5c1524bb18bea16625d7c1e715492d161ce8b44975b111c2154bab85aa0bc25d4c5130a32103256acad506f12e9e03181d50add2e961d082fb09460cf25d1c109151d2e86041839f0bf52e7e13481ad0b292e7606e80e510b52e6e0778245014d2e660dc82c302ed2e5e07c81b301a92e5607c81b501a92cde1d8834693f326a44fc8b3713d11e3e26684c90f1d1e2e26184c7097e1e2a1bfc37f06fa244251ec28505dd03ee51e833681db03ec076891697270e5c1ab8a3d06752e4625782049663036401c8a69079605fc5984b8f811209e406a4b8d820604244814b8b8ae61602547c061151d17262e4821e971308dc5c3c1d9043d171e12e82890b8e087a110c25d03ae08d41104b85874a126c19c4b8389f20a320dbc1b7021604f25c0c1b905860b9a530c2c314c12dfe046838296fb1104050819687e30f5c20983f096f711c428f4b7988e212325bbc1e7047d0cae28d848e86470c8c00f832a96eb078c5aa4b73888e11a25b8c43707be0ff25b7c51b09152db61ef83fe96d7137c2b24b69852e0b6415842ff8a5e1254249805905fe0c925b3c22b14a92d9623c84d496c70b4c1634b61887210ba5afc53b0aa10b9e13c82e696bb04bc1ff4b5b876e11b25acc12b07f92d5e11584d696ab11e424a4b5384560b1215dc29905752d4603f807d0313072c0c44b4f80c6178c54c8a7b169b165400581fa9697020c1d085fa969310e421a4b4780a602925a2c2fb06ba2b7a572c1b501f62b92527c06108162a545278138968700fc070836900e52d0623e84d495bf0ce451ecadf00e510b62168a3c967f13d424d84e6967b06a4156813482f705dc0bd8113085d2a7611a81d715392cee2bd81fa95e3120c57844ab884a1152252c4a5095614d259cc43f0ac12ace1568ab30b5207e259bc273166b06cc1704b3388f2124a598c37b012114262848560962703645894b2f81f20f2a596c27303822b9a524c1c114912cae23e84da965313ac06a4b2780620d0256ccad906512c1e1d98b06964b0ebc1a44b2384be127427b84e694930a045244b21875e0d1a58fc47909b52c762d0858e96370bf458cc3af06812bbe2c185a10b4e)) (q (ReplayFast.packedGroup 6 0x37c01d85ff00e216042cf8c0682c70584047803901be032405d806d00d601a4011801702fe06140c08163138625c449e898b033a028c0bb82330566090c12682451362276c55d81d504ca1722121c023019205dc159806900da25c403589c313ce0be454d8a7f0afe27dc5518b99170e276a0b1c08f00da01a41b78975011e0dbc036806b138e00e40bf808f06de090c0c2806d02c62502125c4390719058e04780390176005c051824b049a09141b7806d07120e144da89dd0106058a1c4c395070b01b450a424b833a008c064817706de037c03682f9070a092c1ca8a14870b020404189d9058629fc4fa42f980da008c12f826904ca27845cc89d48497067406f803b00ba2a12121c18100da26320b1c265150d05860b0819d011e00e4034806d01be00ec06680bb07960dec4ba836912da01c41c38581124216340ae4161811e00e406f803b019a032405d806d00460f2c1e8837b02c6090c12582f90712110421c838502f225ec0b083690a92163c0ae89408a93037c1eec03b15f5058606580c900da01a449c896d130e057408181610b1e27c42d38b3c87130dec06f803b00da01742b085090a0601c42bf85810b1a057449a894304be2d2c49d42f9822e01b403485370ab6286c40188370fe6065c0818185163a0c3c306424b819a02ec1e883cb00da0e1c1c4824b049f14e441b836708462112125c0df007601b402e85610a12140c322826b04960da45008c0b00e1092e13580df00da017450a89eb16962c3a121c0cd01760f2c047806d007201ac121892f070e26ec1b489c6848701a4036806b12d6040c06680bb07960dec06f803b030a057458e858f07d22bbc21189c482c7058c06680bb07960dec047803901be00ec036806b048624bc123cafd02b9090e0b180cd01760f2c1bd808f0072037c01d80710afe16042d7858d02ba092c036824305660afc57989248487032c0358067004a08c412382430435092e06f803b00da01a402e80710afe16042d18a810b1a05744908941127624cc081860506e209940c685df17420f742a441638aba156406680bb07a20f2c047803901be00ec03680cb00d601a402e8017004a0e1c0b180710afe16042d18a810b3e092c1278be10462280c109841105f225b44dd89e31402275c081860504be2e842ef8beb02450be601d806d00d601a402e8369138e25d450a89dd0206182a125c55d0ab2037c03680cb0176017400b8025181a0a442838be10462092c17c8645169628041b48a148c8b281c1b48a2085f309ac13289de849701b4035806912d627044dc89af1392020c13383a1150d058e05d817f002e028c0c080df00760324036806b00d20174011824b049e0b340bb8989130226144c3898312ca0be455d8103031a1602047c06700da01a444280390c96023c44f819d020604dc2d585d1149a16940b188e30b43118c47e416380ce01b444f80cd01760f2c1e884f302c61684020804710c20e1c46945a186f61634033806d00d22214081806b116a01740ae8861070e234c2d088e1117a182e17c818c8b4302ec00b80a3046601ac0368067116a0914461825f01ca0a2a0aec18502b9058e1bd858d00ce01b40348885113e040c03588b5022e017400b802502fe2df40b18861070e234c470804705f2020c00a81d5115a2ccc0f9418d810207642b941638082057606d8090811f01b4033808f02aa2392047cbf900ce01b40348411022e03240118645011e21840ae889102f206340ac415d80ce01b40348885022e191408180cd034604dc2d285b102c61684305864902ba23845ef8a4711cd16860338069082229c20b1c06700da01a44428103034604dc2d285b102fe058c470842711ce03340648454811f019c0368069110a040c047889103462c2c439408f8082019c0368069110a040c03588b50192008c0bc817d02fe048c2ce85a10b46163c59e8137119a02ac161808f10e222f2322c41116e21912439c0410306048a328c0db1639192e06680c900da019c22d844911cd0fe603680670c960fe4469464b8ca223741a588f487f3238c1b088e88073192c01c806d00ce0fe40a7887690e308dc11c88c3042622b2328c35511fd0fe61fc864b0ca200e2437c34f111919463288067069e053c43a465180ce053c43f464b8ca20da432588c700da256a049c23b0125194603683f90c9600e40a789528c9700e41fc835106ba053c4aa45dd80d225ba1fcc039019a02ec01380170c96177419283f90ca20d5c1ae83cb12bd19460338027002e0c941fc80cd01762ffc1e5887a8bbb00e40a780670c962e8c03485dd081621bc1ae894c8bbb23b45d1864b007219441ae865106f60e8c06680bb00d601a402e895f129e25341e881ab12ba020c17d85dd174a258c283814912a117762ee85e906e91946033837b07460324035806900ba008c43d886f10e60e141c3887905f621fc24f8a950bba17a41b98425084e21c4328817902aa065a476c64b00ce0d5c1aa887e8c9701b4033864b118e255c6078876918f053c01c465389c20b6453946518192008c0be82cf02f1192e01c8ba30886033405d83cb08460e141fb842f0636104422386510ca613342a9446d839611b201cc0390bfd14a64f4837113d500e63258ba30a5200e20a4c0e104be17ec547857f15b500e60a480cd01760f2c035806900ba) (ReplayFast.packedGroup 6 0x554081806b00ce0174013801705ee01f4020824d11d622dc451839d05f606740c280db01960dec19283e902460a2c2ce85a30ade07d4528424d849a0c6c211415d82ba0bec2c585e706e9024602e80cb0082022c03e810300ce008c5458163055a16340c6889b0122225c0bf8b9910b1032e020807d0206067406d80cb02b90bde0aa8103019a0324035806700ba0bdc0c7824d10c6216c42e837b0243020c1ce82fb033a048442f80e504be0ccc0b1840b0bd221a4183c4ab06e5048617d839d049a0dec033806b031e2174090886b09e6141c24f838510d90bde0aa810300d6019c47588b711460e7417d819d05ee04dc2d685e5067a127c47a42f780ce102c5f988f2849f13a425b40cb8b1e16342d38163026e02d4197824e808f023c0e880b1060e011c0aa8039020601ac033805d01960bdc1ce83891166227446088cb04be06740728ae08713019c1a788a7069e019c464834f00d6019c45d80e5033a040c033805d04be2a2c15688d0866706740728a8e8197032c06482e8866314e4211430781060bde03388d5069e23ba0b1c5a502c6164a155c067004605fc0c08b9911250a2e08185fb0b3a301a0b1c333026d011e058808f00720fe403381210a0e237c035806d096e019c081806b00ba0a44109849702c622ec46e88b109460bdc02381d50c1215ec5f2416380ce0d3c32b86111155048606680bb07a102c60e88155011e0d441ae812102c602c40c789a48163058c047835d03a20554035899502c6023c01c803b03a2040c145835d02aa017449580d90162084c4c8428b82c604840e88155011e00e414580d901c2249a145c24d06f6055406680bb05560a2c27983d085570d744ce428b86ba2a6c12f85870ba20a2c495823302062a6c2bf85a3167a16042c6835d007600940488237030625f44d08a611331058e090808f06ba0d4401c80cd017601740b182ab07960f441bd84f3060e063c1988507141228441ce82fb09460e1613585ea8663063c4f2430781be00ec57480cd01760f2c1bd805d06ba040c06481770c0a0cbc199824f08b6252a0b1c121011e0d741a8803903a2037c01d84110206033405d806b07960dec0b18931139a057458e839d05f6162c2f3861706e5058e06680bb079601ac1c389be8243023c01c803b03a2055418380df02420cc4038835706a201ac4de803b02060334064857f0b02168c2f3859f02ee18140b189cf065e0ccc1bd8455139610941b943318662037c1ae83570076040c02e89b700e207542bf85810b461814511832f010615ca198c05d05560d5c1ae821313d90aae0ce80df02062a6c12f857f0b06168c5408605066a0ccc5a6412186ae0d74155894706ba0d5c03589d103c6037c01d81208557037c1ae83570076040c035805d0556274405889b68557037c1ab80cd019224b455d857f0b4605dc22d8944824301c40c2803b020601742bf85810b46167c528812105560a8a058c07d01610c1e1ab835d135902c60ea80b115760cbc5c540b183aa01f406c8abb0afe168c5408ba7026e0cc405881fa83a3023c18381d1081619320e8c08f09760742183c08f03a20d6c1ae855283a3023c0e88407084219320e8c039022e01a40338159011e2864033808f019202ec0e880cd07960c1c433817f06f6070c1c2845b11ed0e1601c80410206023c20581770c5616942c6809101ba0bca183c067031e304a127c04100fa040c0ce815d01b6163c2c585a70aea17ec0fa8134849b033405d83ca831f033405d8387079505de0d58161881604da047c161011e01b40bb824d0a5209340b08039011e063c18341638176009c00b80a5064a05fc0b1418f80da033405d824f031d0c1e06680c9017601b40358a17060e0e241b88385138d0e2606680c9017601b403589c5070b2a6c2c0858d16610c1e4a08371127d09360aa816082ef093403680cd017605dc0aa818f8796285a0bbc30700da032405d8155142e28140e882d102fe01b450b830702ee0a0c0e180cb019202ec0358069004a0a4c284818f059e08c4170838506e2271c4ba89dd131a2adc4fe438580da01ac0348973127e27e44e280d905f105de036817702aa093a183c0c9017611040e8424f942e0e1c501424d80da286c127424386d220da0bbc06d019a2cbc0aa8a1682c3023c01c806d02c2090c4cd8177049a26ac03680cd01760dbc1e589a6849b01b412689aa82ef01b40348967020601ac4c9803b00ba009c00b892900fa03640bb83850b1e02441bd8213131e2aec0ea85810ae6167c183812313460fa4192438580da24a406c83dc82ef01b449480d900d2259c0358993007605fc4bd8177133e0be60d48a8882ef008c0648177056601b45cc899705f208e4109898e85f301ac036899303b2099406c8af5043d090e01c806d00d205844b3810300d6264c04780c900462a6c12f857f1546168c59e899f048605fc17c892912f62e640bb899705662e2217cc039011e0584036824302fe01a44b3810300d6264c54d857f0b462cf42c385d104be038405d8017014608cc1788288849b0dbc1b489a7070e268a121c06d00d2259c081806b13262a6c2c0859f0b1a038401d812307d2090c4d3824d13460da44d5424d80da009c00b832506f60e1c0488928848701b41b789aa82c70fa409141618b42058c0b0808f007201a403689710206))) (q (q (ReplayFast.packedGroup 6 0x2252499c23505dd24c618c83e107fd24be27484d68c6f0704163457b8af6005c30b863691df05b4477492d88b610ca282c537125a15842828b64925b0b3c479c1dd16a921be47982d910dd24ae2a38b688cbb102c32e41dd88f22d9426d81dd124121ee5f9803490ef21ec43b48f790f621dc3d2412991ee04a4167816b022a05040c848fb89d22d9246ac8d511f524a616b86ec924f11243a249258ec20b5c3a14923821e14d2490c4db09da08c247fc05315f123f6353841d0d5d0526031814891f71cf416e870491ef10fc51c803502520ff20e6c197032a07340be456b8ad629cc22387ba915f107c45748d585b20b5c37b486f8e5a1c6438f886f0e29182629d88d4839f073c304458188f21602479c7590ede1d84437875491df0f9c21848ed8456136a475c22b163d23a65f98a4891cf05bc21a48e58d6e079c37448e385fa0d12470c4c10f89234e18888d291bf1ae40f386ea91ab15142a3872691a70c3c3bb487b87b221ea467c43f118d22d629783e1113911fe23f88b4919b056c465c51d085523264608ab08d5b106420f86ac918f079c462c2a90546045c28d88bf07fd230e22185689183056c0c845158a2a10aa45fc305091d22f60368b00879f03441e748bb80a6065227fc3bf09fd22de42c8a2c916b080425c48b3809a086a36bc1f1092d15c62b886d1083a1b622b8c5710dad22be210874c8043021c01088ac8bdf15d42f788ae916322a416248af8f46105c3bd46cb88321b2a456c2c70592022445448ab810e022416448a9853e0a8401a48a7810e02140ca48a581e20f42451c4491143105c23448678892105c233418f8892063a29fc53f10cd227e228818e90db21b4151489d897212d444dc3b10681226629b8a40912f0c6c5e8485f850a217a42ec28510b92256224846691270a1427f489184760aa2446c4470ad1222e18d84929113083c25b4887882211a20e8c43f03a10e4621e809d063a0e42442c531058911ee23d81eb0929220e046818891032ecc51d811708220ff243fc15b16c521ee1ed87a290f30c34245487787ae1eba195c32b054521d620e8873861e0fba438c059065121be185841d0c2d21b614a82c490d714b429884b290d3102c48d48678836154242fc2f310be0902431c2d314d9218629d8bc490bf061415446d788321b5a42ec1cb05e5216e2a382d9155521660f1849490af079c2c7480383ce0a8a3c7c2830a19165e14b85968f17079c567424d88760b3c126478983ce08fe046823e8d031064340477983962f221f9c3f3054d1b3e14182508cc704742b943f38a3a0fca32bc44914dd19460f182a28ae715cc1f9464d882616ba300c1cb0c01192e26484cd0d9d19262a284510ad1191621e831d16b9190600b86408c67045c52b462b85ae0ada30ac1c305e1184620987b08c1b0a4412c460b8a8e0b642b34609839a0352300c44508d1062e0e5818a8bff04741ec83f28bdf106421087788bd70a4428645e7839611a22efc0e90bdd17761ec8bac8b9314fc53545af889211a22d2c2d71559168620983ee8b3f1a4408e87ac8b3b0474152458f823a0aa22c6c2d705e1162e00b86148b0307bc24a457b802e18ca0c3c1cb030d15d620e841f08261e0a2b9c51d054915c620e841f0da1011e25f80468adf038c562455381d22e0a2a7c063173d15260718b928a7b06ac5274529874a2cfa049c2691565010e0218092831b018c0c644bb94b6280a216c1a717bd0fe625f878e87bb09cc5cb43cb81ca2a4a1c4c3a106f10e161ce8ac286eb099c550437380ca2a52145c43b05150cbe13f8b90862707045684307836a29a217bc06114a1036606c8600857706ec21642ab8946048a145c16f086509360b784310a660b2a123c07f01020aea0fac3b304f603520e8c12b07fd063e2a2856482c70384091415d846a1732091cadf0ae104860ec8bda81b7132c26284cf0f81033625e84cb09921e42065c78d0f161e22064c3df086102c620f854c814701241b084890625024624084d4811f076c102407d8456094202ec0530145011e29e854e80830a5c28f403989462c1200bc069011e005c01c804106b60d744bc404180d2019c4458359111900e600b808f00d2019c01c835110dd00e60aa806900ce005c0478039019a02ec02388811106017444483cb031e0dec42b888700820e740ae405d802e2ff2023c06906ae0d744bb835d00d205542ee896900d2063c06680bb07960dec1ae803b01be091c49140458b7607ea00bc08f007207440588047002e05545fd8039011e074405880470b42005e0aa810300ce0174013801700fa0ca419383e906f6024406580db11d6228c04182fb019202b407288c5042623d4457849f008a075459d40c9833a0bec1ce80830206019c06488c5042623d4457849f008a07545d38a790b3a09a41328123119e0aac45f40c9833a0bec1ce8083019a0324033805d04be0ccc0b1840b0bd20c1c47940db82aa01f401380170122032c193837b02060334064806700ba063c431812110b5032e0358067116e063c42e4091802e009c193837b06520fa4081806b00ce01040488651112902460458017004e0c9c1bd80cd019202ec033805d0196228c45083d1073a0bec06d81f511322e7404881ab08b622920fac06d00d6019c28388a7096e198a06dc25f04d6226428388a880fb) (ReplayFast.packedGroup 6 0x12bc489891d01ae00f41ae80730afe2a8c0db8221121906de07e8917036e0e5c1cd8913095e247a0dbc0f9120a03f448b80d7018202f401e849901021f940eb89130a9206dc133891f094e12b449189971201248e09e810d124506de02f8a870bf606dc48041d781fa245c060803d123a0dbc4b3849903c615fc2c38a810bb2075c48484af123e24741b784f509a22c344a741d783ae09940fd40f581fa245c26980d701ea215407e891701f224144c88909017e266448989930409266607c890501ea215407e891701ae030405e80fb132f102c4cac45b1235264e01980c106912646040819d04ca2a1c54483990736243c48d898f8626247a10fc25d046a2bfc10f498d8bb628fc519891309320cec4c5c35d123926260e0845a930f08244834985842e241a4c1c011002604dc2d481fa8bc717842f18a4d14f604dc00781fa9303019c07a80d492fb097c132890d15ae242a4bdc3ad08b525e60ce8145120125de1aa891c92eb24040a2891892e70ce44b8c49f123925be07980ed10aa054c01e896692db00f45a2496b827a2402434ca4910d125a600781f892cf038c0394965843224324b1c1c71239054e1ab835310aa054c48c496180c6166c53c85c100260de24afc081184517e64858b81120517de0ab891881d303a413583570555172e52485538c7224721cec39d122914a627b849d04be154c005852903f5154e12f8063176114a65ec85c2872b020c1ca807489a70e5448a444b80f2215216dca7f1201071e2e5855309360d541318397038e0ce42f185f50a51071e27c826301d2126c1aa839700ca00340e3833b0bc62a642ec859509a60b6c2278a6e838f003413180e9072e01940e385950896151416d8568838f003427c826301d2126c1aa839700ca17dc26985290baa166c0e3844b083211a22e5c2630b9617e4294495d921a098c074835705562424104890d123a126c1ab84f901d2241c01e80730a92161c2ec85c909a5256e0a1814710aa0d6c48c4739827e24120dbc19b036e240a381c03912251c0631c84f509ee245c48682730c0d1bce379870105ba1ce2379c2d905ae1bca37ac70305b20b5c37a465b859a196a4acc7610cf6047436445f188820e2a1bec0e30be20df243bc1030add04c6027813086fb0df443b495792ae095a09dc13b022924a602988fa8cc325241aa836f0fb5196e52a81b90589116622c892d01a9196616c89288c7b116c22981bb086918e65dd863d011221ec31c463b890e147a31cc6610c7618e426386588c7b2eec31e8661099a133c32d463d8cc218f4264863892af006401589568c77198426684bf0c75255e14881f292ab1114233492d818e030c043892c92a715142064951810a022412a46619776198224ac2170929253e48384891221253616e8568917f0dcc56e842c8cc32cac33286610982190a28cc3d50a3222fc40448ad806a05d4456429b84560b3403e825701de029208cc29b02320a924a4c7e11292212a06ccab501b1251e4a386d892870d5c1b189429297110c5b045118aaa14424a1c943108d25261ab8846928f0c4436a49458a360a8a4a1c84100b223ea4a0c367108124fe1c38322925f0e1c5a346e78a6e1b9c08e868c8c2314e42b8853711fa079c30887a891f714dc29c8af691e714dc29c87a90f5a132c3bd48ef8a7217ba473c5471769224623e84d68d9f0b5451a82ef043a1b3a04bc3b3012d18de1d98b40856f06ec31b428985122aea053c44717cd012e02580a6853b0b7414e82b690f711f44974809887e0ffa3f4c4e916811f9e2ae855b032107f613481fc8e77127c35447038e760b7438142ab874a0aaa355c3a9068d06163558809030a1f9a355c18303021fa20bdc1b9058605ea180c301064d0a2655e8288879f02f41e745c783ae08d42e3404584ca01122e2c90d120e171448546a9969e0ce40c6c00d002629e2022c18d00891a8e0708bf700e5106e3558b5f0d521aac20d86a290ef0e541e1486f843a2c420b1c25f02c51b5e02f8a748c830df405141e18462078426a461f88f2135a064c4370191005e30f86410832005a31ac43f16b1187e5af8640802f005c31a4605859a2d4a2c5cb57045622122a9c2630aa5037621d88e680fb0b3403e404381ba010a2bdc43b11dd07de03181f68adf0184545456b86c600fc03940fb8ade0d5c52686050022000c07d42f391220bca04bc2751729009e013809705a202840f7860c8aaf12ec60a452d8ab21442249c52b0a5a0452092c31f0dad025e4798027088211ec23c8493063e0c5c01080970516239c1f3887a812f009c23c8493063e0c5c010831b060a11ec2f7857b062e0c7c1678441127222a401a812502d60b2c0ca8191012e2f4c282c4eb16c9008616780c3018a0ba401040278b02009a053c0eb014d0c960a98196804f009c47942ff895a14d203dc87707dd009e1678479092612540f181f103d6009c18c893f00f604a6454812880f7162c00b8acf0c3d009e23c849503e2009c17f849311fe136c5cd85110aae239c47d8b6509be15aa013c53708f2136c5b2827b09d6137c249849503e20c94013802d11f60b3c43785610a0a140c16781cf032605a406a807b01fd21be21d856b8bde2d7c437856a927f10fc09588a6825310fc51c8129006924f60d7817c92770f145e64939806a05ac45649358776)) (q (ReplayFast.packedGroup 6 0xcee48b80f710aa0d7403c42ff9226081410384991112241c42a896d1239083e0cc820f05ce247a107c031041d0b9e2ef819884cb10b448a41ff894e0bfa0d7c45d123506664848269121e06640d78989123506be4848265121609ac48f891504d2243c0d782c312060acc05a81010062109c21685b70b820de417d889b122506be484806504d2243c13282e7121506660118909028a245c134890f04d6247c12d83b31236066459a81ae833309ac48f89150762244c17d83b31236008c0a2891704ca242c134890f016a040415982c3120610b42d98a9912ee25ca0a2c26b123e01941d6897c81eb06ac0d08739120100ae24e80f4804b00bc032896b093200941008908804b009409b826b0736038c0e98a78804b00ac01281ab033a06a448d8905121e0ebc1ee410984d6102c251810881470e6c13685948023097c0a8890501ca0ec40ce8063002212641a48b2105ea0bf448a891b12222e841bf85d701462472008c25f01ca07540fd85bb14f615e4008891b073204dc5ee401187622c6c1a0891512220bd4320891c801b24240ea8913007216fc2e18a7b149a179400680111236100c20589748023066448b85f702a21194482400d874a09ac251806302a2241419e833b001a00440a2891b0332245c07183530b3225e448c414582ee24040a2891906b224720ddc275154d06ce2e18a810bca15fc19c800700ed06661d580fb80ca116a049c143120101d653d812080cb066403289090126245c071807501f6246c0df81c1037624044878903171a09a4156807f077215ba07dc093122e03ec42a8151035f118c48240fb80ea024c48b80fb122603441b1844e80eb024c48b84d30126245c03a8905035e243c0e081b4835f024c48b839500ea24140d781ff120106be03289090126245c0718137033209a457541378106245203ac093122e038c1ca8065121206640a881af03662154481890f00fe09a403a40e381c6039c09b4395893203ec48980d1068d06c60398007067103ee049891701f624040d8890503ff06fc0dac463123503ee0498917072e01944848199036a241407380fb0816246c0e081bb121e240c5c68269055a01fc2b740fb8126245c0da890501ce0e5c032890900c606640ff890f0372240c03f86a901f6165454c8977067503ee032890904be24340498917036a24141cb80e701f60e52354c06512e224220ffc093122e06d4482839701ce0194484826912e200220dac093122e0e5c032890902a206bc0da81b310aa240c48d890f01c6102c55f409383fe24340498395843221520ffc0d1017a0f4427980651212024c42a891d042e241c0ea8151120a039412f8063033207fc2e783cb121e06e40e08903123601fc197859483ff0194484825f01a216f40fd8499093e05861a3891281272474032890902c2037c48281b1035e06cc4808903121e0ab445c80930b5629340028a7b0b0a258c24c81fc82c321a40328909033207fc489849f06ba1aa4134890f02c229f403c41ff922a020c032890903fe246c434819901a20e5448f89811552113a4c0c0651212018c0cc80d1017a15fc5d0825f121a248e28383d090d302bc0ff891b065f0e7c48a41ff80ca24240cc81bf03822404544890e80cb152403281bd81ca038409bc90502a22152032c9230332084442a891d00be21a448d8065121e09845d0891480cb248c2d18199037a06e40b08901171a244c0ff8137123e01941974161833206f40dc81c112022e340b0891a924715fc4c08922851b098c1464981923a152406880e1168601e4488835d12f72c34489496380e201dc071836906ba245c4888457122522e60d881af11722402434c1c1036a21a4482494f87422452256c40b067507fe0ff81b3095a2412491c21110a907fe10881ff00fe240c0d78923120907fe42a890f04da248c48281af036a240c48d83a7129e00f4483820703fe0384486494f836a246c1d3826d00c2066454280e10a91248e434891c895b08440e0891b074e06e4481807f0332034442a80df0bbe12b2434c20d10d122e6541890290d321a448f8289921a215448782ed04c2037c1048907007a0a2411a890b147e28cc4898499168a2452434c85501be243c106890d09ee0f2c2e782090b062aec483428d89ee0a320ffc07f033207fc55c44ad8cba12b448945df84c61526106890c895b01fc55c803f089f2c34488439580be09ac24e822194f203fe2fd80051171002e036863901aa2e3c12d827d04e6242c484890d03b2002c0fd85c30baa2c8a07ac26b075e0ea448d8917122a0dbc071844f072901960ef890b03b6241c015802501ea12bc0328869122503d60ef890b03b6241c019802b004a2f8c489840b12360ecc52481c101ea17b44bd80fe841f12bc5f1408f86ba02d4056825b00d618e417d820f093228cc102808f121600bc483825d007a2434039857f0bb60cdc1108901081603d4524891a844306f409e420f815a2d140ffc03d130d075e2038135123206740aa8904836f083c4b1890c801f0da41a482fd1221002e31c849f093a244c581891e801306a403082ad0012165454f85bd001e07fa004c00900162fc2084c1ff0b520422079c4f90bbd019604084af1226019448e80d7018202f405f80b9036e215407b80f31302245c482890d072e13ec12e823514ee25e42328918836f) (q (ReplayFast.packedGroup 6 0x24340de81b082170ecc22d4109837a03fc48f81151212018c48081a30062244c0cc810100ca034c140827b121e242c15682b5021606c40b383a3084a06ba07fc1151212018c48081a30062244c0cc84a3074a03fc084890d037a080c1568379121d042607f80d30062244c08a890900c624040d1810100ca09bc139890b121e076415a82ad02120dd448d85bb0b6212ac0b340ff8062244c08a89090946018c4808101004600a403280ff01ae038c0d380d5122e0ab41d5890f1236245457f88be81ff00c448983a5022a24240318901034601fc03081990b3229ec146890d034a00e407f8854851b018c4808115121200c448983a50346066403f80610b3229ec251821317ca241a101c03112260e9403189010346066403f81151212128c2fe41a78062244c03189010202008c014806501ae038c06a89170756246c29e8914822b00bc08a81a7037a24341388204834f045410180631202068c03f8031122606640d3891f0422247442a849b1581069e08a802f034d080e0188913005e0e9448f81a784fe081208ac15b00c600c408a828d122e056c0d3827d0406018c480803112260404011802900ca0eb448e80d5067615fc2d18398851b056c0d3827d040612640318901034601fc018891300c206641cb83950b36247c2f2891d06aa0a2625683131235080e0188063077204520d3c1a7123906c6031890100fe068c08081990add069e0ad80311226018c011802900ca045413f81a707260e5c06a891701da03f407b82891209069e031803102b6045413f83b90932018c48081a300fe00c4489819904222b0442a4115892621ac259852f022900c6031890100c206643f281a703620d040188909095e247c48e83dd120601fc0d182030b321744201890f041a243416c828c8807018c480806106821f940d8803112120f7448181a3033201fc10185990bea2474257891f0932019438084e6840706c401889090406008c014806501ae038c06a83a9122d0f76088811305cd00c6031890100620f740d58b1912350f760318901034e0ab44878199036212641a0837900ca0ba21bcc27304f2243448581bd12bd0d261088908868300c41c983408557018c48080230052019459680fd121e2b4c1568908841f00fc1be891484170664519890b01021b5a0d8c0310689069e59383af1236018c480839303560ea448b80e30202066448a80830add002e005891e83370dbc48e410f841a2422085c5b30b7a076415681f880c700c4087891f0336100c031810f123e09fc484827b121607640cc810b12e207ea085c063021e247c13f89090216240c140890f04f6242c15a81d90332113a0cdc063021e247c13f890904f6242c140890f0216240c24c845c821f018c087890d04de09c44858909033616ec0d384991839069e0cd85bb00c6043c4868271121209bc48581d90e06018c06980310691066e085890300c6043c4868273121e09bc48582b504e224240ec81990859043e08789130336242403180d30062080c1a4410f833624240d3885500be042c481806304fa243c0de810f00fe06641d285990ba206c41768738836306f4146891c834f042c48180630336242413e890f04ee242c15a890f02a2241417681bd0b8e082c48341a5837a128c4478984833700c41ee810f037a14a448e410f80c6034c05f810b120606640118029015602cc0d3819b034a246c482890f1492054413e891f10aa2424087891313160aaa087c0650017002c48e410d82a60aac42a406380ca018c174890e80c7083c48480630216240c03f8199034a06c41dc810d07260ec41d9859b1226246c48a85c1084e2b0a086c1b10772042c48181a5041e242403f810f021a066403287e506f21264252891308b6246c48a83a3084e258222ec19903b20ad460e844f8b7610b6546822286f3245401881b1089e2f8c48983b90216240c03f8199034a083c4848063085a166c2e082fb00ca12ac1bc444f83620ee4085890300fe06640d2820f1212018c018842d0b36170448d8915084e0de417d8402885b03ec48d83a308072f8c48943b9804600a403280d701c603541d689168363008c0148065123e06c406b80e301aa245c1d584028363247c1dc81b10807158c48d41b1929e00c45928913041e242425180630216240c03f8199034a16542c18a990286256c0d8885487bb0e6c1d28917148a244a1dcc91f0ac6246c31b80fa872b0e940db885506ae15dc24d891c841f043c086802f0fca0814107891305cf12a42588534841f1f94087810d005e08140ff891f0932042c4818199065a083c1088855072a0b9c0d3891b0756245448b82ff12b90e561d280e3122e0eac48a891b123a0bec213835d15aa0ce2173c7e503fe084442a891f074a126403f82e6841f1f94087810d005e08140ff891f004600a403280d5041e21540db80f7122d083e014802300ca035406b87e5021e0434017820503fe247c1d284990216240c03f8199041e0b9e4c58576841f00a4011806501aa069c0cd891b120a03b45ca895c833300bc3f2825b03320b9c48f8205041e2404086810f03fd083e12d82e7123e00bc0cc820509de083c4898101072a0e66032817713290e56014825b00460194173891f005e066410284ef01aa247424c820f122602d405685ad149a17942c2833b06aa0ce41a9c2fb1229) (ReplayFast.packedGroup 6 0x241c01e807680230e4c1388639000e019430383af067e245c48d8915002200dc0128a4a8023020c006885504e218e40328607122e0dbc27a80e300be1f944b3837d0b0e16242c189110bb217cc268846307861214482845f06f60c8c48c83f705ce050448081ab0dae028c133890f12160b04170400f821e00a448f8639001a2154032826b0056164406a890b012e3074540857f001e244c1d280aa801f003442a800f002100ae135800d10aa0e4c04980ab0056244a055c35d0245024e0068855015601d2014c639001a2154032802904ea245c06a80e306de0ec44898067922a2b242f285890023112c006c965042e2474049891f0c72019c008891701ee019400683a901aa241c1a4891d09ee096c0de8151120a12740ea81fb14b216f411a85cf12160f2c13c890e8127247431c80670022245c07b8065001a0ea406a81bd05060544482827b0502243c17682170b890036008891701ee247431c8151120a019c03289130126003448f83ad01aa09fc13d82811212242c4878c1d0b7a173c0ae8984801b085c48382110019024e07b891d0c72019c032849f0936242448f827f154d00461a4809304be06f448e8151120a06740088913072e0d5439d401182a224140ce891d037a134c2948217123e004448340fb921a13ec0de820503b6077c4838a9d121503ce1b7805f0106098c1c980f30dae0dfc01b82fd149502be27d891c80732c6c0cd8911007e245448e820d121a13ec1be40139502176c01c8013170902b648081a905b502ae06f873880eb18e40de890d01c6245c032806f012e181c48980df120a240403a840702aa246203ac9010c7206f448680e3122e019403780970c0e244c1ae80af015602b403a891b15ce01ac484849f1306178c19c4075920218e40de890d01c6245c032806f012e181c489835d015e000c03a84ad00d6127c484400386ba17842f28a4d0b1205dc0018076812f21540de890d015e09d4138826f123e2424485849d183a025c489835d0365025e42a80df120a04fc48081bd121a09c44848273121e0ab413a891f093a09bc4858c1d150215fc2df8a4d01c6245c0558135000601dc1b48b17122101d603280d701c6245c31c81bd121a06ec48f860712260d4c030406382fa240a030c35d170900c60d08ba0805303f40dd402395122422004c39301f5001e0188913073a03fc4818063120206640808023005201940b3891b00c2002403a891f026e0ecc06a8007122e03b4576890506662432003c00902ce246c0c68061000e2424018891300c624040cc8097120a067408a40978062244c003890902a600a40118075123e059c48d8097121a054442a897102c501d600481671236008c07f890300ea243457689170062244c003890909460634030806312020664084819d120a054408640758062244c00389090946059c48d8009031a018403189010332008c0148109033a24140a88ae510aa03a448b400980c2001c48480311226018c480819900ea044448f84a30012243c13c890b183a170c2f28ba5122901d60698061000e24240b3891b0062244c0318901020202ac07181bd122e2434155827504de04e448f890b0b56128c03a411180c2001c484806312020664080828104f6243c48581a9055a2b8a030c0071212059c48d80311226019403080e3037a063448b890d01a60aac13a826f08aa247c48584a3024228a408840618062244c0318901000e24240b3891b0202008c0148061033a04cc4828151034e215448f891509460bec0898ae5122e180c2f08a4d03ad044e06985ec80c3001c4848061121e00c44898971000e242407f89030332257c5c0890a80c300c448980631202001c48482ad026e25c40cc80070bfa2422003c1671236001c13b890b01020664138890d037a018c480806104fa243c0d4859b0b820444069806508a904460188913084a0e1448a4007834a03fc4818113022200bc3f2800710aa06bc48f81ff040906be01881b71225001e018891300c624040d28167123606340cc802f026e001c0ce8905122a069c48f8031122606940b3891b031a00bc48e81c705fe24320d3c3b30bd9001e030859b1572179400382050932180a0d2c16712360634018891300c624040308199004600a4032891715ca0eac48280d5033a245404185fb0afe0cec48e418d804600a403280d701c603541d5891682cf059c4848063120206ac018891308160664106890d037a0844104818d10aa241c01e80730b12082c36b85e5093230220c6c211123a0d7442a41678062244c0b3891f0946018c48081ab0816066448a85e306e5059e0b3890d00c624040d580311226102c0cc810104ea0ee409b8a8e82cf06f40318901035600c4489840b033204564b88109969e063419e40ff821203fc48f81151212018c48081a300fe00c448981990202008c014806504ea0ee40b380d501fa245c1cb865d0ade246c1568313121d059e07f891f00c624040d1807f0062244c030819907260ecc1d6859b122a246c48b85e502cd042607f891f00c624040d1807f0062244c0308199121a06f40d2859b0bca04241d983ad122a246c48b816785f6102c4bb83368213018c480890d0212059c08a8909055a243c4c4891b037a068c0cc807f00c206942c985b10202019417582b304c90696018839d1225059e0188913073a))))) (q (q (q (ReplayFast.packedGroup 6 0xb4433d82cd0cf2169434440ed89be063a074c5431119010e0218a910b71024e266809281c7021412940db843a224206bc1e903da00d2066c1cb1755032e0c0858c81770b5c15c40b585ba2ab2057c3db015d02ce1ed8952815f11442064073824e04b401a402d81fa01ca00cc02d003102b6078892e80430b3c49c401980320082055c4490ef9028e58b838c812f169c2de89691679024e2a6851317a90246233808f876e17c2040c449129901fe11482ca80f3045c460407785ae192203ac4e109f901ce1d6892280db0234120406b89b6135413d84f0802713840094069887a0fea022c1d90089019e23082f080cb2514246406389b614bc5a4406195e2136a02ac05715b100e60c9804f032100de02a80510329000e00180db006e133426387be806f036c3e1848501b62382015c033046209ec048402984560b3412b402583da1832011c4ed1651004e25e84fc80232d9418084d4801f104431a400d852e19445aa400b856210145314009845e136a003c2cf0a722ce2002c2ad05ee16a40fe400381960fe40668792800300040018909000a243c1308548800b000c484820d000624240068855000224341318005123e244c48e808f1229000e0008269121e09ac48f80030176051448b8007120a0c4c0da40078002000c07c890d04ba242c131891f04be242405a80131202003442a80051226001c2bf898d0816069c48d4007800603e448680051226000412f890912de261a002c00104ba242c131891f04be28fc4844001800224541cf80088003004c480800500ce001400989010356246c0008909026e003c0038913000603b4006885512ba069c48f4007800603b400989010356246c006803910a900160008909026e003c486800301ae003442a805f150a00dc01f803d00222442000c00d10aa0194003890703aa000c06b80bf001600042bf8a8103f22a8c012890d043e242c0fd80131202008c5c081f70346240a000c00301ae003442a8071005200040024007804a243400580131202000c0068855004600140d5819d1236241407680290afe2a04003891301d2263a003c003002624040ce890501da030405d80b9001a2154003802b00c22444057820e80c3016417e803503a607ec24c83428057000c0098901033a241407681ab1236003442a836316362442014c003002624040ce890501da06ac48d80d7001a21542b580791222054c58d8912800b009448680131202000c06b80c1001a215402f85fb0b2a2a140a4857f0b7a001403c81fb066a12640b040258016003c011c08100fe17e2007c0131202000c07c8905033a03f448b80d70182003442a805f0bf62a142bf803f00f224441ab897a8017004c480800301ae003442a890f0352008c2a4800301ae003442a80131202243c0d480230026240448781a9001a215402f800301ae04dc2fd857f001624440078037007a004648381db000602fc05d80b9001a21540038205093200d417e891512262b2c48e400f8026240448781a9001a215402f800301ae04dc542400b801a215401f800301ae0034038885480070044489800300160ebc07a891a801700444898003002624040d4890f004a01940d18903010e01b40d5891b1492002a001c029122e0094001800f1212097c0068855037a00ac488803f06c604dc36b402b8022244c17e8011122624540418345093200aa014c0250022244c0368003001e242412f800d10aa06f402f80650752018448e863901aa09ec4858081005216544af858309322d0c22b891080530184008891300da0ea4032891d0c720354140802880c30044489806100c5019e0ce890480c7245448f801112260ea4032806d00ce00a45c7890b001e24240ec80250006097c0038c1d0b76170c54685e90baa088c27382b309e60f341bd8377084a057c0314067922a020c01580111226018624c86aa80570094001800f1212097c0068855037a017c1104029921e0ea403281ad13290096012894f123d0096197891b0006003c484825f037a003442a8013015a243c008891300da172a009c00700ca04f2008c01301660042009c00d10aa000c0de800f1212097c4b880ab12390026004891a8023000c007890904be003442a891d093e2b2c48a400f801e09dc485827f123e000c0de891d09ee082454e8906801f245400780111225003e007891700d601941d480128023003c48b806b00ca004448d83ab0027154c06a4011801e245c035891d0006003442a80650c7203541d6891f0936098c07a8aca801f01ac001828300ca247431c80d501f6003442a891d000606f400380650022244c25783af123e246c48a8201027a003c07940118932003442a836f000606f4033400f83562402001c90d123a043c001863900ca127424f891f122609d445e4003801a2154007806900d601b448080751212244c1ae80030c4a0ab44878213120e075401e80730afe176c540801303f6247c05a82888007003c008806d00d612dc006885512260d7403489010626246c1d1800309590046006885500d624240348075121e09a4056400f8052247c31c800d10aa01940078011121212dc015859101aa242c04b82730102307448785bd150215fc03c800d10aa0da44888b1b129e153c48d4011801e00a448f8639001a21540328ad30022244c1ae891505f601842f28589040e) (ReplayFast.packedGroup 6 0x32e0dd80cb0f2503e6284838c80b7027c096831d00b5038e18a81ec81570224071406780ce059c050813f052203e40554167827e0b9426684bf0fd205dc3884123859e0e4409183150be1054e1138bca82170b3c06e852f021504fe17284cd090a04fa085c44109aa0a2c0e6810a80f3295c03c82b88247054c010406785ca1334242813f0fd20b940558179097e133431c80670d9a1c4416c816702461e120b3c05302cd05e625f84cd0ea502ae17284cd0155006e14a81e30035054e117815c827b0f5458a40a7829a029a029c8ed015214bc02940a587be252a033c0670016078c51b8acf1461002e2e48b550016029434387790e4102965aa800b0b921d8a03ec21d09b5006e302886300f9002e0a9800b05ca13242e487968017054c172864b02f20294005878b0ef215042648667003619dc367855f0279002e5aa864b0a82002a052c4c9014905e6264819882a7054c17284cd02f2069c16c81a90f16106c0d780808353195c36941a78d861e2c20d8757035e081432b41798b921c5a0a9c2e516aa019c0a9829716be1e2c5d98117159e121c0f2859707d605e416c8aaf14be182c17880e514b105e6208878b0a8212fc3f4875d0d3e2dc40d7876b035222320a9c2e500ce2d7c0de815310f608740bc80bb036e06bc3c481b282f317243374153897e04662e4872280cf06d45af80670b921b12005c4c916be054c3af81cf0d06191c16c8aaf17de0a5c495860b02322f240058263074e0cca0a9c3110ae6198c1f586710082121c567413d852e22041ea863b159d024e210809282730b4c44640cf819e09e4110410997760422007c00f0bdd04d6453815281ef0b4407b41218172069a029c13d027204d2027c21d16ed006e115829b00a6013c00d812111da14c40bc8b6684b7021c21942579782053626f84d480970534025425388421b2a06cc0d91625014e14d80530051090626f8b6482f3196c0bc42318d6202343cc42298d1a072c3b842238d0a104c34441f58902136a099c1f50265013e14d804f0051088601184d6843f078c0ff420f87fa14ac45a420b976e1362102c20505ba0b6439b42058dde0b5c37d41ad961206b2101c16f159907fe1fa83ed07dd00ae240802b09b5012e025832483fb09d414941fb90b61dfa0fac1f50f520c2c187879c83eb0c34187879483770f040fa41a98de606ec46a40d381a606a20fcc92109a907de35a84cb0d7107a60fb81e906e20d941b588d683c3155c25d887d03c107de0f481f706ce0d7c47a41f791ba0db450641e983d207dc1b0836311f107de4788369144d07d63c983bf0eed07b61818b3709a907a65078a0b06de236207ac3a901e9078625d8c1683bf0c6c1e440cb87761e8205dc0bb0196295a0edc30507050216044808512ae095209dc2a1027502be2a280ae81530b34054400b8a8a002a0ecc36f1285075e35688fc82bb22ac0ae41d5883e1a020e9c6390a5611fc0a041cf8e3a132438d41b983722b42012c2d1013600920e6c173038e10cc29982b6838f05cc21a41bd8b921bf20ddc4bf0de906de20c86f0836b172435e41b38b921a620b8c06716bd03c638884c30e25019e5f782d900cd02962e4872480d303c405680a507fe053c034413b82e204ea0a9c153032d06c623d81f1006903561e383c501a906be148807c835b02f402e41ab852208ac5e541a983c21362039c43d03520ff41fd831500e506a621e83e1028201cc18e8400834f10e4125842f012a03020d2c0591165068e0f188c48337172436e41998b921d920cac3db08a22f5a0c6c2cd0b1504fe172813f09920582040c0ab0e7e1c542a380810f05048e2a0888c815702ac0c6812316be06543a78541175611842b441958e6a299433a4123831a19b453286f88157063409181950a8228ec208812b16e215a422380aa832b048c2f78a3a8247063432b870a81ef03dc05081228327159c26f80db0539063632c86f90cb20b7439a417d89de2d020bdc3df086e231a0bbc6cd02cf1e2c3524163954a1cfa091c43f16e20ff41f181cc81ef10fc5b883fd08020f8c1f0832701ee014c09141618b921e0207bc057064d005e00b80f68183005c06040d7802e035a039c01700e5018600b80608047005c011415f802e11620aec0171161008600b802082a7005c0e74129802e04a20a4c0171151051600b8b8e81ab005c06a4035802e00d20a0c017147104fe2e4877e8123185c1828090824b079c0324109802e11e426d822f021204940604109802e11e426d822f169204f408482bf063e0c5c456410d859a0432084c017169205cc5b0843907a60f1c0848023045a136209ec017169205d45b082c300c2136452483c7012a092a054c22b110a23b2028c0a9178e014424b413982720b0c5a4413989b6136423e8b06826b2d84145852f026904de1678bec826b10e426d817b086504ce3bd88d30f19049e00b8af0824724f40cb4121886e2db208ac2d5126628d2089c2d104a1044626a852f16c1043e11782ca80af015c45d410d84562d9c164853103822b445ab4109878a0f1c22c4101887e100207fc5390bde213a07dc2cd058903061f383e50069025e15685cd04c2025c2e740bd818202f422d40f9859a08ac12a40f7811207d2068c0bd01a20f4206fc52f09a900ee01d80df00e103d607e83d080bb0e3402e838a81e7)) (q (ReplayFast.packedGroup 6 0x224083c52309b504161b7883a81330b5c07740158a8611c4020860b17660b644958bef05e22abc08384e509c610240ac400f801e0264033801481ab111c0484081851e054a03fc12b026900de16782c7058a048c0b480d4801f0054242800f0a821544242800f001a094a00ac6d1002a1d540b087150037194c040401790fe223200ac0150f0e111c09040158da2006c35384250c8601fc0bf843b021a02640f381630566005c167816f0406043c01b801507be04fc0944015813218fc3bd81330646123c1f9897f08ea11cc082811f02ca16d400a416380361a9c086809903ce058a086c02700ff1c54006867d00361a9c04c885702f61dea00dc6d1021a006c33e807f0e7d0436168801b0e7e0a6455281e30522094410e862b0ea9006e3aa88eb0132043433e801b0ef606bc1ef8437034500de01b81f2821f0a7c087407b882a01ea0aec4e502b1003e00786ba81cb182c5f783a705b20a5c17782f1159e297c07281a102b9059e3a681670ebe0f04433875a82cf1d843f4875d0a8622bc2a8410b8e5a2b3c3724095804e1a143b081cb0bde02545b987a4812b078c36c877b012a0f041dd87ad0f2a005c08540958ef6219c3d1408181020252073c08101cd0576040888e82b30204199401581020052098c0810b3502de04080b6823302042fd407d96aa078c03e823c814f0efc4498b5509be078c0534093812608e411d88228127204411b88128037167400d858e8103024c04085c90c45024e04081710102024c20c862c8127020451d861c810708ac30282d304150206318808116a2183a040c6270c32020c30982470c5204340404083959e1e2c0f18b550cbd020632a80830852193a033c06702ce04dc049808080cf0464033841b026e04c40404137845602a40d981b909b104c603384210a7e28ec38b411985ca12fc264813702321fa42e4813082331e2c08c413785ca132425f819b0fd2172436d40d5845a0352098c78b0e49049e33f81cb0eb1048638a8bef0ea904462f5856c82172a943a14109887e11ac23381c30822065c080808b03b503ee120856481f30ae40c08a5681e305ac0fa812702ba06e426b40ef85de2a9414181e310de094204ac2d9155e0bc41438094819f031406740dd83361baa060c4a1055d029e30f821d145901fe05d8754801f02640078161004e01fc0db86ec80ff19b45aa84791666078c0f783050d2e01fc383801711161c342ff8708801f026406e84f30e2a2d5407881e303de11e434b800f0cda163c03f8709112e1c1a007cb5503d607c438a853b0aa211e400780a70e19003e31080c1001d03761728714813f06642b940998ea207ec3874095852e182c5f78acf14be0e9c0d0888e810b21e4237825680ff01f411f406383ce217a030c2310d1101763f08055908e0d44420404d85e6062a011c04d0d35005e03f8017021610e42ac8023039a06b2011c439002e24b42ac80550222073411785030242008a00bc109002e015621c892d00c6136c26c806102e614bc276802301aa10bc04a81ba809b06a439740178872021409b8561057a0afc2198b490a560f7c1f2805d04960e3c1e3830700aa0ca4026801680bb10e403f8085026e158415f843316920f9c1ef857d0262026402e8307002f027c00b81bf0846056204fc0df1691026604284390ac203bc1e3852c810b10e429281c7085e0214584824a810b149421c842f038e2c2429280dd00fe10e4563805c80ff10e4166819f039a01fc60180850522027c12c82510132089400b80d50a1d027e21c82cd00fe15846018085039a067c04f82250492075204fc2910a4e0b34042825501f60264474850a80ff155421c892d01f2067c0f280a1013e01fc15d863c83cb0a440cf83b3078a143203fc2cd169214cc03f80c0833f10e412d805281f310e416681cd049603e40f280d481cf151422483d7082616bc53388950aca15a40cf80e7073609b443b840e83ff1a2419a867c803f00cc00f81f283db08ec06c41d581aa092a086c16f04560432014c77300521a3c0e58bc90e6100a60f6874900521dcc0ea87c50d6e0a140ff87c1059e1ba44728bc305de0874169886c821b0434126402983da1d2433288ed005206ca0ffc1d50f8a07b43a4877311d61adc14281ff0c3e137c10f84ff0f3d087e0f6874903aa15b444c41ff843a1dcc0ea87c503da1d2447586b708f222da0eac0270f8207fc3d5843f043e1adc0ea87bb07be231c37441d58dd2087c35b80270f8207fc3d5843f0f2207b43a482cf03ce0aa408b87b3082e075210fc6e903da1d240d781e3159e1cc20ffc0270f821e440f68749083a0c3c0ff821f035d07fe47281fe82272a940f182ef16220a0c10e8112840b18cc30a8b7c83db1ba4552877305ae2c440f182050506087411a86b7022607b2102ca970ee501e62c681c300f107b634780bb0ee50796112825480c305d403041bd888e06f20eac44508d2070c46441cf9466136a0e0c42508a506f65b584d48137026c34a41bb8496294a0a2c1c1028905860b08792836f11e442c8aa4836b075411141b396ce14c447641a983ce1afa035c3ad00d5069e35588e30be10666182817983c6125a0bbc4171269035e18d8b3281371abc08e8668805312040b5812701ae026c014413f887e04bc02b8808825b191409440a381460e3a071c3e101c5) (q (ReplayFast.packedGroup 6 0x126372847703c62b3c3964013804e00f2005c03d00261ef400580270f71002e02487470ede0b5c01e800b0d660814372400b8092002c3a3404b8546147443a800e809300f400987bd004e1ee40d586b30dca079c085401380261ee459980130f720c6c3d28305001e01ec3d74013806200f4024801301421acc1828c010dc9004e0098bb90079004e1db84fd0026137c02540498092137c270804b968200a2024c03d011e13f2022c3bd001d010e187800e807f003437f4015802a039201ec03d0ede003c2108a3b0dfd00f601d800f0d16072c45187ae8077218400740318996003a016c8a1001d002e5d786e4800b133c0074003898a133c0144001805a000c018800b0aba000412c8157007e00ec47785390a6e1ea40058819109e23cc2448511000a20f201dc0030062002c2ae800104b20844075825112a208cc0a5814302ae012c007803f0ab614dc29c852511de20344168805103e025c41988e9170210c43f3822911ee21ca018c217000500060018157001e00fc00585370a72000401886b50d5e0c3c477884f107a07dc00285108063012c001814b0ab61574000857d0322055c01f803b00620114005882d008608d45c088248003000c0a58157009600fc2ad855d032e0154024800100761574001814b0096156c0cb803f007a055c02a81e70cd61b240c28b8111de010a000c00b0ff21fec11d800080ab003c29c86af01361ffc20a86b0809705440014043801620cc41682ed101900fe4778b5e800b14dc29c893e800714e4002800f0662000c2f7884506ba03fa001c331001e0014001812b023d000e58b8002807723bc40c40058a720cc42f787de8007000c00585108007003c002800b043614dc29c803b007e1f6400187dd10e20bf43ed83550fc100fe001803b0fba0d843f0403b800600ec01f883b0246212a01fc0030076041c29b8539000a002c0d28af680770764002803a807b14dc29c86e70f51001601e8004806314dc0188770807b012c01f800300b20154257884b10a600f4104881a807b13e413185370a7200f41b18841064624a41bd80430fed00f601e84f901ba098c29b85390d46079c3e187a70a7602c202ac003007e015202cc03f0fc101564a4800e809700fc005882e807f002c01f87d5000620ac1b7800e807f000c025803f09ee13ec42684af0006007c421403f8096000c29b8539001e048c1ae836f108620ec57b84af064624a402c884d06f61fd401f88168097000c29b85390fba13ec007812306aa1f643ed832312522bdc257837b0f8e01643f187cf007f098c02140058a46073a001c331007e001400585370a46003c001821b00ba0dec035805f070e1354257804b00aa3042035c36506d21f7a02fc7d906e220f202ec03f000a002c29b821b0006003c19885230a720c8c0f084af09a90156005835d01b220a411d88148093002c04987ef0fd608d43f6403f800a0cc43f0881b109e00fc007800b0a6e14e41b3835b106e20a4191838706f607b43f94045801e1084308403f8752003c586812a8077002c10d403183ce1b22002c00504121484291805911f612e4291806b09a90016007805d001e00c400287e10256047c1d485230a42082401d84b5068d00ee01f8147100e002c417882104be038402f815505f201c440788350afe0674189811910a20e7c42440058062003c29b836900060d9401d820909321f7c3e881470f96053c0aa87c90f9a00143eb828101a20ba2018c7d9108200c401dc5370a4614840018209096900c6007812b107a08240a388010016209c40e825f001e04ac41e805f01c2053c0aa82f90ffa202c418803b062615fc41f80311071007e1ae800e8017002c10c800f003e015401683b1161a1f641b287df0ab6048c28382750112181c1e780a301fa08343e8889b05ea2cdc24c8213029e051c3e787c903fa1f2c0248245020601143e94055841a002c29185210972015410c87da80ab00b429b801f0006141c005800f06aa08643ee401f8242002e005855b003e028c494805507160a4407a40558016156c00f80a312520e2c0458134805b148c26a401f8a6e14e41918133001d002e037800b001e14dc29c801f06460dec0168949070e03643fb402d8a6e14e4191837b0016003c1b7835d10860e1c06c87f2803f01bc08280548017003c29b85230a4214e4119800b003e08544388207113a0d1402e400b8466002c0168219021a2c5c09a87d9001e14e43f0836508461f7a09ac10d162e003c29c81338256108c08f412b86e2250208fc83d06d2213a086c219001e012c47f805d80ba041608282430fb504161a7835d0fb1012e3fb87f306ba1f1a016c219020a002c016800f00961f74083c84306ba212a082c00b005a003c10c8661009724a40078539084607a2016c55b0a6e14e43fa802d021a1fc2016c00f06c21fda005c107011608cc007855b0a6e14e408f800b005a012c05183230432048c08287d882470da41b087dc8097003c2ad85370a72210c1b0810d106d002e08f808b0016211c13780890ab6028c30386ab0fd20f3a005c11f0116003c2ad85370aba14e4425884701460c8c420836302660d7c3f0800b0096213a08fc00f065a047c037835d005a252208fc11f024308643f0411f8116003c2ad85370a720d3c1aa802d107604361c68322805b148c01684d48113) (ReplayFast.packedGroup 6 0x174167803b003a00240018017003204bc28c8447025e10fc215815b0072015c0e1888702010066097803b0356111c0d48108802f000c05c803b002e02a424781e70041005e048801d0076012c0cb400980060024304847d03790026014803b059e00640018009006e02441ec854316f6177414a8016801300bc0198483001100de01d80b9003204a424080370282233a01bc14d0371007604780490ada000c0e080c5034e01c400c82cf006e0074087822f01e100de0628085009215b400c82cf025a04a42978533013a00dc041807e818b01243f4856c818704cc16c813e817b1e2c07e403589c200a2004c009006902e602e81150006111c5f780fe809701741f4800307b2012c20d81d7177902a623785130379024604880b90051024604880970a8602a2048c05d023e04ac00180270076111c04888cd100502e623e8003088e135426f85650a8e0482054c003088e2fd2047c0490ada009c01d808f00420244024856d00060f6409e80d508de104c2cb81708123017400182cf023e200c14a851702720b1a047c04900420174001815b0ada009c01d808f023e200c22388ca811f1774001404b83ce012a010c0030042023c2b68048800705bc001408f888e008406e81590ae22efa010c12b0042056c2ee816e8043009c01d812b00060f640108159025615c45de4021888e04ac2b880908007033c01080b901860314063815f000500860678021000606041d980de8043033c05482cf021e038c01c8021029200d4165808f017a0512071c5ed000502a60718180814f03fc07e8123014e058202ec05d02de06ca02ec1b30152056c169805c800705bc067800281db11f40b980ed09a901be021803a808b03740228158808f07b40c483d107920c740ef803b0062011c1db8b1702e6074c0c681f3017a01ba0f9c95502e507b602383ad168107ae044806f817e01ba0c4c7e9008d03a60688b7f0191011e02380930636077c2c08093060a054c08a8027076e2dfc07a4047808e024c18d81610126077c0138581008e0c141db81a301622dfc34c4047808e0b6401480e90111011e31c809306420c640ef847b0b0211e40fc8149008d024e01480930075061e0ac8125083504f60de85430fd200a2045c449031a179a006c0c9039607b40f98187022e0624045800d088e2dcc2ee842b082204f4095400d801a01bc1c681eb16b507ce064805301a2220c0ac41f1979e00a20f6c0c90396056c0f6806b03df05a42b885ae83db03240b4818d0c0107ae0448570801f0d2c00741e986aa003a0f2c351001d07861ab800e83b70d9c00741d986d6003a0eac359001d073e1a7800e839b0d3400741bb86ca003a0d7c335001d063620b800e800710cc0014181886a000a0bac175000505be0b7800281c70f9400140cf8876000a05fc437000501fe21f807e810b12040714083817e033a029c05301ba06e426f81bf01060632029c581035e00ec0c0800f099602140ac81c700a604d44738132835f07340d781ba839b137c0dd41c789be06be27081ae837f04d40d0813e8377000c44f81688373063c0b441af968200a204cc09901d506b60a181cb0229033602a8171019a05aa0d5c15903ce106a0d4c3bb001d020e11582d310f600a42a1856709be2d5c2988082834b059c53280a28347219c007416d82da000a0d0c5a502d1030600a85a5020901660a9815510b60582026c1cb0099010616c85470082039414b80c10acd00ee01d8058812b00ec04a419f8076249a093c03b024d008e01d802280c300ec030409b8076026a0cec03b03fd00a601d8028833700ec46f41998076167a0cbc03b128d032e01d80ca81e700ec0794191807625620c5c03b11a9061601d8924830300ec30d417b807618ba0bbc03b0f4505ce01d87b482e300ec393416b80761d120b4c03b0dbd059601d873c82c700ec3ba416180761c620acc03b0da9055601d879882a700ec3ac415180761e820a7c03b0cfd051e01d8690828700ec334413f80761b2209ac03b0d8104ce01d86be825700ec36c412380761c12090c03b0e3d047e01d86ae823300ec35c411580761a82086c03b0e81042e01d869c820f00ec3a5410580761bda081c03b0e8503fe01d869a81fb00ec39940f5807619ea075c03b0cf1038601d86b081a300ec34a40c9807619aa058c03b0d11029601d8672814700ec342409780761eb2049c4c1001d023e2bd800281130f7c001407b814a000a023c54b008d01d63f4834480e313ac1e283b480df10bc001406b8192000a033c177001d01663d8877100b22ab202fc1151549017622385151119016616c872e80ab00ec3b340018002290a024c0011481011e0008534807f028c1d488a4807b05f4586400d8872000a005ca97046a18aa002c2d70225000e01e80050006009c005876902e21ca2005c06700050016001800b000a1edc023800b0e561db407286e28017002c001800509921ca4370801b0ed10016002803f0d8d001600680050e550036024800d0dc5012616c8581001a28f43494005800a002e1728002800b0014001c10b001e012400187b90f7a132c00580850f350126005879b00061ee418681e3007a0124168829104b2022c1dd838280931b94005879b00061ee435981e70546146c2478013861a003a001c0130f7a002c3cd800f077a0124014800300e9)))) (q (q (ReplayFast.packedGroup 6 0x111c007803b03ce049419582a30376301200fc0e1024a072c2f381d908d5006600b81370032007c01f803905ae03aa01fc2d702d500e6045801f8056111c0078055145e02ca00cc137002e00b4015801905e2007c0208077016100ae002802b026e00b4044843d007600e401e88c701c100f60c685ae807300ec002843d002e02240158137005a231c0d6402d802e032409f808b02d100ae0df80170056067c0b2816b008200b2015c18b002e00ac2a2805514ca02c2015c05b02b60ae200fc2f1006e010200ec1370032007c00e81c7113d007605d816a8033015407a819502c9005e0048005087a005c015801d003200e41a2803d007d00e622381c10012003c0c582e313f500660f580190766034a00ec0170012001400e801909d6034a00ec009002e00ac03a800f0382111c3f48093143d005e002843d05a20284000856d010224ec03f400f802e010c0078009003a00ec06080b50245005e021800f00720b4400e8005087e005c02a4043801e00240b5818b155900e601d801d0072079c03281cf065500e60078009022a042c2d280e0803b003c00481be802b079c2b2842b0a3e137c23782a709ba060c027400f803a04dc0078053002a03d40a98165006b0a640028055054a065408b80bf01120ff42088038802b00740298137006a007402980bb003a014c09b803b002a041201bc0f905e1007e09b8034803b003c01d8005008e007c028801d00aa03d40b18153027e04940f3804300da13dc44f401d803a051c01b80c8803b00ec06180630039014602e8047808e001402880550a8a19242b4844303d5014601d800514ca02c432480bf0112231c0644047822a29940a1400f80ae003c023805f000a014402a8a3d02e5017e00280e100a31514324807b0ad1011e02b801f807601443f48029012606bc5bc81e702d1003e02b801f008e003c02e803b1802030a028c11501c2022c0a14047803e015c02881cd008e073401d81f108220014595887b00e608bc0c54051803e015c01d8051024a017608a82d901fd0146064846d027d011e01d84910336071c27e401f80ae0cb401d8031003e073c02380dd03360caa023c093008e08341274047800a024c2748051049e14340e08447008e084446d4057826e015c0ea81e903162ab402a846d0161016e00288c300d5015e09b818b00ae00a4002805d04660dec02d805f11a207940f080d9126e27cc05689fe80bf10f40ab814b041d016e119843d06f60804108820d0412234402d80ab03c203640a089ff00d224da02ec13705c5015e09b81af019a0672028c17d003101360d180610705011601d81e703560114074404b817e02240f586370c7901260d18154808702fc04488c48043035c0024019887a022431e81ea801b068c0b9400b88920382002c005001a037400c800b000a00340cc8a57026e041a00cc005001a037400c803b000a00340058119028e215c04b4019801600340028147012e163c005800d000a066404f8096801b00640108115001a002c07a81670cc6215c2c7830500b90086006800b0032064452b813702c90066005800d0042006409b80488033002c010800d0032163c025814280430064005800d03c600845ba803b03ce026c1f880e0804300340058137004200d607980988043003400c811d0ae60c1424b806e8033006400580a3026e217408f40198032040a006c13f001600342218bef026500660b3800b014602ec095401785ae01e2005c0030316001400c800b0086005c01a802101f900d600c800b03161824026401782c6048c2a38017006a159a021c18b000a0064005804302c6048c2a3804d8ace137c2708b1101b600a2021c18b0032044c005402180be046200cc00b000a041c0b2801b0209002e00580030269005e2a381928017014c09f8133000a037416a8a3d01a1001601080050016005c0d08134801703240e581ee800b0084021800500320a64552804d0016047a026caa50532013452e800b03ad013600580e080870084021801700ae040a021c0210032010c33180b1036a2972021c04d02ed00160108137000a010c03e810503162fbc3058bb31256039455782f1089a046c0ae4043800a01440104005826e00840818185000a0692010c167003201541eb85a08033006401081150106059a010c019027e0c14010801702ca01c455240218032059c0c883f100a900661828019002e010c081812b000a047c0818021012a125a021c0190086009c01d40838b0201ba038c1e303ce125c01d405780fa05aa00cc01900ae01c40d6864d01c101c6038804b809602c403ec85b01cd01c6064800d0396110c2ba846880bb05e401d40578146022c0bb4019826e014c00c81030176028a00cc13700a6014400c83f102d501460298a57023a0b5c07980ee809b216c090404b823a0132024caa500320aa2020c1cb01d500fe1c5803f079100e60d48894806f029400d80f48067004c5e7402f827e030c461800c803b007401d80bd02310076017801d028d00be23c816302a204640bf808d00a2125406583c910ca2dfc0ed846c80432ebc01d401d800606dc083401981d60474081400780aa05cc51e80e08007002423c8003000e048c2a381bc800f000c0038091002e0f6400c80fd0082037200cc00908f202e4142807c802f009c0044007800e0024013856c8013) (ReplayFast.packedGroup 4 0x14223800f179e122c5b780291752045c3f4841101da03dc00e401f8026002c223803b0916144c2b44013802a04dc0058017000200ec009815500ee043200ac0170016111c000803b030e004c2488bef0045002e00b803b001604dc0048187002300ec009801703520132005c011000a022405f803b001604d4463810a801700440028089002a0744182800a8033005c01d815903562a92005c017000200ec5e7848b092200a428987e905ae15a4065819b0a02002a00ac017000200ec0c380130066122c24880290a261fa416b8569008a002a008c019002a005c002808903a202fc01281eb002213ac31e401980a6000400b803b002a1fa40148033029e02ec0864015802e00ec00280cb009200cc02580288003005409b8165027e000407a8017006a054a000c00500aa112400b8153002a0b4421f813702ca04fc0c784df14ae045c0848001076e044200ac03b022a00540048165175e04fa00ac03b002e054c07a811500aa063c26f8015076e0efc0b1813f03ce1e3c036401581ea045409f8055089211ac0e2817b0392063c2a2856904da02341c083a1016e174c09885c116fe0c241c483db032a005414b82de802f003c015801700aa28bc05740178032005c00f80b10072050a00fc019005a00ac223803b0116007a01cc02d0056)) (q (ReplayFast.packedGroup 3 0xc05f8089001605b40c0400b800a000400180bf011206c4003c0870301000e0038009088e000c00581550162072c0d4846a8017001c001800900ce0052004c0210001001e000800702d6151422880fa800f000416b807702d2001c01b802701610006007801700022ab40aa4001802200240058093007600c4000801303521fa40064013802e006408640018002005c02c40018012003c000805300ce044c0b54011802204dc03380cd0161003e009800f0012005c0aa8015824e00f2009c013001e00240084013826e003e007800100ce00fa007c001002e0b5c086400b802a04dc000801f007e00ec005801300a6) (q (ReplayFast.packedGroup 2 0x160400040038002000c002802102a50016001806700a9000e004800302d2019c0ac40038006002c0068001000a02fc4988089000e14145aa81b103ba05d409d845b00d50036000811716ea0aa2005c0090196002400580010c1200bc006801b014d002e0008b55000a000c044800100160c640e8400b800a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18702 : (runProg 6 (evenMask 217) (s18702,get4 s18702 0) p18702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h92 h100 h101 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u53 := (R u117 Z2719 117)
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
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s18702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6202,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),(R Z7797 u101 101),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2188,Z3825⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6749,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1175 71),(R u121 (R u117 Z2550 117) 121),(R Z5012 u107 107)⟩,⟨⟨Z387,Z6884,Z387,Z387⟩,(R u65 Z1695 65),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z5437 u91 91) u96 96)⟩,⟨⟨Z653,Z7313,Z653,Z653⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3352,(R (R Z5677 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z6442 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u53 53),(R Z7832 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u48 Z2259 48),(R (R Z4324 u91 91) u100 100)⟩,⟨⟨Z293,(R Z6787 u101 101),Z293,Z293⟩,(R u121 Z1280 121),Z2626,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R Z461 u12 12),Z6910,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1758,(R u121 Z2949 121),(R (R Z5475 u91 91) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z7459 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1993 7),Z3415,(R Z5750 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6622 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R u126 Z2394 126),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u71 Z322 71),Z6831,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1484,Z2669,(R (R Z5338 u90 90) u124 124)⟩,⟨⟨(R u76 Z579 76),(R Z7020 u116 116),(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R Z1813 u100 100) u107 107),(R u57 Z3022 57),(R Z5540 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z7612 u101 101),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u48 Z2047 48),Z3505,(R Z5855 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1137 7),(R u48 Z2461 48),(R Z4688 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z6863 u101 101),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1600 u91 91) u96 96),(R u63 Z2830 63),(R Z5391 u90 90)⟩,⟨⟨Z620,(R Z7168 u116 116),Z620,Z620⟩,Z1830,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z5615 u96 96) u124 124)⟩,⟨⟨(R u65 Z856 65),Z7698,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2117 121),Z3647,(R Z6022 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6234,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z7806 u101 101) u116 116),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2202,Z3955⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1203 u20 20),Z2576,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u1 Z398 1),Z6888,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1718,Z2924,(R (R Z5444 u91 91) u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z7377 u101 101),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1965,Z3359,(R Z5693 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,(R Z7849 u116 116),Z1054,Z1054⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4415 u124 124)⟩,⟨⟨Z298,Z6792,Z298,Z298⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2655,(R Z5259 u107 107)⟩,⟨⟨Z473,Z6939,Z473,Z473⟩,(R Z1762 u100 100),(R u121 Z2955 121),(R Z5482 u91 91)⟩,⟨⟨(R u7 Z722 7),Z7470,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2010 71),Z3427,(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6666 u101 101) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1108,(R u63 (R u48 Z2407 48) 63),(R Z4590 u107 107)⟩,⟨⟨(R u71 Z327 71),(R Z6837 u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1497 u125 125),Z2677,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R Z7032 u116 116),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,(R Z1817 u107 107),(R u57 Z3032 57),(R Z5579 u124 124)⟩,⟨⟨(R u48 Z773 48),Z7617,(R u48 Z773 48),(R u48 Z773 48)⟩,(R (R Z2077 u100 100) u112 112),Z3521,Z5958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6728,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z344 7),(R Z6867 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R u117 Z2852 117),(R (R Z5410 u90 90) u124 124)⟩,⟨⟨Z628,(R Z7200 u116 116),Z628,Z628⟩,Z1834,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5626 u96 96)⟩,⟨⟨(R u84 Z891 84),Z7714,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2136,Z3663,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6354,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z7817 u116 116),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2242,(R Z4246 u124 124)⟩,⟨⟨Z269,Z6772,Z269,Z269⟩,(R u84 Z1221 84),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5054 u124 124)⟩,⟨⟨(R u65 Z430 65),Z6893,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1729,(R (R Z2930 u116 116) u118 118),(R (R Z5449 u91 91) u100 100)⟩,⟨⟨Z701,(R Z7409 u116 116),Z701,Z701⟩,(R Z1976 u118 118),Z3382,(R (R Z5700 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6570,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1070,(R Z2344 u125 125),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u7 Z314 7),(R Z6804 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1364 u28 28) u155 155),Z2659,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R Z491 u90 90),(R Z6969 u116 116),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1768,(R u121 Z2962 121),(R (R Z5501 u91 91) u124 124)⟩,⟨⟨(R u71 Z736 71),Z7547,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2022 71),Z3443,(R (R Z5805 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6702 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1124 u118 118),(R u63 Z2413 63),Z4626⟩,⟨⟨(R u71 Z331 71),(R Z6854 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1546 126),(R Z2689 u20 20),(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z7126 u116 116),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,Z1822,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5592 u96 96) u100 100)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z7625 u116 116),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R (R Z2081 u100 100) u112 112),Z3550,Z5978⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6732,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u71 Z1161 71),(R u57 Z2509 57),(R Z4963 u91 91)⟩,⟨⟨(R u71 Z364 71),Z6874,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2876 u127 127),(R (R Z5422 u91 91) u107 107)⟩,⟨⟨Z637,Z7273,Z637,Z637⟩,Z1838,Z3318,(R (R Z5641 u96 96) u124 124)⟩,⟨⟨(R u84 Z906 84),Z7769,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3691,Z6070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6386,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z7825 u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u48 Z2248 48),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z289,Z6782,Z289,Z289⟩,(R u57 Z1242 57),Z2613,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨Z446,Z6897,Z446,Z446⟩,Z1746,(R u57 Z2945 57),(R (R Z5462 u91 91) u124 124)⟩,⟨⟨Z705,(R Z7432 u116 116),Z705,Z705⟩,(R u7 Z1986 7),Z3388,(R (R Z5723 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6606 u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1082,(R u126 Z2382 126),(R Z4492 u100 100)⟩,⟨⟨(R u71 Z318 71),Z6814,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z2663 u116 116),(R Z5310 u124 124)⟩,⟨⟨Z519,Z7009,Z519,Z519⟩,Z1788,(R u126 (R u121 Z2997 121) 126),(R Z5515 u96 96)⟩,⟨⟨(R u71 Z745 71),Z7571,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u48 Z2035 48),Z3498,(R Z5826 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6715,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1128 u118 118),(R (R Z2451 u112 112) u127 127),Z4676⟩,⟨⟨(R u7 Z335 7),Z6859,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u63 Z1560 63),(R (R (R u117 (R Z2769 u101 101) 117) u118 118) u125 125),(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R u76 Z594 76),Z7154,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1826,(R u126 Z3203 126),(R (R Z5606 u96 96) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z7667 u101 101),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2089 57),Z3633,Z5998⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z6742 u101 101),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u71 Z1169 71),(R u121 (R u117 Z2538 117) 121),(R Z4977 u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z6879 u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u1 Z1666 1),Z2888,(R (R (R Z5431 u91 91) u96 96) u100 100)⟩,⟨⟨Z647,(R Z7288 u116 116),Z647,Z647⟩,(R Z1897 u53 53),Z3323,(R (R Z5663 u100 100) u107 107)⟩,⟨⟨(R Z938 u20 20),Z7778,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2177,Z3799,Z6114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z7799,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2194,Z3854⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z6756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1182,(R u121 (R u117 Z2551 117) 121),Z5018⟩,⟨⟨(R u1 Z389 1),Z6885,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1706 u101 101),Z2912,(R (R Z5438 u91 91) u96 96)⟩,⟨⟨Z657,Z7325,Z657,Z657⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3353,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6450,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),(R (R Z7835 u101 101) u116 116),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),(R (R Z4335 u91 91) u107 107)⟩,⟨⟨Z294,Z6788,Z294,Z294⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2632,(R Z5247 u100 100)⟩,⟨⟨(R Z462 u12 12),(R Z6915 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1759 u100 100),(R u121 Z2951 121),(R (R Z5476 u91 91) u107 107)⟩,⟨⟨(R u7 Z716 7),Z7461,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1995 7),Z3422,(R (R Z5759 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6634,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1104,Z2401,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u71 Z324 71),Z6832,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1487,Z2671,(R (R Z5341 u90 90) u96 96)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z7021,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,(R Z1814 u100 100),(R u63 (R u57 Z3029 57) 63),(R Z5549 u124 124)⟩,⟨⟨Z758,Z7613,Z758,Z758⟩,Z2053,Z3506,(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6725 u101 101),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),(R u48 Z2463 48),(R Z4702 u124 124)⟩,⟨⟨(R u7 Z341 7),Z6864,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u63 Z2842 63),(R Z5394 u90 90)⟩,⟨⟨Z621,(R Z7172 u116 116),Z621,Z621⟩,Z1831,(R u63 Z3231 63),(R (R Z5619 u96 96) u107 107)⟩,⟨⟨Z864,Z7705,Z864,Z864⟩,(R u121 Z2119 121),Z3649,Z6026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6318,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),Z7808,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2207,(R Z4086 u107 107)⟩,⟨⟨Z247,Z6760,Z247,Z247⟩,(R Z1205 u20 20),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5034 u124 124)⟩,⟨⟨(R u65 Z424 65),Z6889,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1723,(R (R Z2926 u116 116) u118 118),(R (R (R Z5445 u91 91) u100 100) u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z7378,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R (R Z1971 u101 101) u118 118),Z3372,(R Z5695 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6514,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z7851 u116 116),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R u7 Z304 7),Z6798,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1355,Z2656,(R Z5266 u124 124)⟩,⟨⟨(R u76 Z479 76),(R Z6944 u116 116),(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1764 u100 100),(R u121 Z2956 121),(R Z5485 u91 91)⟩,⟨⟨(R u7 Z723 7),(R Z7472 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2012 71),Z3428,(R Z5781 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6682 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1110,(R u48 Z2408 48),(R Z4602 u107 107)⟩,⟨⟨(R u71 Z328 71),Z6848,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1498 u125 125),Z2678,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R Z7034 u116 116),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,Z1819,(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R Z5584 u124 124)⟩,⟨⟨(R u48 Z774 48),(R Z7618 u101 101),(R u48 Z774 48),(R u48 Z774 48)⟩,(R (R Z2078 u100 100) u112 112),Z3545,Z5962⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6729 u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z6869 u101 101),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1605 u91 91) u127 127),(R u117 Z2854 117),(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z631,Z7220,Z631,Z631⟩,Z1835,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5627 u96 96)⟩,⟨⟨(R u84 Z894 84),(R Z7716 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2140,Z3668,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6358,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z7819 u101 101),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u48 Z2243 48),(R Z4247 u124 124)⟩,⟨⟨Z270,Z6774,Z270,Z270⟩,(R Z1232 u96 96),(R (R Z2607 u116 116) u118 118),(R Z5200 u90 90)⟩,⟨⟨(R u65 Z431 65),Z6894,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1735,(R u57 Z2939 57),(R (R Z5451 u91 91) u100 100)⟩,⟨⟨Z702,Z7416,Z702,Z702⟩,Z1977,Z3384,(R (R Z5705 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6586,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R (R Z2345 u101 101) u125 125),(R Z4474 u100 100)⟩,⟨⟨(R u7 Z315 7),Z6810,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1447,(R Z2660 u116 116),(R Z5290 u124 124)⟩,⟨⟨Z512,Z6975,Z512,Z512⟩,Z1770,(R u121 Z2963 121),(R (R Z5506 u91 91) u124 124)⟩,⟨⟨(R u71 Z739 71),Z7548,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2023 71),Z3445,(R (R Z5809 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6710 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1125 u118 118),(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z4642 u124 124)⟩,⟨⟨(R u71 Z332 71),Z6856,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1553,(R Z2691 u20 20),(R (R Z5364 u90 90) u107 107)⟩,⟨⟨(R u76 Z590 76),Z7145,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1823,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5593 u96 96) u100 100)⟩,⟨⟨Z811,(R Z7628 u116 116),Z811,Z811⟩,(R (R Z2082 u100 100) u112 112),Z3610,Z5982⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6735,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1163 71),(R u57 Z2515 57),(R (R Z4964 u91 91) u124 124)⟩,⟨⟨(R u71 Z365 71),Z6875,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2878,(R Z5425 u91 91)⟩,⟨⟨Z641,Z7274,Z641,Z641⟩,Z1893,Z3319,(R (R Z5645 u96 96) u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z7774 u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3696,Z6074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6394 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z7828 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2250,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨Z290,Z6784,Z290,Z290⟩,(R u57 Z1245 57),Z2619,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨Z450,Z6898,Z450,Z450⟩,Z1755,(R u57 Z2946 57),(R Z5467 u91 91)⟩,⟨⟨(R u7 Z707 7),Z7437,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1987 7),Z3390,(R Z5730 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6610,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1088,(R u126 Z2384 126),(R Z4496 u100 100)⟩,⟨⟨(R u71 Z319 71),(R Z6816 u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z2664 u116 116),(R (R (R Z5315 u90 90) u91 91) u100 100)⟩,⟨⟨(R u76 Z520 76),(R Z7016 u101 101),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1790,(R u63 (R u57 Z3019 57) 63),(R Z5516 u96 96)⟩,⟨⟨(R u71 Z746 71),Z7605,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u48 Z2041 48),Z3500,(R Z5830 u124 124)⟩⟩,⟨⟨⟨Z87,Z6716,Z87,Z87⟩,Z1129,(R (R (R Z2452 u107 107) u112 112) u127 127),Z4684⟩,⟨⟨(R u7 Z336 7),Z6860,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u63 Z1563 63),(R (R (R u117 (R Z2770 u101 101) 117) u118 118) u125 125),(R (R Z5385 u90 90) u107 107)⟩,⟨⟨Z599,(R Z7156 u116 116),Z599,Z599⟩,Z1827,(R u126 Z3205 126),(R (R Z5608 u96 96) u107 107)⟩,⟨⟨(R u65 Z840 65),Z7668,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2095 57),Z3642,Z6002⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z6743,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u71 Z1171 71),(R u121 Z2542 121),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u71 Z369 71),Z6880,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u1 Z1672 1),Z2897,(R (R Z5432 u91 91) u96 96)⟩,⟨⟨Z649,Z7300,Z649,Z649⟩,Z1924,Z3325,(R (R Z5670 u100 100) u124 124)⟩,⟨⟨(R Z940 u20 20),Z7779,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2183,Z3818,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6218,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u91 91),(R Z7801 u116 116),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2196,Z3866⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6757,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1197,Z2560,(R Z5019 u124 124)⟩,⟨⟨(R u1 Z392 1),Z6886,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1712,Z2913,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨⟨Z663,Z7336,Z663,Z663⟩,Z1961,Z3355,(R Z5682 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6478,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R (R Z7838 u101 101) u116 116),Z1051,Z1051⟩,Z2295,(R Z4350 u91 91)⟩,⟨⟨Z295,Z6790,Z295,Z295⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2651,(R Z5253 u100 100)⟩,⟨⟨(R u76 Z467 76),Z6925,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1760 u100 100),(R u121 Z2952 121),(R (R Z5478 u91 91) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z7466 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1996 7),Z3424,(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6638,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1105,(R u48 Z2402 48),(R Z4554 u107 107)⟩,⟨⟨(R u71 Z325 71),Z6834,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1495 u125 125),Z2672,(R (R (R Z5343 u90 90) u96 96) u107 107)⟩,⟨⟨(R u76 Z581 76),Z7028,(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R Z1815 u100 100) u107 107),(R u63 (R u57 Z3030 57) 63),(R (R Z5557 u107 107) u124 124)⟩,⟨⟨(R u48 Z762 48),Z7614,(R u48 Z762 48),(R u48 Z762 48)⟩,Z2059,Z3517,(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),(R u48 Z2472 48),(R Z4704 u124 124)⟩,⟨⟨(R u7 Z342 7),Z6865,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R u63 Z2843 63),(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z624,Z7181,Z624,Z624⟩,Z1832,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z5622 u96 96) u107 107)⟩,⟨⟨Z873,(R Z7710 u116 116),Z873,Z873⟩,(R u121 Z2126 121),Z3651,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6334,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z7810 u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R Z2210 u171 171),Z4098⟩,⟨⟨Z267,(R Z6762 u116 116),Z267,Z267⟩,(R Z1207 u20 20),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5045 u124 124)⟩,⟨⟨(R u65 Z427 65),Z6890,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1724,(R (R Z2927 u116 116) u118 118),(R (R Z5446 u91 91) u100 100)⟩,⟨⟨Z680,(R Z7381 u116 116),Z680,Z680⟩,(R (R Z1974 u101 101) u118 118),Z3373,(R (R Z5696 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6518,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u117 Z1064 117),Z2334,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u7 Z305 7),Z6799,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1358,Z2657,(R Z5268 u107 107)⟩,⟨⟨(R u76 Z481 76),Z6954,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1765,(R u121 Z2957 121),(R (R Z5486 u91 91) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7481 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2013 71),Z3430,(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6686,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1114,(R u63 (R u48 Z2409 48) 63),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u71 Z329 71),Z6849,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u126 Z1535 126),Z2680,(R (R Z5358 u90 90) u100 100)⟩,⟨⟨(R u76 Z587 76),(R Z7051 u116 116),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1820,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5588 u96 96) u100 100)⟩,⟨⟨(R u76 Z785 76),(R (R Z7621 u101 101) u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z2079 u100 100),Z3546,Z5970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6730,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R u71 Z362 71),(R Z6870 u101 101),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1614,(R u117 Z2855 117),(R (R Z5419 u91 91) u100 100)⟩,⟨⟨Z632,Z7265,Z632,Z632⟩,Z1836,(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127),(R Z5629 u96 96)⟩,⟨⟨(R u84 Z902 84),(R Z7725 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2145,Z3670,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R (R Z7821 u101 101) u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2244,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z286,Z6780,Z286,Z286⟩,Z1235,(R (R Z2608 u116 116) u118 118),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z436,(R Z6895 u101 101),Z436,Z436⟩,Z1743,(R u57 Z2940 57),(R (R (R Z5452 u91 91) u100 100) u124 124)⟩,⟨⟨Z703,(R Z7421 u116 116),Z703,Z703⟩,(R u7 Z1981 7),Z3385,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6594 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1077,(R (R Z2346 u101 101) u125 125),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u7 Z316 7),Z6811,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1461,(R Z2661 u116 116),(R Z5301 u124 124)⟩,⟨⟨(R Z514 u12 12),Z6985,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1773,(R (R u121 Z2964 121) u125 125),(R (R Z5509 u96 96) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z7550 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2024 u101 101),Z3446,(R (R Z5814 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6713,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1126 u118 118),(R (R Z2449 u107 107) u112 112),(R Z4643 u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z6857 u101 101),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1554,(R (R (R u117 (R Z2766 u101 101) 117) u118 118) u125 125),(R (R Z5371 u90 90) u124 124)⟩,⟨⟨(R u92 (R u76 Z591 76) 92),(R Z7150 u116 116),(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,Z1824,(R u126 Z3200 126),(R (R (R Z5596 u96 96) u100 100) u124 124)⟩,⟨⟨(R u1 Z814 1),Z7636,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2083,Z3613,Z5986⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6740,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1165 71),(R u57 Z2516 57),(R Z4967 u100 100)⟩,⟨⟨(R u71 Z366 71),(R Z6876 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1659,Z2884,(R Z5426 u91 91)⟩,⟨⟨Z644,(R Z7276 u116 116),Z644,Z644⟩,(R Z1894 u53 53),Z3321,(R (R Z5650 u96 96) u124 124)⟩,⟨⟨Z928,(R Z7776 u101 101),Z928,Z928⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3756,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z7829,Z1023,Z1023⟩,(R u48 Z2253 48),(R (R Z4319 u91 91) u96 96)⟩,⟨⟨Z291,Z6785,Z291,Z291⟩,(R u57 Z1248 57),Z2620,(R Z5233 u124 124)⟩,⟨⟨Z459,(R Z6899 u116 116),Z459,Z459⟩,Z1756,(R u57 Z2947 57),(R Z5470 u91 91)⟩,⟨⟨(R u7 Z710 7),(R Z7442 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1990 7),Z3412,(R Z5741 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6614,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R u126 Z2391 126),(R Z4504 u100 100)⟩,⟨⟨(R u71 Z320 71),Z6822,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1478,Z2667,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z7017,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1791,(R u57 Z3020 57),(R (R Z5519 u96 96) u124 124)⟩,⟨⟨(R u71 Z748 71),Z7607,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2042,Z3501,(R Z5835 u124 124)⟩⟩,⟨⟨⟨Z88,Z6718,Z88,Z88⟩,(R u7 Z1132 7),(R (R Z2453 u107 107) u127 127),(R Z4686 u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z6861 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u63 Z1566 63),(R (R u117 (R Z2771 u101 101) 117) u125 125),(R (R Z5387 u90 90) u107 107)⟩,⟨⟨Z609,(R (R Z7161 u101 101) u116 116),Z609,Z609⟩,Z1828,(R u126 Z3206 126),(R Z5612 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z7671 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2097 57),Z3644,Z6010⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6744,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1172 71),(R u121 (R u117 Z2544 117) 121),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z6881 u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1689 65),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z5434 u91 91) u96 96) u107 107)⟩,⟨⟨Z651,(R Z7305 u116 116),Z651,Z651⟩,Z1925,Z3326,(R (R Z5672 u100 100) u107 107)⟩,⟨⟨(R Z942 u20 20),(R Z7780 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2185,Z3823,Z6138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6226 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),Z7802,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2198,Z3868⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6758 u101 101),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1202,Z2564,(R Z5023 u107 107)⟩,⟨⟨(R u1 Z396 1),Z6887,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1713,Z2914,(R (R Z5443 u91 91) u100 100)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z7370,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1963,Z3357,(R (R Z5685 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6502,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R Z7844 u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2310,(R (R Z4363 u91 91) u124 124)⟩,⟨⟨Z296,(R Z6791 u116 116),Z296,Z296⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2652,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u76 Z470 76),Z6935,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1761 u100 100),(R u121 Z2953 121),(R (R (R Z5479 u91 91) u107 107) u124 124)⟩,⟨⟨(R u7 Z720 7),Z7469,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1997 7),Z3425,Z5776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6646 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1107,(R u63 (R u48 Z2404 48) 63),Z4579⟩,⟨⟨(R u71 Z326 71),Z6835,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1496 u125 125),Z2674,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z7029 u116 116),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,(R (R Z1816 u100 100) u107 107),(R u63 (R u57 Z3031 57) 63),(R Z5564 u124 124)⟩,⟨⟨(R u48 Z768 48),(R Z7616 u116 116),(R u48 Z768 48),(R u48 Z768 48)⟩,Z2072,Z3519,Z5954⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6727,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z4934⟩,⟨⟨(R u7 Z343 7),Z6866,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1603 u96 96) u127 127),(R Z2848 u53 53),(R (R Z5406 u90 90) u124 124)⟩,⟨⟨Z625,Z7195,Z625,Z625⟩,Z1833,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R Z5623 u96 96) u107 107) u124 124)⟩,⟨⟨Z882,Z7713,Z882,Z882⟩,(R u121 Z2128 121),Z3661,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6342 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R Z7813 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2212 u171 171),(R Z4115 u124 124)⟩,⟨⟨Z268,Z6764,Z268,Z268⟩,Z1212,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5049 u124 124)⟩,⟨⟨(R u65 Z428 65),Z6892,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1726,(R Z2928 u118 118),(R (R Z5448 u91 91) u100 100)⟩,⟨⟨Z681,Z7404,Z681,Z681⟩,(R (R Z1975 u101 101) u118 118),Z3375,(R Z5699 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6526 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1067 117),(R (R Z2342 u101 101) u125 125),(R (R Z4461 u96 96) u124 124)⟩,⟨⟨(R u7 Z306 7),Z6801,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1363 u28 28) u155 155),Z2658,(R Z5275 u124 124)⟩,⟨⟨Z484,Z6964,Z484,Z484⟩,Z1767,(R u121 Z2961 121),(R (R Z5497 u91 91) u124 124)⟩,⟨⟨(R u71 Z733 71),Z7494,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2021 71),Z3441,(R (R Z5794 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6694 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1119,(R u63 (R u48 Z2411 48) 63),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u71 Z330 71),Z6851,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1536 126),Z2683,(R (R Z5360 u90 90) u100 100)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z7105 u116 116),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,Z1821,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R Z5589 u96 96) u100 100) u107 107)⟩,⟨⟨(R u76 Z795 76),Z7624,(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z2080 u112 112),Z3547,Z5974⟩⟩,⟨⟨⟨Z141,Z6731,Z141,Z141⟩,(R u71 Z1158 71),Z2507,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R u71 Z363 71),(R (R Z6872 u101 101) u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u117 Z2863 117),(R Z5420 u91 91)⟩,⟨⟨Z635,(R Z7270 u116 116),Z635,Z635⟩,Z1837,Z3317,(R (R Z5630 u96 96) u124 124)⟩,⟨⟨(R u84 Z903 84),(R Z7728 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3689,Z6058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z7823,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u48 Z2247 48),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z288,Z6781,Z288,Z288⟩,(R u57 Z1239 57),(R (R Z2612 u116 116) u118 118),(R (R Z5210 u91 91) u100 100)⟩,⟨⟨Z440,Z6896,Z440,Z440⟩,Z1744,(R u57 Z2941 57),(R (R Z5455 u91 91) u107 107)⟩,⟨⟨Z704,Z7427,Z704,Z704⟩,(R u7 Z1984 7),Z3386,(R Z5722 u107 107)⟩⟩,⟨⟨⟨Z35,Z6602,Z35,Z35⟩,Z1079,(R u126 Z2380 126),(R Z4482 u100 100)⟩,⟨⟨(R u7 Z317 7),Z6813,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z2662 u116 116),(R Z5305 u124 124)⟩,⟨⟨(R Z515 u12 12),(R Z7007 u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1787,(R u126 (R u121 Z2996 121) 126),(R Z5510 u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z7559 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2030,Z3449,Z5825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6714,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1127 u118 118),(R (R (R Z2450 u107 107) u112 112) u127 127),Z4674⟩,⟨⟨Z334,Z6858,Z334,Z334⟩,(R u63 Z1557 63),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5373 u90 90) u107 107)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z7153,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,Z1825,(R u126 Z3202 126),(R (R Z5599 u96 96) u107 107)⟩,⟨⟨(R u1 Z817 1),Z7660,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2086 57),Z3632,Z5994⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6741,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u71 Z1167 71),(R u121 Z2535 121),Z4976⟩,⟨⟨(R u71 Z367 71),Z6878,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u1 Z1663 1),Z2885,(R (R Z5429 u91 91) u124 124)⟩,⟨⟨Z646,(R Z7285 u116 116),Z646,Z646⟩,(R Z1895 u53 53),Z3322,(R (R Z5661 u100 100) u124 124)⟩,⟨⟨Z935,Z7777,Z935,Z935⟩,Z2164,Z3795,(R Z6094 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z7830 u116 116),Z1044,Z1044⟩,(R u48 Z2254 48),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z292,Z6786,Z292,Z292⟩,(R u121 Z1279 121),Z2623,(R Z5242 u96 96)⟩,⟨⟨Z460,Z6900,Z460,Z460⟩,Z1757,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u7 Z713 7),Z7454,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1992 7),Z3413,(R Z5745 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6618,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u126 Z2393 126),(R (R Z4505 u100 100) u124 124)⟩,⟨⟨(R u71 Z321 71),Z6824,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1481,Z2668,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩,⟨⟨(R u92 (R u76 Z578 76) 92),Z7018,(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,Z1803,(R u57 Z3021 57),(R (R Z5530 u100 100) u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z7610 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u48 Z2044 48),Z3503,Z5854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6720,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1135 7),(R u48 Z2459 48),(R Z4687 u124 124)⟩,⟨⟨(R u7 Z339 7),Z6862,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1574,Z2825,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨⟨Z615,(R Z7165 u116 116),Z615,Z615⟩,Z1829,(R u126 Z3209 126),(R Z5614 u96 96)⟩,⟨⟨(R u65 Z849 65),Z7672,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2115 121),Z3645,Z6014⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6746 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1174 71),(R u121 Z2548 121),(R Z5010 u124 124)⟩,⟨⟨Z386,(R Z6883 u116 116),Z386,Z386⟩,(R u65 Z1694 65),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5435 u91 91) u96 96)⟩,⟨⟨Z652,Z7312,Z652,Z652⟩,Z1928,Z3351,(R (R Z5674 u100 100) u107 107)⟩,⟨⟨Z943,(R Z7789 u116 116),Z943,Z943⟩,Z2187,Z3824,Z6154⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18702 ok18702)
