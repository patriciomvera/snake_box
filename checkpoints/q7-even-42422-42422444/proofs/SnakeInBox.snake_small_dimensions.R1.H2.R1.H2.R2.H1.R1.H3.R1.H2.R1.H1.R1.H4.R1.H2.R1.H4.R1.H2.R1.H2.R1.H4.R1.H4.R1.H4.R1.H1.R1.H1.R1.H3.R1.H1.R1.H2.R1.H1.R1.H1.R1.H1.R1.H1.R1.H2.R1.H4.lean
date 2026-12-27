import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19953 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130500273559961622) (lf 90117) (lf 90117)) (lf 15772016813) (lf 53332287332377) (lf 1053925882802651160)) (node (node (lf 918820095555379332) (lf 1103486373450989606) (lf 918820095555379332) (lf 918820095555379332)) (lf 3557064724) (lf 7181451338) (lf 100067638165556)) (node (node (lf 100615582834835) (lf 909828288926007304) (lf 100615582834835) (lf 100615582834835)) (lf 106115624272048) (lf 17248821441) (lf 954868682172563520)) (node (node (lf 6375596055) (lf 891813892429758502) (lf 6375596055) (lf 6375596055)) (lf 5167996941) (lf 3178821) (lf 983152))) (node (node (node (lf 1335431) (lf 1103478676064174106) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 51683154083866) (lf 819740902141902876)) (node (node (lf 1695889) (lf 1130525564072607792) (lf 1695889) (lf 1695889)) (lf 9076653869361651925142) (lf 16040935630) (lf 981883682867068980)) (node (node (lf 48929945329673) (lf 909804095509004300) (lf 48929945329673) (lf 48929945329673)) (lf 55531042086981) (lf 3195149) (lf 1008922871206690900)) (node (node (lf 87046201075363972919787536) (lf 999910180299456586) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 6375989319) (lf 3211601) (lf 1103490769484300296))) (node (node (node (lf 13221601413) (lf 134701985955872) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 1008928926708908190) (lf 85769960947740)) (node (node (lf 3288604689) (lf 1103492972131467326) (lf 3288604689) (lf 3288604689)) (lf 34638576115739) (lf 2007251) (lf 8634031089679745056822)) (node (node (lf 85232590831888008332066826) (lf 122052099178516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14564253893) (lf 3227927) (lf 128657088397396)) (node (lf 10773348923200854310916) (lf 1728595) (lf 864791188308672523) (lf 1130500272888872972))) (node (node (node (lf 1187977) (lf 1130500274499485732) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 7181475939) (lf 981879282807259180)) (node (node (lf 14161240211) (lf 630578715964833800) (lf 14161240211) (lf 14161240211)) (lf 106115691372719) (lf 8121147447) (lf 12214796342)) (node (node (lf 18143888236557) (lf 999900282681540634) (lf 18143888236557) (lf 18143888236557)) (lf 99740291179273090748661770) (lf 3162407) (lf 8634085152666482901082)) (node (lf 1368229) (lf 134154915848402) (lf 810731501582188568) (lf 16443179028)))) (node (node (node (node (lf 155655) (lf 1130507970141470742) (lf 155655) (lf 155655)) (lf 15772115119) (lf 12691900407449987498008) (lf 1008889887468552216)) (node (node (lf 253969) (lf 1130514568285077542) (lf 253969) (lf 253969)) (lf 134152768102564) (lf 15906726093) (lf 918833288083767348)) (node (node (lf 819738705199775878) (lf 8781532959386884407304) (lf 819738705199775878) (lf 819738705199775878)) (lf 140750441873584) (lf 3195139) (lf 123158187999296)) (node (node (lf 14966579355) (lf 1071957877524906022) (lf 14966579355) (lf 14966579355)) (lf 130305886871693) (lf 3342661) (lf 1103466580228128776))) (node (node (node (lf 873787397950718084) (lf 1130507970409906202) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 1126021967331868874) (lf 954848890963263516)) (node (node (lf 1433759) (lf 134703329247300) (lf 1433759) (lf 1433759)) (lf 106115288719541) (lf 16040706222) (lf 123157382692916)) (node (node (lf 119309428007063) (lf 101164465258508) (lf 119309428007063) (lf 119309428007063)) (lf 117111747289283) (lf 3326221) (lf 116556286312532)) (node (node (lf 3422855203) (lf 1071978769453793374) (lf 3422855203) (lf 3422855203)) (lf 14966972619) (lf 3227993) (lf 1130525561388253192))) (node (node (node (lf 319495) (lf 138001460477984) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 122610177917086) (lf 8264952087519248678956)) (node (node (lf 11879456909) (lf 1130534361105285182) (lf 11879456909) (lf 11879456909)) (lf 12819325083) (lf 2023635) (lf 1008906378532274230)) (node (node (lf 120407194837147) (lf 122058139484180) (lf 120407194837147) (lf 120407194837147)) (lf 14564253833) (lf 3162395) (lf 1053962166686400598)) (node (lf 12148121765) (lf 14698586323) (lf 6845808651) (lf 1130525561656688652))) (node (node (node (lf 614411) (lf 1130507971080994852) (lf 614411) (lf 614411)) (lf 12550840499) (lf 6778798148) (lf 119858310889516)) (node (node (lf 46732801155093) (lf 101164196724744) (lf 46732801155093) (lf 46732801155093)) (lf 7084410014100092207262) (lf 991350) (lf 12482953274)) (node (node (lf 1286298) (lf 118759604551712) (lf 1286298) (lf 1286298)) (lf 129206375243971) (lf 3309863) (lf 14630649946)) (node (lf 1515687) (lf 52232775720983) (lf 100065759117336) (lf 138002265882644)))) (node (node (node (node (lf 286739) (lf 1130525562327777302) (lf 286739) (lf 286739)) (lf 128655344107682) (lf 14564368537) (lf 10201464856)) (node (node (lf 385035) (lf 1130534359494672422) (lf 385035) (lf 385035)) (lf 65425170161703) (lf 62129856929895) (lf 954862085102796852)) (node (node (lf 18143619768341) (lf 76967961591820) (lf 18143619768341) (lf 18143619768341)) (lf 5033746499) (lf 3350935) (lf 12885884992)) (node (node (lf 999903581552459926) (lf 972881985465417790) (lf 999903581552459926) (lf 999903581552459926)) (lf 1695823) (lf 3260743) (lf 1103473177297993736))) (node (node (node (lf 2483101701) (lf 1130514567479771162) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 1826911) (lf 1008892085149630492)) (node (node (lf 1187857) (lf 138002266783818) (lf 1187857) (lf 1187857)) (lf 106115288719513) (lf 974947) (lf 98964100481076)) (node (node (lf 118759605084296) (lf 8191210129628363997196) (lf 118759605084296) (lf 118759605084296)) (lf 954875284410613892) (lf 3260687) (lf 1008922871475208276)) (node (lf 1466531) (lf 16040845519) (lf 3277151) (lf 137998104690700))) (node (node (node (lf 1368199) (lf 134703730999328) (lf 1368199) (lf 1368199)) (lf 12953460911) (lf 6510338081) (lf 100067101294636)) (node (node (lf 1543675923) (lf 1103492972668338246) (lf 1543675923) (lf 1543675923)) (lf 35738356244527) (lf 1859795) (lf 100062404050998)) (node (node (lf 120409073868947) (lf 972859988789952534) (lf 120409073868947) (lf 120409073868947)) (lf 1613961) (lf 3326235) (lf 123153356161110)) (node (lf 56628540203047) (lf 14698569875) (lf 1106040) (lf 16441933844))) (node (node (node (lf 81000833945388945089052676) (lf 1103503965503078436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12282388627) (lf 61029808365607) (lf 94566053888044)) (node (node (lf 1237015) (lf 828744803935240200) (lf 1237015) (lf 1237015)) (lf 864796144030826654) (lf 2056411) (lf 12483084346)) (node (node (lf 2214846491) (lf 999906875724562464) (lf 2214846491) (lf 2214846491)) (lf 129207314768067) (lf 3244337) (lf 15033368672)) (node (lf 12416491657) (lf 1777753) (lf 864774699392434200) (lf 138004682096660)))) (node (node (node (node (lf 1204357) (lf 137999044313114) (lf 1204357) (lf 1204357)) (lf 3221594124) (lf 52232909905947) (lf 774704905868115996)) (node (node (lf 647215) (lf 1103489672657010736) (lf 647215) (lf 647215)) (lf 105015642742935) (lf 62129856897071) (lf 1053941275965440052)) (node (node (lf 48930482233367) (lf 101164465160204) (lf 48930482233367) (lf 48930482233367)) (lf 13624729795) (lf 3260681) (lf 112158239932492)) (node (node (lf 87045020344130017658339344) (lf 909835988728627270) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 909391) (lf 3195211) (lf 134702523547656))) (node (node (node (lf 4630618117) (lf 134701180551200) (lf 4630618117) (lf 4630618117)) (lf 16040468655) (lf 12913153249393488019486) (lf 85769423978524)) (node (node (lf 139277) (lf 134706147819630) (lf 139277) (lf 139277)) (lf 12416622745) (lf 811059) (lf 918834386387435574)) (node (node (lf 50029859659795) (lf 972859988789870612) (lf 50029859659795) (lf 50029859659795)) (lf 12027736546106338197510) (lf 3195157) (lf 116555749556308)) (node (lf 55528894275619) (lf 1513262256589733904) (lf 3309935) (lf 134699569905676))) (node (node (node (lf 9739988966106397196292) (lf 138003608223776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953460881) (lf 15101313240) (lf 8265096202707324796972)) (node (node (lf 10403111059) (lf 1130525565817438282) (lf 10403111059) (lf 10403111059)) (lf 96111964126363120197550110) (lf 2007253) (lf 1053942376416755766)) (node (node (lf 981886983818403986) (lf 8781532967083465801750) (lf 981886983818403986) (lf 981886983818403986)) (lf 50032947060803) (lf 3277089) (lf 15704342614)) (node (lf 88859811120685952352403462) (lf 48933972254741) (lf 85772107743256) (lf 134701314785300))) (node (node (node (lf 112710479126669) (lf 1103478676869480486) (lf 112710479126669) (lf 112710479126669)) (lf 29140480991253) (lf 531485236082262086) (lf 11543707692)) (node (node (lf 84022336846697872777953286) (lf 972852292208558088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362584112) (lf 2105589) (lf 12483231802)) (node (node (lf 2080595991) (lf 999900283352629284) (lf 2080595991) (lf 2080595991)) (lf 1053962173263995074) (lf 3244351) (lf 983140)) (node (lf 1515697) (lf 66526963769431) (lf 954846691940007960) (lf 1130493676490096662))))) (node (node (node (node (node (lf 155653) (lf 134702523662358) (lf 155653) (lf 155653)) (lf 12550774947) (lf 66526426865689) (lf 83570937479192)) (node (node (lf 918828891648401540) (lf 1130507971215212582) (lf 918828891648401540) (lf 918828891648401540)) (lf 1098979476296319140) (lf 16040943843) (lf 8265006135112823734324)) (node (node (lf 100615985504407) (lf 972878683709308936) (lf 100615985504407) (lf 100615985504407)) (lf 1153027620231119024) (lf 17248813248) (lf 105561170034752)) (node (node (lf 6375858207) (lf 909828290939273254) (lf 6375858207) (lf 6375858207)) (lf 42336231399437) (lf 3195205) (lf 1103458883646619656))) (node (node (node (lf 1335443) (lf 1130500273828397082) (lf 1335443) (lf 1335443)) (lf 97318390243469) (lf 50033282596890) (lf 102265050841116)) (node (node (lf 1302663) (lf 1130534360165761072) (lf 1302663) (lf 1302663)) (lf 9076626847213796245654) (lf 16040935598) (lf 119858847760436)) (node (node (lf 48930482233353) (lf 972854491231715340) (lf 48930482233353) (lf 48930482233353)) (lf 11953868503918561476612) (lf 3244301) (lf 116555078352980)) (node (node (lf 87046201075363972785569808) (lf 1071967774337515594) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 7449731143) (lf 3244369) (lf 1103492968507588616))) (node (node (node (lf 13221798021) (lf 138000520839200) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 123160269373598) (lf 10469900316)) (node (node (lf 270353) (lf 1130514569895690302) (lf 270353) (lf 270353)) (lf 4161232946) (lf 2007219) (lf 954863184614424630)) (node (node (lf 85232590957989897477251082) (lf 101166210138132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1630405) (lf 3277079) (lf 116556286525524)) (node (lf 10773348927599370608644) (lf 5839167571) (lf 12214255627) (lf 1130507969470382092))) (node (node (node (lf 1253513) (lf 134702523777060) (lf 1253513) (lf 1253513)) (lf 3557187603) (lf 6778806339) (lf 94566053756972)) (node (node (lf 29139004465171) (lf 675614712372822024) (lf 29139004465171) (lf 29139004465171)) (lf 106115691372703) (lf 7986798647) (lf 8633941019886220738618)) (node (node (lf 15944730714125) (lf 8191210137324945391642) (lf 15944730714125) (lf 15944730714125)) (lf 99740291233317385855918090) (lf 3211559) (lf 123159932829786)) (node (lf 12416589991) (lf 134154714497220) (lf 810731503863889944) (lf 16845832212)))) (node (node (node (node (lf 155659) (lf 1130512368188047382) (lf 155659) (lf 155659)) (lf 102266259734690) (lf 12691900407449987481624) (lf 123155503644696)) (node (node (lf 385041) (lf 1103503965637296166) (lf 385041) (lf 385041)) (lf 1499191) (lf 15906726061) (lf 954862082821095476)) (node (node (lf 819742003801809030) (lf 8781559980984648679432) (lf 819742003801809030) (lf 819742003801809030)) (lf 1597507) (lf 3227907) (lf 105561170149440)) (node (node (lf 12819095703) (lf 972878686393663536) (lf 12819095703) (lf 12819095703)) (lf 129756131049668) (lf 3162439) (lf 134699301470216))) (node (node (node (lf 1089541) (lf 1103489671180615706) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 1126021967331868826) (lf 116558702215196)) (node (node (lf 1695903) (lf 134703463465030) (lf 1695903) (lf 1695903)) (lf 12416639157) (lf 131407344681134) (lf 98964100399156)) (node (node (lf 101165338640520) (lf 828753600296828940) (lf 101165338640520) (lf 101165338640520)) (lf 14295867589) (lf 3162383) (lf 14227783764)) (node (node (lf 6644097059) (lf 8191327254005001420868) (lf 6644097059) (lf 6644097059)) (lf 16040714443) (lf 3277145) (lf 1103512759717183496))) (node (node (node (lf 581639) (lf 134703328296992) (lf 581639) (lf 581639)) (lf 11215908654132681342992) (lf 1843297) (lf 810742498980167724)) (node (node (lf 11879456905) (lf 1103503967650562116) (lf 11879456905) (lf 11879456905)) (lf 1126004372998078618) (lf 2023603) (lf 119858981978166)) (node (node (lf 102814874558611) (lf 999903577189629972) (lf 102814874558611) (lf 102814874558611)) (lf 1630345) (lf 3195163) (lf 119854821228630)) (node (lf 12148056197) (lf 14295916739) (lf 704523) (lf 1130534357749841932))) (node (node (node (lf 1155085) (lf 1103489671851704356) (lf 1155085) (lf 1155085)) (lf 12148170915) (lf 6778798116) (lf 8634085127377715462188)) (node (node (lf 46732801187861) (lf 972852292208459784) (lf 46732801187861) (lf 46732801187861)) (lf 864796144299327662) (lf 8121139288) (lf 119859250413626)) (node (node (lf 10537353356) (lf 122058139484192) (lf 10537353356) (lf 10537353356)) (lf 129207314784459) (lf 3326247) (lf 14630715482)) (node (lf 1368201) (lf 48934106488855) (lf 837753101628162072) (lf 134705073340436)))) (node (node (node (node (lf 548883) (lf 1103512760656707606) (lf 548883) (lf 548883)) (lf 128655344124066) (lf 15101272217) (lf 10201530392)) (node (node (lf 385031) (lf 134702523875376) (lf 385031) (lf 385031)) (lf 105015777091751) (lf 62129856929871) (lf 116560312827956)) (node (node (lf 13745439023113) (lf 738667307118788620) (lf 13745439023113) (lf 13745439023113)) (lf 6644359235) (lf 3178761) (lf 8043735291414593568844)) (node (node (lf 53330676293663) (lf 999903583229689918) (lf 53330676293663) (lf 53330676293663)) (lf 647243) (lf 3293511) (lf 1130494775062216712))) (node (node (node (lf 4630585349) (lf 1103503964831989786) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 53332690034775) (lf 1008892086491807772)) (node (node (lf 1140957193) (lf 134704671424600) (lf 1140957193) (lf 1140957193)) (lf 12416639129) (lf 974931) (lf 12080513076)) (node (node (lf 1269787) (lf 82465519747092) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 3293455) (lf 1008922872280514644)) (node (lf 1859747) (lf 1071978770998051014) (lf 3318163) (lf 1130485979237498892))) (node (node (node (lf 1630343) (lf 138002265882656) (lf 1630343) (lf 1630343)) (lf 12953460909) (lf 6510288929) (lf 918828887755554860)) (node (node (lf 1812111379) (lf 1130514570432561222) (lf 1812111379) (lf 1812111379)) (lf 35738356211759) (lf 1859763) (lf 100063075139638)) (node (node (lf 837756402579759250) (lf 828753600967917590) (lf 837756402579759250) (lf 837756402579759250)) (lf 1777801) (lf 3178785) (lf 15033172054)) (node (lf 10846928735012479320070) (lf 1744981) (lf 983051) (lf 16844587028))) (node (node (node (lf 81000834017446539126980612) (lf 1130525563267301412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12550824099) (lf 65428391780423) (lf 1053936878858616876)) (node (node (lf 47830836387863) (lf 7969669054559328321544) (lf 47830836387863) (lf 47830836387863)) (lf 860289795624386718) (lf 2056379) (lf 128655343566906)) (node (node (lf 2214846487) (lf 1071964470836232224) (lf 2214846487) (lf 2214846487)) (lf 981897982156300482) (lf 3260721) (lf 128650914381924)) (node (lf 1515685) (lf 53332287348821) (lf 954846689658306584) (lf 1130488178931875862)))) (node (node (node (node (lf 1335429) (lf 1103472078994309146) (lf 1335429) (lf 1335429)) (lf 26391299260428) (lf 52232909840411) (lf 810733701679185948)) (node (node (lf 81605370723245044590002182) (lf 1130512369932877872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 135802505322647) (lf 61030076833871) (lf 98964100268084)) (node (node (lf 48929945346057) (lf 855760899175251980) (lf 48929945346057) (lf 48929945346057)) (lf 8338874188302428700867) (lf 3293449) (lf 13691043916)) (node (node (lf 87046200935750735069642768) (lf 972886383511928902) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5302214727) (lf 3244363) (lf 1103486371437723656))) (node (node (node (lf 4630683653) (lf 137999715434528) (lf 4630683653) (lf 4630683653)) (lf 1433767) (lf 123710025195727) (lf 85769960849436)) (node (node (lf 2214731785) (lf 138004682702958) (lf 2214731785) (lf 2214731785)) (lf 12953526425) (lf 64877763379250) (lf 918834387595395126)) (node (node (lf 50031738740763) (lf 96760244731924) (lf 50031738740763) (lf 50031738740763)) (lf 12027736550504854511622) (lf 3227925) (lf 14227898452)) (node (lf 55528894341157) (lf 1513271052682756112) (lf 3252619) (lf 137998104789004))) (node (node (node (lf 1188959098322862084) (lf 134706147213344) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 864788446912544912) (lf 17181712606) (lf 8634031084182186917932)) (node (node (lf 12013723795) (lf 1130534361910591562) (lf 12013723795) (lf 12013723795)) (lf 11732417495893667069982) (lf 2007221) (lf 128655075131446)) (node (node (lf 981886983952621714) (lf 828753601236353050) (lf 981886983952621714) (lf 981886983952621714)) (lf 58829979623499) (lf 3178789) (lf 8053981270)) (node (lf 12282290339) (lf 48384216547396) (lf 7822194189957278826520) (lf 137999849668628))) (node (node (node (lf 112711552868493) (lf 1130500274633703462) (lf 112711552868493) (lf 112711552868493)) (lf 3557179428) (lf 1925227) (lf 7822239241346715402292)) (node (node (lf 84023517438318590189256710) (lf 828753600028393480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362584096) (lf 2105581) (lf 918839883945574464)) (node (node (lf 4228112411) (lf 828759099599880230) (lf 4228112411) (lf 4228112411)) (lf 1053962173398212802) (lf 3277119) (lf 983142)) (node (lf 1450121) (lf 53332287348761) (lf 116558433779736) (lf 1103473178237517846))))) (node (node (node (node (node (lf 286725) (lf 138001058545686) (lf 286725) (lf 286725)) (lf 15772115117) (lf 66526963769369) (lf 10201251864)) (node (node (lf 918828892453732493) (lf 1130511269750145062) (lf 918828892453732493) (lf 918828892453732493)) (lf 134152768102578) (lf 16040943819) (lf 864790092555223092)) (node (node (lf 6715326495144419672198) (lf 999900281473581064) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140750441922744) (lf 3162371) (lf 119859653066816)) (node (node (lf 10671579287) (lf 972878685722574886) (lf 10671579287) (lf 10671579287)) (lf 5167947789) (lf 3227973) (lf 134699301371912))) (node (node (node (lf 1597587) (lf 134702523695130) (lf 1597587) (lf 1597587)) (lf 1062946280693858444) (lf 122610245066907) (lf 864776898415689756)) (node (node (lf 1433735) (lf 134702926594110) (lf 1433735) (lf 1433735)) (lf 9076653869361651826838) (lf 131407344681134) (lf 8634085131775761973300)) (node (node (lf 101715094462601) (lf 999876089398591500) (lf 101715094462601) (lf 101715094462601)) (lf 11953940561512599404548) (lf 3260685) (lf 1053958868151484500)) (node (node (lf 1335331) (lf 999917876880851032) (lf 1335331) (lf 1335331)) (lf 7449862223) (lf 3342673) (lf 1103500665089097736))) (node (node (node (lf 73735) (lf 16443179040) (lf 73735) (lf 73735)) (lf 1450033) (lf 1008928926708908190) (lf 10469965852)) (node (node (lf 401425) (lf 1130525565012131902) (lf 401425) (lf 401425)) (lf 34088820293658) (lf 2056439) (lf 116560447045686)) (node (node (lf 85232590957989897410068490) (lf 104465953177620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13356277897) (lf 3293463) (lf 14227996756)) (node (lf 11611185315) (lf 6107603027) (lf 12885426187) (lf 1130512367516958732))) (node (node (node (lf 106507) (lf 138001058660388) (lf 106507) (lf 106507)) (lf 3959873587) (lf 7181492323) (lf 11543429164)) (node (node (lf 29139004497941) (lf 74768938336264) (lf 29139004497941) (lf 29139004497941)) (lf 105015911309487) (lf 7986667575) (lf 112162668904506)) (node (node (lf 18143888187405) (lf 101166210138144) (lf 18143888187405) (lf 18143888187405)) (lf 99740291233317385788735498) (lf 3227943) (lf 14630568026)) (node (lf 1450151) (lf 134154915848388) (lf 98966247473176) (lf 138001460477972)))) (node (node (node (node (lf 286731) (lf 1130514567211335702) (lf 286731) (lf 286731)) (lf 128654538801314) (lf 15101272277) (lf 83570937593880)) (node (node (lf 647185) (lf 1130525563401519142) (lf 647185) (lf 647185)) (lf 34638307680295) (lf 15906480301) (lf 8265096207105371308084)) (node (node (lf 819742003734659206) (lf 675616911396077580) (lf 819742003734659206) (lf 819742003734659206)) (lf 4765294659) (lf 3252619) (lf 12885721152)) (node (node (lf 14966579351) (lf 891817192172601406) (lf 14966579351) (lf 14966579351)) (lf 129756131049612) (lf 3211591) (lf 137997836353544))) (node (node (node (lf 872488965) (lf 1130512368456482842) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 1126021967331803290) (lf 1008892084881113116)) (node (node (lf 1695919) (lf 138001998348358) (lf 1695919) (lf 1695919)) (lf 101717107974297) (lf 7584210993) (lf 1053941276905127988)) (node (node (lf 118757524684936) (lf 972878683977744396) (lf 118757524684936) (lf 118757524684936)) (lf 14295801989) (lf 3211535) (lf 981901275053113428)) (node (node (lf 1351843) (lf 8781560015069509140550) (lf 1351843) (lf 1351843)) (lf 14966972615) (lf 3162463) (lf 1130534357481406472))) (node (node (node (lf 1122439) (lf 134703462531104) (lf 1122439) (lf 1122439)) (lf 11216124826914795126800) (lf 6510338137) (lf 98967589650476)) (node (node (lf 96766755176584) (lf 1130525565414785092) (lf 96766755176584) (lf 96766755176584)) (lf 1564735) (lf 2056403) (lf 1008906380142968886)) (node (node (lf 120409073885339) (lf 792716001010778134) (lf 120409073885339) (lf 120409073885339)) (lf 1777861) (lf 3244315) (lf 14630469718)) (node (lf 810742502000967812) (lf 14295916691) (lf 9060679782) (lf 137998775795732))) (node (node (node (lf 42334217805837) (lf 1130512369127571492) (lf 42334217805837) (lf 42334217805837)) (lf 12148170899) (lf 55531914428452) (lf 1008900882584829996)) (node (node (lf 83417800140907063963435012) (lf 675614713043927048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 864796144299327646) (lf 991320) (lf 123157785346106)) (node (node (lf 1286284) (lf 130854232637472) (lf 1286284) (lf 1286284)) (lf 120410416439491) (lf 3178801) (lf 15033204832)) (node (lf 12416589989) (lf 52232641372183) (lf 7822284261949826400280) (lf 138003608223764)))) (node (node (node (node (lf 548899) (lf 1130534358420930582) (lf 548899) (lf 548899)) (lf 1417261) (lf 123159866671256) (lf 6641602571436743295004)) (node (node (lf 385055) (lf 138001058758704) (lf 385055) (lf 385055)) (lf 105015777091735) (lf 62129856929839) (lf 981883680853770292)) (node (node (lf 48929945346069) (lf 747674506507747340) (lf 48929945346069) (lf 48929945346069)) (lf 13356277955) (lf 3211529) (lf 954875279242330188)) (node (node (lf 53328528777241) (lf 1071961177267748926) (lf 53328528777241) (lf 53328528777241)) (lf 647239) (lf 3342663) (lf 1103478674856214536))) (node (node (node (lf 1409392645) (lf 1130525562596212762) (lf 1409392645) (lf 1409392645)) (lf 1450159) (lf 12913153249393756520526) (lf 123155772080156)) (node (node (lf 2214731789) (lf 134705074077790) (lf 2214731789) (lf 2214731789)) (lf 12953526453) (lf 974899) (lf 12080578612)) (node (node (lf 50029725442067) (lf 792716001010696212) (lf 50029725442067) (lf 50029725442067)) (lf 56630687883331) (lf 3326223) (lf 1008922872817385556)) (node (lf 1351717) (lf 7584096335) (lf 3342687) (lf 1103466580496564236))) (node (node (node (lf 1122313) (lf 134704670638112) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 141302345490649) (lf 918828890037256236)) (node (node (lf 1812127763) (lf 1130525565549002822) (lf 1812127763) (lf 1812127763)) (lf 35738356211743) (lf 1728691) (lf 12214632502)) (node (node (lf 981871590655615122) (lf 855785094336987158) (lf 981871590655615122) (lf 981871590655615122)) (lf 118760544960648) (lf 3211553) (lf 819286)) (node (lf 10847144907794593103878) (lf 48933972369477) (lf 7822122132363240767512) (lf 134701180551188))) (node (node (node (lf 81000834017453136398098442) (lf 1103512761596231716) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 12550824083) (lf 65428391780391) (lf 128654404042796)) (node (node (lf 47832447000599) (lf 792708304429383688) (lf 47832447000599) (lf 47832447000599)) (lf 1581121) (lf 2105595) (lf 102262635364410)) (node (node (lf 4228128799) (lf 828753601907441700) (lf 4228128799) (lf 4228128799)) (lf 1053955576194228418) (lf 3309873) (lf 8053981284)) (node (lf 1351817) (lf 66526426882133) (lf 8265096191712208519192) (lf 134700240994326)))) (node (node (node (node (lf 1597573) (lf 1130493676758532122) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 50033349713947) (lf 810733702887145500)) (node (node (lf 1302673) (lf 1130514568956166192) (lf 1302673) (lf 1302673)) (lf 7010591510958326464662) (lf 13503521126143398363182) (lf 12080300084)) (node (node (lf 18143619751945) (lf 882782497342128140) (lf 18143619751945) (lf 18143619751945)) (lf 1613893) (lf 3326217) (lf 112158240014412)) (node (node (lf 87046201075363972919820312) (lf 999907981276201030) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 6375989323) (lf 3342667) (lf 1130507969201946632))) (node (node (node (lf 9463472261) (lf 134701314785312) (lf 9463472261) (lf 9463472261)) (lf 1564847) (lf 123710025195679) (lf 10469818396)) (node (node (lf 3288473609) (lf 1130511271360757822) (lf 3288473609) (lf 3288473609)) (lf 864792845495992472) (lf 2023669) (lf 954863182332723254)) (node (node (lf 50031738707987) (lf 12348293140) (lf 50031738707987) (lf 50031738707987)) (lf 98531217821735768159698950) (lf 3277077) (lf 116556286443604)) (node (lf 10773132750418740527108) (lf 12396716473472877428752) (lf 3187075) (lf 1130493675819008012))) (node (node (node (lf 1188963496369373188) (lf 138004682096672) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1466419) (lf 17181712600) (lf 954857687056285740)) (node (node (lf 14161207443) (lf 1103503968992739416) (lf 14161207443) (lf 14161207443)) (lf 11732412989545260630046) (lf 8121147495) (lf 100063612108854)) (node (node (lf 1286173) (lf 891813891624452122) (lf 1286173) (lf 1286173)) (lf 58829979639883) (lf 3195173) (lf 983126)) (node (lf 12282355879) (lf 48384216547348) (lf 774702704563159064) (lf 134701985955860))) (node (node (node (lf 112711552966797) (lf 134702523793446) (lf 112711552966797) (lf 112711552966797)) (lf 3557179412) (lf 61030076801099) (lf 8264961099116549947444)) (node (node (lf 84023517546408279848181766) (lf 855785093397463048) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4362469408) (lf 2007277) (lf 918839885153534016)) (node (node (lf 6375596059) (lf 855785095410728998) (lf 6375596059) (lf 6375596059)) (lf 1679437) (lf 3309887) (lf 15704391786)) (node (lf 1515657) (lf 66526426882073) (lf 1008889885857857560) (lf 1130494776001740822))))) (node (node (node (node (node (lf 548869) (lf 1103486372377247766) (lf 548869) (lf 548869)) (lf 12550791331) (lf 12691792317210438565912) (lf 119856968712216)) (node (node (lf 918828892453707908) (lf 1130512369261789222) (lf 918828892453707908) (lf 918828892453707908)) (lf 134152566751396) (lf 9224444023324234498250) (lf 918833285802065972)) (node (node (lf 711652314142883974) (lf 1071957875511640072) (lf 711652314142883974) (lf 711652314142883974)) (lf 140750441922736) (lf 3187075) (lf 1008911877701107776)) (node (node (lf 12819095707) (lf 999900283486847014) (lf 12819095707) (lf 12819095707)) (lf 112713566560397) (lf 3260741) (lf 1103464381204840456))) (node (node (node (lf 1597603) (lf 138001058578458) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 122610245001371) (lf 954848889621086236)) (node (node (lf 1695879) (lf 138001461477438) (lf 1695879) (lf 1695879)) (lf 9076653868811560468630) (lf 131407344681134) (lf 1008905280094470196)) (node (node (lf 119307280507017) (lf 1071933684510261260) (lf 119307280507017) (lf 119307280507017)) (lf 14295802051) (lf 3293453) (lf 116555749441620)) (node (node (lf 2617548835) (lf 1071975470918910040) (lf 2617548835) (lf 2617548835)) (lf 13893198023) (lf 3178841) (lf 1103503963624030216))) (node (node (node (lf 188423) (lf 16845832224) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 123160269275294) (lf 7084360466799689891884)) (node (node (lf 9731940489) (lf 1103512763341062206) (lf 9731940489) (lf 9731940489)) (lf 3959832602) (lf 2023651) (lf 981884780365398070)) (node (node (lf 102815008792731) (lf 118759604551700) (lf 102815008792731) (lf 102815008792731)) (lf 1777863) (lf 3326231) (lf 14228062292)) (node (lf 12148056227) (lf 6107619411) (lf 9060532310) (lf 1130514566540247052))) (node (node (node (lf 221195) (lf 1103486373316771876) (lf 221195) (lf 221195)) (lf 12282405043) (lf 15772442819) (lf 8265123224305089069100)) (node (node (lf 46731190542357) (lf 792708304429285384) (lf 46731190542357) (lf 46731190542357)) (lf 105015911309471) (lf 8121139288) (lf 954865383637680186)) (node (node (lf 17594132414476) (lf 108863999754272) (lf 17594132414476) (lf 17594132414476)) (lf 120410416455883) (lf 3260711) (lf 128657491050586)) (node (lf 12416508041) (lf 52232775721031) (lf 819738702581776408) (lf 138001997414420)))) (node (node (node (node (lf 548875) (lf 1103503964563554326) (lf 548875) (lf 548875)) (lf 128655344124076) (lf 123709622493337) (lf 83570937692184)) (node (node (lf 253963) (lf 1103512761730449446) (lf 253963) (lf 253963)) (lf 34638307581975) (lf 1957999) (lf 8634031088580233429044)) (node (node (lf 1253401) (lf 693631310173995020) (lf 1253401) (lf 1253401)) (lf 5033730115) (lf 3318163) (lf 128655746220096)) (node (node (lf 14966841503) (lf 909831590682116158) (lf 14966841503) (lf 14966841503)) (lf 129756131000460) (lf 3227975) (lf 1103472077786349576))) (node (node (node (lf 1409359877) (lf 1103492969715548186) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 1126020317460381850) (lf 85769960734748)) (node (node (lf 927837191354318982) (lf 134703731900490) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953526455) (lf 7584202800) (lf 128654940913716)) (node (node (lf 972878684850667656) (lf 999900281742016524) (lf 972878684850667656) (lf 972878684850667656)) (lf 117111747289221) (lf 3244303) (lf 119860995244116)) (node (lf 1368227) (lf 16040714439) (lf 3244383) (lf 134699569807372))) (node (node (node (lf 1237127) (lf 138001997414432) (lf 1237127) (lf 1237127)) (lf 11216124835161333678096) (lf 53332690018337) (lf 8264961094718503436332)) (node (node (lf 1204243) (lf 1130534361507938372) (lf 1204243) (lf 1204243)) (lf 35738356244535) (lf 2056371) (lf 123157516910646)) (node (node (lf 120409073901723) (lf 101165136347158) (lf 120409073901723) (lf 120409073901723)) (lf 14564237449) (lf 3277083) (lf 123152819290198)) (node (lf 1368103) (lf 14698569923) (lf 835595) (lf 137999044263956))) (node (node (node (lf 80999653353768227677749252) (lf 1130514568150859812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12550856883) (lf 6778552356) (lf 94566053871660)) (node (node (lf 83418980732527781374738436) (lf 6493929528659879837704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 864796144299262110) (lf 2056427) (lf 12483067962)) (node (node (lf 1302559) (lf 972885277557686304) (lf 1302559) (lf 1302559)) (lf 129207314800843) (lf 3211569) (lf 123153356292192)) (node (lf 1450149) (lf 4353854988144777773078) (lf 864774697110732824) (lf 134706147213332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 134700509429786) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 26941055082509) (lf 1794139) (lf 774704904660156444)) (node (node (lf 647199) (lf 1130507971886301232) (lf 647199) (lf 647199)) (lf 101717107859607) (lf 62129856897103) (lf 1008905279020646452)) (node (node (lf 18143619768329) (lf 792710503452540940) (lf 18143619768329) (lf 18143619768329)) (lf 13624713411) (lf 3227913) (lf 1008918474770874444)) (node (node (lf 53330676293661) (lf 972885284000301124) (lf 53330676293661) (lf 53330676293661)) (lf 778319) (lf 3162443) (lf 1130500272620437512))) (node (node (node (lf 2483134469) (lf 1130534358689366042) (lf 2483134469) (lf 2483134469)) (lf 12819243183) (lf 12913153249393756454942) (lf 85768752889884)) (node (node (lf 3288473613) (lf 138003608961118) (lf 3288473613) (lf 3288473613)) (lf 106115288703129) (lf 811091) (lf 864791192066850870)) (node (node (lf 50031738724379) (lf 101165136265236) (lf 50031738724379) (lf 50031738724379)) (lf 12027664488512300269574) (lf 3178773) (lf 123159530176596)) (node (lf 29140078338083) (lf 7584096333) (lf 3285391) (lf 1130488178260787212))) (node (node (node (lf 9739988966106397196292) (lf 134705073340448) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751766673) (lf 140752589668568) (lf 954857684774584364)) (node (node (lf 3422740499) (lf 1130534361642156102) (lf 3422740499) (lf 3422740499)) (lf 34638576148527) (lf 9224480056518695862450) (lf 12214648886)) (node (node (lf 981886983952629915) (lf 972878684648833046) (lf 981886983952629915) (lf 981886983952629915)) (lf 1663051) (lf 3244321) (lf 835670)) (node (lf 10847144912193109417990) (lf 48933972369429) (lf 702645112806801432) (lf 137999715434516))) (node (node (node (lf 95118293082253) (lf 1130534359360454692) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 61029808136231) (lf 94566053969964)) (node (node (lf 47832447049751) (lf 101164196823048) (lf 47832447049751) (lf 47832447049751)) (lf 35738356162593) (lf 2056429) (lf 12483166266)) (node (node (lf 6375612447) (lf 972878685588357156) (lf 6375612447) (lf 6375612447)) (lf 1053962173398221003) (lf 3326257) (lf 917604)) (node (lf 12416589961) (lf 48934106603545) (lf 8634031073187070640152) (lf 137998775877654)))) (node (node (node (node (lf 1204359) (lf 1130494776270176282) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 51683154083914) (lf 98966515908636)) (node (node (lf 1433745) (lf 1103500667773452336) (lf 1433745) (lf 1433745)) (lf 9076653869361651925158) (lf 13503516619794991923246) (lf 8265123228703135580212)) (node (node (lf 48930482233365) (lf 891789696731086860) (lf 48930482233365) (lf 48930482233365)) (lf 55530505150531) (lf 3178765) (lf 13691191372)) (node (node (lf 87046201075363972919820304) (lf 972888582535184458) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7449731147) (lf 3178833) (lf 1103489669972656136))) (node (node (node (lf 11074117765) (lf 137999849668640) (lf 11074117765) (lf 11074117765)) (lf 1958063) (lf 123160269373646) (lf 128653330300956)) (node (node (lf 139273) (lf 1130512370872401982) (lf 139273) (lf 139273)) (lf 1531963) (lf 2056437) (lf 8265096208204882935862)) (node (node (lf 85231410240267290920763402) (lf 118753161642004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 113263053914246) (lf 3162391) (lf 1053958869091172436)) (node (lf 10773348927599370608674) (lf 1513271053890732048) (lf 3219847) (lf 1130494775330652172))) (node (node (node (lf 1188963496839159814) (lf 1130494776941264932) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 3691421747) (lf 6913040483) (lf 116559775957036)) (node (node (lf 12013756563) (lf 1130534363252768862) (lf 12013756563) (lf 12013756563)) (lf 106115691405495) (lf 8121147479) (lf 12214730806)) (node (node (lf 18143888236565) (lf 972878684917268506) (lf 18143888236565) (lf 18143888236565)) (lf 99739700883462732043010058) (lf 3309861) (lf 1008926170144309338)) (node (lf 819750800901554310) (lf 1098997070630109380) (lf 774702706844860440) (lf 138000520839188))) (node (node (node (lf 774704907479523460) (lf 138001058676774) (lf 774704907479523460) (lf 774704907479523460)) (lf 29140413874196) (lf 7382851682) (lf 819754096281436212)) (node (node (lf 84023517546408279781031942) (lf 891813890416492552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691389105) (lf 140754267570412) (lf 954868679890862144)) (node (node (lf 4228112407) (lf 882806693175001126) (lf 4228112407) (lf 4228112407)) (lf 5167996997) (lf 3350935) (lf 15704457322)) (node (lf 828759099600830600) (lf 66526963769429) (lf 83569595301912) (lf 1103478675795738646))))))
set_option maxRecDepth 524288 in
private def p19953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fc28a4a69878a12ea30dc61b14d12a0627784aa94d309145344a7f8622005a50ec3a1073a287253ec4f303160a54179461b94fa090c277861b015612aa30dc4f30c3529ee027818b14f529f612281c494f70a540824a7984c209ea519c23d09e613bc1078213042a06945194a778b76159253ac11301f129ce2ab8a718b76145a3c9c0490f2529be08b8198943b22244e8888693f7011c04d8a4101fd1e5e27883ed0892223230dc2ef055e0bca0e2ca370f2e071430d89fd09e613bc4fd8889047a083c10982ef042a0694429816f031e061c06088d910620e940338a3293f708f427784f109e6084c177802701560dea30dc1c50c3628dc27984f109de28744fd880c943b071430d8797146e27f427984f109de28744fdc23d0426009c4fd837b055e02ac1794a6d86f6009c1094a1d89e613bc444823d041e084c10a8023034a27ec4298a1d055e03040b9883105e6019c0c78a33074a2362535c4ef0e1d1e3627982bb05660baa0e2ca0b042a29ac53481c513fa0e7c034879709e613bc11e82130046069450e8a6d1466030405e81fd0f1929b60b98179103129ae0e289fd073e01a430d879709e613bc11e820f0426085401181a50fee287406087f302e228ca534ca370c3627ea3c9c02f00ad07164fe8a370f2e186c3fe839f00d208b427984ef047a083c1098023038a287442f881f02f227ec41f8a3503fa1e4a30dca370c35299e444847711a529962df852093eb27d41264a6389e213bc40f883108ee27444164a5f89221d9a4f4c03f00fd186e30d818b09ea13cc0fe823d13d128fe51f856493d70eb452446378a5616f428f461b89e613bc11e820f14be27aa30bc6170c3606ec31b458b89e61bc2283c02d0a1e016c0ea8513002a141c2c5833894770e7c1d188d28a23165404d85110a69143e2b085690a0e143c289859314752986297809a94bf062c27984ef047a083c1798221052a07fa286c09b0a5614bc283850d0a26163c51dca3b00b529762dd858e94b708841074a59809e0a540854a578ad216cc2c94a55834a084a529c28b021527ee27a84f3099e1314151830905d51e5e4fe8a4d146e21ec11889fb02de062c0c3882300ce1e5a4fdc4f509e608f44fd4a51847a225601182128f2f22540f981fd0f2d293e02484f309de074c0d2823d0425293627884ef073e0e8c525c89d13a2226a524c4f108911e5e42188610f2e28d44004a4793a22352522c057000603e22b7c06f049614842df856e947b28f404d4a438b761502520c541147f16ec2974a3d8a62272407c45758a1e15d251dc007067128e62de853e946f09044e74a35808e00c405d81171463015c4f9c09b13e6144a2a7c5b70a9d273e27984ef139d27f627984ef00f609044e7c1af042501ee4fe807a91770a2c17a89ce80f722ec505807b043e228a03dca3110ee22440d38a0b042a13cc277823d0426008c50e883700ce01ec51980c110b901ee279823d09de084c010807b072227bc057818f11bd28ce114804909e6026c4fb852f05ea143417585650516074a518c8bb0442282a509ca130ac128be0bc80f8939f092c4e781d2945b16f42b04a0d89ea13cc4fdc2f3141a0bba4f8c5bf0a9522ee3e58a0b13d6217405a89fb046e019410a84f309e213bc10e821310ee008c0138037143a20dc0b0806f0a3e141c2a488bb05de02ac0c7818b06f6237c40a88db01aa106c0a048bb941622ec4f5c4f709e613bc112823d0f5901ee50584f709e613bc04e809f05de095c03d82250f5b06b4109407b941613cc04e809f05de095c45182f513d6028410a84f509e213bc03d80c706ee217418487ad11b627ec149804500d2224411489f094570df427884ef13a20e1c46b88cf061a289446f8a2987521122513c5bd0b1528961ca804b02fa026c295852f0a0e14342cf858f077210cc19b4a238b7e14b2510c5530335287e27984f102ad28760c389e6943703044fd80490332155c286851700bd28662a185b70acd285e07c8057142b14fc509c5bd0a2528462aa8a0f8b7e14e245dc2ff117528361578308941713cc27789fe941302b42244a078a1e15a2502c0c30331280e2b4809b0a1e14ca500c4f309e227e24ffc23d041d27f642e89fb82de13cc278817102e620dc40a89f981b2056a4fbc24b13eb026c2b689f38b7a14aa4f8c4f109de0314125856d0a0e14ac04d8393072a27b24f7c4f109de0e841ce89ed91ae274446d49eb89e6027404f82f293d30c2417749e789e613c40ad49e5875a1122176c4dd09d10bae17680a905d5278e26c832b07bd277e26d89de89d70fe427549e187860f724efc26705090bee0cb82fa93bb13cc1658273041901e603c816a93b708f410549d9847608324ebc3c307b5275616581ad13a708f410649b9863226e24e8c3a706320dea4e7c5610b7a15b24e6c09d014211024e5c3ad031a11024e4c5b70a85271e1348282938b0ea41bd49c3876202ba2d6c5bd0b59270627784f30de526fe1dc858b137b16f42cf49bb847212a24dcc3a706e5110e28084fe887f110c055843e936f138420284ea936b0d6c20f49b3835e082a3a7c4d5099206140c382a088470d6c211473381c20552393c7270e660fd43a7472787f20ffc39344b589c213aa24ac4eb096a09ea249c493092a026a161c265059e0b0a4d8c1af0476077a4d7c3c7083d) (ReplayFast.packedGroup 6 0x45c54ec0bb150b011402f455589e2152c2df855503362a0e225843e8c470bd427985c105160bac1698883059e05a4169881f09e6188c4f4c15f0fb5170608b80bb05a605bc02285c10f82207c549853f0b7a144c4f4885f143b00c402b49e9817602740228057005600b43df822100fd1f3601689e88f831f0408b80bb05a605bc05580a909de151411884ab106d1f060b78a450f9a045c05d8045152614fc2de8513143a1f040168056948b045c05d82290a892876022811702de2a4c29f85bd0a2602ec05580a909de151402b8231006212ac44249e982c201ba442ca9b10ed17062e082d302d61f36022811702de1f34549853f0b7a144c08b80bb02de02a4022854500ae08a40188aa50f591f3608b80bb05a605bc054854504522a9441145c185a605ac0ae8117017603c40b780ab008a13c4277881f00ce0354549853f0a8615042de85b70b76144c298854d027e05042e0888906ee0e1c442803300b11706033816f099e131420d888d031e0a9c4418a8b05a20d7404d42d3815602a427884cf098a13bc2798a01030e06242e087cd05a6273c1538a9f1106223441f8a17058a084c10a8023004e05641bd815d111201a44f482f7156621ec5548aa50b6e1efc292806e93d3045c5478a9d0fb50b4e2e0818905a6273c44642d38f9a17040c3816f015602a402284f109de13cc4e78a9f110620fc08b89e9142e0b1410982150046009c0ac837b02ba222403482d30b7e148403787bf154a21ec17b822b13ed0b4e296855501360b4c0cc4a17805e1f6a4f4c4f109de2872421c2f7049d1f362e08a01139e1ff22e1c451077d17060c48187140205bc05480450f9a170c3fb8809102202ec1178aab0b822abc365c09b0a5e16ec2b2877c8b8328040c385c3101208bc3fb80bb0f9a133c26281cf054e011427a830710020bdc2e08ab08b87170c36587d38176031442146cb8f9a28040b786cb045e15144f481170fa51df60548a828a8b01142a285b30ad2074c0088005142d170e3e6818902de02a402284ef09e61b2c1178a850b86216408b85450b6615a43be4545808a146c2a28a44950b02a405d80b3154a1eea2e1c6cb045e1f340b780ab0152011427785c30b6e14c42b381d3001a026c25586df874a27ba2e1c6cb045e1f345008187099e13140e782a7026609940b780ab015201142778a851552170c25386df10ba12442498a3f947e075a542c7cd1402061c26784c5039e0a9c55946cb8f9a28040c384cf098a073c1538189008a13c45428849118a02ec08b80570a3216dc55486ca956713c43654aa98ab2150c0b7804509e213cc08b80f901fa033c219815902ba066a41dca9b10751f3655481871402011427a87f7101202ec11787cd060e2a9c17b85c5156328043fb818710120bdc0c48811155605bc4fb821505891f36500818910222aac0c38809045e1fdc05d816f008a02a4557809b0a5616f428987cd005e047402b4aaf80ca2ab655287b2955713c4277839d074220344e8880a9553061c054804509e213bc279828f150a212405d811700ae144c28a85bd0b7e14ac29f8521155202441148897058a2a9410982150f86008c037815d02b12aa60c38849022e02ec0c488c502de011427884ef0fca034407d83ed117e27444618069073a026a553c897051e2002511c4f3046e12fa430c0170136288c28447ad89de13cc3d68860953706b454d45858b7616122cac57f0b292a9627784f3043e083a551c239094d2a86296809a937b026c1df89bd0a552a7e05d883e953b034c068881f14021ff254dc4ef09e6087410849e9822627a254cca7303312a5e02280b3152d1f5e016802f0fae1ec411187de952f01bc02c8a9594e2148a549c0d501f110861e3843308412a462798187046e0bba4e7c4ef09e6273a547c045017605cc0cc80f9151b290c2ab49e9823a1fda111c0c9044627a24e7c1af0476084a453c4f305fe0baa413c53301351e764148a0110111c3e50088268c37098413e426589e213bc27982650c361c3c5008a8d112e20244248173114e02a40558189118a084c4e78027035a220c1bd88690452230c034839d0f39229e546884909e213cc0ad8157004605b4500880902e613c427784f3058a084c110807d015a089c11f886906ee23244618069073e1e7651a88a703fa1e72546ca0109ea2a3c54683070dc52a3626784c515192a3e26784c515162a3615381dd139d2a2e17a8a8b13811b8e27784f30dc50b1e13082c68e1f186c13284f5060e1c3a371ca8b0dc51c3e387881895130124541c4ef09e61df652a81d28e1f0994411861b105213bc17b870e8c3709943be861b10451df6541818714190996132877d1506133c26284ef09e619d412982eb05de062c0fc81e505451df64e084cf098a1df44148a8d04a62a2c0fc8a88951b13bc33a4a8b89de2a2c167870e951713bc36d477d83f22804277877d04a619d23bec4ef0e1e133c26282a1138213bc45382cf0db5099613289c0858b13bc27982c4897f061c17942c58422083c01180a913cd099616282cd058e09943be8a01097d1df610a84ef09e6083c11a823f104620dc256877c9513079414f4a8783e6209a25fc4cf098a13bc36d82a103d20a9a162c4bf099e13bc162826504c21b6c35782ab050928060c28a00950b00bc3f24a83848608dc0e245398a72)) (q (ReplayFast.packedGroup 6 0xb4c0b780a9008a13bc27980a3106e237c4f78067013614ac2de8513042606b443b803100b5028e05f81910146123a28bca4711b1123e169883500ce05bc05580a9008a13c427784f30426009c0d6837b10e62364018839f0935028e05f80f1031613c427a848f060e145c2a180a3107e220c444852710f5028e52a80a28a4f0bdc20d870481470e940b7804500ce026c29785bb0aca13d40c5830705b6074c23b828b0146149c29f88530836125a051c0ab0152028c27784f3117e084c013833e8a4f14fc17b8527092d14fe03383a509e21c142b385278836227228bc4f501e2062c18383a505a605bc05484ef09e6207c414881910460bdc10985c5034a159a247c3a5017e123c169816f0152011455287b700ca00b424dc09b092714ac2de851300b5123e1d280bf01e205bc05480a3008a13bc2798067013614ac29785bd0b76144c2b2848f107e20ec109822300461df4087828b0211123e1d280bf02de0114033809b0a8614c42db85b10a5616f428f80a909de13cc247841b041e2a9410a87cd0f8d123e0b78451086d03c60c880f105a605bc054804509de13cc3f987fd1022019c52a8aab0426009c29f88150462123c16d80bd01662ab4400448f8156028c23b833f10150b6e50181d4832303c40c6818f10121fdc0c8880505ee07e4400419181e206343fe8a5505a61fcc033818f101208bc3fb80bb099e1314153816f015602a402284f109de06440ea848f0956200440a847710162744406839f013614ac2de851f05b5123e52a82d30fe6019c404816f09ea091418386e30a7e205424d856683230114078818d031e202416987f30ffa1fdc05d819100ce08bc26784c5054e05bc05580a909ea13bc2b485610b6616f4299856d091e2a9c183824f0dc6124c2538814891f03c42b485b30a4e0b6e169818d0fe6019c3fb80bb015213bc279820f154a08543e687b28323019c117816f015602a427884ef09e61df42b485b30a66026c109802706f60e4c40640f18a2e03c40c8828f045e05bc0548a890aca16ec2bc82da8323123c0c888488acf08c402280bd013614ac29785bd0b7615b42b2824f03aa1244535453f815602a4540448f8322170442c82d3103214fc05580a909de211c17f8567091e0712078c19105a603c42e08573103117060c788488ae702a40c880f110b20bd428b80ab09de14fc2b98a5501aa019c0b780ab0152011427884ef017e0e5c04d852b0a5a14bc2de85bf0b76144c284854b0b3215940ea84ab119211dc45f89d11186106c0a0815d0b82188e003805a8b830274022801706be00ac016837d01021f0a2b9c231094e232229fc517032202ac05484ef09e60bac145853f0462159e253885c8a7f01142a18853073a019c0b7853e8a8702ac05484f109de13cc53640f18a2e064407882d3099e1314166828f054e2acc5458543103115560fc88b68a870a3c11780670a86213c0b78045017e0e54365454380ce05bc02284f109de2744429835d0a7f02fc3654517832220fa24bc4f109e62acc16786ea85af13c438241918b82064424b851705ae0a2c453887e85af17040c88497031e2234169881f022e02ec0b78045152614fc2de855305ad145e0c880ab015213bc25581c4892f045c05d80450aaa21942a185570ab216ec2db85170aca14c42b98057022e02a43d6802d000a000401580bb02de02ac054804509de08a43c6824f013607540ae8497094e286a2a1c555031e045c05d816f008a06840cc815d0c4614fc2a185bd0b6e144c2b685310ace015c0158001000a00b43c6845111411e360b780ab013a02a427782290496093c04d81d5042a125c03f84a70f95188e0b780bb022e06640d084f509e61f0414582eb0aaa0c240c782d3008a1e3441a862301f603443e7486589ea13cc3e0828b05d61554184811701760b4c0b780a9008a13bc11185130a2e16f42dd853f0aae15c40d081990f1a208c114824b0fdb0854107478d831e05bc06a815f01f61fb4311c4f108661e3430345558f820a2c0c78117017605bc45388b71536219411185170b76155c16bc4510341088e0228a1c8323170408b80bb05a605bc022819105ae29142aa8829112e03545498a8f0a7e05740b085bd0f86144c02c8223006221a22aac16f03220b5c08b80bb045e151216bc19105a6170408b881f01aa27a4547419181e20b4c0c885c10c46207c44189e905ad1496538857085af14943df82d3103e170408b80bb02de02a427784f3033215542ac82d70b6e15cc1078aa5042a092c43d452585a6207c03385c1022e02ec0b780a909de13cc0b081990ab216dc292820f042a00b4037455581aa019c2aa813e8c470b4c05484f50c4605ac54f8aa5060d188e169828f1052019c52a80bb01e205bc04e8045155200ac016803100661f0c43488bd00fe02041118215070e2a9c4618229072627da2e0c117017603c4169816f013a011427982f50b820a2c1758623051e20a40338a9f14aa2aa4015802d006200cc3e18869117a02041118387154e230c114839313e6017a554c2d31052035403380f10322045c05d80ab008a13c427a84ef00b2144c2de8505002e0c2c1bd843f118611741878311117a0d0445f4a55815213bc2798a54953f045c05d816f02ba2aa40cd85570b76145c54f4aa985a613cc14582eb01e206442788a82953f) (ReplayFast.packedGroup 6 0x168420e40a5817e02922e2c4ef1545156e02f8a73034110660bd8067083111c60228622883b13c454183b8814b04e405284f1014628a2052c139014611f431e89cf014906ae0518a48814b171409c80a309e202940d589e511a506ae09c817b00ce11c420e81aa88e3028c27889e5110d06ae11980450136028c2788a09014613c427784f3041e084c10a81a5035a279429785bb0aca14ac2de855b046601144368031037a07540e9825f08e10296119806702f6011404d852f0b76159429585bd0a26028c27784f306660d644448a6703aa075c0d2800505160a3c1098057101a02940d5435980ce011404d80a309e20c441ac8a090a5a16fc2848067008a13bc2798213034a06b442f8031002e034c3ed4359808a028c27884ef09e611dc22480ad0426069416d413580ce011404d8139014613bc279823515360b041078213042a069409a89eb11a614b42df85090a5616f428f8067008a21b43e2803106b104d60338045013614b42df85090a5616f428f864300620b7444487bf062204d216ec04505b9190e29685bf0a1214ac2de851f00ce011443787bd062200b409ac13500dd171609c847d0146171431ec9eb05a517164e782cd032205ec0338045013614ac2de85130af7028c02284f109de13cc02d802d006211243e58877015a296a2bcc52f0b76159429585bd0a26273c44882cd0322028c02284ef09e6221411a81a70446084c0e9810f0042008c145828f020a20522b4c28f0a891556115822f10f51436277823f095511f627880a308eb0ec4224441981aa0a3c4fd42dd88ee0b6a146c4f3095a1bda0d5c10f021504e609c841911be13bc27881ab13a223541d18067139e22341188477017e0a34462817b09de13c44e8850d11a906ae20c81ab017a155445042c1846a2a920d5c41911b206ac462813908320714148c0a309e608dc2e282ee851b019c051804509de13cc4e7823d111a084c1798231034a0a2c0e985690b6614cc04d817110b106ae4e78419111a04e446f839f00ce05ec0228233013614c42db857b083a06ac16e89c105220a3423e84ba8357019c0bd8233058211c40d543598c8601bc1ac8135826a005a20cc9cf027211d431f86df02fa019c20c8227047a08d42bc8883112e11dc05e850c883304e423a863f0832028c27980bf0c7a0644116823105de21ec17f887e8c7b13c427784f30426009c1bc837d041e08544e886df02fa019c022809b0a5616f428f86430dd60e1c31e463f93fa232223ac41909e213bc23a80ad06f6009c11384f3046a08443e9813909de13c420c837b062e0ddc36f817d00ce011404d852b0b7a144c2a1863d89ee13bc279838f00fa1bc4277863c8a8701142a188ce88eb02fc4e78139059a064427784f10832274436f817d00ce0114279809b0a5616f428f8475041e084c01383790c7e1bc609b86f30de2124437b4643805a01ca31fc37d042a011404d852b0b7a147c27780750dd601f431ec6430c7e124431e46eb8f7e1f14371c4770a1911d603380a309e213bc279820f0426085401381ad06f221dc1be8a2b006201cc3e541ab813614bc2dd856505b6075c0d582910975106609c841b08321b8c36f806702fa02fc0228227013614cc2d985b911b613cc11e89cf046a230c444889d095a1bdc24e82c108e311d423884ba8dc7106c05f813911b61b7c0be8067027b011427784f3139e084c44481ad04621b8a09cc4f109de04f409c89d107560dec46a8317119a00cc0338045017e0e545408227048623140bd849a827308fc09c8a808dd30e4c0228311067115860228338827304f446c83af11aa0c442b081391189171617f88b68273028c27982ef017e019c02284ef139e084c44681a5035a21cc018805b0a2616f4282801702721f322b0c13d072602fc033817b0927011427784f3139e084c44681ad045e124c439413d847e2a0409e85c508360ebc1d588d30efa15822e2c41b02fa019c3c683970dd104f609d8137027a1f042e286eb04861f1c46246eb9022028c27987c7118a0bcc177828b05ea123c42c45c58dd6019c27884ef0b8a0eac1bb837b06fa0c2c3f9822704861c142bc47f38b8a0eac54045c58dd6106c3e0813d026e028c27985c51186090c17982ef05160bd424788528f8304f409d87c10f8e23141218a7d116d1f361c9806709de13cc1078a3304a622823e3c06709de13cc4e7823f0f1a084c44688d9034a06b411788730062011427780bf0726026c29684ab0b7e0ebc2848a7f11a91f0620d86eb0f811df646182430ef91f063c688c3047a1df653e88b08dd7106c375823f0efa1e3627984ef047e084c01384f107560dea3bec4ef11a60ebc25546eb82760e8420d806709e213bc37483ab06ee0dec1be802706161bac0338705817e2892375c4ef09e6089c10946e9808a13bc27988530176273c11f8213111206b411786e390de124e04d803109251b2e46f83ed102914d629a809a8b8b204420d880c8b8313c427789ec8af313c427788bf118a274420d88c28ae7044c07d4567808a045c07d456189e213cc37586e908360fb440645438066016a29fc4511379149e53885a28a1b0114286448f822e2a3a051c9cf01450b4e51d88d70736236a078c52b0135028e05580a909de129c078818b014606460c882310466220a0c8c891045e2322051c0bf0322))) (q (q (ReplayFast.packedGroup 6 0xae015839507320e4c28b847d0b81017e27884ef149500ae05382dd038a273c03d80a309e2124c16e81ab014a00ac1d9863e805706ac05284f106f20b740c88067008a026c29585bd0a26017c0d585c11122016c0338045013614b42df85990a960294015800700060014016835f028212743e5837d02ba0854043407b939e06ac16e805f014a11c41d6813d09de0b740d58191015a019c02284f3094618fc256807a8947029416e80ad09de13cc109820f034a085424e83b3112112760338045013614bc2dd8565014a27dc0e9828b092d11c61d988d68357029c16e805f014a13c427788971136228c4e8889d094606ac45086f302f6019c0228233013614cc2d985b90a6216dc2d8852d0b7e166429585bd0a26029421b849d076e11c2251c0a7139e21ec119817b014a019c02284f109de13cc0568213034a1bcc16d42dd8dca143209ac0ad094501ee3f689f480bf029c05284f109ee017c51b807b07661bac43d405f939e029c27b82dd014a019c022819100be026c0bd863f0766225a02fc191014613c4295852f0b7a16ec289858f0aca04d4224852107661b2c027805e876712b41d9405f8146011444886cb00b6017c002810f14a6074a290c4f110f61bac45144f78a1a0b764e782dc86f312b43b4435991420fb440042dd814e0294372835905ba05ec31f83b3095a0de444b43b389e21da21bcc04510f6171423b850e85bb029c37282dd06b30644290807a85bb13dc05384ef015a13cc372820f042606b41128215004e0ccc0338045013614ac2de85130b3e0b741bc83b306b215ea1bcc4f109de0de41be8387077612b42a142dd90f61eb445181a705b9171605180ad09e60bcc1458a4f10f515e6232847e8927112409e4291951a0682053c9cf014d04f60bd817d1189029e05180a707220e545248516814f04f405384f3046e028c17782ff052227ac45642918af213d422d8493052115e6051823709e60bbc17f88468927029427884510ec504f605380a3046e13cc17782ff027a05c4423413d827a029c4fe84f3046e028c17782ff10fe028c053823709e60bcc1458067008a08c423b841d947e026a09ec0a7046e1b7a053c0a7027a0e440d5413d827a220c05380a309e211240528067075a0ec41d488bf0c7e230c23b83110c861ba219ac5bf0b3104f609e8391072a0e641c985c50b8104f605380a309e204f42244195846a02ba09ac045026904f60bd80a700ce01141d883a90322026c29585bd0b3e04f44448335083904f6033817b008a026c29685bf0b3214ac2de851307620eb41d480a5027a234c0ca847188e20d7a09ec06702f6011404d86e30af1029e0528067008a13c427780a70de2145c09e88c5117e05f44e888c30b8a064404d852b0a5a16f42df85130b3211c4249451789e213bc1cb83930a2d04f637880a7014a17140c8870500ce05ec022809b0ebe13bc27889d10a6216dc2d8852d0b7e16640bd80a500ce15e43b28437046a04f41af83b70ed11bce37987668def011404d852b0b7a144c02d800505b51bc605380a500ce011427884ef015a0e4437888c5117e05f44e883af1186064404d852b0a5a16f42df851f0b32124c00384ef09e60b0410787c3042a0e0403946f18722029c0528067008a05ec37881910dee026a3b2c8d906be0b041c087c88def13bc27880a50dee15e23afc52b0b7a144c238470589e213bc46b86f78ece1d94379c4910ed11bc60bd8391015a019c27784f307560ebc4698887045e026c295852d0b7a16fc28f8599032a0d7c00382c1041e1f1410a8072832b0e0416087c4814f029427880a70b8a06543788882832b029c2e28191072a019c022817b032a026a19ac38105821efa0cac045072a171429785bb0b1e04d429685bf0b32152c29585bd0b3e144c0bd80a509e213bc2bc819506ee0dec1be830b0776297c2b0419589ea116c1ca8333014a019c0ca856114ce11dc1b2888d107e12442e14195814a019c02284f1000e004c188833500b2050442981950ebd04d6199833706760c2c188813514ce236a053c0a509e2029c44186e50de318fc375c4770ec9190e2c685bf0b32124e1af838105821f0a053c39506660914033804502f61b940c883b3013614ac2de85130dd6124c0538133014601143218107021e01640b480310fad124e033817b015a13bc27986cb0926084c1f681a505ba1ff2375c52f0b76163c29685bf0a9614ac2de859f0a2605ec1ca80a500ce011427884ef066e0cec185800700260de402c814106fa0ee42bc819508ee20fa372c0ad0dbf13bc2514643815a13bc2798894814b02fc052463d8c7e090c0518a0c8c47026c52080fa8273090c25340a5827213c405180a508910a3604d852b0a5e16f42dd85130b1e188c19b413b85320bca09ac4f109de0dea052c0a502720eb41d8813b117e04d40e2413b939e04e41d88135014a18fc1d48391015a13bc279820f042a0d6409d858b08ee0a3443d43598a42019c0228359113a12b44fa4521845a08c443d4135939e029409c83b10c7e0ea41d685210c8618f4160813502e21eea31ec4f700d60e041c6863c8c87299c2c5463d89e61b92290c1390722019c09d81370c7a14841608135814a04e41d8863f07520e4409a87be8c7b029409c83b10c7e0ea41c88889026b08c409a4521805a0e0403885210b7e) (ReplayFast.packedGroup 6 0x13cc4ea41c582e60712286c1730acd142e0b98a448a130e542b0405b808a016a02ec04500b90166022805883a701240e9407380ca01ca0a0c0670281051603381448673012c19c406f80ca01ba1b0c06906c10cde0258336867b012c19e433b80960cea0a1c0670285076602481d883af01240eb40ff808e03fa07dc04701f503f602380fc81f3011c07c435f80d20d7a1b1c06906c501c6032807080eb019403a436580d20d9200bc5bb002d141e2dd85a88a0b16ec29d40f18b7a03c2216c5bd085913de2de859689eb15fc2da44a38afe169224ec57f0b11125e2d985b8892716cc2af448f8b6e16aa243c5b70ab110be2df842e88fb16fc2c144758b7e157200bc50b002d10be2848016885b141400b40578176011402b428781aa011c517413f82e204fa0efc4db050d014602881de859713cc16543e189b20f82215c4f1085510a6278842c87cb13c421743e389e210a2082c04f02090436027810c820f013c08343df89b20f921d9c4d907bd0de626c83e286bb13bc243428589b60a12144c4db05110a0e26d828286b3136c4e3433f80a226c2015c02b0f510b76091819a80af2a6402b413f80ce034c0af813e85af114c2ad4109809e0422085c04f02150b4e11580c105ee092a162c17b00920a3c54942c180a60cfa153c0a1088d09962d9857c844315fc2ce420f8b7a15220eac065016e085c01b806e838b034408880f8835700941984191804e0cc20c1c04903a9026e298809a827b0124147841c8147104c22e407b878e26d202fc251015d00ae4e7802b00f6017c05181c4814f16dc29e40a380be028c27884f304860bbc17982f5051611d427884f30146056c0678a1f02ba2804053813d091e060442c413d8fee05dc408402b80f6029c044809500be00ac051804509de13cc40f8823141608f4109821505de0bcc0d288ba814f273c053807b00be1e340e240a7939e017c26784c5014e04f450087d31522288c17f82a2827b02ec0158818814f017c05184f109de13cc0538a5102b5029e03d805f059a00ac4118831103e029c1cf863c814f00ac41880691466017a03dc05f0056028c26784c509e608dc17782f305fe1c3c151405f8056028c27884ef09e6017c414815b004a01ec461837b015a0eca03dc05f00f6273c441407b8056017c3ce807b02e6212203dc1ab00be225c015879d09e2028c3f281130fa61e4c28985bd0a5608a4034804501360e441ce813c80bf273c278807b0056028c02f8a290305017e0d5855509de13c403d89d106ae00ac053805f105a221c05e8a010581029e0d5807b09de13c405184f3014e056c01284f706f5029e2aa878d06ae00ac02288371046207c53183a3017a1bdc287800d03a901ee4e7820f05ba06ac01580a309e206441698a0100f605fc0c189e5101501ee0d582dd041e064416987d314020b5c16e81910356083c1698a01099e1314153802b04ca088403d839f06ba029a110c2c500d213c427980a302b6033c3e98a01008a026c295852f0b7a16ec28985410a0e0d641108a170ffa124c3ed422180d2011404d852f0b76159429585bd0ada147c10a802b04ca09344fb8491092e0b6c0eb835b000a069c14780730ff208843d94359808a20043ef84f510f50b4e01580a3106e208c418882d103e01a41cf82d313d6060a169c0bd008a026c29585bd0a2602f401587cf0f26047440c420f939e083a12ac2f70331083e16e81ab032211f410784f704a9083e0d582dd032211f427884f30146056c011849d08920b740c881ab08fa28043e984f109e6028c0ad8023019e127419982d3008a128c04d852f0b76150410782dd0356064423e8a01094613c427980a302b6033c3e9833305a60d64162821506f1128e199806911b6203446c8a6707da17221bcc04506f227dc23b858b059e10721acc89d154e20041ac806913f5127627784f3015a084a23ec33305a600ac41b8831103e11f40ba881888fb11dc034802b104602f402282db034e2a1c40e42c190160b043f342d7911220343f482c1851e044c2a242558056028c27884490305083e3fe87db0f2e15ca0d5c1ab046a0eca0d5c9cf03560b0405182d70056028c27784f3105a014c11a820f04aa02ba0d5c2c1014613c4224849d03220b0401580a3008a13c4277818303560d5c1bd80250616279c41b8a6307460ce42e7858f0b7614bc05f809a86f313c427980a302b6033c500802b030620543658891051e02fc4fd41ab893a00ac0c181910582028c0d582d7846a0b5a0d5c0bf06660b4c0158837103e20c423b81aa85af13c4279847c8583079401584a305ae060c24e819105810b5e05680a313d60de2160c0ad014613c427784f305ae0b02283c045102a1fc427a8890858302fc1c880ad0056011427884ef09e620b44e8883115360b041078069103a1edc10a809b00620e0431b80728947127425184f789e602b427784f101460b5a27ac28f14e9128e0f2802b106e08cc05f8391103e11dc01580450582141c3db449d84721b7a23eca1f02b6007c23e80ae8927044c02b447d819205b2238ca270a250ece01580a309e213bc27982d710510de601580a309e213bc279882d05af22540ad418382fe060c4088a01106906ae02280690a221ba2015c0bf005504f622488c4814f13d431f830710ba0bdc16b40a585660a7a03dca4d1145)) (q (ReplayFast.packedGroup 6 0x26ae25a86d491b713a426f874c8eaf137426f875688db236c236471b89ba1c6a3f8c1b50fe125c620883e092df0fc41f043c7878e1ca23a5c3c30e95250619083da90ef118443b864e896703a425945e581ce179210dc2fd04360594140493d829a05a245ec1bb1179021e0dd827a807f00fc043473b8d26197c39d893783761fc2480c1bb0a6115ce0dd857309da0f643e748df84de0b7c16548dd8fee1b32321c3570c851d8618c83a706e91d263b083f90e91236e18e837891b30abc14e42c787f212d213fc133058d097e12f827e91af04dc16348d581d6186a150c2a111a7061406c8154919f0ffc27648cd878a21da2ecc0eb01d21762382c3c30e091cf639e812e9193137c27548c589ce137c34e470581d61c12461c0eb0fed22fe32080eb0e8522f60758280896f12dc24048bb80c604b22f9c3f90be5215642a88b1889a114c42b47df87e2113422987df07b22502340c4b50d01215642a845111b922b61ff86b48b3702fc2cd482d831a04322bdc0bf0af50b5e05f82d68f7702fc4164241861e090221cc0c50f750b7605d82dc858b0e5c21c417d845e0b12039c03700e505160be81448fd30e8c3f4456f817215ba037c03500dd166605c85988a8704742a1452b818614aa290c0c10a4122161c98884888b06242224873831221ca42ec03510b904ee0c5813a90470364411453d831e14f20e2c047038903860c480e08b7f06242df48a7847626ca451c03f039922861bb837507920c5c1bc489d8036007410680ad06e9226e23b82d8912f05342144895876208fc057480b8376202a443c14d110d213e08b884e9123285402c45bb823a00bc2dd473d8262042a38cc3ab0a1f08fc24284a485b30b64287421d843a144228bc73d06421c62212c02d0a2d03860708424848701340638242911b114c1df4889834e08bc0e945c3818e170a443c3c908552216187837f06bd06be0d789d8888b0ea4222488381b229ea3e0c48908ce0da41ae44a1805e1f0209ac135094121ee020807e87f70fdc1fd83fd0e6921de12f84ba903b11dc40e4873884e0552437c28b05d121b60c0886987da03ea432c1f303bd217e0bf884e90bb059405a80708a170a3c2854073842e01ca42cc28b0839214e0d381d28ae706ec14042238ae6088a427c22f0ad121261b5835c888b109c2224847891a01f41c74829834e20a23f3c1790fcd0f6e1e283da908706ec23747bd8f7a016216cc015000a0b622e4c5c900e120fe111851303a203c241dc525049920de481811911e120d608888f0906320c408b811d126d20c649e8113129d03fe0ec8a1901fd20b628c8591066e001c02c482984520b6a287c50f0305208e0c28127020d207e0d3881d8462060a2cdc3b90abb15742d1424187260dfc1af83230b0a166a09dc241027520661c38815862e0dca212c42502b5051620d81449023109c4dc480d855e0c12156c2ad13bd202e2358809896213a2402c45f08d106ae00c81aa9003072414447fd864211a23fcc4e109d11fde12f827c8fe70d6c24047f188c211aa3f6c3c507b906ce50a80f8836306c40d984d68fd311dc19d47e781aa188a3f2c069073a03c2389c3d906fe1c4a21cc44d08711f7e3ef844d08a625c23efc9ab08a225ba3edc0c9043e020a3ebc1870592054a3e9c1ad04151f3e230846c8f9b0e041bf891c8f97092417c45c58b8a0cda3e4c923023624323e3c02d070201c23e2c41b06bd15262a485228ac300ec2b047c3847a02ba3e0c0bd00b114e61ec853900b11efe06880d5121d14e629c80ee8f7b10bc28a4623808e188a253c0a1013e129a3ddc4ad049d1ede0c280d902190ba60c382c9047a0ba211bc23705e51ece1d889ba8f5b0f0c1f983dc8f53117c25d479d88be11aa3cbc25306111e4e15b82848f1b0cac1ef477d8792278a3b4c23d05e11d9e27884fe8ecb0f241f0476387920de23afc26903bd1cce03e816c8e1f0adc144470587ea0f72379c14d08551bc611e82ee89670f7425984e68dd7092410c46e585760c22371c4df09cd1b7e26c84fe8d9706b4106464388c2120225fc23d059212fa31fc0490b2629745038a61001a060a31ec069073e03c231bc04101011726532858c85b30ce4238805a80df0594037426584560bdc413826505b1171623880588b8700f404045c1830a03640a945bf884a1cca2dec41308b116ee17b817500ad16e60bf828f01f116de0a9815701c20f8a2dac03100b516ce20b8448858b0a3c1628a1903a516c60fd89008b5710cc0cd45a9834e088c141ca1303a5099e13382828b4b0e5c078459d809e062c0574599805a0e1402c8597952a01c22c7c18f0485162e22983b88b130c3419b45838762157a2bfc3ad0581090e12189c28afb2a1429383b88af7114c542857394e6066a2b7c38500e1159e229819a8acb03c4510456187b203ba2afc24309510c5618a82c08abb29c402d42bd89b60af22adc30d067115662cf83b88aab122427f454b94e22a122a4ca7100b1150e0b8815f005e015a2a0c17d01e114f612182f08a63097c13d44cb845202dc01b82170a610a9608b8286853b0a7426582a48a7708541be80828a67295c19c42d7808a0b5a298c0650add0b6e02482da883b012420e450f8096143a297c173146914b605f83b88a570e5c2e145218456210a20cc22f0831145e0328a968a23) (ReplayFast.packedGroup 6 0x10c0c881cc8d8b0e4c1dd46c180860732356c4e7096211aa330c3a906e5176e2ed86608d4b0dc41f142b185620c02154c2a913bd1a7e15482668937011424d4651805e034c0af80bb0282194402c45bd83020fa42de46998742162234ac39b06220cda347c0d302e2050229cc02f0a711a2e186868787b20c8a340c11d022e24d233ec985051e264233ac0bd00b50b4616882f88a670e8c0d38532884312141ba4137826e1082335c34d06f110e611684388b8b04442e242438a02116a05bc18f048501ce05b807280df02d40374669809220fa332c047147909960ba8264844702ec111453388ee14cc40e45c582e616f2286c03300b1000e08b87bb1392143400980030b89198e13682848cbf103c1f043dd81ce0f72265c98b12ee24b4265898482030404151465b818e020a32bc11d022223ba328c9f10a290f361e483cd02b5052e0a5802888db11b4388464d906223dc41a88e88c0f11444944605831e0b2a300c235041517de0c281068adf00e42b745ef84d20a122f6c18501b204122eec18702b51446288893f11d6045c49c45bd81a203ea288c4eb11e604744a844eb8222044c47c4079813a01e226bc3ed0fcd11b637c82cf0dc1110e0d7874b0e5905260a4842a8297052c0b443c784d60a12178c2a301ba135a135c26b04da00a2103c4330e55077e0ef820680fb01f41c642ad8c0e10cc30242758eae13a212ec48b09de110a103c3c70e01077e10383f5040e100c2f7402189d60fc432d84eb07e2021c25b84eb07e2077c0108087055a09d433a877f05e2028c2de84fb04ba11241d48511071509d627581df055a09d4236865f07ea1992236c46d07ea27a434e446d93661caa13ac67903be09d427542f18bee0fd42018600804309bc010427584ea0ab615682f107fb0ff41fa84030c090ff62fd83fd0e55081e37f83fd0bd900860a689b10cc6081c01043f78e86183c1fb875a878f1c0c1fb85f085e30ab43a3861307ee1d720efc4eb07e2077c25b808683bf0f1c0ef82f1127a19d4230865f0c9a194433484e111990bc60ef83c709d611b41f8893d010e16f412e8449015a0bc43db88ba8bb7176c1fa84030bb9176e32b83fd0bb511b623686668bef1c941fe85f68ccf26cc3fc86bc88db0fd42018601126e17821e3c1df078e11b2331c08713821162288c31d10861aba25bc77d0a21077e27583f104d2021c22c825d096e053422480ad0d96077a330c65d0cc60fdc2ef465b810e194e280845c8c9f1edc0b445118656278c1e5845d09f60e2c4e2845889d713b436c44b5842e109224ac3e5089111b63568672878f09d433c43c586fe166a1adc2df10190b1e33b81bb0d6109760a389c080f302842244021810e05344d88079004202bc1b3843b112d06be1e283c6810f021c3b689eb010e23243aa4087835e097413482c706b61a94043866a86b706bc26a835b12de27ac16381af04de27421adc35b0d3227ac16381af04de1a1c23686590c9e199c27083c510ed11b64f489c686b727ac23082c7035e09bc134825d0cfa1a34270868714d21a7a163c1af09aa0b1c4b7835a858f0b1c0d7826f04d227ac1ad83ff0d1e1b04480865a86b706bc13789eb058e12d436d42c7858e1a1c4f58461035e09bc26a835b09d611b424a83f107f21014329435b858e1a1c4f581af04de09a434a835b0d010b1e16389eb035e09bc49b866109290b1e4f581af04de09a43458511058d1a1e37981af8d0e06bc3a94687835e1dc2321c32906f106be0d789eb0eb21a620d7c9eb0d3210141fc83f10d0e190c0d786c50ca71774432816907c2194c09983c108451b161f881bb0d8a1f3a34cc4ed13d51a1e4f587690d8e0fe434c89eb0d8e190c3b4873b06b70fe44e9886506b61a1a39dc9eb0d8e1da434546c793d61da4462468b87f222b4345466187f20ffc32b4643835e221c4f588c90e9913ae32186c709d61982363c4ed126e1d2234ac69509d91b1618e83de8c87137c27086c68ae7071c0e58028892b12d432841af835e233c4f541af892a27ac3a0873b0f2606bc362449593d6190c46784948a231a0425a85730ca1125632f85110d2606ec24a83f90e55144639785110266108439545118a22077a362c6c5136e17ea321c9eb119e0534288865f0e82190c36287f1126e1a4a321c741029a0a2c32184b693d71de436cc6d90cf11bce26a86f28db31dfc36c8275926e1ad20d7c2690f2609d40d749d584d20ad414247f185560d6236cc77f0fe21d7a0d7c2a9035e2752356c6d90d5927a60dd87cf07b20a022fec40307ea17f24f3c7cb0bbd09d60118274938f240435f46439382190c21446f3829a271c37949e5837609ee13d84b908d52776230847e90cb0cac4e1476990ca0a1233dc3a906ed1636507858c896f1da416542c78cf60b1c34542f185e22772259c4030965107e15d813086b70d6c22684b7083d276627386d789c2137436b49d591be0b7c0a386a1820e0a7234ac6a107f21a52232c465092211fa351c6a308661a724e9c40507f2178213ac14b136109ce13982750051274627384df09c21b224e7c0ef1422066a443c3c9110e05344e3c3e50752270422349c388220f7a3a9c9b30ea52706054818f13b9086e124821a937b092425749bb83761e723acc3f90eb126ce26f84e88db3240436c446d837611b24d8c9d30595)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc492822f0452114448d87f1150a146424382f903410a9605f881683a3003c48f81d1069623820e8c2d90c4e245411781d112361fc441982a485b3003c48f80ab05b215a418a891c8ad300cc2b442d9801e247c0b7834101fb2474019849b00d21cc2054c059000e0ce2007c627122a003c486818b123608bc48880c301fa23841ca82d908ee249c05580a9095103f61ca800f121a0614487806702de189c48a80491222030c0c5891b045e298452e818d124a02ac054835312460f9c3f484a9124d003e1ca8627122a05bc00789231222030c07e83ed124a063c0c4891b121e1efc117828f00ce199408b835311c112be0fe86f281fb24441ca80c30006205a007c91107d60e543138915009205bc06180fd0a8e290c2ca84a3066e1fa42f2800f14c208a425740fd8232189c48a80fd103620ba353c6a711c120de08b8910906b07bc4894833942a2a123f8c18b1222045c48645698fe2189c48a804902de28c4033890f030a061c2b448318c4e24540b7818d031e2434415891a8ad315a448d482f851e246a415c84f1221208605e8816903705bc0c58187031e24343df886912490a960c5818712220a9448642938526246a40bc53b11c120264888919024607f447047f19246048c48847e7822e1f7e07f88e0854b0a9448741e383c624623e7c0bf0935079e1d782c083b30e4c187836081ff079c48c4011922e07e448c400d82fe011c147800d14c227ec53b801103b10036005800d01fd1ee617f853c8e030fb4380453f872e14fa24ac18f090a12523dac47b042507c60f88912809b013406580ae8efb05d411580f08ec30e543aac3930e6b247c398c6db12411c8e0e98a1315091c4e1148395009603141d883ab124a2484034891102ee1144078859f072a0ee41a887cc8e03043448646ef817e016a362c9170d4f07dc48c4297852e2462149c29312311a5e34186488d1b11dc1d18a5d14ee0ce4344c01510391a0e062865984621df2324c8e103e307c448c4569921a1f242b44647922e08b4062877d0c772454313c1e91231189648881710f6e243a29dc1fd12310ef60628399095a0ef429d824c8c3f1b5438682cf0ddd046e4b488f70236253a30cc11b0242048c4994617817629ba30ac79505ee1e6a305c7010c4a03ac34245fb8b3617ea2ffc38506fe24822aec0bf0aba178207ec17307d603f22f2c395111904fe02084d9062e04fa2f0c37f0d8916ae0bc89c90a9e121c07d85ab028105f60d3817c8bb302fc1df852700b1170600983368b3717642f2861e84c705840cd415387ca054c1f140e384c6038c13e4225844a1a422bdc4d909b61ac43238742878b0eac1f1422586421a22111c14d11bd01be037869707b2088c07486030bfe2024234422389b61a6c26d84030bc101be03782bb07e204c415d84f903f60c220b3c229030504b60f9879880df018c1f8810f025a04c4159806f03e6059c1e2822306aa15ec229822488e311c402e422580c60fc427c845d0c92182a111c3f109f211741a182250e46212c43588cb116205dc11143c587e213e422e812d09b20c741ec8355044a22c439041ab944e16020b3c06307e204c4159806f03f2059c096810f09b20d541e2818d0b3606ac086459b8af60df41c3859b0f2a1e8c3d080c508a60e544df86948b3700bc2e084530726166a2e0c8d108a60e542cd457b80821364426878b005e01742898a270d2a1f3c09f8850878b13e422e815d10aa182a0b3c3f1025a13e427e834308ba08940b386db0715089626089cb0f6e1b6c1f2416782ba13040b383e311a608940af84530f1220bc419882b005e0e5c1e2422589820f8c26c88571096214440b841b0e25059e0ae806b09821d844dc842b02661704102816707e213e422e84d909b60894229868d0e6a1cc44058658844b0fc427c845d02ba136c1ec80eb0fbe226430a86a704921a0a09fc387066101be03183f1026201bc0b684fd09b61e2c3c181f303f205943c782250f2a185c10b82ed0c3101be03183f102620acc09687b707e213e422e8755021e00bc02e8515141e018c1f8813114ca01bc06980ed0a26083c0b68627027e1ee40b8857a827f10940dd81f3027d189e313863a827f20e453c813e80df205c3da81f303f201bc40d82171041172605c8695070217223e7c30b0f770e5419b472386861e7a34bc4d90e520bb4391468b817e1432318c62901d21872313c4d90c4e0ffc318464982d204c409682b30f6d191e074860e8c5b00ec345460b89b2136c316869701d61c82156c2ad0c150a8e14f82a303160bc408346158c8e18540cb86488c0b0624302465b81a205cc4e74463807a196a09cc3b102710c7e10b8015000e158c532847500e60704231831f08d1099e15582668efb0e8c44d476d8166016a3b4c175018614d23acc23f04251d563aa881702ca1ed23aac16302be1ee23a9c8370246045c4ab474d81aa03ea0d8c1b104151d2e1d4842710291d2620b84368e830ea440a473b82e6045c02b472d8362276a395c501060d1c9611780f08e070c441cd83388d0300b402c41538312054a085c18d0215195e340865711cd0a460b982908dff05cc3798291852203e2379c1111231127624e85288acf030c2b345f781b217da36dc3a706320b0236cc63f0672127e007801505b50e961d2849e8d8f02f441d805a8323) (ReplayFast.packedGroup 6 0x20840bc801700ce011c1108aa113e2033c00784a705e6121415f808a8127007c0578093094d08860f68145124e024448f801f001e0e441cd80af1242079e24284a681b7024448f8395122e036c48d8821028a249c054890d02f2019c048891f002e033c00f89fb07da24942c781258a76033206dc1ed104205144938627122a02a4486817900ce024448f8047002e007c011800f024a2a8420c81e713e20cd41f682bf124a036c10980af08f61214490831106ca105c03c4125812204920f6c17b028b0a94048891f0746189c48a8477015224340bc8067008e005c4138535140e165411081ed122e051440e88e1002a001419e80f5146107b6054890d0c4e245448c8091123e0e8c0bc801700ce011c4138a0708ee07b440f89128443024448f83a3015224340bc801700ce189c48a84770839079e054890d00ce011c13289108123009416080a9121a005c0678391075a0e9c4928921030201a4152809104ae188a048c2a5015224340238391075a24940c08017074e248403480f10a26024407a83e912460d041a4891d0a1a2382048c0a9121a005c067809107220eb41d389251242060403482a513f60fa41a38922812302a40f389c90a3214ec4708091122e08840f8c821150902460f8839901210a46148805a852719d4148c00503a5079e0f380a9121a033c07c82578a762384110c3470f9107c611a80a9121a005c067801f001e02bc02680b111c2244408b817301f219944e480010a3201620f3c0a903c72434085c173122102460488926815302a4085817b847e249a085c0a9021608d448b410b8216245411d80a8828b208423b882903e1042e1cc88210216012406c890f00ce005c53080a9015a0094160868d123d042e06c81e3121d02a601280a902160b0448f410b828a249c00f800f015202bc0588293122a0364487801708ee0e8c0854145815212a2085c1e30db1037614a891881530a94054891b01ba246414a862481bb0e441498915009203644878067002e026c4138a610a6a153c5038a5d0442036c49380dd074e247c23b868907220ce206ec0d9121e019c00b839105262454024809b0a9e14d411080db124e298452e80a91236033c011892101ba084c15f81450215037649089270722019c00b80490a6a08845308a7114ba11ec06e841b021724941d6891f08ee0c4419c40dd87220d94188830f123e24741a2834111c20a4454240db8722033c01183af07620eac48f89251242106c0a2831104ad02a6149891500920364487806701b6005c01182cd02f602a415280dd07220ebc1d883ab0a6a247c49289210442106c188810b06c9037605480d9059a036c01180dd1242121416240dd804a02a406e81e7123e0a9406c890f00ce005c0bd8293122a012416c853504420c44255800f08f616cc1b240dd81520a9406c890f00ce005c0bd8293122a012401280db01ba0b6429a8221059a008c49282f11242106c162847b06ca0c4417742f1890a10ac1bd42ef83ce247a16cc1e7024b0e5448f40a9854a02a2085c47b058902a649380d9121e019c00b817b0526245402482ef0a6a08844138497015224940858477123e1b6c49083430836221448e410b802e0e9423d82d881530bbc012857f123e2464149891508ee012406c890f00ce005c0bd8a6114e22974178810b021e049405488e085e30a4c48a847701b2243c033801702f62162177c3a3073e1cd216cc0d9059a036c01182c58596084a149c2970046014207fc92701fe2384139c1e50c8d095e1b282bf0f69078e0b88910802f089c011801703c6014210ec0f90fce24420f1c01703c6245c1158292812300940f3408b828a248200bc227003e003c48a8231124e005c05784a7122a08bc48d808b0592005c1188927001e02444928093892a0f442244091922a08c44938485124211ec117891b01160b2448782bf0452245c0078227002e013447089110132033c20d81450a9a1544538822106ca0d8c00383110f9a247c1a0813d1245022e48a8229122e003c1138017045e246c00f80af0046276c12b86f0802f24541148917045e246c11889270116089c0678023001e1ec43d783b1124a005c17982ef04260a2c138891105ea0bfc241845105e20a6c37f890c802f08c449383ab12420ebc48f83110762249400f8229122e08bc48d809901260244067802500320afc13982c9121e106c0a2854d0aa208841b2847b043a244c0d3801700621a9a148c10f001e1f2452c891883a305dc488416f82ee14fa09ec0bb01f7048c02c405d8ad628b42ca85130672001c02e400f854a03ec1cb8925001e20c4470400f801e247c2b48627122a03ec1cb8925031e246c0c6890d051e24440c487bf054a114c08c86c5052103ee0b7891105b2238409e891b0316061c0c7890d0f7e24940e885b912460fa407d854709ea0b122dcc2d911c2003c1a4891e83a3003c48f81190ad104f615281d105b223842dc8911001e247c3138915009205bc117809b090e04f4486818d124a114436281a106921bda362c2f70d891bde4048922827b189c48a82a50b7205bc117813c8b730a94007891f0c4e24540338091121e06140c38189121a246c492800d07d215a61a4892285b324441528627122a0b6403380010016243c0c28187121a246c08b88910b710b6648882a503a2189c48a816f1062)) (q (ReplayFast.packedGroup 6 0x57c34741cf830a27e20bcc12305ad02d608a84ea815302d4131403782f21d32003c037000e24b201bc1a7103a28b428980370dde240c07181fb1315001e0d3881d0ad6165423b8079132e29dc2b88231036a073c0ea899f070e001c4c581ff018a12b4054846283ab069c40e856b0b2a11dc03c89970082075453b8571094608c41d183110dd2078c481898b018e031421c83bd05b6064c4b441d588ee173a003c477103e28b428981e3000e1bbc0ea41e388ee207c2b585950a1207560fd890283a7109c4e241d187860f720dec77b0f0212443bf40e3834e012410b803700ca158c18f8a6508ea10bc0ea80e3037906861ae8183847e12a20bfc96512a6045c47d417b88be1ff20a8c395077500e601c8323093a01c20a4c1730335049608f856082370474328408d880e169c2838a270aae0cdc04b808d0335042e08f856714221582083c22f0f9d04161ce87c481fb10f40a440f38912212206ec0270416084411f87c0812719dc33683b70ca9022e1fd808b08061014390408f89f60c0a045c3fb0ea20fec200872880fb01f430485f907e6180a03ec07d0bfa17d203ec3ff0be5014e280830480a31d4c08d404f8c9e04aa026c18f088d007e246807c80230304045400f81861692001c63b1232000c11481f9122d000e3b0863b009e003c486853b11c2000c0298913011e1464243801105ea24440b986170a5e0574033801e802314ec47080531226069c00880b1009e023c2898a2d03a60a2c0268183001e243402882e90cd205e4487408f80a6244c29d88e10062003c4868011016220dc02c405383e62462028c00f121a0044058853b11c2019c047890f10de1512027c63b001e243448d817f002202c429d882b11c10136007890d0a7620dc470400f801e0494008400f8006003c086804d01ba246a026c0110006003c0868107021e0a2c058853b11c2013448a822f0b5220d2026c003001e0a5c0864011809e247c0268011075a07444924011809a078c028804f123e014c0088627122a08a429d88e10006003c08681070516043c0798513145a074c0eb80050db60c540578921123a08fc049892681e714ec47081f100210136028804f123e00443138915045214ec470882101fa01440088627122a08a429d88e1104201140268a61009e247c0348921074e0c52026c53b11c20044313891514e2036c48e804f123e0d0402640db80661bba028c755009f0ccc0088627122a08a429d88e11042003c3418051072a249c11f80af009e243406d80f300d21c6449040f3808a03c4530849b051a144c53b8005150a03d40e940db82fe246c0c08583124902a610a824c812717fc2ae830f0dde124428984f706c102460d380310dde0704249851a811708b45304079872a156a028c91f122a01e44898051124e1a0c40b40798452012c15283910006003c34b892707560ec4490892500d20c440e8882701e22984503851314ba0cdc380828b05221922028c229075624841d8892500d20a941c8871311c200c40e8849a809b08a44108003001e29c453b8a850526043c3e4828b0209007e3eb890e801b05d4006401782ee1f92006c2f70341000e048891f072a0034026892701b60a9400f8091123e02a44868017019e24440b980030c4612bc470404d8122247c028891508ee0a9400f80a9121a005c085808a801b007c02889150122247c054890d002e0a9411f892708ee003411e891a803f0a94054890d021601e448d823d003e02a4486804d01ea011c00b8a6114e22a1440b404d81262494079804d124e0ec42544079815224340288915008e005c14780f3009a249c06d8a6114e229dc44482910c92244a026c0f300a22454048891f002e11dc20e801f81262494026890f003e003c03489210752109c03c80ae81e7024c492804d121e003c05680f300d2248407fc427089103ce028891501522434023801714c229dc0bd8091123e005c23b81d680a308ec054890d002e033c01182a501e603fc49380db00a20a2c08589fa81ff07ac470809104e6247a079c091123e03fc054890d02a203cc07a82a5008e005c06780db0136272410e41518fbe02a448682a5002e033c01181ed021605420f6c093124a01344878025001e01a4000892100b20ea421383730a3a11041be84a308960ee20a8c66505160142049c63b1222024c48b8091123e07b449384770152243400b891903ee02ec0a841f783020fb404541ed8126245c11c80db03da244206dc04d121e0094011806901b624820f6c093122e0a94054890d0302024448f83ed002e033c31181170de605460fb88e08127024c40b4145890a1d62049c821015224340c08091123e0fb4026890f002e0094011808b08ee249c0498069124208fc06dc3ab090a084c0a8837a812702a448680170302024448f83ed019e20dc311408b8c7e127c19e404d811605144938627122a02a4486817900ce024448f8017019e003c11c82a5012601344708911022e0e5448c84d70cca2494145828f0f72246a049c145124e02a4486817900ce024448f8047002e0e441d583b10a6a248449285950125022e0a28927015224340bc80670122247c0238017122e208411085350b2a022c1d583b112422494049c31107da0cda045c0a9121a003c0998145124e245c0f680db0516189c48a828f1236024c492801f015e) (ReplayFast.packedGroup 6 0x6ce4ab8903051601444a384a101a206ca16cc66b07c10b5e157819c859f14044064023804600640e642c382e605c44ab85f712bd0afe4c2898b0452240c0ff80bd049608543e942b986de0f8a15bc43f0c9a0ab4482896b12c2150c4a442b587e2194c03e42ab837a1dfc2bc877a8547073c0b442978e9e0f32144c501033a0a241de805e85130b8c182428589a21354151426d8e3e0c843a3426987ca110211fc23f100a19c211fc843100a1aaa11bc4ef067908be206878c843307ec47e42118a4e2a120efc88302d1037e1e480de83a3232434e41cb808a0cea0b7c0c302dd037e1de80de82d712fc0b541c9881a11720e3c34d08b906861a6845681e70dac079820503420ec4055829682b70dac079815304750456319862907e618ba014c01b00fd009e01389df00510426217871c81fb1d8c1a687648107195c49d88f502262532013c2ab01fa0fe4013808281fb00a40f9875e81eb140c133406d80da086206fc0fd015d037638582490cdd02763ae861301ea1b82041c6f90e220b0c37040298bde009c01483f908da0bac11b4029850a00a406e802907a20074144808306e209b4084802705d60b641358945013a0ff4309811512a902760fa81e1013a014416d409d868e0d3406f408f86a61172041c1c904da05b40478169010602740ad41c387f21b820dfc1bf000a070a0d1c6ed0e120b3c3674153813e028425440df89aa134c18d83d081bb0e6c144402980520fa406e40299002037401480df004e0fe40de86790f0226f4388402980521de43fc86d4805303740148153051206d4237846b0f3a12c425c851709ce199c1ea832103461ea428b87f90d71068e38d851709c61aea0a9c40f034500a614481c7042200a406e80df81be0a22014c289005206d41fc877908de1e7428b40df8396071c1b480df08ce0e3206fc48908320d7201fc71f00da1912014c02705d60a2414284d504da0744236837b079600a401f80df085210fc4b1894b1262058c3224029879600a40a9836d1141074611781a281bb17bc40080dd051206d40e8861307fa1ab44d541d1804e037414481b5047e0fe40e885db03be1f2c1fb41d18eba1d1c0e88644847f187c23683fd0d5908de09a823e81bb068c14282890392009c134826d02120fc41a982370c9a0372154c351076509ae1fc846c84cf13bc2aa423f837a265211bc4ed08d90376276860f13ce17c2047c26901ba09aa014c02504cd009e15a823700c6009c20982b7033a04bc128818b03de0bca013c23707d208dc1ee82b9004e00a420881c9042100a64ea82b513be08dc03182b5026208dc16b82b507ba0ae4012802707e20c7c11f8489011e0afc01482a8847f0fc411b82d7056a0a2440083dd057208fc1b4823f06e20aa64ec843284cf0dc40a94237856a0aa4280830903de0aa415a826706b21404029823703390aa615a841105520ffc16c807d082a07d402882c488671dac38f877912821d1a11fc46706ba08fc3e9442f86421d0a214c7710ed610cc3ae42db85b617a2179c69f06b20bca210c8df05be17dc14e441d8a02079418442c5858a184a1b4c3690571106611f820a88230ad41444003805e00b400140e3834e038c0b342bf831e0afc0264237846e063c22d43278ff20c9c27644078db60d52088c0c302210a3e062828e8443137c11044018186100219bc187066d0f2e1e58642820f00c408340d581aa16aa202c0c10ef9003e0bb800e8807282c3964401872a162a090c1210a710ffe331810886f70dec14443fb87e2117403e42b985720e321fcc6d709d1013e15d804e87d30ae42f743dd83961c3a193c3dd064e1afa1eec3ff07f21af21d7c253075d0cb627084dd0da10c9e1fa86c885b30b64142832d064e09aa1e8c28903960e321e7c06308290f1e16f83008787094c0ce42e782060b9c14e42e59206251c08e8968854f027415342a185ca0b9c057426f84de0b7c15088de84e312cc308410184e204021dec43b04850ebe15d819c8223044432d43a58062015a1cfc5f702d10e6e0fa804e80bf096402f408581920212178c2f11129017e178805e871b0bc41e3414b85e2052a135c2f104d50dee1788572832b0bc40ca436385e21f0a1b0c2f10b1d02be17880ae852f16dc214402985e20a5c3528028867b122c27f433b806602ec3de43378592055a18fc2b503de0a2218ac30d06450c0e1868532856f0adc02942c58eae139a0d1c2c50509067628083088113068c044819c85ff28b4289867485e30bc42e682f11366171a178c2ed0ba10bbe0bb819a85b719f44ab42d986f2135414242d788221e4c162c4d507c10afe05682f2854b1a8c354401788a2005a045c3a3067501f6045807c852f0f441e780288527269c256898a85230e541cc839313590a3e1cc84ad077d0a36393876f0eb60fcc3a14273914e27fc14f426587561082131c0670a81005e1c980c3002e156212bc02f0176047402c4007934e25dc4cd8007130908f62c4803308e108ee1c6887b071508c631a83ff0c55046608c88e282b3166c2fd862b01ca1a4a073c1590c62039c072869082b317e42eb80eb0bc5037e06f8158845f0fc44ec422189ca1b82054c1710151046e0b8811a843b030c2f24217881a12da0ecc37f03b1084e1ca858883ef02cc34041f1805a1db20f6c1150b79078e1f3869883ab))) (q (q (ReplayFast.packedGroup 6 0x145423e8513144e00b41c2821310ba278418a407388960a9a030c001068e031c0498011069a25fa008c0c912f6031c47d89810162028404f803300b2144c28e8a7109ee128c00884ad1312129423d81d9090a260a008c965019225ec1ca804b016217841df8983089611144ad806702e200440f38988800300044c3845112c900064c3806113020004495896501ce01940258397016201cc007859f028d01ce0738397023223ec065897b045625f40a985a30b42297419a8a6500e6260c18883810d2a04141af83ed12b6105c4a982c9039d01ce058809f090a05fc0398975035a1b2c0a282150592058c03a417f86fa0e14132831712fd054e058814787720e0438c8982823305dc1cb80b1014203842d185af07720df41c08385130625fc3a4881481cf0e5c0588989028e25ec065896511f6039c4c1838102a60ee2073c989028e25ec06588fb12ca012c07381190a56054e07085a28233051c4bd896502ee032c47d83970162028424c811912fe03842d185af077210dc1be84171029038653880e081cf2594032800f0a26039a0a3c065009608b4256816f12c9000603089810096261c064897b12ca00044c1806902a6262411684ad02dd0006064897b00020a3c38c89888003259406388fb00960e5c058859f000203244bd80a1045a143c4c44061930e01840a386db1305058e0b0895a828f0e5c0a385a30b4229c419a8a6502c625ec064892b12ca0e0404b4163845625f40b1892b02fe25fc0f8834511f505fe442856f082e106c0ae833712b5058e06388fb12ca095c4a1414781620ee41bf80fb868625fa030c98700c224ac06388fb01f61b6c4c18343016e25fa07dc8fb008a25941cb80b10b3e00060008263021e05fc2fb895a800301142d1859f14e2003c000805880c325940328987072e03ec007804500c223ea07dc0b10a26167c1dc838512fe0d044c2834511f600b407d412792b6208c4a940f3824e254a073c8fb12ca038604481f6812f21744a1409392ca23ec044c11d1285021e45f86b0810b0abc3cb405f8176159202ec3f901cd015631080eb0d85013e2138660802b058c01a80d300ce012c1d1822d01362a842a78a65028201c420b837d06e500161d1847700ba207400a800508e20ce201fc04f007e0aec0fd88f6809f00fc15d804f03f6017c47f404f80aa00fc15d810f02ba0bd43d980850e06013c2c88487140a05d410c408583f6241c23b81e511f5013e15d8055007e057417a87030b22164c2438a07010a07ec0274085821e2814145809502e6075c0fd88f1053223ea02fc2bb075a021c02f4055807e021415d85b0807f021415d810f02ba096412882f500aa03cc05f8a850a32121c0a3819902ea00fc4c7859d06c20eb44d189990cb2013c14c8982807f043c04980bf150a146424382f502ba051c044844b0332025c0b881750a2613dc51380f304a600fc1888695087e105c1b2847b11920aaa01fc44b00aa0aec027803f088e0eb44c6895d11560a6c0708402828f024c0a381b30762017a0d9c2bb12d9051e15d8093017e051c4b383ad00bd051e15d865903ca2592079c055057604aa049c0550576021e0c6812a810b0ea402f818902d101b61fc86dc80a7105c21f403f810e001e16f82af00a609d417a82df055e001c111830102ba009c27780510852043c21f899312d607bc0fd817512f20e94482400785be0abc18080fd055e081446f82df007e09d4003806d1342021449783810e3d001e102802704ea096407e88df09de16fc04980070ef225c4136823e8127122411d406d836603f4157814701e500fe12c824501fa0abc10282df060a13ec11d808504ea024c036803f0c0d01b6319806d0e2d051e26884c707c609ba07ec14703ca051c07e82af11be0b7c0e44147855e0f1a07ec02705be13bc0e688df028e088c1ad8501088a1c64157805f074e07940fd842102620a5c07e41cd856201420e4c421053a0b9c469836f00bd06ce46981e511b106c60c783628007000c02c4115846204520c0c22910a5056e1fc8428827706b401381cc81e71224079815a82330e144df8078816f0e4c1bf852c816b28e451383ed0742170443640578a22186402b80b5023e23b202bc61902322392028c00700a207ec16b4051855e02dc2108057000e014414482b5054619341624051800e015c05b82cf0302094c17082af084209d407387e100a206c4326813a83631f8414d81b083030abc0ce8006816f02dc003413b81ce17ac30d85e2816f0abc20e4057800e013628081c8800f01340fd82af0276105403e89471166013402b8051060201f4157841505c6060403082e1015e05640ae82f503ea0d2c2658007016e0f120c0c43f134a0ab415280e90e5e081c39b413b855e013426c805700a202f61a982a880af07ac026c2af009a01f420a890305ea251c017896905ca0b0c02b815d09da039a026c04d055e02f207ec90512d6261c4d4899d01761962026c1e505b6013407e807d082a0abc481898b05be0b8417a8947005e19d429282be81fb0abc02680bd89b20b64028c4c90509013616d82df055e0bd409d80fd00fa1054481898b017a255c0d98051012a060454289a50a3601341d885750526093a14bc3f109da10a207ec2db055e0b7c09d82e301fa05a414b82d881fb0abc17a80fd02ae0ada16dc2af0601) (ReplayFast.packedGroup 6 0x2041be838712fe084c0d5862c80c3006c4c389851302004c4a1800b12b6034c00a815d018e0d444bf40138036261c1ab80128037250c005895b01a600e4495898500360e1c4bf806111f602fc02c812080c3006c01c892b070e25fc1be898512860d2c4c0862d0b0a168c200896480b3057c4b2401b92860ea4005895b007224ac00d801d007a0dcc47d84170236259200dc01b12fe00e44958001010200960ae896512862614005895b01a605c4085401b801600e4495800102d218da005c039125600040058987084e062400d815d10e6055c00c802500fe08140e9401b930a00e4495800b130e0ea4213881912fe250c1ec803b0036254c4b284530221006e00589870312109c1d4800101b2073c00d882d02620a84350401b807224ac005898712ca109c0e783a9103225fc0c48001015e261400d837d00b208240e9405992860f6401d830b06320c8c4c080438b0a168c200401b807224ac0058987084e073c1d48463040a0dda005c039125626141ab8943002a1134009806112ca05dc02180c30336155c2a98a430a0e07b44a98185001625fc1c3801b000202bc02c83748017030c226801502ee066c2ab85070a0a154c1ab894300020494004800b0036026c0074061807224ac1ab8013130a11341cb894302ba170c1be838712fe00ec1ec80610772168c52e858503c60c8c4c0830b074e0b02030c0c312c9004e47d80bf0025016610084628087113c4a1801506160c5c18c897f13020f641f3808c8073250c0018964806b250c001c1650005004e4c28983128623ec017801500b2144c28c8a27091e006c009897f03c600b636d89808037289c2268983002a0e9c1d5898113120f9c045847309d21022009c985089a23ec1cb8015128600bc02c851d09460ee41be8815082e23ec4c28943002a00bc02c85130b5a11341cb834313020f9c21a4003807223ec00980030086005421282150275000e01c80cd11f6250c00180d112a6034c4ad8185002602e401a80150002065402c851514ca1f1c4c183a9130e032c4b240038026250c01a8065002a00040018985005a0c5c01c88fb008a027c0fb842506fa144c28a8215141e03bc07683d307ae09dc0308981032225d40668279037606dc11a842d04b60c4c198801b113a180407e8071065a12ea038c41f0c1901861a1801280730d44009402d800602e44a18035002a260c1c080710a4614140778013002a250c01a898513060e0404f88fb017201c429484a307260ee41f985c900c1000e05c8943006a005401c88fb0006260c2a487c6800700e447d83f10172250c01a806b002a000c2898515041e283c07789651286004c18e80cb005a261c225844507b607544ad4039869e004e4bf856f0a46141400a859911f6250c01a8013130a00e407680e706922602073c56f0a46161452e851f070a0194025830d00f20c9421680e183721e7201cc94301a2034c09340138ade148c28280b907b215840098038819b23ec4ba8015096a25ea065c94302ca114401640c981820952063c1e30b1a158205bc3ed016e17dc4a940b787ce0fb4079898481530d0c05440b3928600540c6818912a625944ad815f029102a61a380a881631a2c29380b68153250c4bf803b130a0f64054895301a2259422c8173075a042c0af895b031202c2054c97f130a250c1ec803b08b20eb40c680a902d202c62248417084e09044c140a992ca25fc4c2894307b202a41a581308153250c00a85f70baa057c4ad4033806604f204bc015068a23ec05f809681270df41c38093077100b6059801503ee00b428c8987090e0bba04fc1f70166165a04dc227015d025e1be838713060e4c2be402d8186005401681f70a2a1464532848700e21f1c054837d020902260618015042101d647d80150a95013e1a988fa802b00544b24039870a00e200ac08911f6250c08f801186a62612006c5ad086d000600a8985009e23ec03a892b12ca048c22980c912f600044c08395001a262425685d9005e250a006c015130a013c47d896502462a7403a892b002a261402788fb12ca048c22980c912f602c428c8487002200344be40118142157a000c0fb002a261402788fb00ea24ac4b2812308a60004008868b0a3a128c05b8983063215fa049c393130501d64b2804f11f600b400a89850002114c09e81230a2a146453284870152256c03a897f012e0df41c080e680eb013c47d8015130a00b409e851514ca0e1404b404f809e0d2c4c04061868a2602027c0c7125601944b280cb12f600544c28001016201844bf807506fa0e044c183170e82013c20b895b02c205c404981d51285024e1ca804b08a615442a7820f0946026c2a9821d048e067a03ac965018e24ac00a898501261002030c965018e24ac1c284010b4616143168942802b00041a3898100c224ac00a897f070a027a00ac07512ca032c4bd806112560d1c4c0800101620284066837d0702260c18b804f12b605c44a1801502fe2622066c06112560d1c4c08001013f25941ca80b1054e112c1dc80938b42299404b4075800201841a3898112ca24ac47d839507e202c407080cd0126148c2a685570b4609140fb851300ea25fc04f83b901520df41c0810592b6039e3a58982813f01941ca804b0162112c4e68417012e0e044c1842712b605840b8819902860b44078407583ee)) (q (ReplayFast.packedGroup 6 0xfe031806a806f07bc0f2806b00c607e4087808900ce0d341a38037007e016442280010f32218c45288ab02ea0e5402a4059908a00043cc8863115222ac0d3830d06060e5411e80591172033c29e810d116a0fb4401403f821e12f426184f909fa13040528101108a00043cc8863115222ac0d3830d060600b402c88b901a6160c38c882507c60b242ee4037897a130c01b80a5021e00fc0c681890002218c41288a502fa200a01bc063021e062c01b403f807e22d2033c4c1025e019c0c681850316040c215815b00f1019e122873d01020a2c166884500021e6443188b30176019c04a82f902f1022627c80a2810312f4261829f0e7901ae0fc81fb04ea184c42284f909fa01ac3cc407f89820ae203cc4c3114a22d4302826a807f130c01f88a503460b2c0a7815a807f11444224037831e061c26c84db0f32211440188b5104a02ec54e84510a261464354873714720354143803702ba1c1401f40758576096412884f9060a1674095407189f213f4035c11d005901a609a81bd1171019e0d382830b6901963c887a108ee1eaa030c02700a1017e0b6806b0dd500fe4618632807700fc372402580760092006c03b0019016601d81ca80ab00ec083400f8076003a029c03b02dd013e01d849a809700ec0784047807627d2021c03b0a5d010646d876a807b13e418382bc8077174c27484df0b9500e6405802703a21aa201ac7dd095a1fba019c8dd0d5100b63f087e309fd00a6110875c804b0124392401d804e1aca00dc9591212045c4b9401980620bfc0c040158376086a009c673092219da008c5df0c9603a432e400b858e1dd2004c0550cfd000e3888771032e1912000c96500121144061800313060e744a1801500222604000897f00760c3c1bf80b1077223ec2d183490b0a1a1c4c240018022260401a892b001211440bb894300020d041a2898511f6002c04b8012802300d4495800908a2030c0bb8003130600540008311002225fc00c898507ce1eec2c88a5d090e168c01485668023000c4c1831100121144061839d002a0dfc05883b911f6168c0088a5d0f75006601a892b001211440618177002a00041a780750aae168c014819a8027057431b401180120f9c008400b805e04f453982dc8013000c4c18393003226240058985130e250c000800911f600bc05d813d0a32121c178845301650026009897d004a0024016822b0035002600589850006260c4a180470012012c4a98981068a25fc1ec801c805b261c00c89890762004c4be81750006260c03489430002209c2ba8035125600f4016815d02be01fc4ad8215031202bc11c82d312f500b60ba8003130601a40788553002a032400d4019803200d44954019802625f4119817500162614001898300d2250c00c88fb008a00bc05d89f30279006600c897f002625f4119800b130a0d144c0804b02ea000c4c18069002a000406184530ed21594251802982ba024c31b401980162614001898312860f6400c80470012254c00ec37f0006260c18789430076005419185810b0e13dc053835f01de105c0ae815f11a6256a00cc003130601a40058985002625f40ba8233003223ec00e80258182006a00ec003130601a40ba8233003223ec187894307b200ec00a8a610c7a16142a9832306fa0e0c495803d0b86057406487db12f5006602280bb13e600ca009c00b130a261c00189831286005400080350186114c49583611312004c47d802f016204f42ec897f0a3a12b402084a312f6024c3ed4013801626144c380031306250c009898106a225fc1bf804306fe18b2009c001031e0eb41b1400b8016261a006c521080a15b2005c34d00160d344bf80031306005422580b1009d002e4bf8003130600541a988fb0d16144c27b80531109000e4a189650016000c495400b805a2594006837d1286004c4bf80150016256c03380d302e2057c0128039003a00640008227015e063c4be8233045626244bd8485043e00a41064039801605a2012c395061a012c061803b01e2298443085370b022974076832501c201e2005c01d001a0e24005887d10fe13fc22a8444803b0034009897f072a2594061837d128600544c3802502ee11440cd83b902be168c044895b14ba23ec05b8212803300341ca896501860df44a1801507520d9c4c3802502ee11440cd83b902ba057c2cf895b016a234c4a9400d92ca004c4bf8943002a0004061801d01560e441d48987004a05dc228819b02ba057c2e1808112b623ec00c868b001a055200ec01d12ca002c4a18039130226e440884170692256c08d88fa80730074005887d007223ec2e1846300b211540b48237084e19ea02cc03911f6170c00e844502d100e6009897f003a10c44b2894306ae00543458513144e083c1098039089611144ad80d302e2057c4d7814080730054009897f0d1614642438395009600744b280c31286000405980af044e00e407f895a8073019c0b8815f00bd00764b280c3002625fc00a8001130e0e5c0bb8451004a066c0ae85c3010223ec00e868b06e6003628984170019009600a801312fe155c538868b11f60d4c005401b83f625ea009c34d0017004c00d800b068a25fa005c025003600e44958013007a002c4ad898512860004040838707be02a402c8114803700e44958013007a006c4c38985128600044c083e700c2) (q (ReplayFast.packedGroup 6 0x2741f7400786561d8a002c275045e009c00284ef0656270c028800101e900164328217000a009c157805109e210fc21488b6800b000410b80050a061d9c10b8503087e10a400286df099a02f4015400584ea1224013877b000a001c35784650d65001e00389bb0ee5001e23289370ee90016244848d0ef6004c33989dd0cdd000e12e8001800607f400040038002136400183cf0002018c45984d900f9000e00084f9011d000600580bf000a043c542851b0aea000415d82b30012001c0448003001a005c007824b04521f62007c03700721c32006c009001a001404480010566002c05f810f150a000c022851307f2091c26d800f00660ed40c9804a801f001c016800500020acc004800d001602fc0878a850a2a11d400180450a26003c018802f07f21dec41e8023003100be12481bf038206a413e400f848e20e417b84ad001e0152016c1f30001005e26d807f0d0a097c35b4003800207cc0028089001602fc0878a850a2613dc00082bb05660034004800700fe1dec001883d1072006400b80dd00470014006800909c6001c41e8229095a002c05f810f150a144c5138001008a117c4028479063a0ccc1ca821306aa012c09480f70fe9005e256885b10720854048871908be11fc42881d908d1000e04484d9064e022400184ad02ba05a42dd82e91102219c46382290e3223041c980430f6e201a002c001001a002c0048007004607cc00280bf005e016c289804509f2136426d84ad005a20f441c885b04520064145803d00ba077c2c1801708b6044c1938612805b0474012c2750c25008e00081f3000200340058009000e1f6400280bf008a08a401a87d10faa16d400c85130516003c01e85830fd5005e3fa8813001e160c4074001804a146c2ba8513000e0024005800d000a07fc25688b9000208a405f8045097a130c26d8017108a092c0078215116a008c2c188a5053e20b42858802804b002c05f84f909fa016c017802c802f091c124851b0aea144c42284ad001e0b4c45c88b50b062292006c005001602fc004800709b61acc00b81ff036a0004114800d09b62114359803f00e214c42f3401789b61acc00580bf0012001c00b8229004a0bd4157824f00da15c453885b500b600bc12f40258012001c0058017004a0af401fc4db0d660a2c00c84d9007e09c43a2403f89b61acc2bd8280804b002c05f8009000e005c114810f150a146c2ba824d0566009426d86b30dba202c369402589b61acc00580bf0012001c00b8229021e2a1428d8575049a00940dd8776804b136c29886b2802f02fc41e8025002e016c289851b0a3a28e42ba84a30a4214ac440888b007e0acc29e888f045a0e6414784390326013a01fc4db0d660af414582950ff605cc08b81c501f2035c13e4025907a001427c82f5060e005c02d851b0a3a15d4251824f087214ac04c888f11160efc0398360802f00bc3ec400d821e2a1428d8575049a085413a877500ce0694480872280171e1426d80170d661364005861101d21d12005c00b0f3e00341bf87a3080e002c00b80070f22012400482290f16014c3d3800d0f3e0dfc3d184db0d66031426c834708261e8422283950f1205a40b888bf00d600e4023400d802e1e2c27c84d9001a1e841a387a508ba0a32006c017000e1e4402480090452014c3d380c5072a054400685a30f361a342c187aa802f002c3cf80250f460dfc27e838b001212b43d580070f2208a4024800509f21e2c00b87a70b060c1c30a86fb05da1bf2012c009095a1c643d5400b825a0d343d2800b09f213641fd400b800e00141a1800b00ca1e841a681ff0e320acc3d2802500de1e12012c7a509f213041f583e70f0e1e9c3db818d07621174134400b800e0d0c3d087910f1e069c004816701c615ac3c1859500b1002600287dd0f2a001c43c80bf007e002c28c848f0a26136426d806900ea01e404080870012022c31488930576182c04683b505f60b54012408d800a136439b840b0119022e0028795000e21e401f808b09b201d426d8009000a02fc0058519090e13e444982bb0c160be442f82d50ffe0bf4094819b08ba03ac354408d8826227a045c4db09b200143ca800710f202fc01f808b113e224c09482bb0ffe182c42f82f8810301e403a80050f2a001c43c80bf007e13e405186e502ba002c28c848701021c1c36682f905aa066c17e4081800a224c0ae802f01021ffc42f884105f21cea045c3f300dd02060028129113e114c420407f89b20c9a03cc3f900eb0014159889280d7136426d86b30e7203ac31c4069800a1f7401f84d909b6056430980050fba00bc0058515141e144c51c815d073e1ffc06880ef00d201ac2e2884080d71b8c309406987ea01ba01fc0050fba0474420400b800a016c01787dc800f07a40f0803f017e0cfc13a88630b6a1474251851309ee00c4002889303b6077427c877b00d211ec003800b095a22e40c18719076201fc45788b503b222a40d08428801713643a1806b0ee9001e26d82150416001c01b8249001500de26d80370e1501ae363809902f60eea033c77509b213f426d86c1114622a41c7810880b304fc38187a280ab21d4433858310e100fe0f48798806f06ec342400583ca00dc035810f09f200fc0fc8305026201d41a683470f32211400088a91156001445c8583075622d445784510161) (ReplayFast.packedGroup 5 0x70002003c008803100060084002802d005e04dc00582d8800b000c01080070002003c00880270062003400288d70015000600182150001000e004801e8003000c0008036800b001c130827d01ca0152001c02700a2000c4f2801a8007014400a80348003000400380050005001e0298007004200bc015801301d61eb4016401380020062003c017000e004c0184017802e00ca00cc025003a006401180250096186c00880288033009400e8051004a008c01c8043117a0062019c27b00a1005e00b8050804b00dc011802b004a014c01088d5006100960118021004e00440288015801a00540074023806a00dc011805f001d008e008801f8062009c009800c802f06ec007401384fe05a2008c205006a004c232804e8013009c02c800f000f00440b4804100a208140098461000e0022008c20500a205a40208047002604cc211846109020d5c00f803280131fcc0194003806600d41db802c8003000c15781c3004e0004006400380060672000c0010fed000e1298027009e003402889bb001d00060018001004e003407580208007013401540018a02116c00085010076000c1578061098a0022000c501007605a401285ed000605b4000846300ae0fc4013804d0022009c028801701d2011402489d6802f00fc480803c8003140401d8025004e000c02680110002005c028800d037603a453c802280b301444f2800c80830534020400989e6002202ac65f0049014e013800c80a309d43bc401184ea0042027c2750ef5012e13a88be809309d4112404784ea06ba022c2750d35010e13a8640807f09d4348403d84ea1b0a01cc2750ced00de13a8710806b09d43c0403384ea1c7a018c2750df100be13a875c805b09d43b8402b84ea1d1a014c2750de9008e13a86e6804309d4322401b84ea187200cc2750e85005e13a80210ef1004e13a877e801f09d433c400d84ea1ad2005c3c90081001e10188470652001a001c501010a0fe400587330006003405680a101be010412184310efe1c7c1fc807b0eb90036280808504a61cac006807702d50036129872b0362090a005c501010a0fe42808085075e094c005872b02d601dc121818f000604e41e181df0896085417a8613001a10ec0b480af084e015c0418227018a092c0e38347052215c42bb81bd14e2128c00d80db07720dfc485400d875e184c2808027048610c400187330082110c1fd800f001a03a435a400f8e7e26d438a400d8fda0102005c1fd0785002626784ef04e5001e197814a800300041334005845e0cac1bc83c107be0fc400289c3000e056c1fc80290eba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19953 : (runProg 6 (evenMask 217) (s19953,get4 s19953 0) p19953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19953 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6192,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u85 Z1053 85),Z2255,(R Z4872 u107 107)⟩,⟨⟨(R Z295 u69 69),Z6414,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨Z522,(R Z6842 u28 28),Z522,Z522⟩,(R (R Z1653 u80 80) u94 94),(R u126 Z3306 126),(R Z5615 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z7590 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u40 Z1928 40),Z3632,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6250,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4964 u124 124)⟩,⟨⟨(R u71 Z322 71),Z6524,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1390,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z5395 u124 124)⟩,⟨⟨Z561,(R Z6895 u74 74),Z561,Z561⟩,Z1729,Z3373,(R Z5754 u107 107)⟩,⟨⟨Z783,(R Z7756 u28 28),Z783,Z783⟩,(R u7 Z1995 7),Z3690,Z6002⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6306 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1172 71),(R Z2449 u107 107),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R u7 Z342 7),Z6578,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1459,(R u121 Z2952 121),Z5469⟩,⟨⟨Z621,(R (R Z7079 u74 74) u80 80),Z621,Z621⟩,(R u100 Z1846 100),Z3425,(R (R Z5785 u63 63) u127 127)⟩,⟨(R Z887 u20 20),Z2083,Z4319,Z6060⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z6360,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u57 Z1242 57),(R u57 Z2512 57),(R Z5277 u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z6713 u74 74),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1584,(R u57 Z3022 57),(R (R (R Z5508 u63 63) u124 124) u127 127)⟩,⟨⟨Z654,(R Z7359 u28 28),Z654,Z654⟩,Z1894,Z3498,Z5819⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z2185 u74 74) u110 110),(R Z4790 u107 107),(R (R Z6130 u28 28) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6200,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R Z2267 u36 36),(R Z4887 u124 124)⟩,⟨⟨(R u7 Z304 7),Z6428,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1340 u74 74) u94 94),(R u126 Z2806 126),(R Z5371 u124 124)⟩,⟨⟨(R Z543 u107 107),Z6862,(R Z543 u107 107),(R Z543 u107 107)⟩,(R (R Z1658 u80 80) u94 94),Z3319,(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z7596 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1960,Z3641,Z5966⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6260,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),(R Z2342 u110 110),(R Z5019 u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z6538 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1421,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨Z582,(R (R Z6936 u28 28) u80 80),Z582,Z582⟩,Z1743,Z3380,(R (R Z5759 u107 107) u124 124)⟩,⟨⟨(R u1 Z819 1),(R Z7767 u28 28),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u71 Z2018 71),Z3727,Z6020⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6316 u80 80),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,(R (R Z2453 u107 107) u127 127),Z5201⟩,⟨⟨(R u71 Z363 71),Z6600,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u85 Z1487 85),(R u121 Z2956 121),(R Z5474 u107 107)⟩,⟨⟨Z629,(R (R Z7134 u28 28) u74 74),Z629,Z629⟩,(R u100 Z1853 100),Z3441,(R Z5792 u107 107)⟩,⟨(R u84 Z901 84),(R u121 Z2115 121),(R (R Z4603 u107 107) u115 115),Z6092⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6368,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1268 121),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨Z456,(R (R Z6738 u28 28) u74 74),Z456,Z456⟩,Z1600,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R Z5558 u63 63) u107 107) u127 127)⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z7449 u28 28) u80 80),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,Z1903,Z3505,(R (R (R Z5836 u63 63) u120 120) u127 127)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2196,(R (R Z4812 u63 63) u127 127),(R Z6148 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6224,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R Z1074 u69 69) 85),(R u100 Z2283 100),(R (R (R Z4902 u63 63) u120 120) u127 127)⟩,⟨⟨(R u7 Z309 7),Z6448,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1359,Z2826,(R Z5380 u124 124)⟩,⟨⟨Z547,(R (R Z6886 u74 74) u80 80),Z547,Z547⟩,(R u1 Z1672 1),Z3328,(R (R (R Z5652 u63 63) u124 124) u127 127)⟩,⟨⟨(R Z754 u80 80),(R Z7737 u28 28),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1977,Z3647,Z5978⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6272,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2401,(R Z5036 u114 114)⟩,⟨⟨Z334,(R Z6548 u28 28),Z334,Z334⟩,Z1426,(R u57 Z2939 57),(R (R Z5415 u120 120) u124 124)⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z7006,(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,(R Z1763 u114 114),Z3386,(R Z5768 u114 114)⟩,⟨(R u85 (R u65 Z854 65) 85),(R u71 Z2023 71),Z3754,(R Z6032 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6326 u80 80),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1213 84),(R u40 Z2463 40),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u1 Z389 1),Z6630,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1555,(R u121 Z2961 121),(R (R Z5494 u114 114) u115 115)⟩,⟨⟨Z644,(R Z7198 u80 80),Z644,Z644⟩,(R u116 (R u100 Z1860 100) 116),Z3449,(R (R Z5800 u107 107) u124 124)⟩,⟨Z935,(R u121 Z2128 121),(R (R (R Z4730 u63 63) u124 124) u127 127),(R (R Z6110 u74 74) u80 80)⟩⟩,⟨⟨⟨Z269,Z6390,Z269,Z269⟩,(R u121 Z1277 121),Z2626,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨Z493,(R Z6754 u28 28),Z493,Z493⟩,(R Z1604 u127 127),(R u126 (R u121 Z3156 121) 126),(R (R (R Z5580 u63 63) u115 115) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z7465 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1914,Z3547,(R (R (R Z5852 u63 63) u124 124) u127 127)⟩,⟨(R u84 Z1010 84),Z2242,(R Z4836 u124 124),(R Z6168 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6236 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),Z2308,(R Z4935 u124 124)⟩,⟨⟨(R u7 Z316 7),Z6502,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1384,Z2832,(R Z5386 u107 107)⟩,⟨⟨Z553,(R (R Z6891 u28 28) u74 74),Z553,Z553⟩,(R u65 Z1698 65),Z3355,(R (R Z5745 u115 115) u124 124)⟩,⟨⟨Z779,(R Z7748 u28 28),Z779,Z779⟩,(R u40 (R u7 Z1987 7) 40),Z3663,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6294 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1165 71),(R Z2426 u63 63),(R (R Z5044 u114 114) u120 120)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z6566 u28 28),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,(R u84 Z1434 84),(R u57 Z2946 57),(R Z5459 u115 115)⟩,⟨⟨Z612,(R Z7049 u74 74),Z612,Z612⟩,(R Z1788 u36 36),Z3413,(R (R Z5776 u114 114) u120 120)⟩,⟨Z873,(R u40 (R Z2052 u36 36) 40),Z3824,(R Z6042 u80 80)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6340 u80 80),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u84 Z1225 84),(R (R (R Z2502 u80 80) u104 104) u110 110),Z5270⟩,⟨⟨(R u65 Z424 65),Z6664,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1574,(R u126 (R u121 Z2997 121) 126),(R Z5504 u124 124)⟩,⟨⟨(R Z650 u69 69),Z7271,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1876,Z3472,(R (R (R Z5813 u63 63) u107 107) u127 127)⟩,⟨Z943,Z2151,(R (R Z4750 u63 63) u127 127),(R Z6118 u74 74)⟩⟩,⟨⟨⟨Z288,Z6406,Z288,Z288⟩,Z1296,(R (R Z2634 u52 52) u179 179),(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨⟨Z514,(R Z6789 u80 80),Z514,Z514⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z3200 126),(R (R (R Z5586 u63 63) u124 124) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z7528 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1922 u69 69),Z3609,(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2248,(R Z4866 u124 124),Z6180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6194 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1054 85),Z2258,(R (R Z4874 u107 107) u124 124)⟩,⟨⟨(R Z296 u69 69),Z6416,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1336 u94 94),(R u85 Z2758 85),Z5345⟩,⟨⟨Z525,(R Z6844 u28 28),Z525,Z525⟩,(R Z1654 u94 94),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z5623 u107 107) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7591 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1931,Z3633,Z5954⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6252,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1114,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u71 Z327 71),Z6532,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1391,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R Z5396 u63 63) u127 127)⟩,⟨⟨Z564,(R Z6897 u74 74),Z564,Z564⟩,(R Z1734 u36 36),Z3375,(R (R Z5756 u107 107) u115 115)⟩,⟨⟨Z784,(R Z7758 u28 28),Z784,Z784⟩,(R u7 Z1996 7),Z3691,Z6006⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6308 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1175 71),(R (R Z2450 u107 107) u127 127),(R (R (R Z5055 u63 63) u120 120) u127 127)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z6580,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R u121 Z2953 121),(R Z5471 u124 124)⟩,⟨⟨Z623,(R (R Z7097 u28 28) u74 74),Z623,Z623⟩,(R u116 (R u100 Z1847 100) 116),Z3427,(R (R Z5786 u120 120) u124 124)⟩,⟨(R Z890 u20 20),(R u57 Z2086 57),(R (R Z4367 u63 63) u127 127),Z6068⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z6362 u28 28),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u57 Z1245 57),(R u57 Z2515 57),(R (R Z5283 u107 107) u124 124)⟩,⟨⟨Z446,(R Z6731 u74 74),Z446,Z446⟩,Z1585,(R u57 Z3033 57),Z5517⟩,⟨⟨Z657,Z7367,Z657,Z657⟩,Z1895,Z3500,(R (R Z5822 u63 63) u127 127)⟩,⟨(R u84 Z1001 84),(R (R Z2187 u74 74) u110 110),(R Z4797 u124 124),(R (R Z6132 u28 28) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6208,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u85 (R Z1070 u69 69) 85),(R Z2268 u36 36),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u7 Z305 7),Z6438,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1341,(R u126 Z2807 126),(R Z5373 u107 107)⟩,⟨⟨(R Z544 u107 107),Z6873,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1659,Z3321,(R (R Z5641 u114 114) u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z7693 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1971 u104 104) u110 110),Z3642,(R Z5970 u80 80)⟩⟩,⟨⟨⟨Z35,Z6262,Z35,Z35⟩,(R u7 Z1137 7),(R Z2344 u110 110),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z6542 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1422 84),(R (R Z2877 u115 115) u127 127),(R (R Z5410 u115 115) u124 124)⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R Z6961 u28 28),(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,(R u100 Z1749 100),Z3382,(R (R (R Z5760 u63 63) u107 107) u127 127)⟩,⟨⟨(R u1 Z827 1),Z7812,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u71 Z2019 71),Z3729,Z6026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6318 u80 80),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1203 u20 20),Z2454,(R Z5206 u124 124)⟩,⟨⟨(R u71 Z366 71),Z6618,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1496 u94 94),(R u121 Z2957 121),(R (R Z5487 u63 63) u127 127)⟩,⟨⟨Z631,(R Z7142 u74 74),Z631,Z631⟩,(R u116 (R u100 Z1854 100) 116),Z3443,(R (R Z5794 u107 107) u124 124)⟩,⟨(R u84 Z904 84),(R u121 Z2117 121),(R (R (R Z4619 u63 63) u107 107) u127 127),Z6100⟩⟩,⟨⟨⟨Z247,Z6370,Z247,Z247⟩,(R u121 Z1270 121),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z5294⟩,⟨⟨Z459,(R Z6744 u74 74),Z459,Z459⟩,(R Z1601 u127 127),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5565 u63 63) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z7450 u28 28) u80 80),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z1905,Z3506,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2198,(R Z4824 u124 124),(R Z6158 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6230,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2286 100),(R (R (R Z4903 u63 63) u124 124) u127 127)⟩,⟨⟨(R u7 Z312 7),(R Z6494 u28 28),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1372,Z2828,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨Z548,(R Z6887 u74 74),Z548,Z548⟩,(R u1 Z1675 1),Z3351,Z5709⟩,⟨⟨Z768,(R Z7738 u28 28),Z768,Z768⟩,(R u40 (R u7 Z1981 7) 40),Z3649,Z5980⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6282,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1149 7),Z2402,(R Z5040 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z6554 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1428 84),(R u57 Z2940 57),(R (R (R Z5416 u63 63) u120 120) u127 127)⟩,⟨⟨Z599,(R (R Z7038 u74 74) u80 80),Z599,Z599⟩,Z1765,Z3388,(R Z5771 u120 120)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z2024 u104 104),Z3756,Z6036⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6328 u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1219 84),(R u40 Z2472 40),(R Z5259 u107 107)⟩,⟨⟨(R u1 Z392 1),Z6632,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1558,(R u121 Z2962 121),(R (R Z5496 u114 114) u120 120)⟩,⟨⟨(R Z646 u69 69),(R Z7217 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u116 (R u100 Z1864 100) 116),Z3469,(R (R (R Z5801 u63 63) u107 107) u127 127)⟩,⟨(R Z938 u20 20),Z2136,(R (R (R Z4731 u63 63) u124 124) u127 127),(R (R Z6112 u74 74) u80 80)⟩⟩,⟨⟨⟨Z270,Z6392,Z270,Z270⟩,(R u121 Z1279 121),Z2630,(R Z5308 u124 124)⟩,⟨⟨Z500,Z6760,Z500,Z500⟩,(R Z1605 u127 127),(R u126 (R u121 Z3157 121) 126),(R (R Z5583 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z7467 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1919 u69 69),Z3548,(R (R Z5858 u114 114) u124 124)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2243,(R Z4859 u107 107),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6238,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2310,(R Z4947 u115 115)⟩,⟨⟨(R u7 Z317 7),Z6508,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1386,Z2837,(R (R Z5388 u107 107) u124 124)⟩,⟨⟨Z555,(R Z6892 u74 74),Z555,Z555⟩,Z1706,Z3357,(R (R (R Z5746 u63 63) u115 115) u127 127)⟩,⟨⟨Z780,(R Z7750 u28 28),Z780,Z780⟩,(R u7 Z1990 7),Z3665,Z5994⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6296 u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u71 Z1167 71) 85),Z2429,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z6568 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1437 84),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5462 u124 124)⟩,⟨⟨Z615,(R (R Z7071 u74 74) u80 80),Z615,Z615⟩,(R Z1790 u36 36),Z3415,(R (R (R Z5778 u63 63) u114 114) u127 127)⟩,⟨Z882,(R u40 (R Z2053 u36 36) 40),Z3854,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6346 u80 80),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1232 u120 120),(R (R (R Z2504 u80 80) u104 104) u110 110),Z5273⟩,⟨⟨(R u65 Z427 65),Z6672,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1578 u63 63),(R u126 (R u121 Z2998 121) 126),(R (R Z5505 u63 63) u127 127)⟩,⟨⟨(R Z651 u69 69),(R Z7322 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1879,Z3488,(R (R (R Z5814 u107 107) u120 120) u124 124)⟩,⟨(R u84 Z945 84),(R (R (R Z2157 u46 46) u58 58) u170 170),Z4774,(R Z6120 u74 74)⟩⟩,⟨⟨⟨Z289,Z6408,Z289,Z289⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2719,Z5317⟩,⟨⟨Z515,(R Z6808 u28 28),Z515,Z515⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 Z3201 126),(R Z5603 u115 115)⟩,⟨⟨(R u7 Z719 7),(R Z7578 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1923 u69 69),Z3610,(R (R (R (R Z5868 u63 63) u115 115) u124 124) u127 127)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2249,(R (R Z4867 u63 63) u127 127),Z6182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6196 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1058 85),Z2261,(R (R (R Z4875 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z297 u69 69),Z6420,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1337 u74 74) u94 94),(R u85 Z2761 85),(R Z5350 u124 124)⟩,⟨⟨Z540,(R Z6845 u28 28),Z540,Z540⟩,(R (R Z1655 u80 80) u94 94),Z3317,(R (R Z5631 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z7593 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u40 Z1937 40),Z3635,(R Z5958 u74 74)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6254 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1128 u94 94),Z2334,(R Z4989 u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z6534 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1392,(R (R Z2874 u115 115) u120 120),Z5399⟩,⟨⟨Z580,(R Z6898 u74 74),Z580,Z580⟩,(R Z1735 u36 36),Z3376,(R Z5757 u107 107)⟩,⟨⟨Z811,(R Z7763 u28 28),Z811,Z811⟩,(R u7 Z1997 7),Z3696,Z6014⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6310 u28 28) u80 80),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R Z2451 u127 127),(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z6592,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u121 Z2954 121),(R (R Z5472 u63 63) u127 127)⟩,⟨⟨Z625,(R (R Z7128 u28 28) u74 74),Z625,Z625⟩,(R u100 Z1848 100),Z3428,(R (R (R Z5787 u63 63) u120 120) u127 127)⟩,⟨(R u84 Z891 84),(R u57 Z2089 57),(R (R Z4467 u63 63) u127 127),Z6076⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6364 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u57 Z1248 57),(R u57 Z2518 57),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨⟨Z452,(R (R Z6733 u74 74) u80 80),Z452,Z452⟩,Z1590,(R u57 Z3034 57),(R (R Z5541 u63 63) u127 127)⟩,⟨⟨Z663,(R (R Z7413 u28 28) u80 80),Z663,Z663⟩,Z1897,Z3501,(R (R (R Z5831 u63 63) u115 115) u127 127)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z2188 u74 74) u110 110),(R (R Z4798 u63 63) u127 127),(R Z6136 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6212,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u85 (R Z1072 u69 69) 85),(R u100 Z2279 100),(R (R Z4892 u114 114) u124 124)⟩,⟨⟨(R u7 Z306 7),Z6440,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1352,(R u126 Z2818 126),Z5375⟩,⟨⟨(R Z545 u107 107),(R Z6884 u74 74),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u1 Z1663 1),Z3322,(R (R (R Z5642 u63 63) u114 114) u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z7734 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1974 u104 104) u110 110),Z3644,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6268,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1139 7),(R Z2345 u110 110),(R Z5022 u107 107)⟩,⟨⟨(R u71 Z332 71),(R Z6544 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1423,(R u40 Z2888 40),(R Z5413 u124 124)⟩,⟨⟨(R (R Z594 u74 74) u80 80),(R Z6997 u28 28),(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,(R u100 Z1753 100),Z3384,(R Z5766 u124 124)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z7822,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,(R u71 Z2021 71),Z3750,Z6028⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6322 u80 80),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1205 u20 20),(R u40 Z2459 40),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z6620,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,Z1553,(R u121 Z2959 121),(R Z5492 u124 124)⟩,⟨⟨Z635,(R Z7191 u80 80),Z635,Z635⟩,(R u116 (R u100 Z1858 100) 116),Z3445,(R (R (R Z5795 u63 63) u107 107) u127 127)⟩,⟨(R Z915 u114 114),(R u121 Z2119 121),(R (R Z4702 u115 115) u124 124),(R Z6104 u74 74)⟩⟩,⟨⟨⟨Z267,Z6376,Z267,Z267⟩,(R u121 Z1271 121),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5296 u124 124)⟩,⟨⟨Z461,(R Z6749 u80 80),Z461,Z461⟩,(R Z1602 u127 127),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R Z7452 u28 28) u80 80),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,Z1908,Z3545,(R (R (R Z5842 u63 63) u114 114) u127 127)⟩,⟨(R u84 Z1007 84),Z2207,Z4828,(R Z6160 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6232,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1076,(R (R Z2291 u107 107) u124 124),Z4921⟩,⟨⟨(R u7 Z314 7),(R Z6496 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1373,Z2829,(R Z5382 u107 107)⟩,⟨⟨Z550,(R Z6888 u74 74),Z550,Z550⟩,(R u65 Z1689 65),Z3352,(R Z5715 u124 124)⟩,⟨⟨Z771,(R Z7740 u28 28),Z771,Z771⟩,(R u40 (R u7 Z1984 7) 40),Z3651,Z5986⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6284,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 (R u71 Z1158 71) 85),(R Z2422 u63 63),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z6558 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1431 84),(R u57 Z2941 57),(R (R (R Z5417 u63 63) u124 124) u127 127)⟩,⟨⟨Z606,(R Z7042 u74 74),Z606,Z606⟩,Z1779,Z3390,(R Z5772 u124 124)⟩,⟨Z864,(R u40 Z2038 40),Z3757,Z6038⟩⟩,⟨⟨⟨Z141,(R Z6334 u80 80),Z141,Z141⟩,(R u84 Z1220 84),Z2486,(R Z5266 u124 124)⟩,⟨⟨(R u1 Z398 1),Z6644,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1559,(R u121 Z2963 121),(R (R (R Z5498 u63 63) u114 114) u127 127)⟩,⟨⟨(R Z647 u69 69),(R Z7248 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u100 Z1866 100) u104 104),Z3470,(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127)⟩,⟨(R Z940 u20 20),Z2138,Z4741,(R Z6114 u74 74)⟩⟩,⟨⟨⟨Z271,Z6398,Z271,Z271⟩,(R u121 Z1280 121),Z2631,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z503,(R Z6782 u80 80),Z503,Z503⟩,Z1606,(R u126 Z3195 126),(R (R Z5584 u120 120) u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z7491 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1920 u69 69),Z3550,(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2245,Z4861,(R Z6174 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6240,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2313,(R Z4950 u124 124)⟩,⟨⟨(R u71 Z320 71),Z6512,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1388,(R Z2850 u63 63),(R (R (R Z5389 u63 63) u107 107) u127 127)⟩,⟨⟨Z557,(R Z6893 u74 74),Z557,Z557⟩,Z1712,Z3359,(R (R Z5750 u120 120) u124 124)⟩,⟨⟨Z781,(R Z7751 u28 28),Z781,Z781⟩,(R u7 Z1992 7),Z3670,Z5996⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6298 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u71 Z1169 71) 85),Z2431,(R (R (R Z5050 u63 63) u115 115) u127 127)⟩,⟨⟨(R u7 Z340 7),Z6572,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1443 u124 124),(R u121 Z2949 121),(R Z5464 u107 107)⟩,⟨⟨Z618,(R (R (R Z7072 u28 28) u74 74) u80 80),Z618,Z618⟩,Z1791,Z3417,(R (R Z5781 u115 115) u124 124)⟩,⟨(R Z885 u20 20),(R u40 Z2054 40),Z3866,Z6048⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6348 u80 80),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1235,(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z5275 u124 124)⟩,⟨⟨(R u65 Z428 65),Z6690,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1579 u63 63),(R u57 Z3020 57),(R (R Z5506 u120 120) u124 124)⟩,⟨⟨Z652,(R Z7355 u28 28),Z652,Z652⟩,Z1885,Z3489,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127)⟩,⟨(R u84 Z948 84),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4775 u107 107),(R Z6126 u74 74)⟩⟩,⟨⟨⟨Z293,(R Z6410 u28 28),Z293,Z293⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2731,Z5320⟩,⟨⟨Z518,(R Z6839 u28 28),Z518,Z518⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 Z3204 126),(R Z5606 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z7588 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1924,Z3611,(R (R (R Z5870 u63 63) u120 120) u127 127)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z2252,(R Z4869 u107 107),Z6184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6198,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1060 85),(R Z2264 u36 36),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R Z298 u69 69),Z6424,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1339 u74 74) u94 94),Z2766,(R Z5364 u107 107)⟩,⟨⟨(R Z541 u107 107),(R Z6847 u28 28),(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R Z1656 u80 80) u94 94),Z3318,(R Z5636 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z7594 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1957,Z3637,Z5962⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6256 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,Z2336,(R Z5015 u114 114)⟩,⟨⟨(R u71 Z329 71),(R Z6536 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1393,(R (R Z2875 u120 120) u127 127),(R Z5400 u120 120)⟩,⟨⟨Z581,(R Z6900 u74 74),Z581,Z581⟩,(R u100 Z1740 100),Z3378,(R (R Z5758 u107 107) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7765 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2016 71),Z3725,Z6018⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6312 u28 28) u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R (R Z2452 u107 107) u127 127),Z5195⟩,⟨⟨(R u71 Z361 71),Z6598,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R u121 Z2955 121),(R Z5473 u107 107)⟩,⟨⟨Z628,(R (R Z7133 u28 28) u74 74),Z628,Z628⟩,(R u116 (R u100 Z1852 100) 116),Z3430,(R (R (R Z5788 u63 63) u124 124) u127 127)⟩,⟨(R u84 Z892 84),(R u57 Z2095 57),(R (R Z4602 u107 107) u115 115),Z6080⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6366,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1265 121),(R u121 Z2550 121),Z5285⟩,⟨⟨Z453,(R Z6737 u74 74),Z453,Z453⟩,Z1591,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5549 u124 124)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z7446 u28 28) u80 80),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1899,Z3503,(R (R Z5834 u63 63) u127 127)⟩,⟨(R u84 Z1004 84),Z2194,(R Z4810 u120 120),(R Z6144 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6222,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u85 (R Z1073 u69 69) 85),Z2281,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u7 Z308 7),Z6446,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1358,Z2825,Z5378⟩,⟨⟨Z546,(R Z6885 u74 74),Z546,Z546⟩,(R u1 Z1666 1),Z3326,(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7735 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1976 u104 104) u110 110),Z3645,Z5974⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6270,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),(R Z2346 u110 110),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z6546 u28 28),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1425 84),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5414 u63 63) u127 127)⟩,⟨⟨(R Z597 u80 80),(R Z6998 u28 28),(R Z597 u80 80),(R Z597 u80 80)⟩,Z1756,Z3385,(R (R Z5767 u63 63) u127 127)⟩,⟨(R u85 (R u65 Z849 65) 85),(R u71 Z2022 71),Z3753,(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6324 u80 80),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1207 u20 20),Z2461,Z5215⟩,⟨⟨Z387,Z6628,Z387,Z387⟩,Z1554,(R u121 Z2960 121),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨Z641,(R (R Z7192 u28 28) u80 80),Z641,Z641⟩,(R u100 Z1859 100),Z3446,(R (R Z5799 u107 107) u120 120)⟩,⟨Z917,(R u121 Z2126 121),(R (R (R Z4707 u63 63) u115 115) u127 127),(R Z6108 u74 74)⟩⟩,⟨⟨⟨Z268,Z6380,Z268,Z268⟩,(R u121 Z1274 121),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z5301 u114 114) u124 124)⟩,⟨⟨Z462,Z6753,Z462,Z462⟩,(R Z1603 u127 127),(R u126 (R u121 Z3155 121) 126),(R (R (R Z5576 u63 63) u114 114) u127 127)⟩,⟨⟨Z705,(R Z7464 u80 80),Z705,Z705⟩,Z1911,Z3546,(R (R Z5850 u120 120) u124 124)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z2212 u171 171),(R Z4829 u107 107),(R Z6166 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6234 u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1088,Z2295,(R Z4932 u115 115)⟩,⟨⟨(R u7 Z315 7),Z6500,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1375,Z2831,(R Z5383 u107 107)⟩,⟨⟨Z551,(R Z6890 u74 74),Z551,Z551⟩,(R u65 Z1692 65),Z3353,(R Z5736 u124 124)⟩,⟨⟨Z774,(R Z7744 u28 28),Z774,Z774⟩,(R u40 (R u7 Z1986 7) 40),Z3661,Z5988⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6292,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1163 71),(R Z2425 u63 63),(R (R Z5042 u114 114) u115 115)⟩,⟨⟨(R u7 Z337 7),(R Z6560 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1432,(R u57 Z2945 57),(R Z5441 u124 124)⟩,⟨⟨Z609,(R (R Z7043 u28 28) u74 74),Z609,Z609⟩,(R Z1787 u36 36),Z3412,(R (R Z5773 u63 63) u127 127)⟩,⟨Z869,(R u40 Z2044 40),Z3823,Z6040⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6338 u80 80),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1222,(R (R Z2501 u104 104) u110 110),(R Z5268 u107 107)⟩,⟨⟨(R u1 Z401 1),Z6652,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1564,(R u121 Z2964 121),(R (R (R Z5502 u63 63) u115 115) u127 127)⟩,⟨⟨(R Z649 u69 69),(R Z7253 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1871,Z3471,(R (R (R (R Z5810 u63 63) u107 107) u115 115) u127 127)⟩,⟨(R Z942 u20 20),Z2140,(R Z4749 u124 124),(R Z6116 u74 74)⟩⟩,⟨⟨⟨Z287,Z6400,Z287,Z287⟩,Z1288,Z2632,(R (R Z5310 u120 120) u124 124)⟩,⟨⟨Z512,(R (R Z6783 u28 28) u80 80),Z512,Z512⟩,Z1614,(R u126 Z3197 126),(R (R (R Z5585 u63 63) u120 120) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z7527 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1921 u69 69),Z3551,(R (R (R (R Z5861 u63 63) u114 114) u120 120) u127 127)⟩,⟨(R u84 Z1013 84),Z2246,Z4864,(R Z6176 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6244,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u71 Z321 71),Z6518,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1389,(R Z2851 u63 63),Z5390⟩,⟨⟨Z559,(R Z6894 u74 74),Z559,Z559⟩,Z1718,Z3372,(R (R (R Z5752 u63 63) u124 124) u127 127)⟩,⟨⟨Z782,(R Z7755 u28 28),Z782,Z782⟩,(R u7 Z1993 7),Z3689,Z5998⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6300 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u71 Z1171 71) 85),(R (R Z2448 u107 107) u127 127),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z6576,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,Z1447,(R u121 Z2950 121),Z5466⟩,⟨⟨Z620,(R (R Z7078 u74 74) u80 80),Z620,Z620⟩,(R (R Z1817 u107 107) u115 115),Z3422,(R Z5784 u124 124)⟩,⟨(R Z886 u20 20),(R u40 (R Z2055 u36 36) 40),Z3868,Z6052⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z6352,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u57 Z1239 57),(R u57 Z2509 57),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),Z6708,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1580,(R u57 Z3021 57),(R (R (R Z5507 u63 63) u120 120) u127 127)⟩,⟨⟨Z653,(R Z7358 u28 28),Z653,Z653⟩,Z1893,Z3495,(R Z5818 u115 115)⟩,⟨(R Z969 u115 115),(R Z2183 u110 110),(R Z4782 u124 124),(R Z6128 u74 74)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6412 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z5325 u124 124)⟩,⟨⟨Z519,(R Z6841 u28 28),Z519,Z519⟩,Z1637,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5608 u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z7589 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u40 Z1925 40),Z3613,(R (R (R Z5871 u63 63) u124 124) u127 127)⟩,⟨(R u84 Z1017 84),Z2254,(R (R Z4870 u107 107) u114 114),Z6190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19953 ok19953)
