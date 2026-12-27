import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30650 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125358687969366) (lf 90117) (lf 90117)) (node (lf 1315079680977813508) (lf 15435874362) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874309) (lf 5460866824533992112136) (lf 57729796874309) (lf 57729796874309)) (node (lf 3219847) (lf 1044917583902130198) (lf 3219847) (lf 3219847))) (node (node (lf 106507) (lf 1008892084880998428) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 136354744336504) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 747672309632122888) (lf 14698602707) (lf 14698602707)) (node (lf 3195179) (lf 1071984262045827104) (lf 3195179) (lf 3195179))) (node (node (lf 1204243) (lf 139653278957694) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1130531058946473992) (lf 1482805) (lf 1482805)) (node (lf 193520556818512) (lf 6272586616372495335436) (lf 193520556818512) (lf 193520556818512)) (node (lf 3514795) (lf 882809985267433534) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 12214403126) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117039) (lf 1130507971080994852) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449747505) (lf 828752501322055700) (lf 7449747505) (lf 7449747505)) (lf 98965106786356))) (node (node (node (lf 1138823) (lf 15033171979) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 8265123235300205346880) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 7010429355525432049672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3195149) (lf 936849887898239002) (lf 3195149) (lf 3195149))) (node (node (lf 112711552868493) (lf 9371927859933582409756) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 139652339056726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 101164197134344) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440955) (lf 909828290939273254) (lf 3440955) (lf 3440955))) (node (node (lf 10182836931262867980292) (lf 864790089333997620) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 1130488178797658132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 127558718603460) (lf 1044912086343483404) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424633) (lf 1071964470836248644) (lf 3424633) (lf 3424633))) (node (node (lf 121506572230797) (lf 9371927874227233570870) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 138001058709546) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859763) (lf 1044916484390305812) (lf 1859763) (lf 1859763)) (lf 981884783653765174))) (node (node (node (lf 1409392645) (lf 981879287236476956) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 117661435084872) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 675614715594063880) (lf 5436465227) (lf 5436465227)) (node (lf 3293463) (lf 936839987327189024) (lf 3293463) (lf 3293463))) (node (node (lf 1187975) (lf 981884785868357686) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1035953273654001760) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224209946) (lf 936823494653034504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211591) (lf 1071957877793341482) (lf 3211591) (lf 3211591))) (node (node (lf 118209782145171) (lf 119858847760436) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1130514567211335702) (lf 12416639157) (lf 12416639157)) (node (lf 127558852821158) (lf 6493929535256949604372) (lf 127558852821158) (lf 127558852821158)) (lf 126452897726475)) (node (node (lf 6375596059) (lf 963875879145439290) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1130534360165761072) (lf 14161584323) (lf 14161584323)) (node (lf 25233924200) (lf 82468069965846) (lf 25233924200) (lf 25233924200)) (lf 475147))) (node (node (node (lf 7231862348606289805445) (lf 981870486714007580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 126459138850888) (lf 12416589961) (lf 12416589961)) (node (lf 53331750363153) (lf 747672307484590088) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178785) (lf 130854232637472) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 15302230088) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1130480481410842632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810589) (lf 6493920523659648335884) (lf 1810589) (lf 1810589)) (node (lf 3342673) (lf 936856486981271620) (lf 3342673) (lf 3342673))) (node (node (lf 50029859676187) (lf 981884780365168694) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559221) (lf 1130534358689366042) (lf 12953559221) (lf 12953559221)) (node (lf 7449927727) (lf 7453178241490100633620) (lf 7449927727) (lf 7449927727)) (lf 1116978478823964700)) (node (node (lf 1335331) (lf 981902372551442490) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 138001863393348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1720444884563640414) (lf 101165136658454) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 12886040640)))) (node (node (node (node (lf 286727) (lf 1117010364392734806) (lf 286727) (lf 286727)) (node (lf 160532187619332) (lf 1144050653250650170) (lf 160532187619332) (lf 160532187619332)) (node (lf 12101532530700077023300) (lf 6272523563778688778248) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3318163) (lf 101165404782618) (lf 3318163) (lf 3318163))) (node (node (lf 1155211) (lf 1008918477186793500) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8265123247394833252438) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8781397851398063046664) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 101166076379172) (lf 3244337) (lf 3244337))) (node (node (lf 10134659219) (lf 17047060606) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1130488178260787212) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248821457) (lf 693631313126834188) (lf 17248821457) (lf 17248821457)) (node (lf 3506535) (lf 936853181466984510) (lf 3506535) (lf 3506535))) (node (node (lf 18143888236565) (lf 981896881167351862) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1130496976098770982) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047094321) (lf 828755799856988180) (lf 7047094321) (lf 7047094321)) (lf 963869282075574283))) (node (node (node (lf 1204363) (lf 1867787) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 8486511185782886891584) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982089117834) (lf 7674512142180183867400) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3326221) (lf 8560172040397571784730) (lf 3326221) (lf 3326221))) (node (node (lf 6346382602072256233604) (lf 9371954881531346681884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248573974) (lf 1044936277747367944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887))) (node (node (lf 99516339626117) (lf 12080185396) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 137998642167828) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 828759097855049740) (lf 1892455) (lf 1892455)) (node (lf 3539321) (lf 8781695121958818873412) (lf 3539321) (lf 3539321))) (node (node (lf 990878240020267148) (lf 9371954895824997842998) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 1130514568553513002) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121147495) (lf 8560226080294565445652) (lf 8121147495) (lf 8121147495)) (lf 1116992772475125814))) (node (node (node (lf 4630683653) (lf 1116987276057837596) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 136353133035592) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 8559964864919107715080) (lf 6375989323) (lf 6375989323)) (node (lf 3490073) (lf 936842186350477344) (lf 3490073) (lf 3490073))) (node (node (lf 1302667) (lf 105564659515450) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 9371981940512506298464) (lf 12819226791) (lf 12819226791)) (node (lf 1126020867820241050) (lf 7674755336560062316552) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3342663) (lf 1071957878195994672) (lf 3342663) (lf 3342663))) (node (node (lf 963870385950048390) (lf 123157382692916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622839) (lf 137999044313114) (lf 16711622839) (lf 16711622839)) (node (lf 8121032807) (lf 675621312663830548) (lf 8121032807) (lf 8121032807)) (lf 810733698323546123)) (node (node (lf 10671579287) (lf 1035933474257109050) (lf 10671579287) (lf 10671579287)) (node (lf 1017928978064244931) (lf 138002669437008) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 140754200363192) (lf 1044917583901622294) (lf 140754200363192) (lf 140754200363192)) (lf 139647305891898))) (node (node (node (lf 319495) (lf 1144000075715264540) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 16643981384) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 123709085556881) (lf 882780298318970888) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178789) (lf 107756837699616) (lf 3178789) (lf 3178789))) (node (node (lf 3288473609) (lf 117661435789398) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 137997836353544) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 666609715362562060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359067) (lf 111063023042630) (lf 3359067) (lf 3359067))) (node (node (lf 50031738740763) (lf 12214288438) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 138000520839200) (lf 12685058205) (lf 12685058205)) (node (lf 140203773452495) (lf 738671705165398036) (lf 140203773452495) (lf 140203773452495)) (lf 11543199755)) (node (node (lf 6644097059) (lf 1008926169741606970) (lf 6644097059) (lf 6644097059)) (node (lf 56630687883331) (lf 16845094982) (lf 56630687883331) (lf 56630687883331)) (node (lf 1153061709118554302) (lf 1071957876451164182) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 1144019867797536832)))) (node (node (node (node (lf 548883) (lf 14630838362) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 1116998268757803072) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 630578720930889736) (lf 1663051) (lf 1663051)) (node (lf 3514795) (lf 936833390257373210) (lf 3514795) (lf 3514795))) (node (node (lf 1155085) (lf 8265105201110486532124) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1026943874704867414) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810629) (lf 828759097586614280) (lf 1810629) (lf 1810629)) (node (lf 3506485) (lf 7674728330355460833316) (lf 3506485) (lf 3506485))) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1130500272888872972) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789635) (lf 738667307118886924) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 8560199081786545356862) (lf 3457393) (lf 3457393))) (node (node (lf 10477894764999764770828) (lf 8265105215404137693238) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9371810785588483047582) (lf 1130511269750145062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 811091) (lf 882806691967041556) (lf 811091) (lf 811091)) (lf 12080734260))) (node (node (node (lf 1597587) (lf 15436177510) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 15302393920) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 5682272789415183171592) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260687) (lf 1071941381092261914) (lf 3260687) (lf 3260687))) (node (node (lf 139271) (lf 126454307012636) (lf 139271) (lf 139271)) (node (lf 4228243499) (lf 15302606938) (lf 4228243499) (lf 4228243499)) (node (lf 2040023) (lf 7674701293364533772296) (lf 2040023) (lf 2040023)) (node (lf 3440961) (lf 882796791127900198) (lf 3440961) (lf 3440961))) (node (node (lf 810733704834072708) (lf 8043744285419708792884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841239) (lf 1130493676490096662) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029808136231) (lf 1044936278015803404) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359103) (lf 1071971067906097222) (lf 3359103) (lf 3359103))) (node (node (lf 990895282651824268) (lf 126456051843126) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1153027620231151792) (lf 1130534359763107882) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523800663) (lf 6272586621870053474326) (lf 8523800663) (lf 8523800663)) (lf 4832313355))) (node (node (node (lf 11074084997) (lf 819740897981153308) (lf 11074084997) (lf 11074084997)) (node (lf 15637880999) (lf 1144031961552699464) (lf 15637880999) (lf 15637880999)) (node (lf 7449862223) (lf 828747002958528520) (lf 7449862223) (lf 7449862223)) (node (lf 3277083) (lf 1044931877552914464) (lf 3277083) (lf 3277083))) (node (node (lf 1433735) (lf 15302230074) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1117019166726881382) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 1044909887320735752) (lf 15101305051) (lf 15101305051)) (node (lf 3195211) (lf 7674728336952530599984) (lf 3195211) (lf 3195211))) (node (node (lf 1543675913) (lf 1144039661758300212) (lf 1543675913) (lf 1543675913)) (node (lf 16711688377) (lf 138001058578458) (lf 16711688377) (lf 16711688377)) (node (lf 1621361843598311496) (lf 693635708623208468) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 864776899690758172)) (node (node (lf 2214830097) (lf 13690798138) (lf 2214830097) (lf 2214830097)) (node (lf 178125514752004) (lf 1130511271360757822) (lf 178125514752004) (lf 178125514752004)) (node (lf 2056413) (lf 747680006213517334) (lf 2056413) (lf 2056413)) (lf 963875879145439243))) (node (node (node (lf 1368199) (lf 1026926278626246684) (lf 1368199) (lf 1368199)) (node (lf 1044936280432230536) (lf 14362968150) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 123159329751184) (lf 74773099184136) (lf 123159329751184) (lf 123159329751184)) (node (lf 3309861) (lf 111055641034784) (lf 3309861) (lf 3309861))) (node (node (lf 5436219409) (lf 1008926174841929818) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1130500272620437512) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451407) (lf 8559955859918876213260) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162463) (lf 130854232637510) (lf 3162463) (lf 3162463))) (node (node (lf 85232590957989897477251082) (lf 918839889314185270) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 16844898336) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407076245678) (lf 101165002129428) (lf 131407076245678) (lf 131407076245678)) (lf 123156845821963)) (node (node (lf 15235063971) (lf 1117012562409111610) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 138002266046538) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17249067201) (lf 7674728322658879438870) (lf 17249067201) (lf 17249067201)) (lf 15301926984)))) (node (node (node (node (lf 1138821) (lf 1144034160575987723) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 1144026468424073280) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 6051198663690790535176) (lf 113813212455107) (lf 113813212455107)) (node (lf 3211529) (lf 7453250302382673575962) (lf 3211529) (lf 3211529))) (node (node (lf 1206980094371930122) (lf 8265123215508996046876) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103915728511117) (lf 1144039664040001622) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 7674638242969750470664) (lf 1761367) (lf 1761367)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567))) (node (node (lf 14161240211) (lf 1008905279020417076) (lf 14161240211) (lf 14161240211)) (node (lf 846776247694688404) (lf 1130514566540247052) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1035953273856082082) (lf 882782497342226444) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539315) (lf 8781695118660283990078) (lf 3539315) (lf 3539315))) (node (node (lf 1279039888305586188) (lf 8265123229802647207990) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 137999850127398) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056419) (lf 1044936278552674324) (lf 2056419) (lf 2056419)) (lf 864791193341919286))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 9371981922920320254016) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769868) (lf 6272568599774962565128) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3162391) (lf 1044925280483049504) (lf 3162391) (lf 3162391))) (node (node (lf 647199) (lf 981883686356729908) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 9371981937213971415130) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (node (lf 3178821) (lf 8560226090190170095654) (lf 3178821) (lf 3178821))) (node (node (lf 5838725143) (lf 9371909858729212428340) (lf 5838725143) (lf 5838725143)) (node (lf 828762948696850582) (lf 138001058545686) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 131407277777063) (lf 675621310113693716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506559) (lf 1044949469739335760) (lf 3506559) (lf 3506559))) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1130514568956166192) (lf 4765294659) (lf 4765294659)) (node (lf 2039929) (lf 747680004065984534) (lf 2039929) (lf 2039929)) (lf 119852807700491))) (node (node (node (lf 13221601413) (lf 9150404801462079504412) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 1144034160575987784) (lf 15637815461) (lf 15637815461)) (node (lf 130855844045002) (lf 7674539163777948139528) (lf 130855844045002) (lf 130855844045002)) (node (lf 3391773) (lf 111063023042592) (lf 3391773) (lf 3391773))) (node (node (lf 1695919) (lf 125357211877440) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 136354877866086) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843421) (lf 666609712812425228) (lf 1843421) (lf 1843421)) (node (lf 3342667) (lf 104465953243198) (lf 3342667) (lf 3342667))) (node (node (lf 153933104447496) (lf 864791188308705334) (lf 153933104447496) (lf 153933104447496)) (node (lf 1414164371814629418) (lf 1130514567479771162) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16712016101) (lf 828747003763834900) (lf 16712016101) (lf 16712016101)) (lf 981870486713761803)) (node (node (lf 4362346513) (lf 139646433034298) (lf 4362346513) (lf 4362346513)) (node (lf 15369609413) (lf 138001460740158) (lf 15369609413) (lf 15369609413)) (node (lf 1810621) (lf 7231916392896497319958) (lf 1810621) (lf 1810621)) (lf 1008911876090232843))) (node (node (node (lf 9740205138888510980100) (lf 9371810766343270563868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 1144034165810774106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1761491) (lf 7674584199774221926408) (lf 1761491) (lf 1761491)) (node (lf 3260711) (lf 130849266253856) (lf 3260711) (lf 3260711))) (node (node (lf 11879456905) (lf 125359359361120) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 137997836664840) (lf 12148170899) (lf 12148170899)) (node (lf 105785658228184424395685918) (lf 7231799293808627335180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375457) (lf 1044949475108126800) (lf 3375457) (lf 3375457))) (node (node (lf 120407060603027) (lf 1026926280371077174) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705591) (lf 138004682096672) (lf 69823216705591) (lf 69823216705591)) (node (lf 909417) (lf 909808493555613716) (lf 909417) (lf 909417)) (lf 139649520484363)) (node (node (lf 12013887651) (lf 1144037459110920250) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1130534362313244752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1157564758855778496) (lf 82469680889878) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 117661435486294))))) (node (node (node (node (node (lf 155653) (lf 125358688002134) (lf 155653) (lf 155653)) (node (lf 160532187619362) (lf 1144040757645852730) (lf 160532187619362) (lf 160532187619362)) (node (lf 44535120437257) (lf 5534653800828964536328) (lf 44535120437257) (lf 44535120437257)) (node (lf 3227907) (lf 738675003700281370) (lf 3227907) (lf 3227907))) (node (node (lf 221195) (lf 125354795139100) (lf 221195) (lf 221195)) (node (lf 95669055742090) (lf 15436709990) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134467) (lf 7674593206973476683784) (lf 14430134467) (lf 14430134467)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 1543675923) (lf 15436447846) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 1130534357481406472) (lf 169328347856932) (lf 169328347856932)) (node (lf 193520556818464) (lf 828747003226963980) (lf 193520556818464) (lf 193520556818464)) (node (lf 3539297) (lf 7674728344649111994430) (lf 3539297) (lf 3539297))) (node (node (lf 981870491076804746) (lf 1116992771199664182) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117023) (lf 1130514568150859812) (lf 140200686117023) (lf 140200686117023)) (node (lf 860241) (lf 7674584206371291693076) (lf 860241) (lf 860241)) (lf 98960878764043))) (node (node (node (lf 1204359) (lf 1117015860944044043) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 119859653066816) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 7231790284410349322248) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3244301) (lf 1044936278955327514) (lf 3244301) (lf 3244301))) (node (node (lf 112710479093893) (lf 1026943870812553244) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 9372062999808240975958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856248672326) (lf 909828288926007304) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522875) (lf 936849888703545382) (lf 3522875) (lf 3522875))) (node (node (lf 99516339626131) (lf 8043645206227906461748) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091763) (lf 137998641659924) (lf 105015777091763) (lf 105015777091763)) (node (lf 127558718603428) (lf 828753600296828940) (lf 127558718603428) (lf 127558718603428)) (node (lf 3449251) (lf 936856480941473860) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 1026943872557383734) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 1130507971483648042) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728691) (lf 7674755343157132083220) (lf 1728691) (lf 1728691)) (lf 1008906378532012043))) (node (node (node (lf 2483134469) (lf 1008900885000749084) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 15302492232) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 7453160220494521352200) (lf 5436465223) (lf 5436465223)) (node (lf 3326231) (lf 1044926379994693664) (lf 3326231) (lf 3326231))) (node (node (lf 1302673) (lf 12215222326) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 15302656096) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 74773099495432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227975) (lf 882806693846089776) (lf 3227975) (lf 3227975))) (node (node (lf 118209782210711) (lf 9150566944242804670516) (lf 118209782210711) (lf 118209782210711)) (node (lf 136901614297269) (lf 1130517865746268182) (lf 136901614297269) (lf 136901614297269)) (node (lf 130857454854310) (lf 828744804740546580) (lf 130857454854310) (lf 130857454854310)) (lf 136348502523915)) (node (node (lf 4228112407) (lf 981890277923356730) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 138001461477438) (lf 15235326147) (lf 15235326147)) (node (lf 17249018089) (lf 909809593067241494) (lf 17249018089) (lf 17249018089)) (lf 136347495383047))) (node (node (node (lf 1105927) (lf 1008892084880883740) (lf 1105927) (lf 1105927)) (node (lf 15637881009) (lf 1867848) (lf 15637881009) (lf 15637881009)) (node (lf 5436416017) (lf 792708304429383688) (lf 5436416017) (lf 5436416017)) (node (lf 3211553) (lf 104459913379872) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 126455380754504) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1130484879457419272) (lf 12953460881) (lf 12953460881)) (node (lf 14832738461) (lf 828743704692031500) (lf 14832738461) (lf 14832738461)) (node (lf 3359063) (lf 107764488323140) (lf 3359063) (lf 3359063))) (node (node (lf 50029725442067) (lf 1008906378532044854) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 137999715434528) (lf 12953559213) (lf 12953559213)) (node (lf 8523735119) (lf 7674539170375017906196) (lf 8523735119) (lf 8523735119)) (lf 1144000075715018763)) (node (node (lf 2617548835) (lf 1008923970718318650) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 1130534361507938372) (lf 47833655337027) (lf 47833655337027)) (node (lf 1720444884563640382) (lf 936849887629803542) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1116998270033264704)))) (node (node (node (node (lf 286731) (lf 1144031961552699403) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 981890277923422272) (lf 11611185315) (lf 11611185315)) (node (lf 12101532526851584983048) (lf 828739306377019400) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3350935) (lf 855768595756744730) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 1035940074951065628) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1026940576169934934) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728709) (lf 7231889363602151653384) (lf 1728709) (lf 1728709)) (node (lf 3375413) (lf 8560145024297365651492) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 1144050656337707128) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 137998104789004) (lf 103915996995733) (lf 103915996995733)) (node (lf 140752589652176) (lf 7674539165976971395084) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309929) (lf 104459913445438) (lf 3309929) (lf 3309929))) (node (node (lf 18143888236557) (lf 13691699254) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656622) (lf 1130500274633703462) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1657385142991847472) (lf 828759098391920660) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 963869285632622644))) (node (node (node (lf 1335435) (lf 1867915) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 666607517949919240) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162383) (lf 1044919782925189146) (lf 3162383) (lf 3162383))) (node (node (lf 7526974222789667537028) (lf 1035953269090598940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 9150593986731289870426) (lf 4228259887) (lf 4228259887)) (node (lf 14430134423) (lf 1071957875511640072) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 855775193363628070) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 1116991671688036404) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091735) (lf 1130534358286712852) (lf 105015777091735) (lf 105015777091735)) (node (lf 61029942616135) (lf 882806691430170636) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 1044946171204288582) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 1035953270835429430) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 1130517867088445482) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121147479) (lf 1044916484390502420) (lf 8121147479) (lf 8121147479)) (lf 1144014370239397942))) (node (node (node (lf 4630814725) (lf 8043591149838238384156) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 981902372551442504) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 8781325793804024987656) (lf 7449731147) (lf 7449731147)) (node (lf 3162395) (lf 101166881308704) (lf 3162395) (lf 3162395))) (node (node (lf 1433739) (lf 11543314490) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (node (lf 1126020867820175514) (lf 8560199052099731406856) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457353) (lf 8560145030894435418160) (lf 3457353) (lf 3457353))) (node (node (lf 963870386419851398) (lf 9371954894725486215220) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526453) (lf 1130494776270176282) (lf 12953526453) (lf 12953526453)) (node (lf 7047274569) (lf 7674521155976508391444) (lf 7047274569) (lf 7047274569)) (lf 85765799510027)) (node (node (lf 12819095707) (lf 12885426234) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 16845832286) (lf 1613893) (lf 1613893)) (node (lf 2089211) (lf 828752501456273430) (lf 2089211) (lf 2089211)) (lf 105562176553024))) (node (node (node (lf 581639) (lf 864776895194464284) (lf 581639) (lf 581639)) (node (lf 1044936280432230564) (lf 17046683720) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 123159329751244) (lf 74771488571400) (lf 123159329751244) (lf 123159329751244)) (node (lf 3195173) (lf 936856480001851424) (lf 3195173) (lf 3195173))) (node (node (lf 5435957257) (lf 123158993928288) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1130493675550572552) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391835) (lf 114361557975110) (lf 3391835) (lf 3391835))) (node (node (lf 50031738707987) (lf 1116992771199549494) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 16845832224) (lf 12684992669) (lf 12684992669)) (node (lf 140203773452463) (lf 747678904554356756) (lf 140203773452463) (lf 140203773452463)) (lf 105564659515403)) (node (node (lf 11208532131) (lf 125358956036154) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 138004279394374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140754603163838) (lf 855766398881218582) (lf 140754603163838) (lf 140754603163838)) (lf 117656804573256)))) (node (node (node (node (lf 548899) (lf 14630469643) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1144019866924679232) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081278531) (lf 5534689829625983565832) (lf 50033081278531) (lf 50033081278531)) (node (lf 3547567) (lf 1044919782924877850) (lf 3547567) (lf 3547567))) (node (node (lf 9887580933094851559428) (lf 1026938373254332444) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 123159664394326) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810581) (lf 7010555456314998652936) (lf 1810581) (lf 1810581)) (node (lf 3522869) (lf 936838887815823396) (lf 3522869) (lf 3522869))) (node (node (lf 12013723795) (lf 9371765743541136310324) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571364) (lf 1130507969470382092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789603) (lf 747674506507845644) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 936853182406590526) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 8486466144289054965814) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019320927797406) (lf 137999849930790) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 811059) (lf 101165002440724) (lf 811059) (lf 811059)) (lf 1144013269854748683))) (node (node (node (lf 1597603) (lf 1117019160485757030) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 1144039662563606592) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 675614713043927048) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293455) (lf 101166075904032) (lf 3293455) (lf 3293455))) (node (node (lf 253969) (lf 9150620974244193681436) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1117018066544164954) (lf 7449468971) (lf 7449468971)) (node (lf 16711950551) (lf 855758702299824136) (lf 16711950551) (lf 16711950551)) (node (lf 3506497) (lf 7674728331454972461094) (lf 3506497) (lf 3506497))) (node (node (lf 1237015) (lf 8265105214304626065460) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1130494776001740822) (lf 105015642742935) (lf 105015642742935)) (node (lf 108203214782563847118798918) (lf 8560145011103226118156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 127550328913990) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 9150620988537844842550) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 138001058758704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8523800631) (lf 7010456384819777716246) (lf 8523800631) (lf 8523800631)) (lf 13690683403))) (node (node (node (lf 13221568645) (lf 7084369465202851627036) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 1008926169741606984) (lf 15637733513) (lf 15637733513)) (node (lf 14027448523) (lf 7231817306008113594376) (lf 14027448523) (lf 14027448523)) (node (lf 3293467) (lf 104465953177632) (lf 3293467) (lf 3293467))) (node (node (lf 1695879) (lf 1409082) (lf 1695879) (lf 1695879)) (node (lf 4362477615) (lf 1144040764491153510) (lf 4362477615) (lf 4362477615)) (node (lf 1810651) (lf 8781695088973470040072) (lf 1810651) (lf 1810651)) (node (lf 3244363) (lf 936845484885590064) (lf 3244363) (lf 3244363))) (node (node (lf 2214780937) (lf 126455917625396) (lf 2214780937) (lf 2214780937)) (node (lf 1116998273120780468) (lf 1130507970409906202) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904835916005) (lf 6051225691885624573972) (lf 136904835916005) (lf 136904835916005)) (lf 112160655245323)) (node (node (lf 4362346525) (lf 119852807815226) (lf 4362346525) (lf 4362346525)) (node (lf 13758931139) (lf 138001460543550) (lf 13758931139) (lf 13758931139)) (node (lf 2056381) (lf 765694404723032086) (lf 2056381) (lf 2056381)) (lf 963875882702389312))) (node (node (node (lf 1122313) (lf 8486367050803601473564) (lf 1122313) (lf 1122313)) (node (lf 1044936280432214152) (lf 1008926176989413466) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 123159329734800) (lf 1044909887320227848) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162407) (lf 114354578571296) (lf 3162407) (lf 3162407))) (node (node (lf 9731940489) (lf 125358956707930) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 138001058430984) (lf 3691405347) (lf 3691405347)) (node (lf 69825364418639) (lf 8781316788803793485836) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277151) (lf 936859785516154954) (lf 3277151) (lf 3277151))) (node (node (lf 85232590957989897410068490) (lf 7896071254737473241142) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 138002265882656) (lf 69823350956091) (lf 69823350956091)) (node (lf 139654017433774) (lf 855765297221861396) (lf 139654017433774) (lf 139654017433774)) (lf 15302230151)) (node (node (lf 11476983971) (lf 1144034160575987770) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1130534361910591562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17249018081) (lf 882787996645490710) (lf 17249018081) (lf 17249018081)) (lf 126453166161992)))) (node (node (node (node (lf 1204357) (lf 1144034161448697946) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1026938375670251584) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 6124985639985762959368) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227913) (lf 8781415875692177211418) (lf 3227913) (lf 3227913))) (node (node (lf 95117487743109) (lf 1026940572277620764) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580123812) (lf 126458199326806) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470535) (lf 792708307516522504) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871))) (node (node (lf 7748434236364146507923) (lf 12080070708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163456660) (lf 1130517865075179532) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 128108474425541) (lf 76970511826956) (lf 128108474425541) (lf 128108474425541)) (node (lf 3252619) (lf 936856480001867844) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1026940574022451254) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 1130531060959739942) (lf 175926223028256) (lf 175926223028256)) (node (lf 2056403) (lf 8560145015501272629268) (lf 2056403) (lf 2056403)) (lf 100064618414134))) (node (node (node (lf 1409359877) (lf 17046683659) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 136352327729216) (lf 12282355879) (lf 12282355879)) (node (lf 990904631520952460) (lf 6493929528659879837704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3211543) (lf 101166210138144) (lf 3211543) (lf 3211543))) (node (node (lf 647215) (lf 12081004596) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 882780300064096264) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 8781587019075087368230) (lf 3195205) (lf 3195205))) (node (node (lf 5838921751) (lf 8265123228703135580212) (lf 5838921751) (lf 5838921751)) (node (lf 855785096552431766) (lf 1130507970141470742) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 131407143526567) (lf 6051207677487115059220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539327) (lf 8781695128555888640080) (lf 3539327) (lf 3539327))) (node (node (lf 6375612447) (lf 9372062982216054931510) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1130517867491098672) (lf 5033730115) (lf 5033730115)) (node (lf 206716307161192) (lf 792716001010778134) (lf 206716307161192) (lf 206716307161192)) (lf 119856096297018))) (node (node (node (lf 11074183301) (lf 9371765730346996776988) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 15033172040) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 693629115714191368) (lf 1712209) (lf 1712209)) (node (lf 3440925) (lf 114361557975072) (lf 3440925) (lf 3440925))) (node (node (lf 7600842271574581133446) (lf 12886310976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 139653412798566) (lf 12953460911) (lf 12953460911)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (node (lf 3178833) (lf 1071961177267748926) (lf 3178833) (lf 3178833))) (node (node (lf 153933775552520) (lf 100060390441014) (lf 153933775552520) (lf 153933775552520)) (node (lf 1414164371814629402) (lf 1130517866014703642) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136355080093924) (lf 7010456383720266088468) (lf 136355080093924) (lf 136355080093924)) (lf 1008892084880637963)) (node (node (lf 6509830161) (lf 119860458373178) (lf 6509830161) (lf 6509830161)) (node (lf 13758931077) (lf 1130531062570352702) (lf 13758931077) (lf 13758931077)) (node (lf 140754267373756) (lf 792716002487304214) (lf 140754267373756) (lf 140754267373756)) (lf 1008911878976176192))) (node (node (node (lf 9731907717) (lf 112160655605788) (lf 9731907717) (lf 9731907717)) (node (lf 1342097980609806346) (lf 15034056800) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1794259) (lf 8560027915313891016712) (lf 1794259) (lf 1794259)) (node (lf 3309863) (lf 1044946171204288544) (lf 3309863) (lf 3309863))) (node (node (lf 14026940553) (lf 15033794656) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 1130514566271811592) (lf 12282388643) (lf 12282388643)) (node (lf 105785658223678075989245982) (lf 675616914617319436) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408225) (lf 1071971072872398928) (lf 3408225) (lf 3408225))) (node (node (lf 120407194820755) (lf 8486367065097252634678) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 1130494776941264932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 909393) (lf 936830091722489876) (lf 909393) (lf 909393)) (lf 819754097556504628)) (node (node (lf 15235113123) (lf 126459138850874) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 138004279394398) (lf 57729796874311) (lf 57729796874311)) (node (lf 3162371) (lf 1044917583901933590) (lf 3162371) (lf 3162371)) (lf 1671179))))) (node (node (node (node (node (lf 286725) (lf 1035945571099918422) (lf 286725) (lf 286725)) (node (lf 160531180961796) (lf 16643981370) (lf 160531180961796) (lf 160531180961796)) (node (lf 57729259970569) (lf 5682227753418909384712) (lf 57729259970569) (lf 57729259970569)) (node (lf 3252619) (lf 747682203089240090) (lf 3252619) (lf 3252619))) (node (node (lf 352267) (lf 1116978477548503068) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 16644669560) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 747672311242735624) (lf 14430134419) (lf 14430134419)) (node (lf 3178801) (lf 882806693040783396) (lf 3178801) (lf 3178801))) (node (node (lf 1812111379) (lf 1117019162968784998) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 1130484879725854732) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520556703776) (lf 7010456379322219577356) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408231) (lf 882809986878046270) (lf 3408231) (lf 3408231))) (node (node (lf 981871590588432522) (lf 1144014369366540342) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833775) (lf 137999715909668) (lf 140200551833775) (lf 140200551833775)) (node (lf 860209) (lf 828753600833699860) (lf 860209) (lf 860209)) (lf 112162266054667))) (node (node (node (lf 1335431) (lf 126459139121254) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 9150566950839874437184) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982156300426) (lf 666607516339306504) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3260685) (lf 8560145018799807512602) (lf 3260685) (lf 3260685))) (node (node (lf 112711552835717) (lf 8486511165991677591580) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 1026943874973302874) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 936849886690279432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211583) (lf 101166210596902) (lf 3211583) (lf 3211583))) (node (node (lf 10537312403) (lf 105565196386356) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 1130496974890811412) (lf 101717107957927) (lf 101717107957927)) (node (lf 125909249589412) (lf 828755799320117260) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473785) (lf 8560226106682844512324) (lf 3473785) (lf 3473785))) (node (node (lf 121506572181645) (lf 8486511180285328752694) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744817) (lf 1130511270018580522) (lf 141300197744817) (lf 141300197744817)) (node (lf 137454121795762) (lf 8560199058696801173524) (lf 137454121795762) (lf 137454121795762)) (lf 12214255627))) (node (node (node (lf 4630618117) (lf 125355869569052) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 126457528238152) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 7674521149379438624776) (lf 6376005711) (lf 6376005711)) (node (lf 3408153) (lf 882798990016725024) (lf 3408153) (lf 3408153))) (node (node (lf 1433745) (lf 1116992774689718326) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1144039664711090272) (lf 12819226795) (lf 12819226795)) (node (lf 12765570287405265141786) (lf 1044909887320539144) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260743) (lf 101166881488944) (lf 3260743) (lf 3260743))) (node (node (lf 819742003734659206) (lf 9371927873127721943092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 137998776385558) (lf 12953526455) (lf 12953526455)) (node (lf 130857387704486) (lf 7010438369321756573716) (lf 130857387704486) (lf 130857387704486)) (lf 139647037456395)) (node (node (lf 6375596055) (lf 1008911876090232890) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 16845832262) (lf 14161633475) (lf 14161633475)) (node (lf 17249018041) (lf 936831191234117654) (lf 17249018041) (lf 17249018041)) (lf 136347495383051))) (node (node (node (lf 73735) (lf 10469457948) (lf 73735) (lf 73735)) (node (lf 15637815433) (lf 136354743648328) (lf 15637815433) (lf 15637815433)) (node (lf 12396644407632502259728) (lf 101164196823048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3244321) (lf 1044939574134423584) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 1409096) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1130485978969063432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424599) (lf 1044942878038360132) (lf 3424599) (lf 3424599))) (node (node (lf 50031738724379) (lf 125356539854902) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 137999849668640) (lf 12953559197) (lf 12953559197)) (node (lf 69826438291535) (lf 693635712783958036) (lf 69826438291535) (lf 69826438291535)) (lf 1144000076588236828)) (node (node (lf 2885984291) (lf 125358687567930) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 138002265882694) (lf 56630151028807) (lf 56630151028807)) (node (lf 1720444884563509310) (lf 101165136855062) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1144019866924613639)))) (node (node (node (node (lf 548875) (lf 1144031962425442390) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 1008911876090298432) (lf 12148056227) (lf 12148056227)) (node (lf 12101532530700077023240) (lf 7231754255613330292744) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 3449251) (lf 882790193923620890) (lf 3449251) (lf 3449251))) (node (node (lf 1400971) (lf 13691486236) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 119861129461846) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728661) (lf 765686708141637640) (lf 1728661) (lf 1728661)) (node (lf 3391797) (lf 8781505953182282924068) (lf 3391797) (lf 3391797))) (node (node (lf 12013707411) (lf 918834391621746740) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1130494775330652172) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 8559982881516640485388) (lf 1859683) (lf 1859683)) (node (lf 3285391) (lf 1044939574134489150) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1144026467752984630) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 138001058676774) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 974947) (lf 7674638249566820237332) (lf 974947) (lf 974947)) (lf 981883684142137396))) (node (node (node (lf 1597579) (lf 139653278687358) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 9371954901322555981888) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301387) (lf 8559955857719852957704) (lf 121510062301387) (lf 121510062301387)) (node (lf 3211535) (lf 1071941381092065306) (lf 3211535) (lf 3211535))) (node (node (lf 7527046280383705464964) (lf 15302098972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 9371954915616207143002) (lf 7449485359) (lf 7449485359)) (node (lf 14430126230) (lf 7231979435594699227144) (lf 14430126230) (lf 14430126230)) (node (lf 3375425) (lf 8560145025396877279270) (lf 3375425) (lf 3375425))) (node (node (lf 12147990677) (lf 981896881033134132) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 1130488178931875862) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029942616103) (lf 101164465569804) (lf 61029942616103) (lf 61029942616103)) (node (lf 3219847) (lf 114355518177350) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 15302311990) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9445602264933595545776) (lf 138000118562858) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121147447) (lf 8781695095570539806740) (lf 8121147447) (lf 8121147447)) (lf 105557411708939))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 1008923970718318664) (lf 15637815463) (lf 15637815463)) (node (lf 6375989319) (lf 693629111553441800) (lf 6375989319) (lf 6375989319)) (node (lf 3195163) (lf 855780690384781344) (lf 3195163) (lf 3195163))) (node (node (lf 1695883) (lf 13691617338) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (node (lf 9224362949183415074970) (lf 936823495592640520) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490121) (lf 8781505959779352690736) (lf 3490121) (lf 3490121))) (node (node (lf 7896026205551422750854) (lf 1035953270701211700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184565) (lf 1130496975293464602) (lf 136902151184565) (lf 136902151184565)) (node (lf 66527500755017) (lf 675621314274443284) (lf 66527500755017) (lf 66527500755017)) (lf 85771235573788)) (node (node (lf 12819095703) (lf 1116998268757737530) (lf 12819095703) (lf 12819095703)) (node (lf 1459205866317692932) (lf 138004280049768) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2056411) (lf 828753600967917590) (lf 2056411) (lf 2056411)) (lf 105562444988480))) (node (node (node (lf 1122439) (lf 7896071240443822080028) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 1144050653250650184) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1008921229322190992) (lf 909801896485847048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227941) (lf 107758448312352) (lf 3227941) (lf 3227941))) (node (node (lf 3288604689) (lf 1671340) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 1130494775062216712) (lf 3557187619) (lf 3557187619)) (node (lf 52232909938767) (lf 7674512144379207122956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440987) (lf 12348801094) (lf 3440987) (lf 3440987))) (node (node (lf 85231410240267290920763402) (lf 1144014369366425654) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 138001460477984) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 139654017630414) (lf 765693303332274196) (lf 139654017630414) (lf 139654017630414)) (lf 13691617415)) (node (node (lf 11476967587) (lf 1035947767908483130) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 138004682096710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17249067257) (lf 8560145016600784257046) (lf 17249067257) (lf 17249067257)) (lf 119856096297032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1008918479602712640) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175256455500754599946) (lf 5682263782215928414216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707))) (node (node (lf 9887580933094851559428) (lf 117658213859356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 1035953272982913110) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613973) (lf 7231916385199915925512) (lf 1613973) (lf 1613973)) (node (lf 3359031) (lf 1071946878650204196) (lf 3359031) (lf 3359031))) (node (node (lf 14161207443) (lf 864790088797077556) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571348) (lf 1130511268005314572) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15504007363) (lf 101164465258508) (lf 15504007363) (lf 15504007363)) (node (lf 3359091) (lf 8560226103384309628990) (lf 3359091) (lf 3359091))) (node (node (lf 1279039888305635340) (lf 117659958689846) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 1130514568285077542) (lf 1581121) (lf 1581121)) (node (lf 679987) (lf 936849887495585812) (lf 679987) (lf 679987)) (lf 1144013270727770164))) (node (node (node (lf 7158066364012550996100) (lf 1117019160754192486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 6051207670890045292552) (lf 121509793800333) (lf 121509793800333)) (node (lf 3326223) (lf 882795691481792544) (lf 3326223) (lf 3326223))) (node (node (lf 647185) (lf 136349911810076) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1144039664308437082) (lf 4228243495) (lf 4228243495)) (node (lf 2040033) (lf 8560145008904202862600) (lf 2040033) (lf 2040033)) (node (lf 3522881) (lf 936839987327451174) (lf 3522881) (lf 3522881))) (node (node (lf 3691175955) (lf 1026938374864945204) (lf 3691175955) (lf 3691175955)) (node (lf 855785096552530086) (lf 1130496975025029142) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 131407277777123) (lf 8560172032700990390284) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408255) (lf 1071984262045827142) (lf 3408255) (lf 3408255))) (node (node (lf 2214846491) (lf 9371981917422762115126) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620096901296) (lf 1130507971886301232) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798679) (lf 7231817313704694988822) (lf 7986798679) (lf 7986798679)) (lf 117653516009483))) (node (node (node (lf 10000375941) (lf 8043600157037493141532) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 14630469704) (lf 12416589989) (lf 12416589989)) (node (lf 16040730831) (lf 693629114103578632) (lf 16040730831) (lf 16040730831)) (node (lf 3326235) (lf 107764488110112) (lf 3326235) (lf 3326235))) (node (node (lf 1433759) (lf 139649520484410) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 16644866168) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832853197) (lf 5534689831825006821388) (lf 14832853197) (lf 14832853197)) (node (lf 3260747) (lf 1071953475719970864) (lf 3260747) (lf 3260747))) (node (node (lf 2214764553) (lf 136351522422836) (lf 2214764553) (lf 2214764553)) (node (lf 34638576050203) (lf 1130511268944838682) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638257893) (lf 6125012668180596998164) (lf 15638257893) (lf 15638257893)) (lf 963856091224653852)) (node (node (lf 6509830173) (lf 589882) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311491) (lf 1130514569895690302) (lf 125907840311491) (lf 125907840311491)) (node (lf 2105565) (lf 828759098526138390) (lf 2105565) (lf 2105565)) (lf 981890277923356683))) (node (node (node (lf 4899020805) (lf 105563585773596) (lf 4899020805) (lf 4899020805)) (node (lf 1400875) (lf 14631403610) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 6308806688) (lf 3211559) (lf 3211559))) (node (node (lf 11879456909) (lf 14631141466) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 1130507969201946632) (lf 12282405043) (lf 12282405043)) (node (lf 105784551419033653416149022) (lf 675616912067182604) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 1044946176573243466) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 8043645207327418089526) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 138002668584992) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144045712428351662) (lf 882786895388737556) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1409163)) (node (node (lf 12013854883) (lf 15033172026) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 138002668699728) (lf 44535120453701) (lf 44535120453701)) (node (lf 17249018049) (lf 8560172038198548529174) (lf 17249018049) (lf 17249018049)) (lf 1105992)))) (node (node (node (node (lf 1335429) (lf 125359359058016) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 117660629778496) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 6493920521460625080328) (lf 120410282221763) (lf 120410282221763)) (node (lf 3326217) (lf 882806692369694746) (lf 3326217) (lf 3326217))) (node (node (lf 95118293082253) (lf 8486484144393913319452) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 9371981935014948159574) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 47834326425623) (lf 855785093397463048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035))) (node (node (lf 1220629) (lf 1116991671687921716) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 137998105296908) (lf 1499191) (lf 1499191)) (node (lf 125909316706469) (lf 909804095509102604) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375481) (lf 107758448328772) (lf 3375481) (lf 3375481))) (node (node (lf 103914386186389) (lf 8486484158687564480566) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 1130534359494672422) (lf 175926222913568) (lf 175926222913568)) (node (lf 2056371) (lf 882786895523250196) (lf 2056371) (lf 2056371)) (lf 963870381587218443))) (node (node (node (lf 2483101701) (lf 17046790270) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 139650862661696) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989720716) (lf 828744803935240200) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3227927) (lf 882796790993436704) (lf 3227927) (lf 3227927))) (node (node (lf 81605370723245044590002182) (lf 100067101327414) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275530) (lf 8560172030501967134728) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342661) (lf 936849888971980842) (lf 3342661) (lf 3342661))) (node (node (lf 84023517546408279781031942) (lf 1026940573888233524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 1130511268676403222) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 130857454854370) (lf 6124994653782087483412) (lf 130857454854370) (lf 130857454854370)) (lf 105562176487435)) (node (node (lf 2080595991) (lf 105557948629050) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 138000521216048) (lf 5033746499) (lf 5033746499)) (node (lf 206716307161192) (lf 101165136347158) (lf 206716307161192) (lf 206716307161192)) (lf 123154631229498))) (node (node (node (lf 13221666949) (lf 864776894657544220) (lf 13221666949) (lf 13221666949)) (node (lf 15637880997) (lf 1117015860944044104) (lf 15637880997) (lf 15637880997)) (node (lf 5436465225) (lf 8559982879317617229832) (lf 5436465225) (lf 5436465225)) (node (lf 3490077) (lf 12348801056) (lf 3490077) (lf 3490077))) (node (node (lf 1187857) (lf 1144019870012129344) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 9372063008604333998182) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (node (lf 3211601) (lf 107764488126532) (lf 3211601) (lf 3211601))) (node (node (lf 153933775536136) (lf 112162400321590) (lf 153933775536136) (lf 153933775536136)) (node (lf 1414164371814563866) (lf 137999044821018) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999)) (lf 10469212171)) (node (node (lf 6510092321) (lf 1671226) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311429) (lf 1130534361105285182) (lf 125907840311429) (lf 125907840311429)) (node (lf 2089087) (lf 855785094336987158) (lf 2089087) (lf 2089087)) (lf 1035933476740448320))) (node (node (node (lf 79174032212100) (lf 963856087936204828) (lf 79174032212100) (lf 79174032212100)) (node (lf 1342104577880973322) (lf 1117015866581385312) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1728707) (lf 828753600028393480) (lf 1728707) (lf 1728707)) (node (lf 3326247) (lf 1044949469739221024) (lf 3326247) (lf 3326247))) (node (node (lf 14027202705) (lf 1867948) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1130517864806744072) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (node (lf 3440993) (lf 130854232637534) (lf 3440993) (lf 3440993))) (node (node (lf 711654513434574986) (lf 105565330604086) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 1130500274499485732) (lf 106115691372703) (lf 106115691372703)) (node (lf 909361) (lf 81370168950804) (lf 909361) (lf 909361)) (lf 864790088797028363)) (node (node (lf 8338730055520019054755) (lf 1867834) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 138004682096734) (lf 44535120453641) (lf 44535120453641)) (node (lf 3187075) (lf 936831192174034966) (lf 3187075) (lf 3187075)) (lf 981902375571374166))))) (node (node (node (node (node (lf 548869) (lf 14362001419) (lf 548869) (lf 548869)) (node (lf 1315079680977813508) (lf 17046683706) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874249) (lf 630578716770140168) (lf 57729796874249) (lf 57729796874249)) (node (lf 3293443) (lf 765696601867157530) (lf 3293443) (lf 3293443))) (node (node (lf 614411) (lf 1144000075715379228) (lf 614411) (lf 614411)) (node (lf 95668988559498) (lf 17047322750) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 8560036922513145774088) (lf 14698569923) (lf 14698569923)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569))) (node (node (lf 1812127763) (lf 16644407416) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 1130485979237498892) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101305041) (lf 7231817308207136849932) (lf 15101305041) (lf 15101305041)) (node (lf 3457383) (lf 8560172060188781084734) (lf 3457383) (lf 3457383))) (node (node (lf 1286173) (lf 963882482657837110) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 1130534359360454692) (lf 140200551833759) (lf 140200551833759)) (node (lf 663601) (lf 7674593213570546450452) (lf 663601) (lf 663601)) (lf 112162266767412))) (node (node (node (lf 1597575) (lf 126459139154022) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 9371927879724791709760) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 7453151213295266594824) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3293453) (lf 8781505947684724785178) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 8486511200076538052698) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 101164197330952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277119) (lf 1044936279760633894) (lf 3277119) (lf 3277119))) (node (node (lf 12147925139) (lf 112162266218548) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 1130517865612050452) (lf 101717107957911) (lf 101717107957911)) (node (lf 127558718357668) (lf 7453250294686092181516) (lf 127558718357668) (lf 127558718357668)) (node (lf 3506553) (lf 1044942872669569092) (lf 3506553) (lf 3506553))) (node (node (lf 846763051944411276) (lf 123157516910646) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 138000118366250) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523817079) (lf 936830092662407188) (lf 8523817079) (lf 8523817079)) (lf 12214951990))) (node (node (node (lf 2483200005) (lf 11544002588) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 1671240) (lf 15637733541) (lf 15637733541)) (node (lf 5302214727) (lf 675614717204676616) (lf 5302214727) (lf 5302214727)) (node (lf 3424537) (lf 93463186325536) (lf 3424537) (lf 3424537))) (node (node (lf 1695889) (lf 1144014372453990454) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (node (lf 1126020867820241098) (lf 1071931485487415304) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293511) (lf 936849889374634032) (lf 3293511) (lf 3293511))) (node (node (lf 963857191810515078) (lf 1026943872423166004) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184567) (lf 1130534358420930582) (lf 136902151184567) (lf 136902151184567)) (node (lf 1908841) (lf 7231799298206673846292) (lf 1908841) (lf 1908841)) (lf 94568469200907)) (node (node (lf 6375858207) (lf 125357210992698) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 138002266783818) (lf 15235375299) (lf 15235375299)) (node (lf 16712016057) (lf 82469680578582) (lf 16712016057) (lf 16712016057)) (lf 136348770959418))) (node (node (node (lf 188423) (lf 1116978477548388380) (lf 188423) (lf 188423)) (node (lf 15637880969) (lf 15435874376) (lf 15637880969) (lf 15637880969)) (node (lf 123709085573325) (lf 855758700152094728) (lf 123709085573325) (lf 123709085573325)) (node (lf 3277089) (lf 1071961172301299744) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 136350985551944) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1130488177992351752) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 7231790286609372577804) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490135) (lf 1071964475802632260) (lf 3490135) (lf 3490135))) (node (node (lf 50029859659795) (lf 1035927976698921014) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685058221) (lf 138000118136864) (lf 12685058221) (lf 12685058221)) (node (lf 13503584176538181550126) (lf 8559982885914686996500) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 98967589650443)) (node (node (lf 2886000675) (lf 1144031961552699450) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 138002668585030) (lf 56630687899719) (lf 56630687899719)) (node (lf 140754603163886) (lf 1044936278686892054) (lf 140754603163886) (lf 140754603163886)) (lf 1144019866924613643)))) (node (node (node (node (lf 286739) (lf 1008926169741606923) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 12885491776) (lf 15369281699) (lf 15369281699)) (node (lf 12101532530700077006856) (lf 630578719320277000) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3482023) (lf 84667093221402) (lf 3482023) (lf 3482023))) (node (node (lf 1663115) (lf 8043744272225569259548) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 9371927891819419615318) (lf 103915460059301) (lf 103915460059301)) (node (lf 14161584277) (lf 765686709752250376) (lf 14161584277) (lf 14161584277)) (node (lf 3424565) (lf 882795691616272420) (lf 3424565) (lf 3424565))) (node (node (lf 14161191059) (lf 8043600170231632674868) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 1130496974353940492) (lf 103916265447573) (lf 103916265447573)) (node (lf 15504023779) (lf 8781343810401557757964) (lf 15504023779) (lf 15504023779)) (node (lf 3309935) (lf 1071961172301365310) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 8043744286519220420662) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 1130507971215212582) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 974899) (lf 855785094202769428) (lf 974899) (lf 974899)) (lf 12080701492))) (node (node (node (lf 1335443) (lf 15435874315) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1035953271506518080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 8781316786604770230280) (lf 114912724082829) (lf 114912724082829)) (node (lf 3244303) (lf 8781559990880253329434) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980976582794) (lf 1144039660147687452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 1035953273251348570) (lf 3154468903) (lf 3154468903)) (node (lf 1843415) (lf 855758700689211400) (lf 1843415) (lf 1843415)) (node (lf 3408193) (lf 8781505954281794551846) (lf 3408193) (lf 3408193))) (node (node (lf 12147925125) (lf 13691682868) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841255) (lf 137998775877654) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3416479) (lf 1044949469739221062) (lf 3416479) (lf 3416479))) (node (node (lf 8117414155484147122316) (lf 1144039661892517942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 1130531061228175402) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8523800679) (lf 693636808134836246) (lf 8523800679) (lf 8523800679)) (lf 105562444922938))) (node (node (node (lf 10000343173) (lf 9150395794262824747036) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 14362001480) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 6272586614173472079880) (lf 7449731143) (lf 7449731143)) (node (lf 3244315) (lf 96761721258016) (lf 3244315) (lf 3244315))) (node (node (lf 1302663) (lf 119858310889530) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 15436906598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126020317460381850) (lf 8560226073697495678984) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162443) (lf 882802288686039088) (lf 3162443) (lf 3162443))) (node (node (lf 2214780949) (lf 15302295604) (lf 2214780949) (lf 2214780949)) (node (lf 16711622837) (lf 1130500273828397082) (lf 16711622837) (lf 16711622837)) (node (lf 8121032777) (lf 8559964871516177481748) (lf 8121032777) (lf 8121032777)) (lf 864776894657298443)) (node (node (lf 104464276209814) (lf 1144019866924613690) (lf 104464276209814) (lf 104464276209814)) (node (lf 1459205866317692932) (lf 138004682702958) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2105595) (lf 7231871356900223533078) (lf 2105595) (lf 2105595)) (lf 963875882433953856))) (node (node (node (lf 1237127) (lf 8043645193033766928412) (lf 1237127) (lf 1237127)) (node (lf 1044936279761125512) (lf 981902380201885782) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912791199888) (lf 936823494652723208) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260709) (lf 1044942872669356064) (lf 3260709) (lf 3260709))) (node (node (lf 5436088337) (lf 14362706006) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 1130496974085505032) (lf 3557187603) (lf 3557187603)) (node (lf 69825364451415) (lf 666609716973174796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3539291) (lf 127555697705030) (lf 3539291) (lf 3539291))) (node (node (lf 85232590831888008332066826) (lf 864791188845625398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 138001863180320) (lf 1564735) (lf 1564735)) (node (lf 139654017630382) (lf 792714901499150356) (lf 139654017630382) (lf 139654017630382)) (lf 117659288002646)) (node (node (lf 12013838499) (lf 14630469690) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1130517869235929162) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17249067233) (lf 882787995034877974) (lf 17249067233) (lf 17249067233)) (lf 123154362794056)))) (node (node (node (node (lf 1106053) (lf 1144034161180262490) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 13691781184) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 666607513789169672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3178761) (lf 828755800259641370) (lf 3178761) (lf 3178761))) (node (node (lf 1206973497100812292) (lf 9150548916650155622428) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390243469) (lf 15302574166) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960373522580) (lf 792708305905909768) (lf 120960373522580) (lf 120960373522580)) (node (lf 3408183) (lf 828755801064947750) (lf 3408183) (lf 3408183))) (node (node (lf 12013756563) (lf 981883680853540916) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 137998105100300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15504007331) (lf 855760899175350284) (lf 15504007331) (lf 15504007331)) (node (lf 3424627) (lf 1044939574134685758) (lf 3424627) (lf 3424627))) (node (node (lf 1279038238836817932) (lf 9371909859828724056118) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 1130517866820010022) (lf 35738356162593) (lf 35738356162593)) (node (lf 1666396739890462770) (lf 101165002637332) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064886734902))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 9150620994035402981440) (lf 12282290339) (lf 12282290339)) (node (lf 990906280989769924) (lf 6124994647185017716744) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3277077) (lf 936838887815544864) (lf 3277077) (lf 3277077))) (node (node (lf 385055) (lf 139648446742556) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 16644833494) (lf 882780298453483528) (lf 16644833494) (lf 16644833494)) (node (lf 3547567) (lf 1071947978161831974) (lf 3547567) (lf 3547567))) (node (node (lf 3691241495) (lf 117659824472116) (lf 3691241495) (lf 3691241495)) (node (lf 855785096552530070) (lf 1130500273559961622) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 128108608643239) (lf 5682272796012252938260) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441023) (lf 8560226109981379395658) (lf 3441023) (lf 3441023))) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 138000521019440) (lf 1597507) (lf 1597507)) (node (lf 7986667575) (lf 738672804677025814) (lf 7986667575) (lf 7986667575)) (lf 117657073008698))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1117012562409111624) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 3375389) (lf 12348604448) (lf 3375389) (lf 3375389))) (node (node (lf 1695903) (lf 1008911881190768704) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 17047519358) (lf 11879702701) (lf 11879702701)) (node (lf 14832853149) (lf 5682263784414951669772) (lf 14832853149) (lf 14832853149)) (node (lf 3293515) (lf 882809992917844030) (lf 3293515) (lf 3293515))) (node (node (lf 153933775552532) (lf 139650057355316) (lf 153933775552532) (lf 153933775552532)) (node (lf 32439015923739) (lf 137999044624410) (lf 32439015923739) (lf 32439015923739)) (node (lf 16712016103) (lf 6493947549655459119124) (lf 16712016103) (lf 16712016103)) (lf 963856087935844363)) (node (node (lf 53330676293661) (lf 136347495497786) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 1130517868430622782) (lf 15369543875) (lf 15369543875)) (node (lf 2105533) (lf 7010555464011580047382) (lf 2105533) (lf 2105533)) (lf 981890281211904064))) (node (node (node (lf 4899086345) (lf 9150449837458353291292) (lf 4899086345) (lf 4899086345)) (node (lf 32438747488291) (lf 1117012568046501978) (lf 32438747488291) (lf 32438747488291)) (node (lf 6107619411) (lf 738665110377365512) (lf 6107619411) (lf 6107619411)) (node (lf 3227943) (lf 127550328717344) (lf 3227943) (lf 3227943))) (node (node (lf 14026940557) (lf 1117012565899018330) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1130511267736879112) (lf 12148170915) (lf 12148170915)) (node (lf 105785658228184424664121374) (lf 828744804203675660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342687) (lf 114361558089808) (lf 3342687) (lf 3342687))) (node (node (lf 120407194837147) (lf 8265006136212335362102) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956063) (lf 16845094944) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144045712428351662) (lf 81368558338068) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 136350985551883)) (node (node (lf 15235080355) (lf 1117015860944044090) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 1130531063778312272) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248821441) (lf 936831191234428950) (lf 17248821441) (lf 17248821441)) (lf 136348770959432)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 9371909865326282195008) (lf 15369412773) (lf 15369412773)) (node (lf 120410416439491) (lf 828743704423596040) (lf 120410416439491) (lf 120410416439491)) (node (lf 3178765) (lf 101165405093914) (lf 3178765) (lf 3178765))) (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580123788) (lf 136353804124246) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65427317907527) (lf 882806691161735176) (lf 65427317907527) (lf 65427317907527)) (node (lf 3391803) (lf 101166210400294) (lf 3391803) (lf 3391803))) (node (node (lf 3557007381) (lf 1144013269854797876) (lf 3557007381) (lf 3557007381)) (node (lf 34638307581975) (lf 1130534357749841932) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108474179749) (lf 936825693675978764) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408249) (lf 1044942872669372484) (lf 3408249) (lf 3408249))) (node (node (lf 103914386186381) (lf 119858981978166) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 1130500274902138922) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859795) (lf 936830091722801172) (lf 1859795) (lf 1859795)) (lf 963870385144250422))) (node (node (node (lf 4630585349) (lf 864785696924631068) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 9372062987713613070400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 7231799291609604079624) (lf 1695823) (lf 1695823)) (node (lf 3277079) (lf 91264163037216) (lf 3277079) (lf 3277079))) (node (node (lf 1187979) (lf 864791195556511798) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 9372063002007264231514) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275482) (lf 909801896486158344) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162439) (lf 1044936280029069354) (lf 3162439) (lf 3162439))) (node (node (lf 100615985488019) (lf 8486484157588052852788) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 137998776188950) (lf 106115288719541) (lf 106115288719541)) (node (lf 1071984270166999206) (lf 6272568606372032331796) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 117656804573195)) (node (node (lf 4228112411) (lf 112163071459386) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1130531061630828592) (lf 13624713411) (lf 13624713411)) (node (lf 25233924214) (lf 882787994900365334) (lf 25233924214) (lf 25233924214)) (lf 126452897726522))) (node (node (node (lf 13221798021) (lf 112160655491100) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 1144037459110920264) (lf 15637717129) (lf 15637717129)) (node (lf 6510223433) (lf 738665108095631368) (lf 6510223433) (lf 6510223433)) (node (lf 3522845) (lf 127555697704992) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 117659287601224) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 139654620758136) (lf 11879686289) (lf 11879686289)) (node (lf 1810637) (lf 6272559594774731063308) (lf 1810637) (lf 1810637)) (node (lf 3244369) (lf 909834889216999492) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 963870381587251254) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1130531060154433562) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8523735143) (lf 693635711173345300) (lf 8523735143) (lf 8523735143)) (lf 1116978478555529244)) (node (node (lf 87046201075363972919820304) (lf 139651667968058) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 1130517868833275972) (lf 15369543813) (lf 15369543813)) (node (lf 69826438225983) (lf 882806692101259286) (lf 69826438225983) (lf 69826438225983)) (lf 12885426187))) (node (node (node (lf 1138699) (lf 981870486714122268) (lf 1138699) (lf 1138699)) (node (lf 10994520702000933650442) (lf 1867980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728659) (lf 7231871349203642138632) (lf 1728659) (lf 1728659)) (node (lf 3162411) (lf 127550328913952) (lf 3162411) (lf 3162411))) (node (node (lf 936845489248239752) (lf 136354744074360) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 819754100241744018) (lf 137997836861448) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332689952801) (lf 6125012663782550487052) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490145) (lf 1071984267011932264) (lf 3490145) (lf 3490145))) (node (node (lf 8043492070650799079562) (lf 9150449851752004452406) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 138001058660388) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449944113) (lf 1044916484389994516) (lf 7449944113) (lf 7449944113)) (lf 864790093830291508)) (node (node (lf 1351717) (lf 139653278580794) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1130534363923857512) (lf 57729259986953) (lf 57729259986953)) (node (lf 3195139) (lf 8560226081394077073430) (lf 3195139) (lf 3195139)) (lf 1008923970718318603))))))
set_option maxRecDepth 524288 in
private def p30650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe32805c101020e3fac5a6500981260b5431086878e5a1a1a7dec08f08a6036a058c0b1048602c47de81cd048a3ffc59c50078e3618f2802c63d20071c6c3174fff95e6054c5b54fbd8592174c2e785cb1f793f565bf8b5d038a2cb25bfc1bd03822d1233fc00707d9002615682d51fa21a1400480670bfa19fc59a4b63810602145a64b3181e203a457e40b18592174c2e785cb01620e3c1c98329076918e63958638816307340588b3116c6054c5bf824f15d502c60e680b116d22cdc0a98af1049e2eca058c38d059202247f48fe703ca0acc04281cb039a06cc06b85d30536172c0588fff06520e2c1ca82d50d0a17f433fc67f04f502c604485cd016203b40788fd516ea3f845b95001894204f27ffc0890b9a160459c8bc900ce3f547f08bc69fcf2e7c5d082510afe2eba328c70d0ca13f5615980850b9a112c47a827b0d02180431680bd01da2d2425d8b7691c7174c2e785cb01863ef21c6c5d311c63f54044838d1f9e0b247f3829b1fd307cc1434fe79f9e2f3c7f1c5cb07463f5e194838a9f9f3f5c7e74f739ee60b527e7cb9d1f9e2f047f188e31faa0a345d882af010a01a42e58bfd1f9202f431786050cee3eec18e8fe69fc7238c7e78bc116f2172c0738b031fc607347f48fe79fce0e2a7f4c59d04c20ce27f1c2bf0b960b741c74fcf871a2e1c5ce81e31faa022447185d305a20a6c1628287005e3fac5b080831f9e3ecc0768b789f670aa403485cb017a3f4431783950c0a0e2c33b831d045d0e367ea88e30b960a4414b8bb117820214153838d036607345fe8b4716f23f2403380ed017a18bc30286771f662e747e88fbb072a0c741c54fb3871a06cc7ea88e305222ec4042829717820a9c5fe8fc9039a2d1c0338b7901da02f431585fd0d0a0b542e583951f660e2a1c6cb79071a3ffc581438d9fc603447f4815307193ffe12d8bce9ffb0b547b9822e9ff71cac3394fe39faa238c14b85d30b9e172c1c98fe3071d3f567ea80c91ff53f564718ff716f2174c7ea82a11ff607345a381531ff93fee4718ff7057e172c7fd4ffd84ae2c0a7fdcfe7071d3fe6396864c9fab2c7c4718ff716f203847ea82bf010217342e58289050e2e1c017803300863fac5b0818b0126187c2fe864b1ff20e3c06b81cd08522ff45a38bf3020e12ec0b74ff991c63f9c7fbc5d3053e0a8c04682c51feb07b41434ff3886210bc5f68be317f20ee41fa8fef17f93fc639586be9fdf110c03581c1017a18ac31785fd0c0a1b6c361846509ca0faa7f6c72d0c591b56328870d0da93f7e7ef86329f7f174c2e785cb1f7d060604581809f8f1674037807106723f1a7f5c1cb1f6d3fa60aa815316562d1c33cc109028918fe31f870d0cf13f9e1d18bce9fcb174c2e783931fc70d141da4fd9811a3f627f0c42f08493f7e1178fdd8c1219ea471c8e311f93f6e33d80bd0c1218ca7e9c5cd1fa53f6616282829faf2de47eac1b30b9a06d40db8b61168e3f2e0458fd29f77079c117438d871a2d1a471c5cb11c60e2c7e28fc71f96032c06a82a505920afc1628b9d17822ec403480851f762ff42e681c503822d1c5b08fd3822206127ddc39517fa3f247e880e916063eec03e4fd185aa02f4342872b0c553f3e7e48bfc9f97238c2e5838b0ba6173c2e685990726032406b81cb17fa3f2c5f98429077e1484292825d1f9b09641da4fcb96c2173425d88f49f9311345f64fc78b96033c06883929f8b172c7e1c0c31f8303141c948e391c6173c7c3c5590e230d242e4460f8c1e1c42471c8e31f0e241a7dfc0c501f23ef61da838e9f77166402880530a493e1e2a3836f1e96172c4844f499e9216ea471cfbb1f7a2ffc2cc854911c63e1c29f4fbd8a9e2ffa7ddc8e71f7624142a58bfe9f77166411e853e9f73087c7bc4fb78b9a3ed604581849e97169c7a54fb386522f3a1c6c32b179d0e2e1c680d507153e0e2e582cd0aee1a6e06b838e8c27117c2a78f8283ef184c34d41f583ea07dc2d24fb183aa140a04fc09f08793ebe0b281929f5b1c7c7d5c72f0d191836390860d0d620e627d4c5b507ce128a7d3c2f506293e9608e83049f47169c2df46ad83ae140a30ac6150d59184637f86110d660e6a7d0c5b30bc93e7e0ee839a9f3b1ab434ac7330d293e6e0eb839a8d1f1a3c1cd860d0d613e6617483049f2f04ec19047178e2e165a374c6e90e66195a2f4c5cb0bd1192630886489f2b1ccc37446998c1a1a641904f9389ba06b2371c7330dc53e467c585a49f1f196c7c6c7230d1d3e2e01780310a313e261b285da9f0f152411e88e29f0b137c1ec84369f0716ec7c0c50108e71c8439186fc88d711ac06384729eff17b42e44f7d858a0a027bdc30d021a04c27bcc34b1eef0d841894f75821204c27b9c6730e561a127b8c5cb0be23dbe1b185da9edb1b147b5c70d0c7d3da606680d3006907c60f781f10b493d9e26d84389ecb01b403e46f18e561bc27b1c4db08793d862e58a069ebf119435f872b0db53d7616085749eb72bec25d8afe9eaf023c1df8f569eb301b407d807c9eaf10ac22984209eab138c7a9c36b0bb53d4627185da9e9f0b1c1414f4d89b6176a7a5c5bd0bc63d2638e87318e661cc27a3c5ab0b7d3d1608c817e9e8716b42df4f4188fa11fc01a435985e20dc41ac4f3f83e60b0c11f4f3d89ca11dc25e4a7d88be29f2204c3e70811) (ReplayFast.packedGroup 6 0x412434e85d30b9e42141d88564a10b2d4c83885d30b96173c7f49085211e234c484837311b60d141d6508f8ba6423a842cb530ba64214847c29b04862d42845d091139542162e5909311a541c62e9808d01120a7c3ba45658aca2d2282ec0691f7608bc8098b4c8acb41245a580690d3a2d3c5a982ab0b9606e41cb80ed13961f7c51e82d51fa20de4344843f0e3619dc11990690aca2d82824c69d0b964164058904920b60e3a824c69d0162174c2e7905d07693f9e121829a8d3b16742e5869d20b242148368fe520e2072c824838f06720b7411e856f1fce240a836d06d0d39421634e90590b3a16642e5890905ba0e2c1c781cd212e425419c469da10a16742cc85cb0d3a2d4c84582dd2122423c1b99097066a4256120824d2129425e2cc85cb04aa098c84ac52315ad423e842869d16a6422c16e909105ae167484a823d211e0cd284ac5cb0ade40fc5b0508b8d3a2d4c842859d0b32172c484837306f2236c4618345066a0904126852311f91a76842859d0b963f948458249067a1a7484882dd212724241bc88c2a123172c848837106f228f2848c5cb13720dcc4be469d8b32422c12a82630a463f942ce8249067a423c4d6908505a20bc434e835aa11f166412a82630a464234518469d8732185630a869ca11b0b7447e508b9fca42142ce85cb066e422c16e8909211a230a845c59d066e42142e5908b12fa28f4846c3791785422e2ce8337210a172c5e1837306e226e2842c59d1ec2234c16e82d71396422c8478fe5211a0cdc842508d8b324232847c59916a2423612a82630a4627f2845c5cb071e072c836cb51169241641308b2320d942261ba8968a10f3eb4181508592d20dd45e150838bbe2d72840c27f0d061c6c33b907f9fc241f6294856ca0db41b4596507b839a0ce283cc5b109d6179283bc2eb060541d60a98b6ca0e72f542258bdca0e3172c82c906f83960e4a836c15315cd41ae12a83b0a0cf1a4c35b87290b7d3f960e48fe4a0b30b34805c2bf01613f9e2af838c9f7f172c1668f8388aa15ca7adc0c31f7d1b5e7ad8ae6816b416416885d30b96173c7f38fd920b23e0c16880b1059a3f1c2ce85cb063a0ce40e6838f072a3f945b190632032402c06e80b501c603c4833906908ae11545cb8b5b17ea2fbc5f38fbb077a12ec33d86f50dae1052834c5cb0ae5419e5878bab0112419622a80daa0c70a9c1548b88a0173f9416a86890e3619dc80c8b630b96402c11990618a5215ba805d0190b962d2c2b9843f1fa207045cc4f8385a202c42e985cf076a3e0a800c067175a2e9c80581c52001417e1de80149f07172c1c5823d1f052c8e2e581cd06560e4a590c10b1fd52c265918b21160a06245844b21831e062c5904b2396462d240c68b0aa0b3416482ec2cd0b96412482dc0d70ae541262e59048a0af01bc0e69056a0b30b4405850578656051282ac27b017a3fb43404fb3811a0b1414381e11f65414e05e9051a0063eea827c71b0ced186e38d861aa00b019c05e900502794136399869c97d714b42988beaa0972cd40a98b66a0930e3c1a28392a08f054c5b94b3181d2038c598860b15c118060f386011f75411606b8392a08717340478425162e10bc5f3504181da03a4574503f8b9628d42af8a3ca07b3eb42de503b972a14c45f250398e5a188281bcb970c162c32058c38d0afa02c281ac057015140ce0268bb2a05b0214034902ca0631cb43405003a00619da817c0691fc140b60f38fe10c03180433a502b836a062c814c0bd012a409e315872b0c3d2ece079807c8cff01bc03e86738ba61744026804f035d182e2298bb28c131b2405e860b0c6917f6339867b0bfa182430b86c70cfd181630290258c5e02f2811c5811755408605e862b0c5e17f430286170d8619fe33f8078a03f1c6c361501b8cf61bd4363501980d201ac5c950178462404e0f082869fc3079c1184bb3811217347f040b181622ecc5788bbf81ce2da25d9c009071a2ecc5c5859904ce096c29f8bbf0a4614b45674fe7876a0e2a7e9c3bd09420fca058c0b101120e3480a800917160adc0348fd301aa06cc0e681cb169e020c05e862f0c0a19dc5d99013177e14b411881e103ce0a1c5cf4fd3816202240048b8b071a406480d8b9f1fce3f4c80b4fe783ce0adc0348fe7046214c45db501d8abe2af27f3cfe5169e405415b80690cee18143178fe70179406e04485cb058a0a0c148838f07260a1c1a2801d004a238c03e8268a033020c0428b4f173e3edc162802f050d405e80a82b700d2172c05e862f0c0a19dc7fb831d07262ecc1628b9f03ce08c42968bbf2027099c8094ff780d208bc7dd81e1173e0b141434fd381123f4c5b440b1871a40540048b8b056e01a47fb8b111fb202045cf90172036406405880bc9fa706d40db8b4f1fa62cda80dc1e701020adc31686018c021a0413d5017a02e2c4280cc081036602f480bc0e116d140562278bb6a01f0ef47ffc4bb082d02c60588fe5169e3f9e0e08bbc9fcb022c7e940b1966e07145de40098b960b2400481b31fca0e3a004c38d1fce02c42e985cf0b9600241da838b06662ecc59c857f1ffe094c5e640099fee3f6416485cb0652093c1c58393072a0734807901300122c2c583815315c1404e5b48af12023054c59b4009810a038c004500f88a240362278be89fcf02c47fb8fd91fce)) (q (ReplayFast.packedGroup 6 0x272a2b1d0c3160e42ac5b181b300ca158a51ed0c3160e42ac5b181b300ca2f742b1cfd10b96158c51e50ef8c5602f2876c60b17a943ae0028078a1cf0e5c1aa88c8a1bb435c1558ba2960f035c06a85cb0ae62c1a867c1e720a941d61aa89e89f9311345e94b07960e07347e48fe79fce0adc15c8b8e9fcf2e7415a8bdc9f9341d458381cd218606cc06a80c900ca3f9c5ce8b6117ba2ff47e48083017a18ac3958669219e2ec414381e103da2e1c01e8204a19f430c5b08083036601947e480bd0c5a1cb4340903f86aa079c13c4fe7a0ea2c1c0e690c31fce2e645ec8b5d207e2eb41aa900d207e2eb40f390c316ba020c0d990c980ca02f4316872d0d0209fa81fd0c316ba020c0d980d701aa032403285cd050e00cc0f0842917e2112c82a853117d13f9e83a8b07039a06cc03285d30b9a172c2e78451219e0ec486490dd010602f4317871b0d86439c7f38b65171e2e545c585df21d53f9e81f85cf0ba607341d880d5019217342e581e103c63f9c1438b7d0bbe2d9c5d490eb872e12ec513503f88a206cc0328083017a18bc38d86770b9e174c0e683b120aa08bc298831d17a6177c875903f16e612ec86350eb8bbe40fc1cb90eb218d40fe04184510b9a172c513903f21d712ec5dc50dd8b9e174c58381cd0762114486181b301aa03242e58b4b16a62d245a78b4d0bbe0e5c14387e703c240fa864c5cf0ba62c1c0e690cf0762114486181b3010a43245a58b5316922d3c0f38397207d433e0c2845120ea2c1c0e681b301aa033c0648065010602f431786310e361c3436186770de6432487390dd16ca2db45b98b670bbe12ec14384fb005e433c24c831d0291437622890750366019404180bd0c5e1c6c36190c921ce18c438686f30c561cac30f8b07039a035487685df21d612ec5d490b321ba2c62876c08301aa2e8c85990dd162543ae0d980d7018613dc27e84ff21d611c45d550eba18603542e985d10b9a172c85981ad03aa2282874c5cd0b962e8c5d485df09762ae2873c0d701aa032403285cd085200cc1db83bf050e2e945c490d1174d432622890750366019404180bd0c5a1cb43408b07039a4322870c5311fc1434629890d0a193020c8608b8f1fce09ea860c5cb0bbe0d545034b2f8b9a2cbc5b65075960e073486180d50b9a039c07480df01d62d245b68b7716d22c2c5ba90b30c162d9c597cb7306aa12ec4f74b07a0ea430c0d980d500ca2cb45998b45010643248608b2f166a43545a382b721c2415407480df160e2cda870c531167d41567ed8230965f41d459982af168a430486490c3165a020c0d98065165e039c82a50c981aa03240f081e7050e2cd283ad0e120e9431686280bca0eb432483a50e581aa15ca81fc2b700ca03a405e862f0e3619dc1188529207d435606b80d520d143260a98b7721862d2486a80d701aa172c5b583a32192157405850d5a1aa054c06b80d50b960e2c18e90e5056e4322872c065020e06cc867867b0dea190409e84a116e1438e0f682a28c4f024c313867aa1c30dbc87050c78b9a172c863837106ea27ca4bac5cd0b9625d4513837913853f9e06a80c903c2079c7f350e18266430c0e750dd8072437286fc5290aed43760c58092a1b72ec41448b86a1b312ec5cc50d785620a9c5da50d582a62d92869c2b9176143461fc83eca19f03540648fbb045e404c5b350cd82a62dda865c4511f91400e8018232a19315cc5bc50c78b9a172c4d0837312c14316318870d0d4d430e0af8184960f42cc58350c1889a2cfa85fc44901793fd62e582bf20dd3fb600a80bd1fda17fa5becb7d173e02347fa50bd8656422a85cd0b916c10a260f68288a177036423850b986aa2ec285bc2bb171142d635586c8a16702241468282a1630b042b95027a04e02f2857c62d017942b65cf835517693f5e2e58fd6a157023484950a9a12a0e72144c08d05120a12853c5990a81429623b84e5097d428e2e581cb21430afc1c7509f810a09e284ec1cb0679426e1b983988d3f1cbc34f50998d5618a2313c6f50c4d425e2d384e90c2540d604480f5052e40d284ac7210d61424e0f982c3050d181e37a8606a1232d142ef8b46a11f1c34318508b8b960e8c1c550898b4e16f2841c7350dd71cbc37547218e461c82824c63301791a7637387010e7118060a783048acb0bac18241858b961a7482485651fca18045da8b3b16da061406a80d702a62f0c57a857304ce2f74838c57f17b506167f2860116762db40db8067176a41c42e68185005e00c48418ba32112422c5ee908f087e112c2148bd4a11f0a9c04280ed017a18b45e1857f0e5a2f6c340825104f6079c5c7508b96da2cec2e885cf0b3641a422a8bd717b2142c5e984ad09fe12845495089976a2e8c15385cb01b242241658b8f20fa40b2844cbb517ba0b3c842cbc30afe09445ed50839fca2cec14382c717ba054c5e1857f15ea3fa61338bda9fcf0a1c5d146019fca174c2e78fe70c0241c42e9859d067a0cdc11d8fe904860d1414d90849fcf41c42e9859d072a4214844833d066e08ec7f48fe68acb41245a98565210642261ca909121123d82841c5cf0ba61a748248b530aca18061d8908a8acb159434e8b4f20922d4c155859d0b960c7411d8b4b066a0d1430082c716c22d241cb9083147942162e588d312120dcc46d460180d22d345b186008acb) (ReplayFast.packedGroup 6 0x411c5a74021897617341aa910d004a008401380d101a60a1c879416b82d605a413b88e317b20b3488dcb23179544665fa8083088244645d682af20a544665fa8441010602341418fb305ba2ef2471c0830b960d545d6808d21260b1c888828717322fc40f081ed056a2e1401e88e320bf3e0c5fa48e380ca03ac22080bd0c5a1cb42ff905f17d109de037910d04ee2f4c16691188c43115c2b9427780de443425d816b02ca05a404180650b9a1134471911b08b611547df8b0b17aa037c01c808f08520edc04a86230c421c6c39686030c5a005413b80bca23712ec037910d0ba21734889808f08ae109421483b7077e10f40489119054a0b348818b0aa23312ec889911788ae41a2889cbd5059a444a7efcfdf0179238e2e588e308aa44245d19115859a15ca471c06f04f617442e69115011e115c212911108522e8c1df82cd164610f406d80f511c544565d48bd5058a444e5918bc6a21b12ec1aa910d174e2f94888c08d058e0a1c01985cd08ae10a2887c52920a944361aa816921f7113404180650b9643ec22d845522122d9c58380e7007240ac885c2a50ae5442622a91078b9644161638572a1f7113425d808304f617442e68b83011e115c212842900660edc1df843d012243ec8818b07058e0a1a881c0831fdf03ac1fe8feea1f70a9415580db050e03d45cf4b8380ca2dcc5d48bef01ce023484982c7050e0ff45ca81ed056a2e0c593c0bd007a2c9a13dc27b030943d65fe84a1168d2a3e2cd84ad0b9a172c5d18b35175a2ec425085df151d43b658e860b17e92cbe58f860b17f12c2e5ec8bd7162612ec8764b07975a2c3c5d584bb0c162ea213dc27b01d2039c5838b6916163f8c5b54b0b84f6039c06f8b0b01d62dd43058b0721562d9c5978b7684f709ec0c250cd8bbe2af281acbd30b9a403e1aa89ee8c6b18d405e427d86aa09f25a7cb4509762d0259fcb3f05622f4a59fd0ab174d2cf638d8602962b434c8814563a19a2d1213dc56304f628f65b88153167d158e13d856301ae035483490cb17d1158e58390ab04f62e9c0e68bd305620d548618a3c84f7061413d900f21ea43548618b0721562d8c0d98065167a158c05e85cd0b3612b40e790350719158e8078b150ac6430c58390ab16c606cc316872d0c9a05bc0838b4f16752cf680790f521aa430c58390ab16c606cc0328b3d21f602f2881cba305662f7287dcb072156430c0e7838d0566412a59ed00f0ac62c1c86181cf1fc62dac0a9900f01ae03242e68b4509762d0421490f9077e2cf2807cb1521ea43548618b0721562d8c0d98065039a2f645d18bdd056602f4316872d0da243ec8078bd4a1f7430c58390ab16c643d40d98065162a43545ee8ba3056602f406b80c90b9a424621490f9077e2f4281ac2b3166a2eb47ffc4a1151909ee13d81cd0ac62c1c7f18b3996d6054c59c427b830e2c5487a90d50ac6430c58390ab16c606cc0328ba317ba2db4159818b017a2c4c31690350e5a2e04340827a962b2c540c24b6f96c617342e58b6f13e605cc083909096df42e41aa8b35175a177c25084fa96ab02f4593c62b0e56185c03c4b15964e2c548618b0721562d8c87a81b300ca43548698b29817a18b439686810c9a0d54594816c964f2d548618b0721562d8c87a81b300ca435486980bd0c561cac36d8bab16ce0ff45d684ff08c92c965b3818916492c5658a90c3160e42ac5b190f50366019486a90d3017a18b439686810c9a2c9c595c35502e62ca60078278964f2d548618b0721562d8c87a81b300ca435486980bd0c561cac36d8bab16ce0ff40ea8464962b2d542e885cf0a16158c86a90c316aa05947ff818706de073c5b7818903162c542e58b2716562ca427f85df13f12c562b18b070ba616740848b15026209241894b15960e42ac86a90d321ea430c5b181b300ba015487d8b1496df2c1c85590d521a60dbc87a90c316c606cc06b80c90b9a2d9c5bb90fb165e2dbc1df84289fff09045834b55a1862c1c8558b6321ea06cc03290d521a602f4316872d0da22d540c2910317520ef47ff8baca20743540c290c3160e42ac5b190f50366019486980bd0c5a1cb4340835504f243548618b0721562d8c87a81b300ca434c05e862b0e56185c2b1800522060ffc03c5103849209345e650fb80ca43ea880c59b095a17342e589f313ce12ec87fc4a1168143f60c58bad114317342e585df09762282869c2b121a52d5687a90d521862c1c8558b630366035c06480650b9a1094215860b16aa2ec45d282b921f743e405e4b55a1ea430c58390ab16c606cc03282b1017a43e45aa8b15007240ac5b750f98c561cac30b806521ef00fc1fc8078a1eb4354227844d17f943ce2148ba8a0233f8c5e54b4f9fc62ce22b1c563169e2ed40e6901116d12d3e2b180d701aa172c5a790150ae62f025a7cb072156158c5cf82b121862d3c1aa8a3d96c606cc0328a3ca1e30ac41aa827f802609fa2b1c0d701aa172c2b98562a10b0ffc810c0652041158e2b18b7900ca430c5838563001242ac86e8b6d16c606145b381b306aa3d842ef827d0d021cb4316900d017928f605e862d0e5a1a0413e49cb8942401213dcb0721562e8c8618b6303ca09ea2b1cb0701ae03542e585730012158c1cb908517b9158e58380d70b9603542b980090b9e174c1d890ab21ba430c51e85632172))) (q (q (ReplayFast.packedGroup 6 0x281c04181c10566019405e81650ace1812591c27b0b9609dc5e9838f07462f12387cbdd17cd159e315872b0cc209ec2b38b2309fe2dc2302c27b0b962e3c302838e8acf18cc37a870f056614c42b34683811e17343414bdd856609ec03285cb172e2f5c0f3853107260c7411a4b238b962f4c1c7839503be2dc2458c02102ce02640e080830b960d5445888b78bbe281a458c8b101be03ac59748b1973a079c15890cb21911a0e22980fd1fde10a213bc3fd04ed158e2e58a030a5e2ffc1318bce84ef13a4232409984f6172c04c827721562e8c16483930666412a13bc02101320a140b3808f2196070404185cd04ee158c06c82a5058a0aec2148bd3171e2ed41df853101d2433c5e8456384ee008404c828502ce09ec2e58adb0ac63f9c15682b7071e2e2c302c3a31719158e2e6808f050e00cc213842908a60a0c2cc8545219607040418065017a18ac395861f1fe61a0c21880a7116e157c500816511610a161c68bdc84ef02640b3802121960704041806517622e245d182b7050a2b6c3028276850b00845d88b89056e2e9c0b3808f0b9a036421483b7077e440c5ef42778c7a09ec2e58393063a400459a8b23174102660b3808f0042432c0e0808300ca173413b80d9054a10a41df809921560af45d38ba5173e00fc1fc80e916a902660b3808f0b9a09dc06c842900660a942b182bb050a0264879c0e901d6430687d860b1775026601085cd02ce023c21483bf084a432c0e0808300ca172c05e862b0e56185c86985df116e182c503808300ca02f4315872b0c3e059404c857d162122de2e885cb087a029c86085cb116d434e0328bed21ee2f8a2b1c0210ac62ec213bc1670042432c0e0808300ca173456d827721562e9c86980bd160e3d5c87c8ba4960f42ac5d590cb0106070403290d3017a18cc37a870f1762177c2b3852b175e09342c08b9e95b7023c13d80dd01d2037c0758b07050e009406d8453177642cc58d427780420dbc7f385cd02ce023c86581c1010601942e580bd0c561cac30f82770bbe158c1418287006610a4213845315b643060b28a069fe700e404b4adb80ca02f4315872b0c3e172c04c8683014e22da341cb1b161a2c5c1fe85312041158e2ef80210b3215142e58ba7171214c456d4277811e020c2e68bb1050e00cc0f68427170e3fcc01e8097163d059e25d82770d0612ec2b18ba90042059a840c4990295158e010827709760aec5dc857d17e509de01084bb17e6158c5d482b321960704041806504ee02f40738b7284ef008425d8bf30ac62ea4159827b0b9618bc38d867702ce2f541c9831d02d209dc5ca4f618bbe3d822b1c02109762fcc86581c10106158c07480df177242cc58c4683a0b22f5213bc33304ed158e032808d21260a1c5ca81e1056e40ec82a416980ca3eea0b3d0c117e5008604180650b9a00840b48167011e115c888842917d22eb41df8be1007e0fe42b18bf50c162c7406f9117054a0b2c5cc81e704f201e430d86828ac7020c03280eb088641a415282cd17b206fc5aa416782d2008404180650b96059c22a8563054a0b2c1638b99175a079c8404563a1e6059e0b48bf1010601942e58bf501d611040b380d9054a0b2c16682c717322f645d681e7037e158a0b3c5cb02ce15ca471c44100ca0ef44714b9180ca238e1fe83ec82cf05a45f88bf5019a2fa41de83fd17222f640b38bad11c6446c5bf50eb9f7641842fe48e384f6172c1c983fd02d22fc41de844100ca43ac471510187462f2a875cbf1088203ac04180650d861c6c31780bd055e2e641998b7702a62d3a0b3c27b0b960e4c18e838f17ea03ac041806521260a1c5cc81e103da2e1401e80790c2e1cac2fd801502ce44625c8c16917d20ff41de80cd088203ac04180650b9606fc0b58bad056202f4317871b0d86238e83083ec82d701948498287173207b415a8b27170905a60b5845b02d20b1c16582c1054a036406584bb0382008404185cd21d61094305842b08520edc5ef90fb00ca172c2b685291722238c5c94b9180ca11343028b90a1f703a406f8b1097230194361867707da0fe47f08b9097bf07040418065160e2e9c5d280df007211345ef50eb858e0b2c15280d900ca2ea44718b9493c703a4226852f2109238e0f385cb210105ae0b482cd054a036406584bb0b9a05ac5e98bd517ae10a41db910282d705a416582c1054a036406584bb0382020c2e685cb02d6238c21483b7077e41f44f14bdf87f22d524f1c1c10106278c5dd8be717be03a422690cf87f240824f1c1c10106019407584452206433c5c948e380ca172c5f78b9501d611140f38563a0fa41520b5c169058e03440e0816a82d3172c7c185cb0ae600840b484bb0ba2173c2cd845717ca444c2568b4f22021284274850b13c505a62e58f83222e05a415884bb03820084041806517de03ac22280bd0c5618b4395872d0c2e1a045f780eb11c505a625d81c1010617340b48563011e115c0138428a08f0a7c87348e397ca0ff413c806521d5158e25d81c1010605a4888816ba1f62e9a0b4cbef088a2e0c5f2402182d6158c0b281690106019401088e308b6411c15282cd16163f2406f8039205143ce22a90689fdf009c06d48e38042020c2e885cd11c6023c22b842508520edc1df843d0122411c15282cd16163fbc5e95047a22e238e25d816b04ef) (ReplayFast.packedGroup 6 0x11145f44429885205ac0108b47162d430603280bd0c561cac30b8079000a4152214c16b17a605ac010806508524262859c5df17e142c62ef84faa133008458bc5cd0b962fa48668bec885306fc21f808308ae2f945c982b5017a18ac316872b0e5a187c34086d1082a001c8788ba70ace025c58b416b804217342cc816b168e1514214904b971e40dc142442982d62d1c7f38443010601940df842901792c365c485671619274e1aa89d28853019422183fd168e18bc38d86c3204618b439686d10c9a06fc2cc8545004217342e590752096023c21483b7203a2e42825c45b0b9e174428584430042020c8258b91082e40ea83ac45b0b9e174428580210b9a2ff45bc88b709fe41d2825c0210106173400883bd07d205bc5b981d5154d408e1f583f1076e0ef45f0903b17e505ae01085cd0b3205ac5c7902320870a1481fc545206f14c455b502381b2110c01080830b96115c5ea83bd164a2cce83088e2964b1b0439686d108291b265898567174505ae1fe8443010601940df86c91fce02f4316872d0c9a408c24c816b01a6008413d8b2482d7020c0df8065017a18c438686f30c5a1cb432680d9019a00840af8b6f21ea05ac14384a103c21efc59950238c5e1c6c361862d0e5a1934315872b0db606fc1fe84430042020c03283eb07e200440b9816f06aa119445b81d50a622d92364c1bf01b2034c0668443010609ec03286c90932408c05e82b1056a2e645c484a1050e2ccc01781468d93115c0df83fd0886020c0329037017a0ac415a809917120ef42b383eb161a1b2484c8ff2a06f0194316862f0e5a1c6c32686c320220faa811c45701b2110c2e5862d0c5e1cb438d864d0d8640448308b90a02f034c592c147037e03640668083005e0404084828702e605bc1aa8b24a02306fc010808300220ef40b983550131402e2e591149fdf172c8854adb817a18ac317872b0e36185c3618adb07d53d860af85cb036a3f545b68be386660e4a5f0c5cd17bf023c2144a018abe28025eec2ad056e2e2a5e8d023173d2f3e03882bd01b52c6e58d856717552e1e5d88567163d2d1e2e590b09163172c4584b2f857a41a2591c56d161701948874adb800e01e23dfc0650f7d22de317871b0cee2ec40469093173a0dbc7f3827b00ca436c15d81e3050e08bc012802f063a0c7c0a28b4691630b2c2b942cf859e2f945d3844122122f9a167c44708862ea48848bee84ff0aac15a8b8a84ef01945c98ba7011a0b1c80b4099975244245c140218042026413b8be9059e09fc0b38bd904fa18165fe86050566113c041806503ce1efe298905482cf09fc04181bf06aa059a13fc0df01d643b20b3cbfd05662fa42278065017a18ac395861f04fe2ef42c08bf50c16059a13fc8b117fa2fa422782b300ca02f4317871b0d8619dc3df862d0e5a1a0413d82bd0d062fd413f8b910a5609345fd427f856609fa3dfcbfd05662fa4227827b00ca16645cc854503ce14c411a87bf07e20c7418f849902962d12167c02101322ff413b8be9089e023c0418bad21262e6415b853115b60b3c5ec81bf116d2b6e04c8bad04ee03a456d82bb177922de458902117d122c62e68be907f20ff45f08f5717e909de04c827701ce2dda387cb9917fa16645f485450d4f14c45004567857642ca13bc09917e209dc2b38bd88c0b2e6480880088acf008404c80b10ac709ec2e582bf22020e3a167c08304f601942e5808d21260b145cc828707260adc0f0831d045e19ec37a8633017a09f60da8b7684ef008404c8bfd0896020c03281bf057202f4316872d0d0209dc855827d175909de010809917fa112c04181bf00ca0ae405e862d0e5a1a045cc8277207e2eb213bc09900422ff42258083037e019415c80bd04ee15f45de42778c561cac30f809901060aec85981679fe62c7204cc02104f6059c04c82cf04ee158c07380df01d62c2c16486050011158e04c802102ce0b3c13b82850566432c0e0808300ca02f4315872b0c3e158c0048bb50b023fcc5854563804202640b382cf04ee0a1413d82bd0d0615ec5eb8fe3179109de0e0808306aa09dc15e90f304ee0af42b1427780e2023c13d827701ba03a406f80eb01b62cbc22985df1776159c075827b011e01c406e80db08a62f9c0748bbb0a5609345fb45678b32172c501824d0a7909de15882770ac73d8486582b100ca02f4315872b0c3e2f042b18589179e09445ff45639fe62cba13bcf6104f61a0c8658065017a18c438686a70c561cac36d861700e22fb45fc827707fa0dec18e85630a5208fc0f58b87007a01e22b1c3fd20410b3e04c81670042159c167856301d2037c0758b0b057e43022b1c02102ce02642b382cf011e173406c8429077e0edc15290cb0382020c03280bd0c5e1c6c361900b00420a140328bd3171e43445e842cf811e173406c8429077e0edc15285990a8a09d486581c1010601942e5836f06aa0b3c2b180bd01be03ac8218b2f0bbe280c29890368ac7172c45b862f0e361b0c2cc8545219601945ce8bed17c6158c1fc84ef07d5159e0b3827b0ace039c07480eb218218163418b748acf026401088b10ace1814865808303820a141598065017a18bc38d867721c202c45c7460581622f4a2b3c0212196020c0e0809911620a141598065017a18bc38d86770c561cac36d816704f6172c341870f1646)) (q (ReplayFast.packedGroup 6 0x1cac30b816908b2173421384310b02434a159cbd1176105a65c58b7d1782078c3df40b781b20ff40b5827b00ca172c0b480b7038240fc5cc8bbd071e0e4c1ca831d056643ac5d642b381b2033414381e11ff905a60b58083102e05a45cc8bbd05522ce20b4c16b056609d40b49063055e2e2a0b4c2b304f6172c06c881707260c7422b808300ca02f4317871b0cee1afc0b48b948d7f020c03280bd0c5e1c6c36185cb16650ace06c85cb102e115c06683fd02d6020c03282b3050e00bc0f68b3917060aa45ca8b7b007a01e430b872b0d7e2cca5c1c0d901a605ac13d806517722df41de803d00f2185c39586bf07d612642508147166d2ce606c827b0b960e3c1ca8065017a18bc38d86771fa22c9e13d85cb01b20e4c18e80cd1fee2e2a159c5cb173e2e2415482b2902f115c06c80cd07fa05ac04180651672205c14381ed167e2e3c5da8b8105522c9a59fc45b02d60084041806504fe41d45c14b3988ae03640b5808300ca172c51ed0d713a73f1c05e481781b205ac04185cb173e2e8c5c482ab05674184860416b804209ec2e6816b00e20af4159843f0ac641a4865881717e90ace0b582bd04f62ce40b582bd04f6172c15989d307260ccc51e49d38566274c0b582bd215601c4010827b116e41a45fb8b3f1ffe206a5fbcbd701fa2fdc06d4fff8b9a0d547b087bb2121206e2e685cb17622e8c5d585df01fa206c06d48b7974e22dc5e98b2f1ec317342e583550bbe27ca45bcbed0c0b11545f342b382d60af4855802104f6172c45b8393066618145a382b28c0b22dc0b5827b0b960af41c9833313a642ac0108f6105670e3415986050b3612b47ff42b3916e05ac13d85cb057a0e4c19989d321560084041806516862cd434182b3168241d605e8b91219e18b27ffc5cd1ffd3d862e6859b08aa3f8c2568fff168522de4e9816b057a42ac010808304f601947b09069162a02f4316872d0da241d4878808300ca05ac85582bd13a63d848348b15017a01c4010827b0b9a172c45b835513e61eec2ef909181b603f45fc4f6193a605ac855808300ca3d847f18b15017a2f64316872d0da2274c8768fe388aa2fd27b0c9d302d60af48558021010609ec0328f61162a02f4316872d0da23f8c83acbd70d062e445ea4fe38106019405e80210b9a403c45bc0210b9a172c86688b69ec3173422a8bd7201e2eaa4e9c16b057a09ec4e98b39837e3d824e9c9d302d609ec2e582bd1671274e0b589d317b22cfe8558021165f173485b49d3810601940b589d3167e02f47f1907517a5274e4e9816b2156020c0329091165e2c5405e8bd921e318b439686d121db05ac85581678042020c5d6816717222fc2848c9d302d642ac010808300ca17347f18b15017a18b439686d120ea2e445ea808f212141d6318870d0de605ac85580210b9a172c83a85df13e613dc1aa84ff16cd3f8e4e98b2f965e05aa4e9c16b057a09ec2e589d316730e4c7f1833316712e461de841680230fac00883bd027a2d02302c60517592c1e2e685cb13e627a427589e093a7274c5e9816b21562e444e980210b9a2fb458390b7a01e2eb2583c5cd0b9643324e9c16b13a606fc58349d393a62f640b590ab17222c540418065017a18b4396864d0c561cac30b89d307fa008485b8355219305cc0018078a16f42ac5d649d3972205ac4e98b0784922f0a4e9c3fd004217344e9845b160e05aa5c8c16b215600842e6903f1722410e5e9900f174d40fe0df81c117b12e460418065207e02f45c8904305622f0a821c16b21562e445d0503f88ae05ac15e85cb1f8f418413e4b91849205aa13ec62f0e361b0c316872d0c9a238c5c8901117a905ae13d816b04fa10fc2b18b47057e0e34865844b17ea1a0c5f845638886432213ec16b004209f42b182bf04f6172c1c783a31f8e17345e4881781fa205406d427d84fa05ac15f827b0b960e3c1d188171789158e0b58b6b08b617442e7850b207e158a5b5c27b0b960afc1c783a316d540fe01085cd09fe2aa240bc81702d60e3415f827b0b960e3c1d18b8d04f6172c0b582bf07260c740418065056e14c4801481784f6172c0b582bf071e0e8c22a88171791400e80180bc902f05ac15f827b0b960e3c1d18817178909f60e0827c964b0abc7dd481782d6115c15f827b0b960e3c1d190d1178e0ef4471802101062c920b5c817004205ac5a39013962e2f4a5fbc5cd10292c5e1428b8f0b9a166481f416b82d6205c5eb8b8f004217342cc845520862f4a40bc021102e2fdc8658bfd089e2c5a5fbc43f168d205e0b5802104f617342e58bf7168e404c5cc8b97173a177c07e89f3102e206c06d8355216d404e0df808300ca2fdc5a38fe7202602f286dc18b1141404e01085cd0b32151458b903721b52fde5fb8fe7213206fc0418065017a18c438686f3004217342cc85cb0a8a404c870cb99173a177c8588ab907ce2962809c1bf0106019405e862f0e3619dc06c80cd004217342e590e10a6227b455c835506f2177c5d69013046943860df808300ca02f486dc0210b9a403c45b4bf781b2034c0df816b010609ec032859d08ae11545f78bf5172e2f9c1de82b5017a18bc38d86c321a23f4c1f683f316860ffc24c8bf704c60cd40a550d18b964182867c72d0da1408e04682bb01b510960478424885301941fe902282d705ac2148bd2a193) (ReplayFast.packedGroup 6 0x2e1c01080110b32151484c85310b9a2ada0b5cbbb17ae2fe458d8f6117e900460088455168e000c0748bbe8023000c07580df01d200845dd8bd716360d5400882491791004616085cd0b3243444f6854104c62f22001c16b000602c40018011087e402a0b3c3971385000e00880031f922f62001c003082a2fa2001c02102d6059c001841506aa10a413a85d30b9a0aca214c01108922f9220ac00302ce00442268bd900221134223816b00420d5413a85d30b9a2fc4159c60b053e233a001c00317ce0044001844d17e909de863897482cf00440b390cb201a2ff20b4d0151781059e0088099174e11345d64099887e441a008c16b002202c42e58011059a000c13d839302d2026415381671f060c740418b97066622c45a186051fc6041c0de89ca82cf05a404c82a704f6172c00882cd07260c74001808300ca3eec33d86f50c6602f40e0905e813305a40018011059a3efc13d85cb07260c741c7839500ca2eac0469093050e2e5c0f082a91ff900460108099206a000c81f808300ca05a40b580112156437405e862d0e5a1b44315872b0c3e00840b38bd717222f543058ff31625059e04c903f010601940b4816b002242ac86e82b2813300448558ba1174e00448558ba301322ec481f808300ca05a40b590dd017a18c438686f30c5a1cb4368864d00e200840af827b04ee2dbc0b39081216109de855832d151d0266001903f010601940b4816b002242ac86e80bd0c5a1cb4340864d0b960b2c04c827717ae11542bb85290a722f4c8428bda84ef00840418b2a81330b2c85585cb175611542bb85290a722e9c8428bae802302645e980991726026481f808300ca00447f38169004217342e58277203a2fb213bc0bd0c561cac3429003063a431c16a4099802216642a280210b9a412c01080110b32151481f808300ca3f9c05e86310e1a1bcc2e685cb21c2004481f8fe70b32151401085cd206e008400180990106019405e862d0e5a1b44315872b0c2e17348698f5717222fca04cc5990a8a17345cb903717f10046001903f02d6020c2e580990c0a09dc86b841500222e3a20ac08300ca0ace05e862d0e5a1a043268021165509de001903f013218148838ba68133026413b816b21ae00840418065017a18b4396864d0d020acc5958b8e856718bc38d867708aa01942e5907e84ef05ac86b816900062e5c5eb81e7037e190a04cc021010601942e6827708aa44247f78ba3037e02f4159862d07f21cb45d2864d0da23d5c8088415013109de0b48003172e2eac5eb82b5011a0b1c14381bf03c2190a0b4c16b02d202c40b4800302d63efc5dd416982d62edc0b58bb5037e020c032816917820ae405e862d0e5a1b44010863d21562e7c22c816682d3000c0b58bbb08aa00842e6910702d1000e2b18002816f0d5418f8960800702dc001842904ed190e0418065017a18bc38d867700423f44117831d218d10a62c08bec84ef05ac0018bb6816f000c13d85cb016e0b341c9827706522f1213bc16b176e09ec2e582cd07260c74041806517262fa415481c11f6602f48288ba6816f000c01085cd016e42ac82140b7a07e000c05b84290106172c13b8b8f220e0aa40088ba284ef020c0328003016e0aac05e862d0e5a193421480210b9615b413b835502e6003c5858b9284ef172c00184290ada14a40418065017a18bc38d867704ed10a604180650b96036481f8b9317a60ad405e862f0e3619dc8308b9300ca3f8413b40b782d62eda008c1e71645000e0b580210b9a1664008800300123f3c2a28581206e2e2a001d03f0022000c855802102d602da001c16b0022000c010808300ca3f9c21480bd037e0a142c08bb488533f9c1fe862b0c5e1cac38d86170d8619dc214863d0b0243d4037849904f601945ce90f500f20014117831d029518f62cc85450b9a172c5da8b8b17822ef413ec5df0a622ae2008c0030b96445400188b1207e000c1fe816b010609ec03285cb0022435c05e862b0c5a18bc395872d0e36185c32686c30cee18f41aa8b8f21823eec03c8529063a001c2bb83eb01a2126409d814b167500460b5801104fa09fc1548b8e84fb000c1fe808300ca172c05e82b322220b1c86f827c8567020c2e58b8920fa4302008c16b176a2e7c8888b3e800705ac0018011001240fc010816b000642ac0088009016f0acc58a83fd0106019405e862b0c5a1cac39686170c9a02dc31e83550b020a1231ec0210106019486442b38b9a05a685689ee816f2e7c2c08bb08023000c06c827b0b96004481f8be316fd004622b8003215603641fe816b004209ec03285cd0b96166c05b8393063a0ca419984ad02d2004415382b3151900461fe808300ca02f4317871b0d8618f40088bcb0d7e43fa159cbbd09422cda0b4cbad17522cd41de90010942190c85a83ea816f115c06c816b010601942e58a3d08ae000c85580d902d6020c03285cb17462e7c15589d280070ff40b580b70566000c0df82850b022ed40328b8b164e14c42fe400382d602dc058816b016e0acc0b4827507fa1efc0018b988f7f09d40b582b30042000c5c78f611739000e0418065017a18b4396864d0c561cac30b802102be430403c853100060a1485c817288b32ed47b08bc085673f9c5ee8fce82d3174c0b580d9019a116c05b82b305060a1c0f682a30066020c03280bd0c56)))) (q (q (q (ReplayFast.packedGroup 6 0xc5768ae9208201a4220c3971fa110a600185d10b9a172c2e78af116d22ef407984bb01b611542858bbb09fe28844f483731559059e06b90e480fb008403e800315f6174c2e783b116e6059c079804d00063d9457d416797522ee42e9904680fb059c03e427d8c6202f20b3c5cf0ba600841d8816704fa01347ac427d8ba6174414f81ad04fa0d5421484410976439c5bb44418b9a233a214c5cd16d22c445de818b0976218213ec5cd173e2c3c5b38bad03160e5c25d886e82cf000c2e68aef15e22ba436b835502cd02de2e9859d0b9e0cd41d6827680fb01f40369033016d09e613c8bbb16ea2fd407690be84f3110405e80f101de2da20edc397097613fc51040b78b9e174c01083b10ba210e40d685cd016e0d5413c84bb13b502de2e785d10a162e7c5b38bad17560e5c27f8a1480fb000c577835503b500860c280b70042000c57d8261178d008603e81cf004101f613e80210186035406484290cfe01f400e804d050e116203ec0c3019e01f222cc5cd08b20d542308b2f1ec2218431e8b7888c312ec5bb8b1d0316219222ccbb1161e43f45b344298006174c2e88b030dae2bfc5748f6115de159c0d682cfa1b62b8213ed0d5004109e658e8b770316217a0edc5cf0ba2142c00185cd0dae2bfc57e8ae909fe27a205bc00304f1008683680b704ea076c36482891702010c5c78069004241cc1428bd50106023415d828703c22f4c1de853104fa2cec08380150bfe1cb43608fd317b109f60018af5016e023415d8429050d076e2ce827d067a00842cc85450b96076c5ca8b4117e640ec22c8bf083b702dc04682bb050600840ed826504fa167419e82cf0ac618b2167c5990a8a17341678b9d17262e645cd84bb0a562672167c59b095a1734167899d131e2fac87a8bec859f12ec5fe8beb136109f601080b7011a0aec143842903b716642a280030b9a172c5768b0315f21b5c13e8afe804302dc04682bb050e159c00185d10b3a166c0b5843900422d745ab8b5315ce2d2c214833d165a12b418f84a1130d008605b85d10ace05ac21c808d05760a1c00185cd0b36008457a8bd517b22f4c21484bb167612b42508a6e8043020c010816b016e023415d82870ace0a2413a9019059e076c2148461172a2d045f28bef16322fc415a831f020e1284072900488c3167419e90190106159c0b5808d05760a1c0f0828305121184083862b097618b616e82768c572fd45f48b85163a0ef402180e5012e005459e862288c3174421c85cd0b962d3c4ed8a7906f22622214c02f004a167423041db80062bb457e8aeb15c20ad402180e502db409c04b40b7816e008681f802116a502de00181db016e06140b682790b3a0cf42e5835508522e545a08bf3063e42cc4b6442986aa167419e85cd13de10a42b1c4bb169e0c7c5cc442986aa25a213cc27915e91056428837510b905b605b859d03b60cf45d18b89166a0c7c2cc8ba70a8a158c4d840b7830a076c315859d067a10a45b180b702da09e61308bc282db2d1c0b583550b3612b421f90190ba2173c285862d169e05b40838b9517ca2fc413c84148c5b17344b08b0717320c7c5a2416d887e12ec5a78b9916ee3f8c083831f01de258c05e862d0e5a19340ea816c816f167419e80030b9a2bb45728af50dae02da315c59d067a2e8c5d48b89166a0c7c59a85cd0b362e9c2568bad094212ec4c741db8c66076c31581848c7b062c58f462b8c5618f45ea8bd3162e12ec5ec463d8b3215141aa863d172a2f943538bf28c7b0d542e5863d140e177c387463d8b3215145f68bfd0976099431e446188c2051231ec5cd06aa3d844f68b9d0a5e2ffa315c0030b9a2bd41aa86d713dd1186130833483b705ac21481db16b62d24077862b168d076e5a3816b0c6610a45b1843f0c5618f413c81db16ee03bc7f1427997de03bc5b941db86aa40642e785d10a1617342e584bb04f227cc4f4872d09d61b040ed8b7116ea0ef423083ea8c7b2f5c0778b6c84f31a0432683550c8609e2319c00315de09845d0442988520ac41578b8e885310a45d1462ba03210fc0b58b63000602f4315863d0c661afc573826116a11afe21f9019017a18bc38d867700061afc57a8b8f17a609947f0852f17b51afe18e800304ee1b5c1308bc70d0712ec5e54633887e406405e862f0e3619dc06682c10c6641745a54633887e406405e862f0e3619dc2ce8633066a3eec5c78b95173212ec13b4633887e406405e862f0e3619dc316872d0c9a000c31983550c8609841178aec8c87003c0f3817321b22e5231ec5cf0ba60ebc16085cb04c618de853856e8c67000c1308af48c5718c438686f30c5a1cb4326843f17462ea45a68bab175a2d9c25d84ff09ea126480b460b8e1a18da302d0a31fea0e8c19c4003800606122b1cbb10a622e2222cc5df063e26d2214c2b51711105618f89ca856703d40d8427b9fe2185a0b5c455168d00860e181c7168a3f945ae401180ca021c30488e28007000c07380e916d2004400180e716d5004600180e9004200440b5827b08b22ef213dc021002217342cc82b304f60a145e9824d17b614f42958ab685670084008901304f71734010900f02d7000c0748bbf04f6008400180e901be03ac008816b0b322e1c36482b300e242ac15e8bad0d06206c45b824d175e14f429590e88567000c06f8b0d0022) (ReplayFast.packedGroup 6 0x276e1aa837a93a710945ef83bf1ec5273e81c86c093970ef41ff89c387da267613d8078930f019c25086b71eda04f231cc6390c3d25d60c7809492db13740d8404d809a02aa479c481098d233e0e4811102f922de06380c50ae522c608b817c914312ac263486f8392051242fc0e5008a025a428c17d0302046426341e183c202f240dc08300d20ad40df8fde902f14642d247e58532176a3dfc4e10bb51cce85a83ea8e5f13840d6472d85ea0c4a395c4450d511c8e03781cd01b50e9e1d385da8e3717bc2f5471985820b921d1c3a307111c5e06c846c8e2b137c2ed471387720faa214c1cd00de10a2387c3310b491c3601983e08e17128409e4707859a15d2380c1f104551bfe30d80788def147c13846f587120b342f346f3839a0eca373c6db08c91b96351839a87830f0c1e085a48dc3070435446d98bde179a36bc6950d151b4634385008d97038c02186ca8d9f413c11746cda0360fb2167c1c7059d1b2e040900884f3020413c4099810202620b6c08102d91b2603490548d8701a480146bf81c240aa35ec2a913c5004622380108bfb01ac2fe46bb810e2e4235bc4491fa501e60328078845f01a411740978102025a0b7c08302dd05ce041817287df01ac1f743ed80d60fb21f5c06b07d50fce03583f287e301ac1f84171810605c211ac069046908ce0348232827b019c09e40958102025220bc087082d1ad639187168d571c8c37246478e46191a32cc72f0cb1005638d80148cdb1c6c33646a98e5643ba2fdc72b0bf51a9e39586ce8d471adc35a46938d6e1a8a346c6b70d25197e35b865e8d0f1c0437f46838e021b9a340c7010d991976380865c8cff1c4c383467b8e261b2a301c7330c0519e635586f68cef1aac37046738d561af2338c6f50e1519ae37a86708ccf1c34379464d8e1a199a2ffc72d0bfd192e39686ba8c871cb433545978e32165a301c7150b2d005630180148bff17fc00a45fb8bf60052320c069164918f60468f7c8c6f016c7bd4421811e1082056c0890159108e0478422884f023c213423f80e208fa143c08d050d0a0604682808bcf172c2f345eb8b9617aa264c5cd0991132e2e684ca899b173426644c78b9a131a0a2c06f0289052e037814a829b01bc0a640ab811202aa054c089015102be04480ae829301bc0a4414780de051a319c08b1e8905fe045817e82fb022c0be41838116060a267c5cd099d024e20880928c6301c479f462f80062bfa316c00315f918ae0018afa8c4f000c57c460780062bda302c00315e118060018aec8acf000c575456380062ba227bc00315c913c60018ae289db000c573446180062bd222cc003160110a61669064876701bc33c41a9886611ba0d3c1a90bb2069a1d5c36705350e661cc818b031233aa1cccd1d031a35e21c6c2ab01da0e5c16a43578d0e1a02167c27f200a04f42788641030a0dea13fc4ef09da43141bd41858dea1aa205bc3b30bae0eaa049c0210b3a024c7f286048127008415f85cb01260e4c06b908b0b9a166405b8abd02d209942b9853f06ae0e3205bc1850042024c84586828127008415f859d0b96024c19c81cd071e02dc16e8fd8816f09fc0108185057e17342cc85cb04ca02dc29f838d059e12ec55e83578abe2ada167cb99175a2fec157852d20590a1635586d884ff05a4049c021010e42f47ea827f012609840c2827f00420e8c168836f0006173457486d715de288c4f7835707321abc397868d068218044a040938512159c130800315ce2ba436b8aeb15c2041c021818b01c2024c0b7861f05071cac325427f804242f4001826115c909e615480e30c4e3eea13bc08101c6010c04941e1802a181c33d416980062bca010d0c3004102de2e586368043000c01080b715ce093c5a840b78042000c05b80212156174c0b481e104ee093c122829b178e0d542e68bcb0976233a13bc1e106aa05a401090ab000608c413b824315e509de2e985cd0536233a118c0030dad078601090ab00062bbc1278ba082d30084125800304922bca05bcaf5049e2f0a03ec08d1e9d00860c2802100fa2f5405b8bd909762f0c0018af50b32096c0b481db0a4a44242e985cd053623ca0edc0531eb105a65eb8bb500062bd42c48fe8816f000c57a80b704ce2f0a05bc28520e22ed204cc0e31fa101f62e785d300420ec403e809917722dcc1cb8bf100062bec0368bf30ba617442e685cb0bbe289c4e7816510f219cc5d981ac8133008403e81690b9e174c01083b100fa02640ec80030b9a172c5818ae90dae2bfc1cb85df144d02662e785d3076217442e581ad016e0e5c04c81e100d21f942ef8b98816f174c2e881ad03b6173c1d8859d16f22ddc25d88a1016e09dc584833d009e04241a0813081330e5c0f0844b01322c740c5887483c317345fe8b1f0976062c43741db80062c0c57482cf15fd05a62e785d307622e2c5b48169178201a404c8bbc83b301340798f64817b01a4118409984fe06fc04185cd0b9612ec2ef8a2703ba076427b80bd211e1bca03ec07d004209fc0df808303b62e545dc8b7300d20e5c07680991fa1076e010807d058e172c82d85d3011a0b1c141828703da0a8c0f080250132173c2e983b104fe06fc04185d10b9a10a422c80f301b61154285901904f22e5c5b281db173109e604181bf04fe09e4317871b0cee172c830823088b3)) (q (ReplayFast.packedGroup 6 0x207e6d3881e9fef1c7c7d58f989a2f3fdc0378d171a993ff606980c108dd3fde0368c2a9feb01b40388c1b0552098c60e4ff388e230a26d3c4fd1b4d3fbe2ed8aed06ca04c27f1c3f71971369e6d380d3018211c47f14fe98a1e148a412c54d10491a0634087269fc701b422f8ccc9ba70aa403190491fba04d41174da788be01bc6d384951ba60fe47f18fe797b6054c6f84fe3892a376e06980c108e239aa6e9c0d301823f8c2388e7299f701bc031815319f6376c13c8dd29fc7034c060806f08e2054c6fb4fe188e236a27efcfab060d369e22f8bdb1b4d360e12e8d829fab098c6c64fd39bbe054c72a4fd187f23b827e7c00d07e53f260d180a89a133424707818d1a3534260c781891a11128e2ca858f09453f1e6f781531cd13efe0a98d4c8fcb01bc6e081511aed10d621a87e495e711e426f8af29f77169c2f04f7b814e10f25fec1e317b12fae06780231f692f7606880cf073e0e425bfc30f06ca0d4a40ecb7f0b811fbe3f78c07031a31323f7c18f031230123cdc06d17ba1e6c2e387ef103a0ff41fa8c9f092a3cfa40ec5c717d51fc67c98ca08fdf1e6c2ac87f08fd71a3c2b2479b89623dec3f787eb02761e6c1a48f7f17f91fae7bd87ea8fdf3dec40e87ef00de371a4e1c013000a270a7bdcf7b17b93ece037806d18920fec6204f9d80da31cc1fd8c6a9b3b3e741fe84031b393e760368c2507ea308a79fc06f00da3cfa40ecba70ab220745ee855908be1fc209ac137026a3fb27c9c3fd08063b727c6c9cf01293df61a38b949ef701b47b78f33080e330a7b7c3fd07f633427b0c3fd1dd93d3e1b7833c9e7f35f479f8c1f00de01b47a2c14f18793cfe0378d7d1c1701b46324d7d9afa054c0aa8d429afb35c40a88dbc9a3b31140a78c2897bb2f746be85c50b8e12c4036862f1a3a342c24985da9afb171c258806d0046005c68e8cc319a231c46858495061e32ec09883f706ca1fba68ecd7d06a234726bec1531cfe39d41ff87eb02760d243cd4d7982a6397268ec06f1c0237e46e383ff0fdd345e0a881531af9342e037806d188e31c40a78c2a9a0b329c6f281511b2d2c4658886f897ff1794368c6d10e712ff606880cf00e201bc19d8b95071d2fee351873a96270dac5894bf988e231ba5fbcfab06091fbe3f781dd0f952fce0a981551a952fc67c686fc97df0da47a84bed89ae176a5f5c06f00da378465081531cad2fa61128be795f20c4a5f2c07117c7143c2a04bdd9dee2f6e06980c108e12f6615486c88bfb17f405e4bd79f3a0e6a5eac59f0b4607f25e9c2b701792f4623286ff0dbd2f1e1648be2978704140c6816e820f06f4083813c9783019c0e29048977f0f1c2d24bbd83362bfa479c4d5083623ca5ddca8d0b812ee60ce8afe976f036c07b836b035a25b40858fb4976b11a42854bb388ae0f1c2114bb180de051c01480da897f12fc374c6e903292ebe23c85a4975b17dc7b74bab89ba142a1bfc37f16d12ea624084ac974f0d445ca4ba5835a06ac02a80ac974714247b14ba185f2049c18c4b9f86d6029c14f4b9d86ea0e6a5cdcee719560fe47784b9998fa2e5e74e83f91d3d2e562fa85c897232e443ba4b938112023411282a09723022404682dd171f085c14e4b8b842e0c6a5c4c0891ecd2e1e09d8de496bb033405f808f01122d725c2c4e308712e0e6b88d590316338a5c0c4d116e12dfe38f8fab0ac92df6833830496f7086c14e4b7985d2047c1824b7786ca02240458f9296eb35a40c58cda96e71c7c7d5907696e3023c04584ca96df023c04584d309952db62db8f968e5f0224045872e96d7022404682a096d317c42f545358a6a16925a3c367168d2d9e5b387ab06e61e625b3c37106f21fa24e5c44713952d9616e829e968f085c1504b45968a2d1a5b1c5ad16c52d165a28d73031a345a34cc6990e6d2d1e5a38e0a96c70c842df81f70e512d76238843896b7023c045848109992d4e36b8320969f00a406481449693063c0c48d0a8d6b1ad439b4b0986c62c225a3cd5b031e34125a2c189031633925a1c4e90f75182630483ea9683016405645918b1a16442514b3f83f207ec2d24afb95f60dac05545fb80d2078c2fd4b3d88960ef429883f29677108c5ef84d51601071e15a81c720492ce607180ed180d2cde0f18200966b072c0be4b338b5e178a597cf57092213221f4c107037a019c8579025200a17fc82783e904692cb60288f6496572a347a14b27a10612fa592c4bb082d2c8e08b8fb4963f017c01a4b1d8a2a16921abc2a705aa0d5c84f4b1b889e14ac1f64b19839204440a64b1783960b141c44b159f1a1ac2589c4e3014e06c2588c7310bc12c3e83c8b0d8a062c2e343873896130b741da4b07842e0c4a581c5f50bb52c0624084c895ff042c0be4afd814e0a8a57dc0f701592be62d0852495ef13a428144c589de131257ac47b092d0d761b9835c95e70f6424b4af186c2087c18d4aef85d20dd41904aed86c2176a575c36106292ba61ec85248d431a847c6856495cf1bec28044c189d21302572c2c5071d2ab6556830495c704ac24b4ae18a26144401a4aad8b1e16fa547c47b098d2a3684a839a94f304b418c4a6f859a15c251ed04d0cad289e175835e942b020c04081d7032927ce22b857093db0b14837400b80d21b1c80f8fdd204a002c05e49e98bb210da4f1c0590155) (ReplayFast.packedGroup 6 0x17742ba8caa83471afc001800f103e03440368063004a13640d18cb7184a303466285c71846303c022876d061e37cc6b78263030e2dfc64b8281063a09e4646476d80da308c3138c1b04ba10f413182a30ed9308e036806f1882189c06880cf1832306c2858cc10bee17bc22280ef04ba098c63b8c9703c6326c6574c1b8a12176a606c06d0c4e10046608509181a303c2ed8c199be6323a606c06d08023304284862701a2009407080450bb60c3c6f98d6f096a061c5bf8281063a323415781e7045e19d43b7d0390129068e26c881f0462003c00186bf0346176c284880909421dba404c06f00da30fc3fcc3f518891f3e1fd8fe28edf12bc0078003103e08c435f81a30bb614242fb876f0ff11dce0368d9d18511dbe3e781d30eaa3dec3b7423181a6033c037806d004e008c2cd85cd09ee2f847db84ad094208c43fe41a3889a06ec068806f00da018c01288090ee630fc6098c49061e35bc2e3825d1be6061c0d18b7f186a098c1408c03063a012c61d827918712026036852f07ee308c1878d6f1916068c1b284b5010a0abc606835301c234e23b9c4a100da1dcc12e8cf918591dce25085d90bae142c22684fd0182005c3b9880904c62bec2178c19061e068c6b74c1980da306460e8c2701da021c7fa477380da1dcc61648098b8e2024131806d183a1dce6f98772901317642e985d700da03b415483e91846303463a8c8b0086314a1f4c0cf00da018c01183b90ee60dac1b38d6f02fa30646008c1503c6012c040813507d11dce3b7900d0a4a1dca35fc003001e207c038806f00da320461b8c1b18fe12841fa8c830a0e142467c806d00e218042ed400380e201bc35f80031ba2054c71f4003901200fc20286bf00de351c6a585070a12346c0018d489adf008c00b81309a93054c6f0400380de000c0a98dfa80071424283806f000633ee0a98d488007171c00180d10046005c01285db061e37cc0988c8f04c6061c5bf8281063a33ea68dc00301a2018c0118017004a35dc72b8e770b8e176c1878df30262323c131818716fe346c7278281063a09e47234d4b97b6351e40484030d7e01bc6fb81531ce534ee2c083971e95202600786bf00de3f1a3a0c50f0a411afe007806f07f23f4c40483f9001e01bc35f8d4702a635d235fcd3b0a121d0426d807507fe0fe4001800f103e1afc25085db19f337cc257876e8d7f11340378df51b7e01bc0388dcf00c6008c00b85db061e37cc0988c8f04c6067467c8dd91b6a020415486be9a770ff41fc800f00de3f9c6ed4d39863a1b0a3a0c3fd07f2003c0378ffd0e8130be12e852490130ff41fc800f00de1d066f881531cd5003e0078495103e3fbc06980c100de1d0461783fd08de20246a54c2f8e82003c03684951fde207c0378c13101312843fc4741891601bc2564463855214c43a086c8845b01bc03681bb038a30ca007c495103e3fbc7ed8463045a34e4007880907fe054c6bf48098942071427e844d01a60344038806d00c630a460d9013185a10ac219852f184e300460b86b701c21b1480f8667204a13e415b85dd0ae630ba007c81f1fde3f6c231822d1a7212841e585470b8e003c207867b0e4a17042578808801f3f6c40f8fef08c634e425081c5089a01c41318d3b1a7a10cc2188d871b1a368c04383bd001d34f60a98cd89a7734e40e2826304ba34ec06f803902a601c40318d6b190a35a269dc1531add34e6036806f1826352c1ff84331a9e335469c81bb1a76098c6a04d3b80de01b460980df00720ffc6a780711a7a018c642825d1a7508b62318fef103e01bc11684a117b6352a116c463103e3fbc2268fdb00e201bc7f983ff1fc22f6c6a58d87038a360c67684311b460ef41318d8d010e003e15480e900c6409403a901f1ba60fcc007822d2009360e5ed8d831fa90e9e1d483a69b07037c01c80711b0e018c6428d829fc3034c0608fe09fe701b406980c11fe5118e1ec8462a02702040438c010862309a7fac06d00e2306c0f18ff500de304c0e280630c6a19e427c86c90bba034c068806d0a52157c2ba8c2e88c73fbc1fe8fdb07f601b46168ff50b8e207c0378c13094207140388c1b089a118c2ad852904ba002c60c83f303c600343644fef892a3fba808c1e3045d403e2af8532a01b01bc805c59f09593fbe036806f184a35240a98d769fb712546b8806f1a8601b40a98c1e9f93307c6c983fd1b2937ce011801706ce0dac0984da783ce1b2268bc2af205d326e15481b700c60c7c1cb822f0e7a3f6a642c2a903c63212647c0c1002e3f22642c16d012e0f94311904f017930462d6903d1f31207e40f8d1700da37cc80585070a12329c6618c1119a20fdc6d34c1180da30441318c9a982301b43178023002e3fbc2e3806d00e2321431780d100c6008c00b8025092a32ec2ed830f02620d4c0c3836b03460c746088281008a09e4647500b9be6345c036900b199a0fd46d3c4951975322e068806d0046005c012830f026212541b582811915314e6d381e7055e0214037806d0046005c09884950bb630fc0ce8b7f18a60c741f4462b81a601c4036802717c2024e049862aa01737cc0368cc2995f0e3c6574df39be60fe40378df99bf2054c73a4df39be6345a804cf931dc1400e8338564a003396c1fe8e569fff39a41fe8e6a9be712540378df302a639b26d3c30f0bb5))) (q (q (ReplayFast.packedGroup 6 0x6a42e3826304ba070467a8dbb1b6e36bc0be8187166d018e1ff83f9007601bc038806302aa36fc6dc8dc91b8e06a4131844d19ea36ec04080df055242bc81c864304ba36dc0f18095023e080200bc02500de01b401384f70fca000c6198c47045a303c00b875f01a2300a00bc44d00de01b4060801703522bec60b8c3f085e30c41dc8c43020a062425d84170daa05ba068c06f00da009c27b80250fca30646078c47045a1134619850709fa000c0678023008203840c7813718920fdc61f80d106d625d40be861f091630c41418b2f178612ec62140d180da009c0378071186e1f94297844d09ee306406880c103c230d45fe8c3b074e0b920f0c06d004e01bc0388c370fca14bc2268c1900c6095461d877305522f6424f849b04fa1b0c17981e90b2e19340fb81df072e0c8209bc06d00de01c461b806304c630ec1549028804b01bc013806d03c2311460c84f70fca13647d985c70006098c61d80f100e230dc15483fb0886033c011825d186a078c16a85db004a04dc5d6836b06ce05f41a98c33186212bc18e8189036a1b0c1f38754826f009c0f087e5026e1364037806d09ee31141fd8c191f66171c0018263187601c461b825d186a078c16a85db008e03c415484430526300c04b84638c4619b41024293804a0304037806d00c6005c60b80ad186210c40828c4318660ef40da8fec804b0344037806d004a02140408c390526300a16ac0f1088601b40378071186e17dc2f78c33188e08b416a852917b21d0c39e8d3b0e890b56036806f00e230dc06980d10aea118c62541e18fca009c0378003023a0ff45f98dc4826f01bc40483f907fa37c2090c4df092d009e00181510242000c0818c190fca0474038806d029e19bc16a8137004e11b4284850718d230f4630900d077201241fb8c630cd60aa42ed875f185e0782236c1210006053c35f442187ea3332013c4d9092e11ec35f80d300da009c6388c3d0942318c3fe8beb189a12ec6368421085e301c59c860a826f0b5409b84b685ab01b42e3866b07ee31a209bc11d01a6030423c849709be11b435f41218006053c60c82d502421f94001807100da018c0a88c6118de06a41318c0718c6010459c81368c1701b40388c6105520204337806309fa303c68581c5089a12843b690050cf20c7418f84f918ce17745ee42d5824230643f28003023a034c060807100da0b540a8866b0c1618ac6308c6f0a5e20cc41283d908da12bc40284a11a1518ae0a8862b01a6030403686cf17f118ae01380170c562f941f0462b82a214a406980c100da18ac2578bf88c570544248860b023a01c4036806318c231bc0d4842b180e31b4685862b088e1adc0e28c63216a1db2367c50918dd19be03685628c1712d4258879b0942182c400466b80da31ca305c0d3018201c403683d917ca11b44028ccf0a5e320a16ac14f00050486001814f02410a4e149828082431f941fe80030206306408e806d0d9e19ac7ce8c070b8e098c25b8c6301e204842188af318da021c1de87ef0fca0ff4036807118c20aa460c8f9d0b8e000c081804703c10486036807118c20aa40608027002e0f84055851f030e317c02381e3040a19a4337866d1ff6182c344822f02420b5418e8301072a0d4a335c6cf0fca3064001844307fa01c40368027002e31847ce826318c603c41548c0507c212bc28f8c5f008e078c1028c710cd6128439f8bc0980b0ff40368f9d180a011c3f74c0580da0ff4603843118da0ef4043807118c23e742e3826318c60aa407884430206018c602851f18be078c2ff81350cea08ba602c08700da01c4630826318c60aa40f0c06d00e23184031855b0a5209740f08c5e8d9f000c3f28c1900820ff40368f9d04c6318c1fe8f9d00da01c463080e500c604de3f781e30552025c6428623026e1b3a306c60d0b8107860f181e08fdf097462f475f8106020404280d1019e01b401180250ebe3014604828106d605f23afc083010e03040368017182e2bec2178c568c5718ac06880cf018201b401183a70bb60b941b5829902fa1fbc3af87550942153c6684c3d80da31a41fb826318e5308e15686a898371a1c2824c198006047479f41a981a603040d44b3783c60aa43658095072a188c336904f166e08bc180831d06a52dfe5bf8403080a3cba5bfcf1b080e3c7a3f2c00316fe306408e87e49833000c0aa8b7e982f033c011819f02f9303e2838c1a981b053c6204b7f80da000c037881f9882053c63541a38b3e125a001c0d30182068c23880028ee714bc15480ed00160fcc006801317b10c3e25b800f89be11e424b40038006003c036830f1942327c1fa8ca4861f003c001830f0ee6068c03785c7096e123425646bf80da0fa66348c6f07ea31aa187c06d061e32dc660840119890c3e3e78cbd07ea333a0d1c003001e207c03686bf03460c3c635806d18d201b41fb8c7307d2098c63143e980da01bc5bf8c330942305c1fb8c730a1208c422684d90552176c12e8c1916720fa25bfc3f500da31ba3b6c0810552038c31a430f8346000c70541a38d7e13f4001800f103e01b40dd81a302d2307c6508c9f089a0fd41dc8ca50a0e0c3c3b68c0b1832306a3b6c62900da018c011808101c2011431a82b5193a02540c3818b166a3142187c06d194201bc61e84a1089a034c06890b50cf20fcc27c85290a62) (ReplayFast.packedGroup 6 0x1022817c3d708fa125a816c5d703614076047901c917b0dd41b988bc816b181405a802092270dc4489502b8392051a35bc0450d6d40a60e58fb4846308c40d681b101163fac0858b2100ba008480ec3bf0069405e2138511077e149280ac2c5050d3fae019802f0b9a3ed47f580d720272f84010500f892e12bc2d1847f1e8207ac347c339066a07340a343038d1e0c0a769c175035526ee504837113753b461b9839a9933326476883f91da540068008c64a01b122426b8fb30992108c0bc8f689ffb05dc264497f9fb616924b5c96b12fd256e1b9895a9fef0ce47fac1150b493fce06280c3071d3fbe7998f6f1e713fb61fd84071941048e29185a10a22144c18c812300693f9e17b82f9006935e61b483d71af13f6e17d8fda9fc712ac2d24fe1818a031c2bb4fdf89023eca7edc2fd006935e60968fd4939b329c6bc8de492ff27341bc897e9fab2e8418c82f70069121624282fd0b493f4e23b84ef1f512e160538b8492bf0dcc1ba895e9037078c40d496b86ea0dcc4b54fc7828612b2086c10d021e16927ddc2fd06693ede271843a9f67135c2634fad85d60ba44b14b7396e642227d2c09d03592a762d48a9c9f3b0dac0538f8184360a826f7c487084530fe6f88c3f07fa37ba1c8c0c501860e427bdc271165a09aa735c5b11cd53d3e2fb8aec9e93391c1894b278b6213bc23b8b270bc13d0e234846701b53cfe2d281058a2a04126e7c5171b9d39ae371873108ee13bc25285e502663d3a727c3d3092d1a7634e84a49c8f083410e80349c17120c58e46a78d4e187a1a1c3431c1538fe051803a961b2c342f24d3986a234e2705c12d06292c4658885029bf73e7c58acb15060919167d586449be7115c1e28bde9bb704540a44129825208a418c4dd989d6261a6e9c36f16b106be02c81ae9ba315645d34dcf847215026dfc05304d936ee28785a49b73138c00f80a307ba2f6a6dbcbdf087136d60a3833a9b5f144c1078524928b115c65749399b5e251427289389b5f13ac27489309b4741ac1d74d9d8a9e24a26c6c08b011206ba0fec51303f92d2e2128b4b09592f6e5ed843a9b0f0efc2114b3989ca2ce479e4d8387b223b26b7c4eb0da23eea6a5c23d0a1e155429f4d4788ea16546a34d4989d6034a6a3cfa5092d34ee2ab85c89a73155c5ca4d1b8ab23dfa685c4eb1f6133e61df842699eb13a44c34caf8bda179a64dc54f14c52f765ee8306991f05142564c8d9e463cb41fc8ccc99172de44614c8583aa064a5e9c4e917a5319e28b85a498c7137c05183db087931861748b7c893f13bc548419785d2047c24f819698bf01741f04c578a26083c2914bfd81da2ff2629c4d308f6312e02f8c4380b6125a61ecf812111027e271809e987312846774c3789d6178261ac347066930ce2878c18980b30147a14c31812206625dfc2e906050f161e28bbe985f015c0554c19847a150260bc3c70a31302622984228dcb1b9439d4c0784360a6a602c2e9210d28f651e856c9807172c2d24bf988a611c25f5cf6504d920261b1880897d3170438f8fab0aca0c14174896890df21bc2df4be5824a00d25eecfad0b812f6e5ef84530879165e04780350262165a5ecc1d510e12f4e2758a8a97a3137c1ed8ae2978f0d8c5814bc3821604c25c9c1d716c30dc45954b598bda17aa3e5c0030f952d5e1ba8b2a969b0a4414682689697035c0a24a6181aa035c5304b3b83960e3a59cc6eb15cd2cde11e8334966742a42df4b0f8b660dd42f14afb878e2f7a578c5f10bcd2b462b28fad211129960fd81ed0a452986143803317bd28d62a785ba93b7157c2a48f4a82ff0724088817e8c27184c494479b8ab21e6a3a0c5530e81270e2e38c648ebf0b743af49878b5e157c2f049758abe28d2437cfdf0e3d20ce242814109591be67ca86f888e7141423985c0904b13ac1b981d7161d202616e82a2900b1554291480180be10f23fecff71e851fbe1ee82270a491f962af8b328f9f086c292478180061e023cdc21b0a4d1db610d85228ebf086c151475584320a8a3a2c2df05451d0e0758bd084f301a413c473f88ae2cea39ec5af201d071e03481c68dab07144c346cf8562276a008c0eb0021080622d82008d7f010c04b46bb87fe1f3a35bc0e50129131623b84c48cdf111c35d466d80d61ada335c4e31ef519360e68bc68c570444437462386962bc2283c083010e2d645ab8085169a42ac5a5911116c21664283460b8b9a060c018818101ae2f7c0e58020846301b431382310c5d17f61b38b928b2f0efc24b456f8a620a0a2b6c083010a289a283c5310a8a20ba24fcf8f0609126e354800d07d511b62d0854085e7168c19c40af81ee02ba16ac45705270b1c2b84283938617f2116c5b50b5616c456e42078a96153c568420187fa2dfa0fbc55f14cd07a6532854914c10136079804c83c313440d4c47b099104de2d283c1020b145c01a40d38b4e3d242f040d18bce0e3a067c11120ad03061b38be8816707ac11f40638ada03642b7402783c608bc10386430ce900960298f64802f14c45e9400380de01b401387e5002e000c61980d3018211c41fe806f1b89000e0018155004900ee27181b0804b01b4013806f002e30645ed8c451f66098c2c38c3a802f009c60c87e50006009400b83ff07f200ec0318155016601bc0678071004636fc6dc8dc91b8e)) (q (ReplayFast.packedGroup 6 0x20c25b2c089011a1dd41b18b649aab08f46a7c5411a9b168419a4d45853a23f2683ccc70a5a3202681c03300620bfa0d1c4df07b2068c5744b9fa15a36f20bbc36b014e05e40bb80351a06438c5cf4d0387060b6267fc2a119f703d40554c5b8a26084c5744c4786ce085c14d4c3b86e642dc7684c2b8b5a40f45df4c27855202f24f1c43313c5308611f8268951b16b454647bf86d61efa60ec32f0b4930561c381469827043401a4b2f823a2072386c01d0e19274601c8b54816b174c14d80b48d970e5c15586ca8d3b16c434e85e4924f176414f44f5a0260efc01044f1924e13c427a410f8216043c264497b89c2125a396c3410e59249e0c784f4912f063c0c48cfe90ff3b642978e9a90fb0c542e985a48edf373c86280348dff28e44e4837912f515be227856e8de3037c03c466d8bd6018a332c2c7050d0e062f883810bd5198e331818d03123462331cd07031e38322a6c54d19d113e627c8cdc8cc335740c58d748a9b35dc0c58d5e89f335540c58d6a89eb34540c48d0289e3063470444639afe33c40c58d66874f063c0c68e128623010c23186be83c30d8418883b4808312540204099821a04c2048c3650359010604880e121d2026402084fd072a053c0f083a70ede311a1d3c09101c2026402084fd072a0e9c0da84f0874f038487484af205602440f0804101320e5427e876f18b507860aa80918bee1364048850a83bf36a41fe8da0812312bc04881b503760e9c8158d64812303848748099012225b427a81e100720e5427e81df0dfe19920f0c4af1856122c43e8c250942304c8158c1503c22cbc610887e89eb116c07090e9012225b42578099072a0f2c27e8663205612d449383a703be27443328661182630ac80f86f1089a128427c889709ea169c25c85bf1eae1c94613867b0cda153420749d1807203841ca84f0924f40ac4e8466381c243a404c839509fa249c0da81df0cc640e460e8b45184930761ca80e1013213f48748927036a077c33190cf183a07846158f57089a309c1de8b24983b0e54070809909fa43a460e8926984312ec6134c1d836a077c3319039168b00e404a492781c20e5427e8c15007235943b7c1bb09e3077c3b78662874f06ec0db8d4c873f10ac6c34099a1ce125425790e90132061c0c588e7031e30ec1cf8c0e8133125404c818f031643a42578c3a813343a40c3818b11ce13641d390e909e21254493818f072a0262576c1531a9d0266257902b092a02646108a4182a6351204cc9d1183a02642268fbf18550266155806b037202624e8ccfb1849249e0c5818f01220e546b28c15168a357c0dd844d00ca0ffc6b3892704c602646ab49278556098c6ab48e78c1613b2278c495031e43a42fb84d9095e13c425a8bad15da239c1ec88e091cf063c52088e713a2400c49350eb8186035c2374d8788a6361a873c5f720e5356600d90e69a830bc41ad4c3b9e8a40ac6ac4c1d9a8230ec60e4d379a6e054c60a50e98bee136401280fb0a15340604280831a010d5e0f28356a1cf00c41f050e5806600c417f83c0914b053c6714673885611ba314c6730c5121ce45281dd10e540ae088902aa1c3013c7ba50df8296052406190dd80363d921f6c00b07da436e00686c980261b22436c4eb03ba075443650d9a1b228b40ea8878a1b307740e988a8900b143c40250d783b209a286ac4d10991434e0848148a1a307340a550cd9f1e3eba865c4d31601432602f822aa18f0d3c10f90c70626175c2e450c78b42148a862c5150a811ad635a85e486870bd41a150c389e609f2860c37d016d42fe1b090be867f0cfc7d350bf867e1cb285ec05f2039374e6e9839a9f4314c42968eee8d3316cc34c8fa096ab01945aa50b9888e0ef41f5470b838a1c2a6a0c15502a6350285bd0990d5d06a626981a8a16717c41b287bea1630dbc2f550af81d201e2856c5c71b91400e2d590029b8f05440aa8dc6a15316c434c9078a14f2fec76850a59db614c476c42e1889e078c17050a38b7212da84cc69f211d424e0b290a4a1230ba4828508f85d60d6a581c4d71605422e1fc8f24a113157c77e508382a2053c63950818b420ce2301c2eb0c0541fe0d18524a0fb0b1c837cb3f050d1d7e1b1875e8d9f06fc3674fb7814e3eda094c3690251406e2fb8baa8d7f038c35f4bb78bda41ba59ec4dd176d04d60338134859f019c16746cd8a622cf480d823285c314c4366801685b30b8416c80daa0e7136428550678bde1344285505f8bde419c82f850aa0df179c16685eaa0cf419c4c584670bde41bc2f382cd0ae2230c4d6855720e3086c7f4506f96b2419e4db898b1302153c257899520ce1c7c7d584db0bde172c2ed88c306ce0dac488885712d241b608f8564a0d7013c7b25069842e0a8a833c5ab0b752c1e1b38b06a0c715ac2f4506186ce176a82fc4db131541767c78564951b2a342de505b8bde172c2ed505585d6414608f8b7c8707106c263438187060e0406d4b15962a3b42825c08b011206b2823c089011e10ea821c141067140fe19b8243067940ee1ec8520a06f14441eb8520899b40742664c3b82aa053c61d496d86ca25b26bcc3df1af140d623d847f1f692a7628982130a4529965328286947f0bf47da49bb937628fa241c483079108b61168a9c9e8b35f46328f45183d2a8e1f38aa2a0670f6421e440988b6) (q (ReplayFast.packedGroup 6 0x335c0a5849919d20ff439f8ceb097642e4362866709f617741c9473fa0ae00c40d9832b0296033c6af8ce10e7e33cc15b824919b9357e156873f19e529065208d069abb07146774235856e128429882349ab70ac466f4d538582419269ec0ef19b134261fa87128d0b1a1467848c782a6231a342c267114906ce3428ce10366231e4638c008d0b030c6848cdd05521a1467881b318023d94596803719b6078c5bf80bd040b081433a4b7f8a5e33a2342c1b30fda30020d9cb7f1a7a335466c80e70392335c0418cef1a12337415a8d5319e201a40d98ce319d21134354868504c60e346704d539aa6355e0738cd89aa734fc6848cdd036633a429783ff07da0ad45bf4d518512337a69fccef1a6f11346744d0999b234240d9815301ce335467181cd03920944121824919ca335c6778cf119b633841558083007a33a41ff844d16a9344e0768cd89a23094466e4d0f89420fc2684c6431801341e69e8c0099132e0c670483d907a33c25c1c24919c52dfe67281cd16f733645bac15319a905360e6814c96a7092c2c08ce08c87093c671463f84c6338a11ac2350c7e041a30cc45119dd14e629c8cf1018e030c06280bf0c32300407d8a4119da1624670461983ca33a429c8cf101ba00f41ff80790c3208163218204968f044c7fa49c581fa27146764b1f82a62c6e0a28cd492b71264250895a962b06ec66c43a38746338a577cce30486336a520c06d01f2036a50fc18702f9279e0dc82ab0d51274604282b1204927162228cee93770f0458f496b99c60cb466a496787f61fb467849638552110c03580f1018e115c6778ceb010e33640dd84ff0d521b6c4b183f5004a339a4b1c44308c9256e0a68cd491bb113467748d581d601e2464cce1118f098467146d3865a338a337c3bd0cde1b4c80f8b1b07ee0ffc67381db180122fe0428da6917b22f42b7c0f1056e0ff42b748bd9802096c671483d84a2338a3fbc7f719b120c6088880d99ae070467747f7836a18ac66b47f3802e33a23f6c26719c51fa6350908e8c7b0dac31e409d86d602740d844f189e22e0a37fc6ff14060dc44da47dd935e28cc1b889fe8fb71f6c4bc8379138d1f6e1ba837312c91f5e37f837506e6259a3e9c7d3117e23241bc88dc8fa722f4463837111a902ce05982728f8f25ac4dd47bb92ee0de44e244d789ae3ff23dbc1cb02351eae1b9837512c51e8607d906a8f3f0dd44ad479993ce265c1b88a1e8f2f0ff41fa8cbc8f2b33341ff8f2c8f1b075c7d7477f825a1dfa190c82b06421dd23c5c23d04e10c8619085470f16152483887f28f17153c190477f86d213846c6477b843e20123b2c089011a2d1a36bc4df07b2411a2dbc4dd20b510e60478089087116ce2ea85d7209515de044808d0bae0a8213dc03904f61bc21ccc5a10a790c861908089011a2d1c3ba43218aee0c8441c43779ca6054c6ee4321864203240148377028a0e645b280cb0032022c1c485b302621b5c5ac87650b6e05446d94765803200a409887950f921f1c3b246d7811e022403f808b16ea335c6b08d5b1abe354406f8039056206e41ff844716a916ce0658b6501920ddc1c48321005205141cc80890116069c08e8b6f16b212c42d987c90f5620341b8813b1b650c86064802906ee05141cc8b6500e6022404586d7034e047419046d78efe00a400c808b02621d4408f8d371aa116de1b983750f2d0dde1cc854716ca0334065808f01161c441a487f71aaa17542f985ed0ae6132c2db88310a9620f4047808900fe0234045855f1c36389c7168d0f1c5e0ac41bb844701be27422dbc08b0fd21f743ed87d70abe13a471843998a8e2d9406580c90112022c1cc872f034e175c08e871107122dbc5ac84b1064216cc3d58795101a1f2417883710aca16dc09d8b528b6716cc0648029028a1e5c3db87bb06ea355a2d9c0c9005205141b985b30ef61e843cf87cd09de054c6f545b386e616cc3c68d570f1516ce2d985650f9a1a2c0a9869515dd0c8606580c907122d643bf87990f5e1fa417585650dae16cc1bc8321096204ec3e947cd85d62c523a6c54707fe2dfa1ccc0cd0196032405f83990e9a12c45d8474d96de023c0a881551b8e370c6e084bb0fd90e6600c80290262023c044808b0e9a15341cc854716f60ffc3e680cb011200ac0e98cd91ae2037c01c8349139614a4297823f1ad51d3600c80290262151c5bd8a410e992dee06480291efa0d440a28d7c9483032c064802916f605141c48a4096f702341a487f71b120d546c747ed87fe1fb2520cb7506aa29025bac08d1ada054c69f4a41948235ca43fcb751aa520d66888e03031a35a23fbc0cb01923dfc1c747c7811a022c0e9811f1aa235b41aa8d728aef2dec2bb85470f8e3df441c47c7905615dc3e3854710fe20d42a587f690ff032c05f8089011a1c442eb8f8105c91f8e0c68d128f8f15dc41587a98a8e30ca2bbc82b0a8e15dc287876d0ee915de05f80cb0aee2dec5b282e48aef20ac5bd87a9019a032c0648089011a1d7c10d82a10ae2175c1c485e90aee20c23d4c089011a151c3ba875f0436098415085d70b92032c0648389005608fc3d487e30f8e20d41b8887e8a9b34242a64b7b90562dec3ba4577819603342bb802b047e341c2978c889aaf04ec2778dea96f702240468b7a9913032c0668575019600ac11f8c890a56) (ReplayFast.packedGroup 6 0x40612f8c00804708d466e80231a263222011c1bd19ae008c080831d005e08d466e82c9047e2c1408c81170a760b0c66f80850a52044466a81c519d2019c1578635216a343c1d188a519b10b0e58b8af113d9040611a8cdd00460b240888cd5038a33a425082af02020b0c80280852156337a161cce91a2619bc36a8ce1073233ca011c23519ba33a401180290366111c16180dd1a7a344c6768ce11aa60af467986d5073314ac1268cf085873394674810102223354223870b200e08d466e81c50942019c157900513a2337c1618398888f08d466e811119aa071467484a1055e0c745c18ce119c6344c12782430746300466d803d00f218742288b55216a14a47e743a384a2093c67883ff180108d611a8cd8873300bc0428aee846b08d46708111118e335211ac11119aa071467484a10896300466c87730d090746298800b8016436c1f941bd99d2044466a8067055e020c0de839919ba08d467081d11a2614a467784a1089a18d485a864c846b08d4679811119aa00a40d982c10cde290411a8cf3022233540de808319d2019c157843f08ae115431a8ceb19de33b485a83a283a308d4679811119aa06f40418ce900ce0abc6708d131a7e18d485a81d108ae11546758cef19da0e8e1de84a10d8a0faa0e8cce9022233540d9823519e633840e88cef094200a401180db1a2606f4157808300ce34fc31a867900623f842ee84fb097212ec4b341d19a2608d4679839919ba044466a81bd19d20abc080803101b20b341638ce519be0c7c1aa81d1088e14e211ac39919ba044466a81bd19d20abc298844f074608d46708d13107a0c7c3218ce4846b0e8c674839919ba044466a82bb057e337c67281e7063e08d467743a399d20e6466e8531022233540d98831117e344c36a8ce1063e0e8c67248bf99d2113c1cc8cdd0a62044466a81bd0106019c15790490c6a3f7485a883d002e004c09d83f2907b33a4227811119aa06f415780830732337429886c2906333a4227839919ba14c40888cd5037a020c157831d0d861b56674811119aa040401180290366037469e80db19da114c67786d519d50e66674811119aa04040118029005e06cc1cc883101ba34f46898ced19c20af45e78d53047e114c6798cef063a09346758cf10a561b52418cd3f022233540de808319d20abc4188cf319c609441278cf1180214ac84248318106044466a81bd055e019c1cc8d3f04fa3dac6748101005e0b2c11f831d0e1633ba3f9cd0f19dd0e661cc883c8a7333a40888cd5010606f408082af187240121ccc15f19d2044466a8023005206cc2a3839905961fcc21f84430a72036a3f9c11102be151c1cc82cb0cde14a40888cd5037a020c67482af19c6093c8428c0087330e6429e859f02351cfe1c48af10725190e15f82c519c2337c68988be88a30abc3188cdf010a2d52225c11116f50e5e03c8005045d0d5e5c18cdc83a3193c82781e7022b0c7c117411199d204540e88cf30596337422582c719be079c15782c119c202f42978cf1059a3394671811119ae0d54689825d19b60e5c1ab444b822a074467982cb19ba01a40888cd7059a33941638cdf06aa0b046708d131062036404182af020200c433a904f1ff2111c81241d1889619d408a81d119c20af466e82bb19be079c3f9444b8222335c08a81d119c20afc67282bb19be0d5415e8cdd03ce0abc818909e83a3074466e811119ae04541648ce50586337c1aa844b072f0e5c66c444b9a260d5c2bf873e83a3344c6778451106201a40888cd701060abc812901f20923f740d98ce90a62005c3618013063a0fcc24c814a822b112c67581d10222045401886c88897356c6798029004606cc0e880db01ba190c66e811119ae0abc017844b19d214c466c81b5117e2bba6adc029004606cc0e880db01ba190c66e811119ae04541578031005e33bc0e086c919d611241438cdf117e199e294857083a333a43218cdd03a2199c66f843f00d2044466b8083055e356c679845719de33ac0e084bb20e9356e21f811119ae0abc6778531038222fa0e8c6430222045469e866f19da114c26781d116a7355c60041d199ae34f4676845319d633bc25d8cf319b2069c0768ce103a209942a141d199b23374674853103a22272223c173088e12e44b3cbdf19d51b265ef842309aa1322337c023005206cc06e8d3d01b61154676464d8d920fca321c6d319d22c1408a8113005e08fc29d8cf30222335c15789670c8630043268d3d01d233b46708453049a33ac6778cf1097619ba577c28719bd1936321864d1801259e5828115022600bc11f853b19e6008c01481b301b6259c6008b5301f633b24b3c029004606cc06d80dd022a044c017823f0222335c157864c8e7f33c41238cda8c9b2c1429d8cf3089e14a404185a50a6e33c41ff87f7204114e667680fb1a0d0abe157853919e60ab46444539855e0a94080802f0a72115422b8ced19d233bc675864d047e0c74362873f19aa12843858f6d21711cfe01782af054a193411f8b05022a0ccc672907d1ab51b161fe89671801193629c85690a52115c6758cef19d20abc1528101005e06cc1438cdf056233941c9864d063a1b5466a4539855e0a940118029005e06cc06d828719be15c429c8aee8a7714ec2d242af99ba0abc66f82a50ccf00bc14340cf854a11140d980cf0656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdde1bb8c9c8a7339846f481531955140e26a841d07aa10ea27dc45508e112f633a90390d7d126e0e683330765114e19a8c150671114628b8286889717345f642d583aa04ec16a44478ab23df21e6ce3b1b9a054c63e42c9859208fa1a1c3690685056e02283cd0c520252033c06700ca056a20bc37320f10fce81a81a687df100452143ed85c60ed21dec1c70a323e2c00e8130876315a42f343af898e060a1d6c5570e210e8e37a85ea87330dc41bc8a12867f0fe419f438d88922c921abc1ad00aa06aa19fc99d2171089657082250a490c9e1b382251fa90c7e02a80aa85ab047c0ab86451f310b1e4af8972858713a458842078a061be425e41e9840e07a215fc37103a62a3215bc3671fa908d61ed812083a308d42d48aa703a216b44cc8d4b15490abe0e98bba850b0dac0d54235846a074436c423583a2169c11a8ab48507145429e42358b4e16b44d085a91a962ae20e8c1d10b4e2af20f3c367042e1cb20e8c1e703a22aa411a84db14e908d62f785690ad616b440a8811133e1c6c1bf838706de288c5dd81d30a16227c59e88f483cf16a455b41d18a9e29520e3c031003e04c20e2c453085e10920dccde31b2a054465241b38b460cda0bcc5f706ca0eba038c1c508f6134c59b808b038e0d940bc81b303720cd403881d1175e12da0e8cae10a362b8a0e3c8cf066d071619b81bd83923f2a0dcc55b036717d47be8c35049a0eb20d2c5cb20b20e3a0b7c36914f104e6111812f0631046601a8f4107a625ea080c0f7015103fe2ec831b00aa069426f80aa819f086c40240bd886233e205cc3650761001e22280e5097605bc32a8651050a189420b8007012901e62ea902c80df072c0d3402381de1caa009c361067d002e2188b40800301e403780dd058630040328023036602e424c800b01fa33b466c80011fe2004c58f82af19c633741958ce519d206e415a83fd0935004e03789c50015000600583570c2e01bc0058cd901fa33b405c8499058630046748cef088606ec00082b519c6033c672400b99d2338409c8cdd055202e424c800b0c2e3fc47fd811901fe040405e801307dd03fe16180ff00dd0466005861719c204e466e82a9017212641618c0107fa33b4080811919dd002e670813919ba02e424c8cef0552113458a800180de03741618c0100ca002c0808ced07fa000209cc02303661b4c0a2400195b6000405d4119889a3fc403780dd0586300403283f3001a2c5435440b9804606cc0a3408d807e100c46a407999aa0b0c683406f99d2008c0d9806f01720232037c023036601bc18e8b1b1aba0462037c11900de33b41618c0100f2344c0de8cdd055204041c681c519e60a0c1fc8ce702721b3467584530ce504e601181b3093204e415b4119804606cc046c08d0232071a080c5310201071e46e806f19da01e40de8cdd0552344c00581d1020314bc0e28cf2811b01bc6768079037a337415482c31802344c0468529020233cc0e288dd0719040603c81bd19ba33541548d13089e30e40e8408d99aa01e40de8cdd0552344c0468cf30a62113c0e8882f02761b0a046c06f19da01e40de8cdd058630040e2852f105e1af4677406f80f206f466e82a90586300468981b30ade04041fe844319e60a0c29481c719be023416380db00de33546ae823500ca40945aa8adb209e001409d822e838f06f466e82c3180201e42b78cf30202071c67282cd03ce357466a8723011620320f3c1bd19ba079c0428443058630041fe80790552344c03280230366409456d904f093208bc09d82b6838f06f466e81e7010a110c1618c0107fa01e41548d1300ca008c0d981c7204a2b6c8278499045e0c7c15bc14719a9071e22182c318020ff403c81bd19ba0aa401181b3038633540e3822f0cfa3fec30b90af000e051c24c8732838f070c66a831d0fed06f61618c01004606cc66c82af163d01e603c8ce081770ff446a4079837a0d5c5bf82c31802071c037807119aa355c66e8ce907fe338c12a8cdb03c600f403c86171fe23fec05e80bb0fe5071e16a8cf306420b0c0d9832719ba0adc81180db19be2d4c15f80851a2e33948278619038e33ba193c321058630040d98bcf19d2090466d8d57064d0e5e27e84b6864f0b0c60083ff007a10fc01181b300f2185c7f88cef07e2343c4b5895a856f0adc1618c01087e0c9c674838d87fe0a0a193c2c316a50b5619082c3180206cc08882c119da036c69e845719d233ac47186c71fba272c01e8cdb0482337468b8d50858723241618ced01f61fb4678832119b201b40d98ce905aa0c9c679845501b60b2c16382cd19ba337c6728d17209e1a241c643278fda15fc67842d581f61fb4678832100da06cc297852b19ba33cc165906485871fb42c48cf0820333a466e810119b60b0c2c08cf282030aa40358d3d087e008c0d988bd19e6115c6758cef010e0ef43628b1507da412435490250a5e3f7430b901f19e20fac4ad831d072e0402161c2a908ae33ac67786c5010e34f421f8963180200f458a8b54855f054c4b5429381ba01e211ac2d5010e33aa0e2cce319e2344467881bd19c2338c1338c01055233646898b7508aa01a401181b3160a05140a381c5064e12ac66f853505250716042802303660514677831d1a6e06ec82941bd8c7e33c208cc499028d044607e8d52804733a446e802319dd) (ReplayFast.packedGroup 6 0x27d42c3811b06c616142c787fd12b1163e1b5811b0b0e0d8c2c2885d09320c742c789c90b5221bc2df871f0e4e196432480978d0e07540ae81570326066428280eb007a025c083458f86c6161406789c68b0b1fcc1b584af0b0e046c2eb858510c222f4358836f0b1e2df42d389188b1f163c2df87270d0e2bdc48c45858b0e046c0eb8585073a2ccc357858f17ed16162c281d7122a170232fc79f13b1196e0ea8faf0cb6197c39087030b82160c282458786ce01c208dc3670b0e1fcc1b585d9023a174c431811b129d0e9e1d38d210312343208dc78108f2125c8178af307be24343c3811a8b0f218c08e87f306d60d8c2ec85d30b0e244423c8497205e0f7c3a887cb0236047c4294751823e1d4208dc4791fb62ebc570811b1f8e0602488c58706d60d8c08f887091131abc8588f9e9107143c292439ba16e0e6a2c3c36b1112047c48885870b82153c441458783ba1c9c39486870d4614142c3839c922322240ee811f122216a459981dd0b5216fc48ac7270d0e161c282491186d6047457980cf11152226257836b023a176408f8479092e228c1ec888888e7117c2a7847290c70d8c1b3836b126e245425785d71222218c0ee8b2b16ae0dbc48cc5eb10d124461b1836706d624dc48a831d095e175c08f891903ae2cac5ab836f0bd6244248ac85d023e245249bc36306d624dc17885ad06ce01c48288874926f0dc41788b2b029e2d8a497c04d053918e61b190a10c7124a60ff8fe8823716842cf81410235249610d8a7e882b216c20a491f8416086401a485b90b621e41bc8852923715940e990cc8d630e6c35786b11f561c8455649138a9e1702488c913123d232608f88c88c732b9414e40978c72025a479c3711a81216e1b9837110b523760eb8ed091ab35fc8418dc89193074c3e648c79c0e36c40a98c4e917f280450348bd83ba074c43148b193fa28c484d8ad6914f072c1d148a587161f6c1bb484d849a42ac14e483d856a0ac474b48319eca3d1208ac1e3097a04523f9c5d906d61fca16cc2d9159520563d081d90879204616c8a2b03a6229a406cbb3098d1fde0e588b08fe72ea43eec8cf16011f6e3ed87dc8fe3120486588cf09591fbe1b9908e8fdb16742d1906e829b044c0a647978b4216742d18b3f2156199429f479186f241e23c7c5ad0b4e265a08ac2b502291dce2268d0e8eab16c461b473387f61e5a322c02f0c891cae2cf85408e4703f427d470b8886342209cc36702711be626f8e4e870713441c146f180721bc237ac457220908b62dc822c8c27136c30943b18bde0ec236ac4d3151d1b4e0408d008d9b156486346bd8b9616642a080628d5303dc4f1469d89b2403a1b4c5cb026d048e1b481228cfb0bf47fb464580364032118c5d3046108b62d3822c8c330bec63346138bee2ed21dfca4b14b213ac52940b3816609c21d2c059077e10c41f043a187420e942ed45af8fe23baa252c12b024a041216cc1d503ba21d2038c2d912aa367416c89550c322524038892503ba170439386870d5112762758bfe85b30b64497441b86e219ba1a3c3d9206e14842cf851312f62f445f242d9929e22ec0bbc3d90f35034e4a2857080e318644a48177126e16bc4ab84eb00e225546ce80d3058715ec61e4071925e05dc49b8071128211dc16c83470586244216cc2d9172a154c4a742d982ee24dc30c89490b5e255c275895300c64222038c4d50b9a05dc49b85af12ae16c430c894909d61e3c3c882d912223df41a3849d08361a74252836f0d561bf47d8884d08f62a3c0d4807117a210747ed441b85b224441a3813309aa05dc49b85af12ae18644a484eb1252117c547841b0c263bda24ec4d502ee24dc2d789570c3225242758475098e132420d902b1252117c3098dfd093a3cb2309c47101f6273216cc4d502ee24dc2d789570c322524275831d02760b0c23a84c9163224a43228e010b8e2e1a161c177126e04ec30c89490b5e255c275869d06f2246a0bbc619129212c44aa81770b9617344ab89410b4e184a0bbc2c3109a05dc45d85f10f7d05de45d84b112aa0b0c4268365125e255c33e89410902135c7ef841d09c61324479878f0f22029c16c875502ed19f62d386191292184e27486128c8715c42f3463f86ca0fb2161c2c312ae16be49784df1ee222ea161c2c312aa19f435e42c38c861af437d867d12aa24bc16185af0c7d0b0e32c861912920754161894109aa2c040af894f03261b1608e8af28cfb1bf439085a70cf91af630c894903aa1aa6282845f12511a2609d86728d0b07b4332467d946a24a233cce7d0b8e396a339c37905e242a2337c2f116d919562d8837321362fec2f2464d89b6416a31ac50f15d1186630c894f1176033c4a985ef12ae17cc4aa85f7124a276c1b9891a8c33186425789368c53074c7684625823a2c4a30cc92f1176253c25a89550c6a18a44ab864d117624bc48d86251eaa249430c884c8c9b16642e687ef128213bc3178f5917e919162a5863e8c87157c31fcd3912a5189645d8625175918d622d892f09b6142a314c6250c5212d44aa46298c5224442f585e7059a0e1c3c787910a163d0c49746298b961c6c1b78629117624bc4928f551656074c4264629975a22ea312c4db125d18660e98f47212a3b422b7c36305ba301a2b4c5531ef913362d182fb02fa133229dc55f15b1)) (q (ReplayFast.packedGroup 6 0x5be096816f12f608a410a4a538bde2eaa50cc5f10e2a29fa1afc5bf16661c7c168865918620a8a178c2f106bd277e06788ec912f0754282473f88aa1cfa41ac71b14de1b623f1c0cf14fd1f5e72e8e5b1a2a395472b88351b791b96372826c8dff1f5c37f44f989f2225c3f18e048a9f16a42a749938b3e294c488412994320dc44ef41238246148c2d081288a9f16ac2d689928a93153c2a4480d89a22032525ca4b0535085610a887e95931fdc38d4ac58a1e40ea55fc50f207623b255cc3d705ee272a3a6d11100411aee3a686bb196e10046604ab79fda32941ff8eea956b03dc6174aad956a139454c4aa78b5a42422a7cc9b019e153c4724a6782ce0e4a526c24504b60ce228ec51d149920362cf880d0db11ea63d485498a92153c53347a98f52326a547c4dd0bee3e22396c21f0e592a362888513139529e645b84fa94b30ffc1fd8c2894a704944bd4a5183a621ca526c48b0b49292e617829e94830f7c4884a3589ca2b22509c3870bd528365ea8002890b3e2c2424a0b967e0a6a504c4d10bb502b600d80ac940311e4256449f893e2a921abc357015a02424fbc5cd08f616924f6c04f092d278e43f89128dfb047c37e49db812e0a824e5c12f139527660938104939f017c6df49cb824e00d24e4c95120aa27fa20fc15f21310e0e26383832036107c60449c7824a00d24e2c125000526f60f388fc9377042419c45838cfa1a3a2bcc5830af235ba4d0c3bf09d213bc526499786d6261605384e3035925fe09d90a88d3304ec277869892df0b7486b8808817317dc05c479f869618ea32fc4db20c10e6632f896f0cbe0e644de465f8cbe0dc43cf898492e7356400146e98dd2130a46fc41b11bd19b633685e892d711e4499496786e21faa111c235006908461b38497063211fc23e8223042200d24b1c0c505962faa4adc4df0b4a37cc245843692b3172c85949579f6a02424aac419059d254e3128f9881a732bc5db80d30da90f8687283e08d5f0e14357466f86e207745eb866e9297221c19c406f80f20e8c03785ea84d709bc4a0826a929309bc1358053128303e47b2493ba05606aa49cc62b035524de2cf8c188c97072c0d540038006192a244c0030911121e0018486923f000c48f44a580061292266c00309990d1e0018346864f000c19342b780060ada112c0030449041600181049267000c79f491b80063ef248cc0031375245600190bc8223000c088411980060462489c00312fd24460018ae08703000c1c0476f80061dba091c00302452436001901c8d3b000c34e48dd80063f9a45ec0031af122a60018f42910f000c7ed48818006391a1b4c00306d1165e0018596826f000c09b40db8006036a01ac003006921fe0018f40899743546f784ca8fd7074c08f87ea90bf17b442f486b86ca172c581486990a2132a431d0eb17550b161438665058a17a242fc5cb17dd216e0018f488c2318442824835894216523fac109028d1fce5a381468007000c3fa47cd87f23aca170c3b905c11f0e2fb836507690c663e1831882df04b40b785a312f51f2e1fc8e728f8b134c57a47c38b46125a3c7c21702dd1e3678c8eaf0a5e3c3a3c3c36b15f91e062d18314835f01740d7463388f618ca2c8c6ab0b2108061008ccf21163cba399c2c50fd90806100873319891d468688b588e43144c0f585228e07138c21e45858b0a21fa0c6c703031a062c6bd47038002062468f46fd9132224427788a88dcb42ac14d4585906a063c0c48cfc81e324e42c2893a81cb039469780f11a51039607180e51d8d1b86698818f1cbd1b3e04b82a2889f03241c743f1889e0fc2352c5ab0f1d192e7a08496879f1b0432583ce837f06fc36783550d4a3fe40b844898b9a1222357c5ef20c512262d284878912121c01a465b8bbe4362323d05b096d18ee1b38b8a8bff115c21145958e16273c42f458f81061b822c3c0c301ae11c220ac41510b621a22c2c94b09de24ca24fc49f158914ee27484e514a101b6036804f1825139e77f8fa11d4d104e0e68144860b02141539024859f03f423842078a762b7a0c9c6e50fc905862d0853e82370dac45a4107870a418a04bc11b09620dac45a84af02361fcc258858f0b0e025c4fb811f12362aaa04bc0970b1e046c3f984b10b0e075c2eb811f0b0a15943e68fab11122afa04bc7f30962046c4f8858f0b0e12642eb83050b2a0ba417682ef023e075c2738307020e025c3594107823e075c27383070f861f147cf839d06de0aac32d86fb0dfa196432381930332055c0b080e30086041c80282cf0c76081c20985fe8cb7075c57b85eb1411025e324865d012d139e3488fab0d0e222457b8a08860b047c3e181d7060a37ec3488fab0c92197434386af032606641ce816101c60aac4eb86ad02ba139c03a816c8b0b047c2c2458f86c6046c2588a3a8b0b41743c6435b8aca1a4432e81d51f5d0bae1b88f9e8237161c08d85850aca1a3439489130b0e161408d87f306d6175c175835b0b1e15947d586af1f3e0dbc1b985eb110d163e2b28fab0d5e1a4432e85d71f3623743c6836f0bd629621adc7f306c60dac1758585023621ac32d8a0a85d712bc1b18a0d0b0e1614175811b0fe60d6c38181650b1d1c0e257836b1101163e0e88b7c86b7161c08d85850aca1a2c82682eb06b60dbc3f784af0bae17ac52f4585895e) (ReplayFast.packedGroup 6 0x2adc3cf40c1864e03020fbc1f714d52136366834d0bea0d8484683b490630d3c69d47fd938631ca3edc911110e2eba3d3c6d707b2264a02bc1a30dae0f6426f902f17b6015c0018c5b0152031c07b8bdf1f091e3e37c84d10db221a422b8423099605f6018817c8e9b2c74082891285970b2c2f446c583460f6462d8227000518c61ec87c48bfb1fb418a439d842614921afc1d511ad0c662878bae85d7068c57482bf8256049448842b78cd624345c2416f8a9216e415f816f12fa170439486a305d6215c0e9839d11860b4404b82b706320d4c11288c28633033c10d863085d705bc46182bf02de26b44be85490b821ca4351821b05d612bc4d342eb83ba0e741688318844b17f410b822507be0f5c57a42b7935a05be2a485ad0b761c7c7d586c502de0adc3ed807102660d7c17586d9106a17bc22a850b09b623b21afcaeb12110bae4088b6111a50ade15f84af057e0bac10b809702de1b142d688110e9a164c11285fd07ae0f7c446835f056d1d360b7874c85d70afc04b816f0d8a15242d685bb0e521a8c38f8fab0b720d4c0388bbf03fe12bc408839d05a20bac067863085d715242d685bb0e3e3eac426416f82de1b142a485ad0b761ca435182eb057d05be36285490b5a16ec38f869f09c21e3c0b7812d13fa23cc0af82848f1f138415f8479012e15242d685bb0e3e3eac2dc835300e2254c5df8f9903fe047449c897b14fe033c1ef863105be20c2362c8db0a9216b42dd871f1f561b1443a8b7900e228c410b8593142d1b16362816f14611b1615f85490b5a16ec38f8fab00e228c47cc86c5142d0bae25788fb05d6234a3bac45f11d50d7e08e835e8e7b1e8435ec3f91951048e2fe81228d4b0af411f43198f0e262a15fc319057e26b446187a70a9e0f644c5454f8436106e270852520fe36bc288812b138d0c6620d8a0f0d4a0c6420d854f0a9216ec465871d0d2a237a20dc319057e1a942dc841b06a601c460287fd03fe047448188fd034623bc1f384b70276378435e814b0bae218a20dc8fd02df087c0b743198632283c18c86a50a9e15242dd871d0d2a293c20d89d48c630a6c151863121ad0c6615f836b0d4a153c2a485bb0e3e3eac2dc831906a601c47cc811d16262a0c53883e702761af62708de102923b4c0a543198efe04b43c782170c7605bc35e8a7e857f0afc18c86a50a9e15242dd871f1f561f6c038459395d21b5c2c94319857e0c6433fc21f0eea23b45748593951a068a18cc8fd057f16e425b8319057e086c352854f0a9216ec392867f00e2216c4c088571362417c4ca83e720a226e42c9873c90b71ff408e81a3154e223218cc2bf0b720c6425b422586ce2e8411285250b4204e218cc21b09b20c64193c3d707be1254193431986ce2e84112812f063121364568b7900e10afe4d68549115a28c415f89fc8fdb168c42d479786c63e9206fc0df16890f1e2cf83c682df1e5c3bf816e8c8b00c432242318ba208c237cc5ef14250536198814c88fb11f437c44cd85fa133219fc03f067d0c9e2fe8326838303b44f340238376008a003c1c1000d0f1e1e386c8868f1b5c1a342258bfa0892352c6a5135a15540678abe8d4b04cc03886a50fda29ba423c55515891fb62aa892918091f8e3f181d317b228aa3f1c87103ba228a352c6a511fa155455f47db9916211a352c5b9096e033c3f18549026617043ed86a50e3a1a5482f811f112a21d420d88648fc704cc067894e8fb715245f480708f3f3b9477783f51df11e5e3bf88bc8e9b27f44568a31135a2e4c561474581421d1229fc01f091f029402e8bda8757074c5ce426b9e4e3ccc1fc8cd082672bbc10b826b02660d2c3cf82dd07560da602a804f109a09a2184c2dd0f3e0d2c09783aa82b30a8c15082d7050d04ce57787e30eca033c13585b914c6085c1b38ba10e9a11e424785cb095e0da4007811d025e04144b5830910b60f2420c83ab04ca0b3c50081330a9217042d787270c9205641fc90088757085c1d590ab0a7d123e0f383670716123c583859d0e2a12bc2fc448f88f20d9c10b8ba10eca2c0c13186bd075604e4082848e8e9b1f8c57785b906ce1d3432684b68e9b2bbc0f380cf0d4b152435285bd0e3a1ca439886a3116215f43ed85e315ad1af62d1830915c514fe583821704d207647b28b8f018a1fb2247c5a50e9a1512141c5a315924352135caef06ce085c0678a630a921f8c3b2848f0c762c1c097859d0f2e237413583ab07a6092c57e82830e460802247c76509be0d9c10b8ba1160614fc1b48319025e1dba1b4c36717420f4c1ed88dd06d2123c15b453f96061d9426f8367042e033c2dc8a631742152457b8319025e0c24082853f08f21af4499453f896e2c0429f4b03842e42ac12483aa960322dc7b2845915fb303c1004af78eca085c1e983db15eb125415b46bd8d7a14fa578c1d905451f8e3f18aef8ef623f2440c5a308fe11f44408316889f032c22744818b9a2d6c2408932855f28cc15788ae86830bd41a0823d06720504705888095d715241ba82af108d2b962d18ae38df2216a570c5ef08f64354453871a93b3272c440831a90b70bdc4e5823511b908762e5885b06963de457585a5043a276242dc34b06c2168c23f847d10b5024626e896d0216024256dc167191d29be47e8a7f0b5a1894630422985ba23b210ac5d70535))) (q (q (ReplayFast.packedGroup 6 0x72c2f540bb802602ec0f3816e8203124432340bb8cfe23f2054cbdb00aa04040548437018e2bea01ec03d01750fa67f9833487872cec26443ab90fa125c1e18518842f077410b435987a60f144a9810113d10c6e2d585a915290b4e38d86f90db213441c289f310d1085e0e9884283bf0c6c3d587ba8247077c61640c187d23ffc20187ca80f7077430840058026145410f807b069e05bc00280c10246098c3c38a84800b004c03d834f02de2b7c180851500260e2c10f807b069e05bc3e3851700c6081c74684d7000a19a47fd85fd042e1f9439a873b0d3e1a8c1d5854b1e32098c1288ecd188e3abc169827520220d6450244d782de135c27a85fd82de28ea10bc16f042e2fec2fe43ab93060eac44245fd93660eac45945178ef6145227ac90509ea212228ac01300f60d3c0b78ad489eb23141ba81d3032513b6130892e89af05bc485449f89ae036a24dc0a500c1073e0e788a885c723541718c2c884b32d473281551b350d9e44983e7115501ee03d86cd084901ee009807b06ce0302227c44f06f20dd44df444f92ba0dcc4b8442580f60d9c47e441997f210ea17cc4870991082663282f91ca9080e296852b1d550016101800504110e460b78a8486c3155c29e431b93f228b41b889a8858f1e64163837912be2702189c795080e3dbc661430d99fe0a6a184c2730d4a09ba10bc16f040e2b7451b8b0f1365049e53e8a48818305bc483407b824e21d40ec80f920d201ec4d0831280f7049c43a80bf00f6237406084d9042e40bc47e4217824e21d40098391018212d424a830d11fa220c0b788b70635049e09387650026049c05f8217092a032c0158361043e220c1844361824e033405f8217092a023c0448a630b5e254c237434b8b9a282218dc7c7040e3b6a093c1270182004c25a863b095e434c1c5816f0f8e0dda093c0c109b2049c18d8781043e17f453f4127892a04bc09388fd043e244429242f987f2395a060c013018202fc227887516de2d3c1bb89cd16ce1ef45a187c8842f2d3c7a240c186c2085c1a5863b0182124c20c84b1160e004c17c814911491066583859d002617e4830436193420c6c18988fd0b422ae4292434b90ea07641a0c0f905450c5606a80c305c90c261728c2085ef11ac2d7421d8de612b20f0cca91cbe054c6f3406d893e2f4c556401380da16742e7801306c20d2c7bc831504ae0782036c21d00262e447dc821f0c46168417b806d07ae149210ec30911f903fe1fa8f2881d303a419f4013802612bc10e4013869605a400940b78ba2173401084f50849004e05b86cd069602dc00988fd06c22f1c10b88090e8a03fa05bc0b703ce02dc1b0872d11f90c3e79a862d19a502de009834b043a0d845c885fd061e049c05b8341043e156c4818587028a28021a0c36106962e442fe821d08f23ddc2c985a105ee1fb4531855b0792235c4aa8200816f004c1a58b9106c217f41878127025e087423c877b1266276428b8a63079210641a080b7059e093410040b7816e126c5004341972211e44e184ed16d22b6a009c21d0962004a099c0631395004e28a83610e5a04cc2ad851500260d8439681e708d6215c4704133a17e08741a0813310711456426851490af125410045158696145416d89a710ae279c10f846b1325279e7bb826f05ee08fa42bcb9110ae156a4ecc517175e0be417b89d8934f2e4428a834b043a0d8428b8baf05f20bdc4ec801f134e090412c876e934f0d841a5846b0636125444189a6939707dc77f45158696087428a8361062a02dc4e1c2f90826280228ac34b13860bdc18682690a2a270c1a5830d04e611ac2aa8a63092a16ba4e3c3f91d25270e093812f17220d2c10e836106263ee44b5820d0ab6235a276c1050a8906d60da81b709da3f9427b49b9969600c421349b18976332a4cace7d07fa39da46ac8d502aa2bb241ac6d908aa20d2494c40307fa3b3a1f6ce6f197a054c6fa434d83ee14e210ec34b04390b8e8418c48843b0d8410e887505c60fb41a684b691af09c428ac2c9016d08764ca84d9043a14547bb4871925231f23fccc3f11ae1fe210ec21d132a13641b08495062a14562ce8f4e843b265426c84b51362087c4e18361041a265426c8781025e2e4443889b1091a0c3410e89b904e20b6c28a49b98bee0d844dc49c383d211647a749b984820ed24d8c99506c217dc7e649a78b5e298a3fcc7f91881268610f88fc932b213425b499390ca298a438c8dd10e11e063c0849692a7137c21d4939927214b42978ef092733a7c2958ea892533a7c1fe8ea2884332ec2108cc292070804531434d86c20d342fa83b491e73b1476183f91921237e36688fc8f9b1f3446f4425887a1092310c8630b0e3f0423845158a2a150c31083c891df31dc63c83f518e9237e46f8c828a770b3453343bf93420efc29d8a5e91bf31fc1fa8c808f9b1f3420183fd1d611f363e68eb48d7732541fa8c9684031aec10048d788060fe46fb462d87fa3cea303c62d0c0e0fd43134875965a3d94097831a87db17dc1f64865956e21d22d7c5af10ca3f4465245fd892a0f4c2fe485786c2188c10f885717cd22f61ec846a9163078c25e8c26912b1284778487599523be41fe8eee8a2f168428a851710e3272c18a44cb89a2132a432cf9307ea327a431c0d92089216e7b08ef690af147c55c8f76864f) (ReplayFast.packedGroup 6 0xc741388ca905123afc3208ffb0c2e0e8404880af1a621bc428e82250d3914760208e5e87430e8481d404d89b220c4026851d0f420f640ec8f628a3f08b43d4834503fe088428f869d023a16ec38f8fab060e01c228ec34504d2013457483a187423532120c8090f9102ee3e480bb04a6091411e81d90ebe111c424890681770d143e4823d0f2a1ea405d851d1092090441c4849809a210e1ec8526907343043fa81e08a3b0d14223823d096e0dfc11d824d048e430402687f507b222a41a6c0630b5e0d3205dc23d046e1f2440480bb09b21e5441882210006221c28e48318346013240bc06100051e563e4834510121edc3ca4809888e12da2c4cec91dfe162477d42e19d4a3a2477e8eed05c23b8a3e5c60315011f261a287cb0bee1f22400ce9f089a3a923e5c7cb096d1fb63d48f4a8fcb018c0fb83bf1df91f2e1a285f50f932c2447e47c39eca00944f647bd8aa617221d5c36b014e3edc1d581ad147e0f123ddc39d02b118ee31d8cae831b0634708818d1692358a210cc8d08420ff42018f1c873b144c1ce42c38586352226ac5cd09aa2f1a1b4c91f05390cde19a8337049a04241b481308f6f086c2b790ab12dd1eae2e585ed1ea91e662f98f868f2b17dc7c3890686270c4c7f747818aaa30ca3bdc4eb0a022c2c4c342bf94820afa3b2c51b057d1cf62a98c3287e70fcc4bd472d896213d4179822b2192310a38dc3d507ba221a387c55f15ad06667c781988e1b13544344419883211aa383c4ab0e1d18fe2ab8d548b0705944a1442785fa410a1bec1c708f90b6e1e28426835f138409581af12f508a67dd8db482f311f411a8f68812317dc3e181790c7e0b6c1be8229012105862e6823d02c240ac26482f38b3e168c2c142cda05606a20b0c23d06720cec17982cd02c11c063e2847b17a204941d580348de73a3c74883fd11dd1b3659f830c8d7708f419c46a580b608aa097c12f06710ace15982e488a3114485585408d370294001468f88da2462162c6f9058919fe10589151712247a27ac02f05f608dc34744e389ea0a6a051c4e301462002334c20b0432271448f4393a0b20e4a331c55b040119860958e3e870709a401281d9087508a623d8382812308a40488fb48cbf3c342988eac863f0c7c0ac46238c46251a322c8af154e26ba311c8a316f2268a301c27514fd16de7b28025009e1f121e3c457078d00260d280d70b960e2c11e87070012092c7eb81688b5327dc4ad436980b60da2160c2c112c5127e0028700893b0e54528444b8b62127220dc49700c228320bec17d18110e0e5bb84dd0706127a057c0af21cd0e3e68183c485e30d94225427593be0132080c5cd16de11ec489404d8b720bc42d4804d11da0dac39785cb08360f7c1eb88870a92125424585a50a26146c4888159020207640a082e283fb0f5c1ef8b6f110e191448889f6809b07f42d4804d0b7217e4476836b16d609d424a841a84eb13841b587bf0896405c01090590c960e3a0fec1fd0b5213742e585ef1ea623b20fec4af03fa2a1c2a4822d0b7a1c7437185b683fb152417885a911da0dac26e8b6b083612bc11685bd0e3e1a7c1ef83d7110e0014322847b099200d40af823703fa09d40388a2713b917a6038881d140d16a654185a9000a01c4446905513b90c7e02a831e8b6f291c5418a751fa629c22d6c4770c0514ee2cc852486af036434d42bf8b3e0afc4bd40ad87be0f5c3ed4091815a0242114c4dd06ca0d5a026c2290099148e8558523153a40546a6404d85e201341b288ed05360a8c1a281d909eb42ac134404d85e223b41b1829b054642ac026834504d1024626e809112ad0bc64c584f50a9214ec476816f05e213847b885ad0b7a1c7439880cf14f629d45418cf5150d0bc6476816f0352057c2a485ad0b7a1c7c34f856f04ea0bc44ee453b89ea13742f4836b0b6e188c0b79017175a008429d863185ba02c2311c5e909ea0dac1a5816e8bd313d40b78365151e0d2c2cc90170a4a00841188fc5168110261e5840889eb152400285c10e3e3eac038888d16f2262a1ccc2c707320f9c37f43c18bb20a8a00bc1e3097a005a18fc30d063e03141434359919e427457f434b8bee0d2a1a7c3c103cd0c2e1c3866c858b22a41c2871a843f11542f441e783e2205a069c5cb167e0b1202bc63100ad02ee26c902e800b0014258821e800b034c05d834f1062175c2f6800505ea08f419c8fa7025f042434740bb81a602ec0f38013017604bc05d830b01a6079e3bd81e711fd0c2e27a80d3000a172c2f7865f01761dec47f420d80b20562097ca0514762a7c4db866f1595034e10f86cd137a188c069821f10be0012069c21f01a6079c46f40d3800a087c0098661041a087c2468495025e188c2f685cb09be418438a830b0b4a0d6406980a88cc317b406483a2841b188c26f821f069e1b3457288810419191e64c89290d75121e4548f668757121c20e8fb2862f2a8c536413f827e1edc81f420d862e08341d5459387ce3782112ceef1dca1cf43cf421f843e02ec56a421f844a02ec2c9821f11fd164e2c980bb11fd164e2c9862287d309141f48f64859b0b341e1463b976e15c2316c0bf1ec9188e53f80bb0d9a2a122fec6630cc20002165cbf31a390b2611f82c90595145e38683c10a3101f603e8fd90bd114561c4866c89eb02ec54244d78302)) (q (ReplayFast.packedGroup 6 0x9441ac833d0352123c7ba430580e2207445f40d186160e1480a80d1053615c422b845513d10bde07d847085d7221c19a423184362ba205ec5cb0b3217342e980cf04361db403185250012008405e80b1854609941318168801316742e58631016206941c5800904c641ea0dac1b50ac50836053820d1eaa166411887ce841b3e742e78b1306d62614085808b014e0bac10683d50a063edc1e28a6116450bae1b5898501160baa170c45f16710846270812d0421066608f8b7903aa066216fc34516110b3621584b508d50b0e77e88951bd10ade4418062856311142248f36852f13ac2bc82c2851313ac3688754850f0014038427987760e34353809483db07b413c83ff07f631ba13cce73080e31aa07fcf3501fe3cea137c18b1a6109a62ad81e91b31095e1b285cb0be23d42125c2e906ea37ea120c1dd045212c45274229a14e105a113c11f06b5088e1d886f90d5e036a00cc0190c59084e1918352841b089c109803483db265463941e1855240420d9c873093a07545144161908a23e40eb88d880bf017c1064151894a25ea09fcca3194e12ec62840eb81d60fdc2028c6a823307b4002822a81c7038c1824103885a176a078ce4d1bae054c64940eb9cd20ffc63440bb878a3022048c0c50e2d01e66bd8c6f02a23712036cd2d18160fe469540478ab607a472f40078176001c25b85ed0759001e05d8a6300da001c02384b709ea01b417985ed16b212541c38385025604943fa803521020f244a28642808f12dc075805b009e017413485af0e4632ba003c0bb09ea298c03684b705e63dfc5ac8007030e13844bd807903b2099412f87c300a6076c0d381b1013a40ac31e90810cfa04643ba831d1d463b1c6ca8e871a5e3af4023827880f301b425b82f3000e25ec5ac838702c20bcc27a823501220462003c06d096e2d641c382f309ea03c400387c509a601e40298d59099a114a003c4b71efe03c412f826503b2010403682f309ea04fc00385d9054623f2003c46b03b212dc2f684d71efe151c24b87c300a6356406181470b2e1f8c2788d71173e345433c8e5d1c1239640818006827f0bcc03c40f194c604fc07841619ab2051c7a2413f89be124417b40f180da12dc179849701e235642298f4506622d62078c2f309ea01e2075c1c70262221c4dd40bb80da010425b80bb075a18fc2ab85d502c203ac236812e81d70eb42ea855709ea0bcc020849712921a3c01882fd1ab204fc85082711ef607640ed80c71b6d02ee03682f3008202ec07884e101d61f0a078c0bb00da010407890e1009e071c4a540f183b212dc47e80f10baa17642e4826504be0a8a078c2f3092e014c7b280eb81863fcc11440bb808201b425b84f5017603ac24a81b301e20b34380846b069903c627087bf0b8609c413782df052e106419387e481d7138427a82f312f603ac1b5893b0676420419c864b0cfa06ac8508a3f0daa245413440eb89c21cb407840bb808201b417980eb017612540e381b303c2247c31b89ba83c3124c25b826f04d2170c0f0846b0b5e0efc17089cd1eba035c3fa41e18e2a0a645ed41b389ea1a94078c269062a428411440eb859a134c19d83390fee132205dc04100da0bcc27a80f100f30df4111406d896e23f40368a631efe094c03c846b0b5e125412b8f4480f308f425b806d0bda08dc3d5837d00f212341204079847a12dc7bf824704a617b411b80790916090203cc4df07dd01b625b80bb0b92175c125823d096e02ec2e485d500f211ac11d8237008201b40d98495091a0c9c3f282cd00c60a1c0fb83c319563b047788de91df63b6c773803f01d60214158844303862d520d9c4b70b9217542eb82b680db11ac02081b3092a01b416681e10fc60e82036c7e300d902ee020807904a60934123828906ee0dac05d82a3033606a205dc041047a01e4129828906ee11ac24a80ba86ef0dac27082b792763d12144c25308d608f411b81b3038e317c14482cd09a611ec0e386d5021e13244e6859700aa1f5c2ff8b3521b214e42ef8376851311ac05d41b381e20b347a240f188d603c41df8ca71b2e05e60aa8e5c80f312dc11b81b30b92175c03c81790497092c1228af080f3175403c812b024a125401a82b70b0e0eaa03cc0a700f105e611e84b7036617242eb85d506fa05e424a848d09360a24048891e851308f43a282890831126e25b85c90baa10f4144c0550a3905e611e81b306fa08dc28f828902f2086448f887f012105e611e8865046e09cc167817910fe122c24d4179812205e228fc47b04470244111428980da0efc65381551b2d06ce11e82370082094c12682470f0e0a2426f84950aea161c28f87f50f0e0a8c14e843b0c722ee437a81b309920ddc4e683bf0412196c5cd4575846e08f412682470f0e0a2424a84df087a147e02a887f0a3b02440984289848e094c11b84df05120fbe34d8816851308f412682470f0e0df411b828881e340047e490d907de03c443686fc87df216c65343a19caa0fbc72d406d80da3972144c3db0916024401a425786662d62120c66d0a32307205dc5af0fc902be22a857481230bf47c8404d91b2077447c4041868a09043e487950f5202ec1bf8781009a147c04881d9165a095c69880fb1fc2397c2c480410f3e07da048c34501761e543d487c906fe090426c87b70f02013428f8ea70442) (ReplayFast.packedGroup 6 0x3a8c00680251d3a40ac24c8e9f03b21654691403980723a9c011808b002231f4006825f0f4207641328e831b0a348c74c808101c2063c36582771d36187c2148e9f1d4a2004754806b0376308a01cc0232056126431581c90116004463e800d0a8e1ea401280391d3e3a744008ea307ee1c4c3638f7b0ce2044449c8550807303bc8158499001a009474f8e9d1d4a20041fb870b09fe3d7a011c01118fa003401190dd1d4a361400680251d3a012470a8189171a2cb40ec8f651d06348c00f80e104f23a8401c8ea704ca3a6436582771d36187c0e68145028e1c1c74f8801078e01ac2c782ad1d5100e674e8b8d0072051c0a480d705e61b2201cc04909323a7c40083b907ee0f3c3894023802231f4006906a8023004403981551b0a0f3408480e71d3e008c70a8039007a125474e8b990772001409880551a46062c0ad403d839a061c06a8ea503760424073803d066a052201ece9b1c2a20040328b8d095641bc046403980e6200474f81551b0a0f3408480e7028e126424a8e9d173200fc4ce8712804701cc4008ea5037605546c283cd0212039c0e48bbd1a46287c81584991d3e00e40118ea101563e3485c4023810240ac24c81c900ca003424a80ab1d3a1c4c360901f2072409435b82a512363a8a008c0731d4a06ec0aa8d85079a039c032800d171a16840088d23010200f418e833105f6125474e80ab1d3e200402e80231c2a06f446781c920563f7c48d84990b2a3a8a011cea50376039c0c5802280bb035415287f3204a126480f871280473a6c01c8ea500ca008c04a8e97107a017204ac0810cca3aa404a82b9204d02ae24a8b96807b0044691807302aa36141e690d309323a7c40082b7004700f41dc827b07d500462d080731d4a06ec0aa8d85079a04240738065001a015400881cd0392385401190d301c602ac31b8ae9092a2e6453140e390023a7c24c80831d36035402a8089030e02340fc8035076e038c1f5901f204a0aac74c828d0501038e4388b99086643aa046c0831d2e20f459440238392385404181cd1d36035402a80891d4a06ec084831d05f60bd44438131076e061c24a80231d2e20f402e8e9f10022e64304405d86aa020c13f8355010605c40df86512185008e5a682808023015404485a1079a2e3411687f306620bec17584991d362ef41db8e9f1002385424a808317320fac80f89d1204a3a5c15c86651d51003602e8ea31d4a003427f8e3a801b3a9474f800d1a4638ec040806b00ba3a8c22280e301ba008c008805d1d4611140468c7d01f23a641538e9703f61b7481c86bf0d0a3a0a046c05d1d46111407180dd01ea01cc02e8ea30186407c1e681551b0a1fd424c870b007b125474e40119d5201ac01e80111d3238ec07c8c7d00ba3a8c22280e301ba158404680f58dbe1192046c0e30186407c1f88773093237340aa8230807b38ec040805d1d46111407180dd0047008c373401180ba1604751400d9d3e3a9402e8ea301ea3a6400680110b023aa2008c0f318fa01747518ea501c600f40088e9c807b111401f874280233a8471d81bb01ea3a640798c7d00ba3a8c06380c5007a3a5c1538667002100f602c8ea101ea03cc63e805d1d46023401e82910dee046201ecc7d007a3a0a046c05d1d46031c06286171fe2199c471400d801a187433b808c801b0174751844501c603740068464811b038c02e8ea3088a0702006ce3b01e601ac02e8ea3088a038c06e86df0db6407c04680230b1e00341e68e1507d61264815408d81ea3a6406382ad054e3aa474b808d084600cc332408d81e631f402e8ea30862023474e41fb81c6017475181c181ba1192071c05d1d4621c474f80f901e601ac1fa83fb1d32348c71d8e9d1d4e02040e0861f01c63aa415680231d49038e7528e3b0376038a0e0c6bf04be3a0a071c0f31a46020471d80f91d320174751844300d6037406380c5171a097c74180430d7e187c0b681c1054e3a6c74b85710e66122c29a405d81f631f403280f71a4600e40408e3b01fa3a6406180bf171a0f340aa822d1b0a1fd408484991d3e200475281bb05a60a4c30b861b1fe20704071871307d63a6c74b8e9d076e1c1c0fd805d00690b4e07d8c7d1c7605546c282b7892a2e62118c7f51b0908b671d8c7d079a05541d98d848097154c025420780c63bfa08dc6251039034610d8274809717343a0850f07ba1c6c2d284890e421caa013c21b108602f401383630e29009e0028559019e08b456c80bd05a63d3404b811b153e012c2f3802707ce0c5c508892b1192275a013c22d04621564067851b05a6086c05e8f4d09b6012c2f38207012e2a7c56c850d060a16d42a385330e0a1c247d58683004d012e2ac82310a36001405e82d31e9a144406784db0a26168410d82b701a20b241a98ae117b637cc14c80a10705009e0028ef11e423a54133825104c60d4c0258cc71d6e3b5418e82a902a6009c6a384a6860b156411680cf060a081c0318e78860b156400282d301a20d4c72b40d1843608c428d80bd1e9a033c26d90470a260b140688f6285a715641698097096d0b4e05e8714845b02f411680970e2908b6118851b0a22144c2d085590436083406780bd0346137c38a84b7175a05bc11682d317b60346336829901a108b62a380050b821c74398816f023a08b418285e909be00142f1836f066e)))) (q (q (q (ReplayFast.packedGroup 6 0x8d43e5412b8282405419e4091815a12c42ad80ad14c6024401180ad096204e2048c0910046003c23e809708f208d41208b130256017c25780ad175e1c5428c8b3f13b60a6c219886507522042095c0ad00be11e42b181ed175e1aa40da85188123025c02f8023095e02b423c818d12f6125c2e88a63175e09ec095801f012241bc186418d804602b4258805f031a04e60f48138831b145c5d74139812e11e42e88459092e014c120412b815a017c5d7851700be2ebc01180ad012e11e44bd82010482007c13d40e781ce0cfa011ca01092a02b42588097027204ac01185cd0ba2063400e853f063d06362cc824102d21164196854103d1008e0958141012e11e40c684df0fba0854011418d831a0c7a095c139095e025c056812b048206e40de8fb708d6240a0e2c16920ae00820dec097048202b402f81bd014e071416d860714c506f62708097037a06b20dcc12b09c2050c0a080ad00be11e42e689f70902131c0d48c17177a06d659f89da8273025c09c812b048209fc1318141027204ac23c8097048209fc82b832d040e2dac05684b100be0a8c02e81b90a0e189c31786012032008423086050ac606d422682b516621102140c6f311de100c4e3427f8282025c5b580ad0962017c23c816903731d342ad4139815a12c409c81b90f96085626f853e83730504011413989a61f72056c05f012e02f45d785110372086c5b5821502821f6c05685270272015413186ce8273017c05e8baf0436025c5b58215028202b428887db027212bc15f851308f236ec2588af31062125c3e285d502b208c40ec82df05b211ac060421580be11e405e8dbb043608544188af309622a1210ac05f017a12bc04b821b037212c423c8493092a176c2938251068a098c19e85f9042a0e1483741b980be02f45d78513012e11e410d81b907be09fc24b805502b109fe25885d509be03d454241b980be11e405e8dbb175e144404b821b16d61f6c2578141084e0904258827f049a149c4248843092a049c23581b884ff086c271427b8a32079c0c6c01d0d99017e2d0805f0f9e063213cc18b116909de0f4822484df09b41928272831b29fc02f82fd05f60bd42d0847909be411c02d800f006a04c42418997083a09ba02fc05f05f60bf40c68089006a0f4c2ce80ad14fd0636257805f092a12440c6847d16ba221a0c6c2fb05fa017c4868097092a12440d884b108f20ebc0ac821b08d609dc093818d111909de17a82e704ed017e17d809700bd016e04b8479014a08d402d8158826707a42ad813284ef1ea430185c103fe421c4a7426f85fa3f1c7da424183b20d047b24233806a1cbc098423194ae24ac4eb8a5d044e2212116cad5150a08344834229818a42ea10fc45f112d085e54c89e506e6286a109c9ff0b5a25420fbc20104c616ba0c4c56513e9061e1be80a8828b085c1af883e8097051402584eb156205948498b270dd615ec57341458096051414b8ad5104a28c426a88fc809705140c4837306f20a5c27581f708be0a2428086fb1f561bac849804b0026061c0388565023a015a104c11d00d9012e51d87e112ea288c025897c83ef06241b98379052e13ac2d885dd04121cd42f08a0f130229a42b481f6841305147d582090aca41dc108c11d03fe068a104c18906e608220c4c4eb0b6241e439a87391f561a7c34386ad08962c3422f81890413082400289208413004c0384189a11e06242b24145904a08240c38a171a720512104c297150905161048145148a376439c86871a1505160a28a828413222c0a2887a840f1dfc10841fd800a0d4a0fdc349000a07e62588006828b117c3bd40eb81d605120e6c1dd0451070606b81c080db1b5c036405180a20fa20e4c25b09d9070606c873e837f1154839419b823e32120a6ca63130205341a48559096229ac7c38c570bae111c3cc819b0436033c3cd852302b20a6c42187e507be07f467d419b9196296c1208a0e829b29ac534814d13a905f63d485c082e341dc07b8564829b15245b98ad101ef07fc08e8805106103d610d802704e9038e2a98be281bf3dfc10340bb8bae1754159406f85c60cac212406d89be1b12006c00d00da1b543e2842b20cd01b603684b501ea1e3c1c8406d801a1344529806d0b46131c1cf87c480db00345c08a5301ea1b5403682c5085e01ba036c6d514a6173405d400d8daa053400685ef0bd62e042e680df14a601b416280bb065e155423640df829a0034287828313ed0036006806d88f617bc2f580f5114e4352006c5ef029a1b642b586f91702419c454878f030e298c406822301ee03ec0b880dd063a12d400285eb0a5203d423d84af092a27dc0718213065e082400688f300da27341548081037608cc3618675089a40e406f8ca082e303f4833415b8a9622aa0a6c83520cd03d64ac9067029a13440ad80c30c2603d4265415b829a2e041c0414d86fe17bc06c80d720ce1cfc10f41459cee39bc1fc8c7282332ba413a40f988f613243e28c53178503d60be885081c7172c2f5814d0b4903863708d9881a3388c1378e5e8157144429240959272139a046c8a1205501ae86885ea80cb0834068405d80aa042c0cd813080930dcc3f6403f9d723cec2988f2e807b3aec2978f30807312e47ab4023800a04c2008ce3b001a004463e80231b9a053c8358d848047004463e80230072) (ReplayFast.packedGroup 6 0x1e6041808500f2285432b904d00fb0d743e0407980821f7a02fc837096a208202bc837008212d402f80570106001403e87690ece01e461d407d80ae1daa03cc77103ba1daa02fc05f00ae1de202fc0570b9600142f6805f128a01e45ac8bb700fa01fc1c786c908f62f7a03fc38700fe036c04180850da6385c079832b118d01e62f6805700fa01e4040808516b22edc0e583890692349202fc0570bda020c043808500be01f470c405f80ae017c03cc5ed0b96067c0d085da80bf17b40438081010a01f469340578ff6083441440418082011e25a88368083011c0208837000a204c02f8087010601e479e84c1010212c4405895906fe015c3ab40798dda1bbc35586930ada34e4417807909621ed203cc47709ca3ea43d8405f810e12c43c482e10f05016e350856c808f0104411880f09621ffc23b8083010e001426180710dde1a4c2b689f48083011c020883680af06643ce4041800a01043b484d50f650106020882100ae15b4349873b096220ec3d28791100d015e2fa84b100ad01062e6807f0081015e3c9878905e2012c3a4404189620102023c04700ae134c7b8877680af001402b876709aa1e1202bc5f105e2015c3a384d50ea5015e2e6808309a62f1c3b48051947a066a023c00501060204411807110d61d6c1bf81970f4500b63ea87e7001a1f62015c18900e1007601584e1012e06ac00e8009008e00b41c5404780ae00b6023802b012e11e40d7812d024a00b402882dd00bd01465b28104805b12bc270849500561e5c02d846b012e11e40d78051024a12c45b2802d00f22444481407996ca125403c8a63095e138424a802b0f2e016c235809708f206bc02884b1005a080203cc047025a04942588479012e00ac0d78009073a148401a82ff1c1600b202fc009012e11e45d782ff03de282a02dc0a7083219aa02bc495095e025c270802b08f206bc028812d023a12c400e800903fa05bc3e38ed7193a015c1fc8ed880af28445368a5d1306092c49540519eca03cc0d640478056002423c85cd043a00844cb89b8805b153c2ad402b801218ac50040299eca03cc0d84023859601e200ec4b1001f00242e58097001e05bc2f887150c06086c004800f02de172c04b8a18801f08b423c800f0be2007406985cb012e17c438a802301360b74525402388f20b7414e8927189500760078009003a0b742e580970be21c54257800508f2034c3f881c90ade08c41f0830d053e2ad412e8200803b172c04b800f0be21c5425787f109ae049c23583b519f6388401482791a5d003e257800903fa0b64014800903fa12bc16c8023003a022c00285cb08f2137c1be802b026200d41d78af3001e07c459f83a513b500ae3158479022e402c601401d895e007402d8028804712bc16c800903fa432c011802b095e0854014402b804612bc16c800903fa11e411a8028804700240fe80050b96025c011802b0b42026404b8005095e00240fe80230056432c16c8e091ae200b40ec8047023e160c48e404783fa216443b88671e8a0dc408984131ca500b617384f1109e216443b886706e20c0c72981ff0e66276a011c02d0112008c2788760805711e460184af05b200240fe802b00a2011c02b891102122802028c2d903fa00a2015c5cb06322b52014c46b024e396a011c02b005208ca004c009015a12c402f8479004601640288093069e25ec1a2837f0ab60252028c023001202b4258805f08f2014412e809100a2002425880ad00460974046805909c2017c056800900a2097404b872f0cd2096c1e28fb701620164270805f0012025c3978669078a3edc257846a81230d3c046c1e901210146046805081630804521408d815a008c258855a80a3016400480ad08f2138402f805103e2008c1a78baf182e3edc24284b1012e126404680e70f522a02046c1d9149a09140d68335011a40a204ac277026501660118009015a12c402f847900b202c45d781f103ce0d3c60b80e9000a0ef41be87c502562cb40ec825f149a091406280c702fe15c42788095111504ae24c855b03d2039e72f8ca91dde3bd40738ee481d3016423c805f015a002401184b101620d3c2578baf03e2305c12d849904aa09740f488111cf631cc7378e7701d23942058c4af00a2096c12e856301221ea416c40518b9601440b440598046004c02c80938b9e0b7a02cc009015a017c23c8baf069e0ef402c4091979a096c22c405988f2125c2ea82de8047002410c88330046016426f805f12d612bc5ae4059815a29fa011c00908f217446258023005a00c402c81690486002423c85d11896008c016803100b205a412e90c480b3097c122876e804711e40118599018e2cb40b48059065a12b202cc25d0a81008e2cc901317c220cc5008333038a097c2a0400980460024258800f0c062a12004c491012e002402c82a303b21b9202cc09716d602b405881d9074a01642ed816901260ca401040598122016402f84790b9e04dc0a0805f0b9e402c5d740b1801202444ed82bb08a1002601180ad012e11e409585d1092e02c418e81390b960e9401081a502ce002209cc39505ba0a6c15190ab03b218042b3860503c20aa48208f728257024404b8023015a12c45b5812b05361f2c02f8baf0a6e11e40078235026e098c213412b812e2dac048805f175e14dc23c8619015a12c4011812b12d6)) (q (ReplayFast.packedGroup 6 0x7fc10d812c80fb014400282750a9201c408880f712d101460b788fd002604dc046811900a201f400980790c8a3e8c04e871f1f56188a04ed097002a3e8c38f865909be11ec264815f033622b2046c0510b72007425b4051811a014426e85f7023202a408e809d05ba02e4431846f0a1502a62a480a900fa2b444fe40518bee0d8c0288f55014e265c7f58b211b460562054c11915ad02362a4807d115a053403e88ad06c604d41a5801509b62eb4305854912ca05944738b5f04ce2d4203ec013129d01de0bd80e880eb16bc03c4067875a0d242e785b303f100ae2a58078802b2ac447a8015041a29d200ac079002a06245598189002a00ac10d88f6805701f40c480150056227c51281d3000a29dc26c837d07b2068c57480a917b6009c0ec85090181005644f818d023e00ac27e81d10326074c43786b1166616fc553905520a20aac38f871d0e4e0bb417786590dc61924033815d02ae0c4403a8077038606440b9864f0ca619448038015030a023409e83e306f613cc251419380fa288a0c6c005113e01f4491802b09fa06244a181d10b7e1ca4351818d0c522af445c85ef01ea24f20c6c005122d062625a802a8223152459781a2805701f4511802b000a044442581d7122e062455e8a5508e6117c4a185ed127a06341b88f87121d0636002884b03ae18420c4c111000a212c48b802b127a075c1b98193127e033c45c41118056227c0eb8111157a295422f84730312141437d8fab0bda06347c38b79133d063683689ea83132acc4f888f714ee082422f81d70aca306c3484111919227ba015caa5000a01c403e89f5144222644648abd00fa28840028071113227d44b38999023e00ac34688f10e5205f45398aab0bda009a03ec8f5031a0014088809b125a062455d818d0136180c0ff8119157a169c03e41118222062455d8119157a1ea4002893d13d6226c08f8ad0831b2aa40c48abb050e04443d48119157a065c5b981ff0c062b4408e8195034606320cbc19503122aec08c8abd052e27820cac0790222062455d817d0e4e1a1c004821f1081062608885f51f0e2ac2088c111157606540c48549032e01b408e82871822267a0cbc60303fe00144968c2b131106560c480050a92230407b88b8831306244cd418d852e2a2a0c4c549000a24f40a6889a822312d4258818902222af43a8818d1ba2266a0c6c079027634e41a88dd10b262aba0c4c079000a24c44c78a890146223a088c00502220624487813b0ce6245a0c4c1110312047c42a868910c1062627585b100f2063442a813b1f321a2c37184a907ce06220c6c2d51a161bec7d5856512c104460028071113226641748b790d161a5408889f4831334e444e418781f613ea0bbc7a902fa1a04206416787fa01e20a0c3ff00f104ce202807882571c3c567412387f201e2088c5b106f23e5a044c5cf03f501e64728079148e05dc531407994d2044453188e5050e01e45318a47013602240b740f7985603dc608411191ca298c5348111010e2602088c00500e215246158c110422291a083c12314b20442051cb7917e2087a050c0a3045502660ff8098807f0974037400d876217bc08386f9001a088c45480a113a6121a01ec03d007d04660a085f101ea0504476825702560dfc08c81ff0265046600286350232137c41883d9030d050647e83630be2172c38a837f028105362e0871f1f562de20a0c005026d04e62dc855a826f180c0ff894f180a26b209ac5490c0607fc61589ac8133026445d4133800a04b60388c05118504ae2f882f10b7200343f884b6816f02dc3c641279bf2330a088cd9f184a101c6d040e996e20be201ec03d0a5a14ac75a40e78b960d2425a800681b721243b28118816f080c32f40ab87ae02aa058c02305c607b420383fb181a3092056c23d20560cf204dc4db017a2eb204cd077119900b60168bfc812b00b409a4093805a2f02048c02d0bf50236016827c802b00b400a4089863a0532043c009096d021677286bd1ddd020e0638f5b016d020627484ef132101fe0888cae80fb15242de871f1f5641dc4f740798bde03d202fc2751b721e9c08c405b8956376a02bc26f0b490146053896c808f2e8c02e81a8805b011c01685c10a9200b2023c00500e21c7c34f856d0f81010630a909a805b20dc02b8087005a001402384b100821d643ad87490eae3cf437786930ada1d2a020c047000a00b4020807100a2203c3ea8a150cae413402f40518082011c41b84b10106020402887d90fa2139423b81d5097d01460288047106e12c40418087010201e402d87fe80f328540eb865d0d66374a02fc56d0f71014641b805100ae1d8c02087e7005a20640418087010212c4405805b88ee01e2028c051005a20dc041808700be203c02d86571f2a131425887fe80b7014402f805b00821f64041808103a6065203cc1d30dd1017e016805f0106021c40984c5095e201a02fc6ef0d260104041808500fa1f7a02dc0570eb9014602b875d008200b441b8083010e020403c88190fce075c37484770962202a016c05f107600b400689f5106e17b4028802d00821eb450a86591111014601680570e9500b602b805f005a01443b180050e9215b434f800d0eb620dc2f6888880a30014038805b000a047c038402d8972015c0208083005a1d3c00280510ef9017e02b805f0eba) (ReplayFast.packedGroup 6 0x1bd414f403784b6097412187a90a860c3c18d80930bbe00fa00fc05100be137c00180590a16428a001c01b0436003412e805f00a2016485182430432082c2348467000624dc60c809d1056150c111850d222a02c405680bc800701443d490a300be00141be825d04b601e40ff817d0e4a19ec38f8fab09be0c6c02b887f110e0b14049801f000603e4135811d002a0c1c2778934803f096c121805102fa1c743d484df01b61254215803f098e085c7358014801b017c02880590f52006c10d90a3043216e400f8bcd001a11a46078e5f1eca0a5403e8ca90f1612540aa8268801b007c00d821b00a21ea402f805900f200343cf8eef10ca12541b381d901c10036028801b000a017c1be84df0872247c00f87a900b2086c851823d1f7600341b780650fda15742a1401f803e006c10d8138803f014400d8219000a017c1be84df006e10e444380590436428c105801f027a19fc12383391f760034815836f00ed00de00d820b0432017c02880590436007c09e824704be05a412c90a3000a0df42dc85090d52303c2ad828f1056278c1b48887058a01b46a6401f848e014402f8637025d006e26f805d00a205f4392867b0e3e1bac3d4805f00b201e42dc801f00ae011c00d803707b60294043843d0876116c23484110ab60214030807320d616dc0bb8235002a060c1b383b908ea161406883d10986093c35c8163012213e2030c3db00a2018408e8152810b017c78f840f1cde34d41b3807303160fb48158e2880af411c40184390812209a023c05100ba007c26f80470f5216e40438057010a156c05580c11282116438a828b0532106c28583cb0b72156c028817d0e4a19ec3d4807908b60b14207812b1b5a055474040c18b72017400f855b00ae014404384df008e09b45da8f64815716e402e801f0ab601440438047058206fc2b8409380be001407640858b72007c02e855b092a137c40a8057000a017c098810b0212123402e849500a20df444385b9010e137c3d4805900f2036c22c826d04020b4416b82c5039e0f0c1b78913002a183428680ab1435015e02885b9010e001402f837d003e01743d48079046e08ec01a808500ae1254084810b044a093c19481cf0cc5021602e813880af014411b813d0796007c02e817d0e4a19ec3d4805f00b201e402b807303b2093c2058e5f1a6236640c7836680af0214002805f06fa014411b887f003e01743d484590a32015a042c05f00a2016400f804700ba1ea403c85b91282093412481691dde021421a8367092a1b84134401f80ba014402f80051056024c00f837d110d007e028809305fa16840be805d09be20ac11e87250c1e1ea42dc801f07b60294043843b087a151422d82c50aba1bd42c582d106d1024e028805d105616e406080a5010e137c1ed843d08d2007c028823d00be024c5ed806108f60d6486a40c180a216e4043800500be0df402e80db047a05f438e80590182041408080150306003405880770b1a085c73580ec818301442dc8087000a017c02e80db008e08f402c800d00da02b403b82170b560304076c9c9115d030602380510b72021c02f847f001a016406d805d047a01b40568077042e05f438e8e6b017b435400a407782fa1c743d48065035200547358a9680db00bc02f80db00a208f426f8357222a151428680b1002a01dc087850b0e1a10ac09e406580be036c157404780ca173c02383d307b601442bb805d0916244c286823d110e175c02f80590b72021c326806d205606a400a80b1952e02ae0be871d000a16ac735821280df389478b84bb1e2101b60288577008e0f6c1e98887092a175c2e780650916090430c823d0f521aec19e836f202a0a6c131806e80cb137c02f805100b2011c2eb812d0b9e01743d480790b721254245855b00ca021c08c864d181e01b41d282a10dea04ac187406d8626041c0f687a9063a017c26382b100de02c40aa817f065a333c63d8c8718ba03bc40d406587b63d92023c05100ca08f429485d7025a173c04980ab024201b42eb85cf00f2137c02f8005181e071c023843703ee0a0421087cd01822f7c32381bb087e00b2055c051047a167c2d185450b52115460784708127137c835847d0f8a07645ed406580ba0194036c05100be0164851406580a2175c2e787a900f216e432680630256156c60780fe80bb014418e805f00b201e426f80050b72033c07a83d9017a01b405588490bae12dc246812d181e1f0c5d18f85018216bc0fb82810c8e108402a805d01da09447ba86c90f9a1fe421f82a903c23f74049405f80be019402887a9000a01c447e811b13f9055e23d801480bf019402887a9000a017c1ec81ff041e088409e811d17ba01c20a9c7a9000a27f440e807080cb29fc03288ec82a300140a840db80a205f438f8fab02a6001446980db11f9026600280990c05054e028815300121f220a9c3450f6d012684d857d0091054646980db82e201c202fc05f04ea18d45b780da829b1f1400a414782a2169209ec4df208e000a09bc4c7002904d60d4801482530c742278128825b1d143014047892a011a08fc02f12e5010602087ee823301e44328c0f096d04467718edf0976387207bc9cf04da122c24f40e982b601e205cc7e913e902a66f58e6302a632ca04ec32508d902363fa814708fe125a03ec08500f1014603e800500a2))) (q (q (ReplayFast.packedGroup 6 0x37c006414581c2051205dc0e101750136070804c82e718ec006417181c214520b7c7bd001905ae07088da82cb038418a416381c2077a0b0c0e1058d05761b0800c82b70384227415981c220420a9c0e10fc505467c3800c827f0384850413d81c2105209cc0e1074504de07086fe826303845b3412f81c24362096cf7f001904ae0708718824717b400641218be6003208fc0e110a5046e0708a288233038443c411781c21eba088c0e11439043e070838a821b0384172410b81c225e2084c5c70019041e2e4800c820b03844bb410181c228ca07fc0e1147103762e1800c81331714006409581c2217203cca9909d22a42021c0430409013e00683490c560262019c0e1145d00ae72d802b194a05546ca849500e900ae01580331b2a013c4a08ec703b234bc83580dd1bc61254770804501fe094c12f80111d0e3bac0f188b1055212f41dc8079012a08ba07fc02b0066365424a8ee11df201b4775402b80120034070902b01fe396c5e484b50032076486f81fb034e156439e81b300563be207fc0090fea030c83540f9801a00fc2a385c7008e1ff40918e5481ef003403080471ced03d6259800c81e70d2400640e1801a0d4407040f18bfa153403683a708c5038600685f51612038447e40ef801a07045ac40ed9a360032075c5590019027604480eb010a0272075c0eb198502460488179194d03ae65f84bb18a903a62e88169179207640ed80fb0831038e27784e9112103866e8800c81b700248698ddb092d0366099806d198102f605e807700e6021465b40bd817a32f40438cc481a33cbc0918cce813b027462c40c1818201dc0398cba818333340998f22817b01f40b38f1e81733b9c77d80871de1015602a8110816b009c65080ab804e02ac77740b181c60032056ca9b134a13ac4da40ab80ee3baa02ac13f02460152052c5570019028e03084ef024d025e2d885e509de04d2020c655008213bc0af81348123365c3fa89cc8027055c0094021804204fc0b380559dda387c25d8ee8806f2a6c2778a34804f009c0a080851949009e0488ca8803f021c03e8ca0803b3b5c0918ed8801312c400f84b100122bcc01b40098962009c10d8a010012025c0514009892601541ec83df001218ac1d980c3000a3dd400e8ba480ab2be40048b4f021214ec7f1891100aa1eec051c4b1004d027666484bb199900262588009004d00860108ef2813736946d584bb1acd026602d8014812736640498d911b2605040428c1f03b63652049c06d1b25022666889b118b901fe03f8e731cfa0504637407f80fe059c0428c7280ff31ac03b8e7680cf01dc042881e807712d40064035804a096c1ef894103b20314532829d1b0500ce6f1814f1cb5008677b84bb1c41000e03f84b5117a01fc00184b500be00841a18066804301fc02f808909c2151c00181db0642008406c80c701ae115429e8105094a047c69c8b1305ca00d2010c07f00be0224270800303b612d41908021020a129408f8433006611c4167803b018a0d9458980358962052c25a838916b229e43e980f10afe01347334033820a05d40d3402180fe017c04480930a8e000c0ed84b5064214f42a080330132161c01080350b4902661e9846a806b138401a8117021a047c21981a6806700cc0fa81f303d62f840b580b48127000c19085471b9e21fa02fc05f00fe151c5d3807f096a1f8a02fc05f03b604d401c80990126050473884bb1c1d024e62684bb18d9017e03f84b50b0e017c049409998e2050473a409380fe12d42c38633059a004a044c07f096a0f6c235407f803e000c06780268043172c1cf83930041004e02b81368007004c00188bd03d1004e00980030642151c015846b07b226ac04487108027000c1908547063a00ac2c3846b07b22b04002894d091612542588a9b03b6052c09d82d509ee03a40498ad300fe17b43d5801301ed024e002894d15360ba456084eb12fe34141ba8351145d000e25a802b000502460b38ef880f30f9403c408787ea01e2042c3fb00f1020e22e807880fb100c03c4077880e01e2039c40100f101b61fb807880cb117c03c406187ce01e202fc4b90301017625c8182802b132400a4059899e005202bc4d3002901462e680148097137c819404981e6020a023c5c71cad00fe0758078803741ac24b40138b9607d4164400f817201c2006c287001e004c0068047007e0dcc00d87eb0091000e0018ad88093000c45a4047800628ea01fc0031409004e0018ade801b000c013800d1596000c01b809b15a90036001801b140a004c27e800c8027000c1168003001e009c5028adf116a00fc565804b153e00244db80790026028c038403f804e134c2e68bac804f000c483400f8006007c0078acb0bde241c0138a84801f000c483800f072d00de0018a84803f000c56a401b800608b2006c0031596005445a8005044e01c2001c0db02de00340be871f1f56000c0a8400d81b6003403c805f000600141b6801b0c9a000c561805f01b60584239401b81b605f439486a30006240446c804911a100360be871f1f560264001c003124a180a001c05f00a2016400d821b2146007c2f785d7043200141be84df000610e4443820b10fe003412e825504b6090c03c82010626125401b8047098e005401f8c190a1a02c201fc25b0f52036c18d8093007e13bc10b4047874a) (ReplayFast.packedGroup 6 0x32c2020c07f0596019c171403d801200c4007810f006e00940ec8033008a03140638573007a02dc00f80411e2602147854041953613f427580ad140619bc07f402b8062003c0878495000e00dc00d803303b2011406280c70ae600f405b802a807b04dc032803c801f003c01d8162801f00ec0048a93001e00ec4fa810f000a2b3403880310082011c08e814d01b23c1478b806d1e15011e3f4856502be1a2c3988096808312440018f0d1e2e036425080011bd9003e143803b1f5a27d40878031159a16c402380410092015c00740498b6211dc06c86b51e2e3c4c2f280850b221cda007cacd060200c44fa810f026a00040af800f0736423c349873b0bc6053c2bf8dec808f041434c8b6d026a107c34b4001809e000201ac035000101161278000806f0984000403384b60002018c109000100be04c8000805b00b40428077184900b661681671b4100ae00f8021804201cc0368f0880433c0c0428f00803f3ab46998e8b11623b2a00ec01d003e01cc03e8cb4803f32c40998f14803b3c0c65680771e0d005e04281411999004604e80111e720504796400d81e60002003c001021202f40234001802e04b40758007002e0004002800901cd001e00380170076172c045808f017e0334238801f0916002400e800c803f03b400b40078012001c045808f003201540094007802e00ec09185cb000200140a88006802f00ec00b8001047a029400f846d0d75007e0008017047a029400f878b02d2008409f802a8043000400280c902860082015cd4f0001007e00b8027003e116c07d8471019a0004002800901d2001a00fc0170012007a013c805048a02c200fc001000a006400f80218f02001a00bc009002d007e2cd85d102d201243e1401d8002001400c8006802f005c00e801f00ca00ac2358587045202bc45e84df011a0b0c0108027025e157c0ba402781d60d1a010ce571cba12846de401f802e018c08a80eb01be3bc40a0808500da32ac01581db1dcd00765498aa1153604440ee80650abe00ac11480af1cc1005e00b8001000a007454c882d00c22f14003401d802e0004002801d003e001c5e580d900f1007e05f80c90196033400c88031762028a00ec001000a014409a808b000d005e54d8ac100662b4c0e689fa802302740b380771e563ccc25d8e2a801b008402c40018012000486f803b0022000400490d10296052406180d70b0e00c40159013003e037400687bf02b10056081846a80230004008812101ea437c0a4814b005e03540b288fd02de08fc07582708023000400490df0022016c0a490d1029600c408980d70b0e404c01580750b4a146c026800c80230004315805b020e175400a88fb02d604b40ee8e5d09d22422000c00101d600ec00b850f0a4222f400080eb002e004405882450169005e0008011043603ac01d8017005a007c114801c803f009c015801f015605e2016c0170002004410d80eb018a02cc07e80b4802f00ec008800101d604b459681d901f63f847e1804b0056029c00b817280230004075880518ae004200ec0fd016500462938949061208fc06280248003002402f85dd0076007400887a103b605340008e5d09de020408883750c42394a000c009003a00443d0805f0076076c0a681d9000233dc6a18de5031e038c014c58707e50006004805f0bba00ec00e801103b61e840a68029029e024c6cb8253030e000401b862102b500460158011002e3bbc0398068802f02140438de71cbe3b940a78495012500460158029003a076402f85dd04a6099412f801101ca01140348083005a392c72a8d151c66009400b8fe11cc1020e0ec8ddf19ee37546e58025002e3f846f4402d8056110c0ec814f005a3b0c6958d911d0a005c8358fe1017100b60db8495004a362c6c080011fc23f0c852802c80d3378476e8e57092a053c6c9404580d2021c6f08e571a5a3b140db80450552020c0b6401d9e8a125403a800900523d1424a805f0bba00ec2c382290c4202bc00e85390bbe024202fc03b0176017c050809f0055028600480651521017e05d80a100c204b42a3805f0076378409d80f703ba268a05dc0a100be00ec56681dd0176018472b40bb80122a62053cacd08d6019401540a180be00a40048a9b005200ec56089ab03ba04ec6de405f80be0024088409f807608a42c38123005205c202fc10b005200ec09d810102463784030811b0056161c1148170805329fc05281070bae175401d805f0052029c04f866b092a06c204fc0a500be00ec014812d04523e0c0ae4029814a041c2eb85d5000a027c11480fd01a2198411582730f4200a204fc0a518c6027c7b280a1021a04ac15e8542813f02940838c630bae1754062809f092a00a405d80a1814a001413882730472028207ec0fd0219017e0be80650076029401581531cbe395c02f806d1ca9057605281070baa2d7458984a502b905f601d8ac282f70194475411582f62b32000c1d90002097c13282531b02362c08a8010803b007464e417b8abe2b1a08dc065023505e676e8025194105ce7768ef10bbe3b620add0a5002104a609c80d702e50386070815b131900362a3812902ce003206cc4e509de2b32068c0a51b9d011e02380d901a1011e65c8f2502823c6a006c047001904a63fe800c81c3038409440e781ce00320bbc0e1073105d607081b281bf)) (q (ReplayFast.packedGroup 4 0x1c22d8009000204440b0807a8003001c000803103b61e840a681d9001e13f4272800503ba07540148010800b39d473f806d1cd9000600380090062003c0878005092a124400182e3000218ac01c809b00de02240b0815509ca39fa002c009000e03e400784fd021e07740ea8111000a0044270800b01b613940544011812a0464344811e800b04f4018800f007e00140ee8010800b00240b0800f09fa001c00584e50c5e138406d80050062049c0bb8dcf00261234171814100da32ea009c4e1092e051c09282fe802304c408b400b805e014409a8013029a067400a4007801200c4007810f000e122c246805b08fe055c005816109ca005c0ec801100ba03c409e401781820b8a008c10f0062001c245848d00b6002c0ec870301c1002e0108e651bda053c6cd40078062043c00384df0922038400e803703b200cc1e0852711f9001e0048031001e00ac00b8161003601fc00381d5092a04f400f80010c56052c27281a700220a14061800a803f01040168022803700ac01880450a86009445b801a802f14a4018800f021e005c01b81d90066011400f85430042009645b8024802f005c03f402b8062003c08780090056125c01e807f002e05dc0238cc102aa367a023c4ff005a05546614017808e13fc78b80171e15011e7848f150282) (q (ReplayFast.packedGroup 3 0x34c6a24003800200340058007005e002403580a5092a003c00182e2801f0004004800d005e01ac00380a50016125400f400b800e0004006803b005e0294007800b1205003e0038001001a0294294803b0b9600bc01b81d900660064022846d0e56051c0698011001e03bc17b4011853a05146908e431ca222c471c400f800200bc00380a5008a1cac069801908da172c0a3803303b214a401d801102a601cc7208d1f1c6e003c72440118002001c052804508da006401981d90a5200ec2e5802f028e034c0a98e3d1c8a38d468c800f9a2e0794021400b8b0e04e2003c001005e00340944005868e11aa000c00d001e) (ReplayFast.packedGroup 2 0x8003007600c40038027108e033c235814500fd000600180010076172c01787bf01d60d1c004817b000900260018001001a172c01787bf01d60d1c004898b027623a2002c0030002003401780eb00760014004806b1bee37fc03681411be200d46224003801600040018053005e076401989410916)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30650 : (runProg 6 (evenMask 217) (s30650,get4 s30650 0) p30650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h106 h108 h111 h117 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30650 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4598 u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5577 u53 53) u93 93) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1830,Z6713,Z1830,Z1830⟩,⟨Z3320,(R Z7290 u111 111),Z3320,Z3320⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4995 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5741 u38 38) u50 50),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2121 121),(R Z6811 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3519,(R Z7488 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z387,(R (R Z5302 u22 22) u50 50),Z387,Z387⟩,⟨Z1288,Z6024,Z1288,Z1288⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6920,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3763,(R Z7769 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5450 u53 53) u100 100) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1588,Z6368,Z1588,Z1588⟩,⟨(R u56 Z2888 56),(R Z7085 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4659 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),Z5625,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1919,Z6739,Z1919,Z1919⟩,⟨Z3373,(R Z7357 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z289,Z5035,Z289,Z289⟩,⟨(R Z1127 u118 118),(R (R Z5813 u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,(R (R Z6841 u28 28) u99 99),Z2207,Z2207⟩,⟨Z3593,(R Z7591 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z465 u42 42),(R Z5340 u100 100),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1364 u28 28),Z6108,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6944 u80 80),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3860,(R Z7802 u99 99),Z3860,Z3860⟩⟩,⟨⟨Z687,Z5487,Z687,Z687⟩,⟨Z1634,(R Z6456 u28 28),Z1634,Z1634⟩,⟨(R u121 Z2962 121),(R Z7156 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4929 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R (R Z5654 u38 38) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R Z6757 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3428,(R Z7418 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z319 71),(R Z5214 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5838 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6864 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3644,(R Z7651 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z535,(R (R Z5393 u53 53) u117 117),Z535,Z535⟩,⟨(R u84 Z1422 84),Z6212,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2663 u99 99) u123 123),Z7042,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3955⟩,⟨⟨(R u7 Z720 7),(R Z5512 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z6532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7195 u80 80) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4971 u93 93),Z87,Z87⟩,⟨(R u84 Z1013 84),(R (R Z5693 u50 50) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2048,(R Z6780 u80 80),Z2048,Z2048⟩,⟨Z3469,(R (R Z7452 u28 28) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5956,Z1222,Z1222⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6890,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3696,(R Z7743 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z603,(R Z5423 u93 93),Z603,Z603⟩,⟨(R u126 Z1539 126),Z6292,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u56 Z2832 56),Z7062,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4116⟩,⟨⟨Z811,(R Z5551 u93 93),Z811,Z811⟩,⟨(R Z1761 u100 100),(R Z6620 u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7250 u28 28) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z5586 u93 93),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨(R Z1839 u44 44),Z6719,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3326,(R (R Z7297 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5005 u38 38),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5789,Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,(R (R Z7528 u28 28) u111 111),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z6040,Z1317,Z1317⟩,⟨(R u108 Z2497 108),(R Z6925 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3791,(R Z7777 u99 99),Z3791,Z3791⟩⟩,⟨⟨Z653,(R Z5456 u38 38),Z653,Z653⟩,⟨(R Z1600 u93 93),Z6404,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u56 Z2897 56),(R Z7108 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4279⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z910,Z5633,Z910,Z910⟩,⟨(R Z1923 u117 117),Z6743,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3380,Z7375,Z3380,Z3380⟩⟩,⟨⟨Z294,Z5041,Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5819 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2214 u44 44),(R Z6846 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z483,(R (R (R Z5359 u53 53) u100 100) u117 117),Z483,Z483⟩,⟨Z1372,(R Z6160 u111 111),Z1372,Z1372⟩,⟨Z2613,(R Z6982 u28 28),Z2613,Z2613⟩,⟨Z3864,Z7817,Z3864,Z3864⟩⟩,⟨⟨(R Z700 u80 80),Z5493,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1650,Z6472,Z1650,Z1650⟩,⟨(R u57 Z3020 57),Z7165,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4935 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R Z5661 u38 38) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z6762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3437,(R Z7429 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5222 u22 22) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5846,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u111 111),Z6869,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3651,(R Z7696 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5399 u53 53) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u84 Z1429 84),(R Z6236 u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u56 Z2671 56),(R Z7046 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4059⟩,⟨⟨(R u71 Z742 71),(R Z5516 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1706 u99 99),(R Z6552 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z3119 u122 122) u123 123),(R Z7200 u80 80),(R (R Z3119 u122 122) u123 123),(R (R Z3119 u122 122) u123 123)⟩,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4978 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2071,(R Z6785 u80 80),Z2071,Z2071⟩,⟨Z3488,(R (R Z7461 u80 80) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5259 u22 22) u38 38),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5972 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,(R Z6894 u99 99),Z2404,Z2404⟩,⟨Z3733,(R (R Z7748 u28 28) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z615,(R (R (R Z5427 u53 53) u93 93) u117 117),Z615,Z615⟩,⟨(R u126 Z1545 126),(R Z6308 u80 80),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2868,(R Z7068 u80 80),Z2868,Z2868⟩,(R (R Z4199 u22 22) u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z5559 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1779,(R (R Z6644 u99 99) u111 111),Z1779,Z1779⟩,⟨(R Z3259 u123 123),(R Z7256 u28 28),(R Z3259 u123 123),(R Z3259 u123 123)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4634 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R Z5596 u100 100),Z895,Z895⟩,⟨Z1871,(R Z6728 u111 111),Z1871,Z1871⟩,⟨Z3337,(R Z7302 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z247,Z5022,Z247,Z247⟩,⟨Z1108,(R Z5796 u50 50),Z1108,Z1108⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6829 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3569,Z7541,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5323 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z6060,Z1328,Z1328⟩,⟨(R u121 Z2541 121),(R Z6932 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,Z7785,Z3829,Z3829⟩⟩,⟨⟨(R Z673 u30 30),Z5474,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1604,Z6420,Z1604,Z1604⟩,⟨(R u57 Z2945 57),(R Z7129 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4300 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4696 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z6748,Z1957,Z1957⟩,⟨Z3386,(R Z7396 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5047 u53 53) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6851,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3616,(R Z7605 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z487 u76 76),Z5382,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1379,Z6180,Z1379,Z1379⟩,⟨Z2632,(R Z6999 u28 28),Z2632,Z2632⟩,⟨Z3880,(R Z7826 u99 99),Z3880,Z3880⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5499 u53 53) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1656 u80 80),Z6492,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z3030 57),Z7176,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4375 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4952 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1005 84),(R Z5679 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1997 7),(R Z6769 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3446,(R Z7442 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5855 u50 50),Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R Z6881 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3663,Z7707,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z548 12),(R Z5407 u50 50),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1438 84),(R Z6256 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2690 u20 20) u50 50),(R Z7053 u80 80),(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,Z4072⟩,⟨⟨(R u12 Z769 12),(R (R (R Z5521 u38 38) u93 93) u100 100),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R (R Z1737 u38 38) u42 42) u50 50),Z6572,(R (R (R Z1737 u38 38) u42 42) u50 50),(R (R (R Z1737 u38 38) u42 42) u50 50)⟩,⟨(R u126 Z3198 126),(R Z7220 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4435⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4985 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1021 84),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6790 u80 80) u111 111),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3495,(R (R Z7468 u80 80) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z344 7),(R Z5285 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z5988,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2415,Z6899,Z2415,Z2415⟩,⟨Z3750,(R (R Z7753 u28 28) u99 99),Z3750,Z3750⟩⟩,⟨⟨Z623,(R Z5432 u38 38),Z623,Z623⟩,⟨Z1554,(R (R Z6324 u80 80) u99 99),Z1554,Z1554⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7072 u28 28) u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4227 u22 22)⟩,⟨⟨(R u65 Z847 65),(R Z5564 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z6664 u111 111),Z1790,Z1790⟩,⟨(R u126 Z3294 126),Z7267,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4490 u50 50) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z5607 u38 38),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,Z6734,Z1898,Z1898⟩,⟨Z3352,Z7337,Z3352,Z3352⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5029,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1116,(R Z5806 u50 50),Z1116,Z1116⟩,⟨Z2189,Z6834,Z2189,Z2189⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z431 65),(R Z5333 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u122 122),Z6080,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2556 u117 117),(R Z6938 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3841,Z7796,Z3841,Z3841⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5481,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6440 u111 111),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2958 121),(R Z7135 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4716 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z5646,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1974 u118 118),Z6752,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3422,(R Z7409 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z315 7),(R Z5200 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5831,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,⟨Z3632,Z7625,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z500 12),Z5389,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1391 u123 123),(R Z6196 u28 28),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2646,(R Z7038 u80 80),Z2646,Z2646⟩,⟨Z3885,(R Z7846 u111 111),Z3885,Z3885⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5505 u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z6512,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3071,(R Z7189 u80 80),Z3071,Z3071⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4964,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1009 84),(R Z5686 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2024 u99 99) u111 111),Z6774,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3452,(R (R Z7447 u28 28) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5241 u22 22) u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5864 u53 53) u117 117),Z1210,Z1210⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6886 u80 80),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3670,(R (R Z7734 u28 28) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5418 u93 93),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6272,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u84 Z2707 84),(R Z7058 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4091⟩,⟨⟨(R u12 Z775 12),(R (R Z5531 u93 93) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u106 Z1755 106),(R Z6592 u111 111),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z3209 126),Z7240,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4443⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4990,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),(R Z5731 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6801,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3503,(R (R Z7473 u80 80) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5292 u22 22) u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z6004 u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2426,Z6909,Z2426,Z2426⟩,⟨Z3758,(R Z7761 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z632,(R Z5437 u50 50),Z632,Z632⟩,⟨Z1566,(R Z6348 u80 80),Z1566,Z1566⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7076 u80 80),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4251 u22 22)⟩,⟨⟨(R u65 Z854 65),(R Z5571 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6688,Z1822,Z1822⟩,⟨(R Z3315 u120 120),(R (R Z7275 u99 99) u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R Z4518 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4600 u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z5580 u93 93),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨Z1831,Z6714,Z1831,Z1831⟩,⟨Z3321,(R Z7293 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4996 u50 50) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6813,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6028,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6922 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3764,Z7771,Z3764,Z3764⟩⟩,⟨⟨(R Z650 u93 93),(R Z5452 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1589,Z6380,Z1589,Z1589⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7090,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4667,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R Z5628 u53 53) u117 117),Z907,Z907⟩,⟨(R Z1920 u117 117),Z6740,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3375,(R Z7360 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z291,(R Z5036 u50 50),Z291,Z291⟩,⟨(R Z1128 u118 118),Z5816,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2210 u44 44),(R Z6842 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3596,(R Z7592 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z472,Z5344,Z472,Z472⟩,⟨Z1368,(R Z6112 u80 80),Z1368,Z1368⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6961 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3861,(R Z7809 u111 111),Z3861,Z3861⟩⟩,⟨⟨Z695,(R Z5488 u50 50),Z695,Z695⟩,⟨Z1637,Z6460,Z1637,Z1637⟩,⟨(R u121 Z2963 121),Z7158,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4930 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),Z6758,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3430,(R Z7421 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6866 u99 99) u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3645,(R Z7689 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z538,Z5395,Z538,Z538⟩,⟨Z1424,Z6216,Z1424,Z1424⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z7043 u28 28),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3967⟩,⟨⟨(R u7 Z722 7),(R Z5513 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z6536 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z3114 108),(R Z7196 u80 80),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4972 u93 93),Z88,Z88⟩,⟨(R u84 Z1014 84),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u56 Z2049 56),(R Z6782 u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3470,(R (R Z7458 u80 80) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5253 u22 22) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z5960,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2394 126),(R Z6891 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3716,(R (R Z7745 u28 28) u111 111),Z3716,Z3716⟩⟩,⟨⟨Z606,(R Z5424 u93 93),Z606,Z606⟩,⟨(R u126 Z1541 126),(R Z6296 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2833 56),Z7063,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4119⟩,⟨⟨(R u1 Z814 1),(R Z5552 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6628,Z1767,Z1767⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7252 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4619,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R Z5590 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1842 u44 44),(R Z6721 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3328,(R Z7298 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5007 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5790 u50 50),Z1104,Z1104⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6821,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),(R Z5312 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R Z6044 u80 80),Z1320,Z1320⟩,⟨(R (R Z2504 u80 80) u111 111),Z6927,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3799,(R (R Z7779 u99 99) u111 111),Z3799,Z3799⟩⟩,⟨⟨Z654,(R (R (R Z5460 u38 38) u53 53) u117 117),Z654,Z654⟩,⟨(R Z1601 u93 93),Z6408,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7118 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R (R Z5634 u53 53) u117 117),Z915,Z915⟩,⟨Z1951,(R Z6745 u111 111),Z1951,Z1951⟩,⟨Z3382,(R Z7381 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z295,(R Z5042 u50 50),Z295,Z295⟩,⟨(R u7 Z1137 7),Z5821,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2219 108),(R Z6847 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3613,(R Z7598 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u106 Z484 106),(R Z5361 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1373,Z6168,Z1373,Z1373⟩,⟨Z2619,(R Z6993 u28 28),Z2619,Z2619⟩,⟨Z3866,(R Z7821 u99 99),Z3866,Z3866⟩⟩,⟨⟨(R Z701 u80 80),(R Z5494 u50 50),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1653 u80 80),Z6476,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z3021 57),(R Z7170 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4944,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5672 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6763,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3441,(R (R Z7434 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5848 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u111 111),Z6872,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3656,Z7703,Z3656,Z3656⟩⟩,⟨⟨(R Z544 u76 76),Z5402,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u84 Z1431 84),Z6244,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u56 Z2672 56),Z7048,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5517 u53 53) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R Z6560 u28 28) u111 111),Z1712,Z1712⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7205 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1018 84),(R (R (R Z5704 u53 53) u100 100) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z6786 u80 80) u99 99),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3489,(R Z7463 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5261 u22 22) u38 38),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2407,Z6895,Z2407,Z2407⟩,⟨Z3735,(R (R Z7749 u28 28) u99 99),Z3735,Z3735⟩⟩,⟨⟨Z618,(R Z5429 u93 93),Z618,Z618⟩,⟨(R u126 Z1546 126),(R (R Z6312 u28 28) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2869,(R Z7069 u80 80),Z2869,Z2869⟩,(R Z4203 u22 22)⟩,⟨⟨(R u65 Z840 65),(R (R Z5560 u50 50) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z6648 u99 99),Z1787,Z1787⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7262 u111 111),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4635 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5597 u100 100),Z897,Z897⟩,⟨Z1882,Z6731,Z1882,Z1882⟩,⟨Z3339,(R Z7305 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z268 u22 22),(R Z5023 u50 50),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1110,(R (R Z5798 u53 53) u117 117),Z1110,Z1110⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6830,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3570,(R Z7547 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z427 65),Z5326,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u122 122),Z6068,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2542 121),(R Z6933 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,(R Z7788 u111 111),Z3830,Z3830⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5476,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1605 u93 93),(R Z6424 u99 99),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2946 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4702,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z5642 u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,(R Z6749 u80 80),Z1963,Z1963⟩,⟨Z3388,(R (R Z7401 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z304 7),Z5049,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5826 u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2274 108),(R Z6853 u111 111),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3618,Z7607,Z3618,Z3618⟩⟩,⟨⟨Z493,Z5383,Z493,Z493⟩,⟨Z1384,Z6184,Z1384,Z1384⟩,⟨Z2634,Z7007,Z2634,Z2634⟩,⟨Z3881,(R (R Z7830 u99 99) u111 111),Z3881,Z3881⟩⟩,⟨⟨Z705,Z5501,Z705,Z705⟩,⟨(R Z1657 u80 80),(R Z6496 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z3031 57),Z7179,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4379 u38 38) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4953,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R Z5680 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2007 71),Z6771,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3447,(R (R Z7444 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1191 56),(R Z5856 u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6883,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3665,(R Z7713 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5408 u53 53) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1443 u76 76),Z6260,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2694,Z7054,Z2694,Z2694⟩,(R Z4079 u38 38)⟩,⟨⟨(R u12 Z770 12),(R (R Z5524 u93 93) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1743 106),(R Z6576 u99 99),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u126 Z3199 126),(R Z7231 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4436⟩⟩,⟨⟨⟨Z141,Z4986,Z141,Z141⟩,⟨(R u84 Z1022 84),(R Z5725 u38 38),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6791 u80 80),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3498,(R (R Z7469 u80 80) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5286 u22 22) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),(R Z5992 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2418,Z6900,Z2418,Z2418⟩,⟨Z3754,(R Z7754 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z625,Z5434,Z625,Z625⟩,⟨Z1557,(R Z6328 u80 80),Z1557,Z1557⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7073 u80 80),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R (R Z4230 u22 22) u50 50)⟩,⟨⟨(R u65 Z849 65),(R Z5565 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z6672,Z1791,Z1791⟩,⟨(R u126 Z3302 126),(R Z7269 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z5619 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,Z6735,Z1899,Z1899⟩,⟨Z3353,Z7342,Z3353,Z3353⟩⟩,⟨⟨Z285,(R Z5030 u50 50),Z285,Z285⟩,⟨(R Z1124 u118 118),(R (R Z5807 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2200,(R Z6836 u111 111),Z2200,Z2200⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z436,(R (R (R Z5336 u53 53) u93 93) u117 117),Z436,Z436⟩,⟨(R Z1340 u122 122),Z6084,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2589,(R (R Z6939 u80 80) u99 99),Z2589,Z2589⟩,⟨Z3854,(R Z7798 u99 99),Z3854,Z3854⟩⟩,⟨⟨Z683,(R Z5482 u50 50),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6444,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2959 121),Z7143,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4719 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R (R Z5648 u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1975 u118 118),Z6753,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3424,(R (R Z7413 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5833 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z6860 u111 111),Z2310,Z2310⟩,⟨Z3633,Z7626,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z503 12),Z5390,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1392 u123 123),Z6200,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2652,Z7039,Z2652,Z2652⟩,⟨Z3886,Z7848,Z3886,Z3886⟩⟩,⟨⟨(R u7 Z714 7),Z5508,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6516,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7191 u80 80),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4965,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5689 u53 53) u100 100) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,(R Z6776 u111 111),Z2030,Z2030⟩,⟨Z3454,(R (R Z7448 u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),(R (R Z5865 u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3689,(R Z7740 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R (R Z5419 u93 93) u100 100),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6276,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7059,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z4095⟩,⟨⟨(R u12 Z776 12),(R (R Z5534 u38 38) u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u106 Z1756 106),Z6596,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 (R (R Z3210 u118 118) u122 122) 126),(R Z7241 u99 99),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,Z4444⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4991 u38 38) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5734 u38 38) u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6804,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3505,(R Z7477 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z6008,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2427,(R Z6910 u99 99),Z2427,Z2427⟩,⟨Z3759,(R Z7762 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z638,Z5438,Z638,Z638⟩,⟨Z1579,Z6352,Z1579,Z1579⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7077 u80 80),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4256⟩,⟨⟨(R u65 Z856 65),(R (R Z5572 u50 50) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R Z6704 u111 111),Z1824,Z1824⟩,⟨Z3317,(R Z7276 u99 99),Z3317,Z3317⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4602,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z5582 u53 53) u93 93) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1834,Z6715,Z1834,Z1834⟩,⟨Z3322,(R Z7294 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z6815 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3545,(R Z7523 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z392 1),(R Z5305 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6032,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6923,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3786,(R Z7773 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R Z651 u93 93),(R Z5453 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1597,(R Z6392 u111 111),Z1597,Z1597⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7097 u28 28),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4271 u38 38)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4674 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5630,Z908,Z908⟩,⟨(R Z1921 u117 117),(R Z6741 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3376,Z7368,Z3376,Z3376⟩⟩,⟨⟨Z292,Z5037,Z292,Z292⟩,⟨Z1129,(R Z5817 u50 50),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z6843 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3608,(R (R Z7594 u28 28) u111 111),Z3608,Z3608⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5348 u53 53) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1369,Z6124,Z1369,Z1369⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6972 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3862,Z7810,Z3862,Z3862⟩⟩,⟨⟨Z696,Z5489,Z696,Z696⟩,⟨Z1641,Z6464,Z1641,Z1641⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),Z7161,(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩,(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4931 u22 22) u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z5658 u38 38) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z6759,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3433,(R Z7426 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z321 71),(R Z5220 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5842 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2321 u61 61),(R Z6867 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3647,(R (R Z7690 u28 28) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R Z540 u76 76),Z5396,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1425 84),(R Z6224 u111 111),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2665 u99 99) u123 123),Z7044,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3971⟩,⟨⟨(R u7 Z723 7),(R Z5514 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z6544 u28 28) u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z3116 108),(R Z7197 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5696 u50 50) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2052 u38 38),(R (R Z6783 u28 28) u80 80),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3471,(R Z7459 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),Z5964,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,⟨Z3719,(R Z7746 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z609,(R (R Z5425 u50 50) u93 93),Z609,Z609⟩,⟨(R u126 Z1542 126),(R Z6300 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2842,(R Z7065 u111 111),Z2842,Z2842⟩,Z4120⟩,⟨⟨(R u1 Z817 1),(R (R Z5553 u50 50) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z6632 u99 99),Z1771,Z1771⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7254 u28 28) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R Z5591 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1843 u44 44),Z6723,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3333,(R Z7299 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5792 u53 53) u117 117),Z1105,Z1105⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6822 u99 99),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3564,Z7538,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z421 65),(R Z5316 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z6052,Z1322,Z1322⟩,⟨Z2507,Z6930,Z2507,Z2507⟩,⟨Z3823,(R Z7780 u99 99),Z3823,Z3823⟩⟩,⟨⟨Z657,(R Z5463 u38 38),Z657,Z657⟩,⟨(R Z1602 u93 93),(R Z6412 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2939 57),Z7123,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4692 u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z5637,Z932,Z932⟩,⟨Z1952,Z6746,Z1952,Z1952⟩,⟨Z3384,(R Z7382 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z296,(R (R (R Z5043 u50 50) u53 53) u117 117),Z296,Z296⟩,⟨(R u7 Z1139 7),Z5822,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2241 u99 99) u111 111) u123 123),Z6848,(R (R (R Z2241 u99 99) u111 111) u123 123),(R (R (R Z2241 u99 99) u111 111) u123 123)⟩,⟨Z3614,Z7603,Z3614,Z3614⟩⟩,⟨⟨(R u106 Z485 106),(R Z5365 u38 38),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1375,Z6172,Z1375,Z1375⟩,⟨Z2620,(R (R Z6994 u28 28) u99 99),Z2620,Z2620⟩,⟨Z3868,(R (R Z7824 u99 99) u111 111),Z3868,Z3868⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5495 u50 50) u53 53) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1654,(R Z6484 u111 111),Z1654,Z1654⟩,⟨(R u57 Z3022 57),Z7172,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4948 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),(R Z5673 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1995 7),(R Z6764 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3443,(R Z7435 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5849 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2346,(R Z6875 u111 111),Z2346,Z2346⟩,⟨Z3658,Z7704,Z3658,Z3658⟩⟩,⟨⟨Z545,(R Z5403 u50 50),Z545,Z545⟩,⟨Z1433,Z6248,Z1433,Z1433⟩,⟨Z2674,(R Z7050 u111 111),Z2674,Z2674⟩,(R Z4068 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5519 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6564 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5707 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2078 u100 100),(R Z6787 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3491,(R (R Z7465 u80 80) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),Z5980,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2412,Z6896,Z2412,Z2412⟩,⟨Z3737,(R (R (R Z7751 u28 28) u99 99) u111 111),Z3737,Z3737⟩⟩,⟨⟨Z620,(R Z5430 u93 93),Z620,Z620⟩,⟨(R Z1547 u93 93),(R Z6316 u80 80),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7070 u80 80),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R Z4210 u22 22) u38 38)⟩,⟨⟨(R u65 Z843 65),(R Z5561 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z6652 u99 99),Z1788,Z1788⟩,⟨(R u126 Z3291 126),Z7263,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4636 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R Z5601 u38 38),Z899,Z899⟩,⟨(R Z1893 u38 38),Z6732,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3341,(R Z7322 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5025 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1113,(R Z5802 u50 50),Z1113,Z1113⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6831,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3572,(R Z7551 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z428 65),(R Z5327 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u122 122),Z6072,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2547 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3833,Z7789,Z3833,Z3833⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5477 u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,Z6428,Z1606,Z1606⟩,⟨(R u57 Z2947 57),(R Z7132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5643 u53 53) u117 117),Z943,Z943⟩,⟨Z1968,Z6750,Z1968,Z1968⟩,⟨Z3390,(R Z7403 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5052 u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5827 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6854,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3619,(R Z7613 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z496 12),(R Z5384 u50 50),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1389 u123 123),Z6188,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2640,Z7014,Z2640,Z2640⟩,⟨Z3882,(R Z7832 u99 99),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z707 7),Z5502,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u80 80),Z6500,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z3032 57),Z7180,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4958,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2013 71),(R Z6772 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3449,(R (R Z7445 u28 28) u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5234 u22 22) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5858 u50 50) u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u126 Z2382 126),Z6884,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3666,(R Z7717 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5413 u53 53) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1461,Z6264,Z1461,Z1461⟩,⟨(R u84 Z2696 84),Z7055,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4086⟩,⟨⟨(R u12 Z771 12),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1744,Z6580,Z1744,Z1744⟩,⟨(R u126 Z3202 126),(R Z7238 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4439⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4987 u53 53) u117 117),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1023,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1023,Z1023⟩,⟨Z2083,Z6798,Z2083,Z2083⟩,⟨Z3500,(R (R (R Z7471 u80 80) u99 99) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5996,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2423,(R Z6902 u80 80),Z2423,Z2423⟩,⟨Z3756,(R Z7757 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z626,Z5435,Z626,Z626⟩,⟨Z1560,(R Z6332 u80 80),Z1560,Z1560⟩,⟨(R Z2876 u120 120),(R Z7074 u80 80),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z6680 u111 111),Z1819,Z1819⟩,⟨(R u126 Z3303 126),Z7270,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4650 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z5621 u53 53) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,Z6737,Z1902,Z1902⟩,⟨Z3359,(R Z7354 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z287,Z5031,Z287,Z287⟩,⟨(R Z1125 u118 118),Z5810,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2204,(R Z6839 u28 28),Z2204,Z2204⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z440,(R Z5338 u93 93),Z440,Z440⟩,⟨Z1341,(R Z6092 u111 111),Z1341,Z1341⟩,⟨Z2596,(R Z6940 u80 80),Z2596,Z2596⟩,⟨Z3858,(R (R Z7800 u99 99) u111 111),Z3858,Z3858⟩⟩,⟨⟨Z684,Z5483,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6448,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2960 121),(R Z7145 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4335⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4720 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R Z5649 u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1976 u118 118),(R Z6754 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3425,(R Z7415 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5208 u22 22) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5834 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6861,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3641,(R Z7647 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z519,(R Z5391 u50 50),Z519,Z519⟩,⟨(R Z1393 u123 123),Z6204,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2660 u99 99) u123 123),Z7040,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3923⟩,⟨⟨(R u7 Z716 7),(R (R Z5509 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z6524 u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7192 u28 28) u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4966 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1011 84),(R Z5691 u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u56 Z2036 56),Z6777,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3456,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3456,Z3456⟩⟩,⟨⟨Z334,(R Z5246 u22 22),Z334,Z334⟩,⟨(R u84 Z1219 84),Z5868,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3690,(R (R Z7741 u28 28) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z5420 u38 38) u93 93),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6284 u111 111),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2825,Z7060,Z2825,Z2825⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1757,Z6600,Z1757,Z1757⟩,⟨Z3211,(R Z7248 u28 28),Z3211,Z3211⟩,Z4452⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4993 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5736 u38 38),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6808 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3506,(R Z7481 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),Z6012,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,⟨Z3760,(R (R Z7767 u28 28) u111 111),Z3760,Z3760⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5439 u53 53) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,Z6360,Z1585,Z1585⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7079 u80 80) u111 111),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,Z4263⟩,⟨⟨Z859,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z859,Z859⟩,⟨Z1825,(R Z6708 u111 111),Z1825,Z1825⟩,⟨Z3318,(R Z7284 u111 111),Z3318,Z3318⟩,Z4590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4607 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R (R Z5583 u53 53) u93 93) u117 117),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1837,(R Z6716 u80 80),Z1837,Z1837⟩,⟨Z3325,(R Z7295 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5001 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5749 u38 38) u53 53) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),Z6816,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6036,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2491 108),Z6924,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3789,Z7774,Z3789,Z3789⟩⟩,⟨⟨Z652,(R Z5455 u38 38),Z652,Z652⟩,⟨Z1598,Z6400,Z1598,Z1598⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7102,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4272 u38 38)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4676 u50 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z5631,Z909,Z909⟩,⟨(R Z1922 u117 117),Z6742,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3378,Z7369,Z3378,Z3378⟩⟩,⟨⟨Z293,(R (R Z5038 u53 53) u117 117),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5818,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),(R (R Z6845 u28 28) u111 111),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3610,(R Z7595 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z5352 u38 38) u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1370,Z6152,Z1370,Z1370⟩,⟨(R (R Z2612 u118 118) u122 122),Z6976,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3863,(R Z7815 u111 111),Z3863,Z3863⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5490 u53 53) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1643,(R Z6468 u99 99),Z1643,Z1643⟩,⟨(R u57 Z3019 57),(R Z7164 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1990 7),(R Z6761 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3434,(R (R Z7427 u80 80) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z322 71),(R Z5221 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5843 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u111 111),(R Z6868 u99 99),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3649,(R Z7692 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z541 u76 76),(R Z5397 u50 50),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1427,Z6232,Z1427,Z1427⟩,⟨Z2666,Z7045,Z2666,Z2666⟩,(R Z4055 u22 22)⟩,⟨⟨(R u7 Z725 7),(R (R Z5515 u50 50) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z6548 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z3117 108),(R (R Z7199 u80 80) u111 111),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4977 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1016 84),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2058,(R Z6784 u80 80),Z2058,Z2058⟩,⟨Z3472,(R Z7460 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5256 u22 22) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5968,Z1235,Z1235⟩,⟨Z2403,Z6893,Z2403,Z2403⟩,⟨Z3722,(R Z7747 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z612,(R Z5426 u93 93),Z612,Z612⟩,⟨(R u126 Z1544 126),(R Z6304 u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2851 u53 53),Z7066,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4191 u22 22)⟩,⟨⟨(R u1 Z823 1),(R Z5558 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z6636 u99 99),Z1773,Z1773⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z7255 u28 28),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4623,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5594 u53 53) u100 100) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1844 u44 44),(R Z6724 u99 99),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3335,(R (R Z7300 u80 80) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5021,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5795,Z1107,Z1107⟩,⟨(R u106 Z2171 106),(R Z6826 u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3566,(R Z7539 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z422 65),Z5319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z6056,Z1326,Z1326⟩,⟨(R u121 Z2535 121),Z6931,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3824,(R Z7781 u99 99),Z3824,Z3824⟩⟩,⟨⟨Z663,Z5473,Z663,Z663⟩,⟨(R Z1603 u93 93),Z6416,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2941 57),(R Z7128 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4298 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4695 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z5638 u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,Z6747,Z1954,Z1954⟩,⟨Z3385,Z7387,Z3385,Z3385⟩⟩,⟨⟨Z297,(R Z5046 u50 50),Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z5823 u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6849 u99 99),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3615,Z7604,Z3615,Z3615⟩⟩,⟨⟨(R u106 Z486 106),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1378,(R Z6176 u80 80),Z1378,Z1378⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩,⟨Z3875,(R Z7825 u99 99),Z3875,Z3875⟩⟩,⟨⟨Z703,(R Z5498 u50 50),Z703,Z703⟩,⟨(R Z1655 u80 80),Z6488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z3029 57),(R Z7173 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4950,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5676 u53 53) u100 100) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),Z6767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3445,(R (R Z7437 u80 80) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5227 u22 22) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1177,Z1177⟩,⟨(R Z2347 u111 111),Z6876,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3661,(R Z7705 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u84 Z1435 84),Z6252,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u56 Z2683 56),Z7051,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4071⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5520 u93 93),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z6568 u28 28),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u126 Z3195 126),Z7219,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5717 u38 38),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6788 u80 80),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3493,(R Z7466 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),Z5984,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2413,(R Z6898 u111 111),Z2413,Z2413⟩,⟨Z3741,(R (R Z7752 u28 28) u99 99),Z3741,Z3741⟩⟩,⟨⟨Z621,(R Z5431 u100 100),Z621,Z621⟩,⟨Z1553,(R Z6320 u80 80),Z1553,Z1553⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7071 u80 80),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R Z4218 u22 22)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,Z6656,Z1789,Z1789⟩,⟨(R u126 Z3293 126),(R Z7265 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4646,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1897 u53 53),(R Z6733 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3351,(R Z7333 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5027,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1114,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1114,Z1114⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6832 u99 99),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3574,(R Z7568 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z430 65),(R Z5332 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),(R Z6076 u99 99),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2548 121),(R Z6937 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3837,(R Z7794 u111 111),Z3837,Z3837⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5480,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z6432,Z1614,Z1614⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7134 u28 28) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z4715 u53 53) u117 117),Z35,Z35⟩,⟨(R u84 Z945 84),Z5645,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1971 u118 118),Z6751,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3417,(R Z7406 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5053 u53 53) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5828 u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6856 u99 99),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3620,(R Z7617 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5386 u53 53) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1390 u123 123),Z6192,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2643,Z7037,Z2643,Z2643⟩,⟨Z3883,Z7835,Z3883,Z3883⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5504 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z6508 u99 99),Z1659,Z1659⟩,⟨(R u57 Z3034 57),(R Z7188 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4962 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5685 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3451,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z331 71),(R Z5240 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2384 126),Z6885,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3668,(R Z7733 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5414 u53 53) u117 117),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1464,(R Z6268 u99 99),Z1464,Z1464⟩,⟨(R u84 Z2701 84),Z7057,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4087⟩,⟨⟨Z774,(R (R Z5530 u93 93) u100 100),Z774,Z774⟩,⟨(R u106 Z1746 106),Z6584,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z3203 126),Z7239,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4440⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4989,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1034,(R Z5730 u38 38),Z1034,Z1034⟩,⟨(R u57 Z2095 57),(R Z6799 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3501,(R (R Z7472 u80 80) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z364 71),(R Z5290 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z6000,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2425,(R Z6907 u28 28),Z2425,Z2425⟩,⟨Z3757,(R (R Z7760 u28 28) u111 111),Z3757,Z3757⟩⟩,⟨⟨Z629,Z5436,Z629,Z629⟩,⟨Z1563,(R (R Z6340 u80 80) u111 111),Z1563,Z1563⟩,⟨(R Z2877 u117 117),(R (R Z7075 u80 80) u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4247 u22 22)⟩,⟨⟨(R u65 Z853 65),(R Z5570 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z6684,Z1821,Z1821⟩,⟨(R u126 Z3306 126),(R Z7273 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4658 u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z5624,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1908,(R Z6738 u28 28),Z1908,Z1908⟩,⟨Z3372,(R (R Z7355 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z288,(R (R Z5032 u53 53) u117 117),Z288,Z288⟩,⟨(R Z1126 u118 118),(R (R Z5812 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2206,(R Z6840 u28 28),Z2206,Z2206⟩,⟨Z3591,(R (R Z7590 u28 28) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z452 12),(R Z5339 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1358,Z6100,Z1358,Z1358⟩,⟨Z2602,(R Z6941 u80 80),Z2602,Z2602⟩,⟨Z3859,(R Z7801 u99 99),Z3859,Z3859⟩⟩,⟨⟨Z686,(R (R Z5484 u53 53) u117 117),Z686,Z686⟩,⟨Z1633,Z6452,Z1633,Z1633⟩,⟨(R u121 Z2961 121),(R Z7153 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4924 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5652,Z969,Z969⟩,⟨Z1977,Z6756,Z1977,Z1977⟩,⟨Z3427,(R (R Z7416 u80 80) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z318 71),(R Z5209 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5837,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6863 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3642,(R Z7650 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z531,Z5392,Z531,Z531⟩,⟨Z1421,(R Z6208 u99 99),Z1421,Z1421⟩,⟨(R Z2661 u123 123),Z7041,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3939⟩,⟨⟨(R u7 Z719 7),(R (R Z5510 u38 38) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z6528,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7194 u80 80),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4968 u38 38) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R Z5692 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u56 Z2047 56),(R Z6779 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3458,(R (R Z7451 u28 28) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5249 u22 22) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R (R Z5871 u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6889,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3691,(R Z7742 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z599,(R Z5422 u93 93),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z6288,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u56 Z2830 56),(R Z7061 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4114⟩,⟨⟨Z782,(R (R Z5541 u38 38) u93 93),Z782,Z782⟩,⟨(R u106 Z1758 106),Z6612,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z3231,(R Z7249 u28 28),Z3231,Z3231⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z4994 u100 100),Z194,Z194⟩,⟨(R Z1049 u53 53),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6810,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3517,(R (R Z7486 u80 80) u111 111),Z3517,Z3517⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5301 u22 22) u50 50),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1282 u93 93),(R Z6020 u111 111),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2463,Z6919,Z2463,Z2463⟩,⟨Z3762,(R Z7768 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z647,Z5441,Z647,Z647⟩,⟨Z1586,(R Z6364 u28 28),Z1586,Z1586⟩,⟨(R u56 Z2885 56),(R Z7080 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4264⟩,⟨⟨Z864,(R (R Z5576 u50 50) u93 93),Z864,Z864⟩,⟨Z1828,Z6712,Z1828,Z1828⟩,⟨Z3319,Z7285,Z3319,Z3319⟩,Z4595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30650 ok30650)
