import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328596012) (lf 720660611901636616) (lf 57349)) (node (lf 15369281699) (lf 1008892084880998428) (lf 111061412675658) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 918834385582129206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 8486529217773582450784) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 116553870163979) (lf 999873890375745544) (lf 106507)) (node (lf 3288703013) (lf 819749696221659180) (lf 130854232637510) (lf 3288703013)) (node (lf 6107603027) (lf 1026937269984591930) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1130494775867523092) (lf 3211529) (lf 3211529))) (node (node (lf 14027202705) (lf 1035940071326973963) (lf 101164465848332) (lf 14027202705)) (node (lf 169328347742228) (lf 8486511174787770613804) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909938767) (lf 123151745499200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 138001058660388) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957989897410068490) (lf 8456585227) (lf 8191210135125922136086) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 8486457135990288580660) (lf 175926223028272) (lf 175926223028272)) (node (lf 135255904018658) (lf 9150548943038434689100) (lf 135255904018658) (lf 135255904018658)) (node (lf 3178857) (lf 1130525565012131902) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335429) (lf 819754097288069172) (lf 882793497022201864) (lf 1335429)) (node (lf 10847144907794593103878) (lf 8486457122796149047324) (lf 828755801064947750) (lf 10847144907794593103878)) (node (lf 5436448781) (lf 963870384271835190) (lf 5436448781) (lf 5436448781)) (node (lf 7986798679) (lf 1130484879457419272) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017453136398098442) (lf 136347495383047) (lf 6493920523659648335884) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 918828887084367916) (lf 999903577860980798) (lf 3288719399)) (node (lf 14295916693) (lf 1026943867054456890) (lf 14295916693) (lf 14295916693)) (node (lf 3162391) (lf 137999447932950) (lf 3162391) (lf 3162391))) (node (node (lf 7748434236364146507923) (lf 117657073041494) (lf 101165808386068) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 7896026217641687826484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 126452293746752) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359043) (lf 1103492970520854566) (lf 3359043) (lf 3359043))) (node (node (lf 103914386186389) (lf 810733699129049116) (lf 7010510430214329516058) (lf 103914386186389)) (node (lf 46734143692867) (lf 8412724202890844700724) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181459499) (lf 112158642618444) (lf 7181459499) (lf 7181459499)) (node (lf 3539315) (lf 134706147213382) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483101701) (lf 1026919680415924276) (lf 7674593206973476683784) (lf 2483101701)) (node (lf 12416508041) (lf 1008892085552283676) (lf 7453340380972290916390) (lf 12416508041)) (node (lf 7449747535) (lf 100064014712886) (lf 7449747535) (lf 7449747535)) (node (lf 17249018041) (lf 1130514566271811592) (lf 17249018041) (lf 17249018041))) (node (node (lf 253963) (lf 126453166161984) (lf 7010456379322219577356) (lf 253963)) (node (lf 12819226791) (lf 94565114118188) (lf 122052770775110) (lf 12819226791)) (node (lf 1108007568553951382) (lf 116553870278720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391773) (lf 1130494776270176282) (lf 3391773) (lf 3391773))) (node (node (lf 810733704834072708) (lf 126450683035659) (lf 999900282278887444) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 98964502691892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1008923970718318664) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 1130517867088445482) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 7822239228152575868956) (lf 90170691747876) (lf 6375596059)) (node (lf 954875284410613892) (lf 100060390441014) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503516619794991923246) (lf 9150611997831264501844) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506559) (lf 5534653800828964536328) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 954863182198259723) (lf 999900281473581064) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 810742495758942252) (lf 1071950177185087530) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 123151745351738) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105593) (lf 1103478675124649996) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 9328869448) (lf 828755799320117260) (lf 1187857)) (node (lf 3691421747) (lf 954857686116761644) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287405265141786) (lf 1117004865827602496) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 138001461280830) (lf 3309867) (lf 3309867))) (node (node (lf 963870385950048390) (lf 1035953265466703883) (lf 7010456384819777716246) (lf 963870385950048390)) (node (lf 35738356244535) (lf 1008905279020531764) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 125352782102600) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 16443179078) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 1116978477548388380) (lf 122058140024926) (lf 12013838499)) (node (lf 44535120453641) (lf 1008906378532094006) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 1035945569153761366) (lf 974899) (lf 974899)) (node (lf 1026906483658555403) (lf 7453151213295266594824) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 548869) (lf 94562832187403) (lf 828747002958528520) (lf 548869)) (node (lf 11611185285) (lf 1116978477548503068) (lf 828753601907441700) (lf 11611185285)) (node (lf 927853687049044106) (lf 9150503894947532996662) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 1117015860944126048) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 6040272907) (lf 8191264170624869285896) (lf 1155211)) (node (lf 97318390292621) (lf 819749698637578284) (lf 882809985267433534) (lf 97318390292621)) (node (lf 14295916739) (lf 117653784674362) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 134702523645972) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 112159246762060) (lf 855760901994168332) (lf 1812111379)) (node (lf 103916265447573) (lf 9150611975841031946284) (lf 103916265447573) (lf 103916265447573)) (node (lf 105784551419033653416149022) (lf 136347495645248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 1130514568150859812) (lf 3506491) (lf 3506491))) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 999881586957139990) (lf 1286173)) (node (lf 4765294659) (lf 963869282344288308) (lf 4765294659) (lf 4765294659)) (node (lf 135255904018598) (lf 1117004865827717196) (lf 135255904018598) (lf 135255904018598)) (node (lf 3441003) (lf 138001863196740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335431) (lf 98965106786356) (lf 999887087334047752) (lf 1335431)) (node (lf 12282290339) (lf 963856088204754972) (lf 828759099599880230) (lf 12282290339)) (node (lf 112713566560397) (lf 100064014581814) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 1130493675550572552) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293049477) (lf 9060728890) (lf 666609715362562060) (lf 95118293049477)) (node (lf 4228243499) (lf 1008900880973955116) (lf 936856480001867844) (lf 4228243499)) (node (lf 14295802005) (lf 123153758814266) (lf 14295802005) (lf 14295802005)) (node (lf 3293463) (lf 134702523662358) (lf 3293463) (lf 3293463))) (node (node (lf 3557007381) (lf 1026938371845161046) (lf 909815095591780372) (lf 3557007381)) (node (lf 101717107957911) (lf 8486322028001467220020) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821471) (lf 954875276826345544) (lf 17248821471) (lf 17248821471)) (node (lf 3211591) (lf 1130525563401519142) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638229) (lf 7896017197248293535772) (lf 936849887898239002) (lf 103914654638229)) (node (lf 55531042086981) (lf 1008905281033994292) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 963886876946251860) (lf 876645) (lf 876645)) (node (lf 3424633) (lf 138002266128458) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 98965375500340) (lf 765686708141637640) (lf 4630618117)) (node (lf 12416589961) (lf 1026906484061798428) (lf 909818391173873702) (lf 12416589961)) (node (lf 6375989319) (lf 116553870213178) (lf 6375989319) (lf 6375989319)) (node (lf 2056381) (lf 137997836943368) (lf 2056381) (lf 2056381))) (node (node (lf 647215) (lf 136347495432203) (lf 765699906978791436) (lf 647215)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 125351037042752) (lf 16711950549) (lf 16711950549)) (node (lf 3178789) (lf 1130507970409906202) (lf 3178789) (lf 3178789))) (node (node (lf 7822230220957683957892) (lf 136348770959450) (lf 7453367392674450538516) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 963869282075672628) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 1117010363385823304) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 138001058758704) (lf 3342673) (lf 3342673))) (node (node (lf 123705863938193) (lf 8486322014807327686684) (lf 882796797167697958) (lf 123705863938193)) (node (lf 47833655337027) (lf 100061598400566) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911023) (lf 116556689129556) (lf 16040911023) (lf 16040911023)) (node (lf 774704900767711243) (lf 7010393326728413020168) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 319495) (lf 1035927979182309430) (lf 7453340364479616499720) (lf 319495)) (node (lf 783720904639398026) (lf 8264952087519248678956) (lf 104465953243198) (lf 783720904639398026)) (node (lf 12396576851988690042896) (lf 136347495497786) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 137998105100300) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 7114129415) (lf 8191120057635816423436) (lf 3288473609)) (node (lf 3959873587) (lf 8412679162496524402732) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 1008922871206674496) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 138002669240400) (lf 3309873) (lf 3309873))) (node (node (lf 18790662152) (lf 125352782102539) (lf 87970997125142) (lf 18790662152)) (node (lf 69823350956087) (lf 1116991671688036404) (lf 69823350956087) (lf 69823350956087)) (node (lf 134155788124324) (lf 136347495776328) (lf 134155788124324) (lf 134155788124324)) (node (lf 3277151) (lf 134704134553680) (lf 3277151) (lf 3277151))) (node (node (lf 15235080355) (lf 954848888547180572) (lf 104464342630462) (lf 15235080355)) (node (lf 57729259970569) (lf 1116992771199598646) (lf 57729259970569) (lf 57729259970569)) (node (lf 1666396739890462770) (lf 1026943867054456922) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 85769020735499) (lf 8781316786604770230280) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548875) (lf 94567328858156) (lf 7453178234893030866952) (lf 548875)) (node (lf 15369281669) (lf 8412634117704157593628) (lf 765702101304426532) (lf 15369281669)) (node (lf 113263322349706) (lf 8412670160794827784246) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 1117018059967381604) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 125351036928011) (lf 999873891047030792) (lf 1155085)) (node (lf 103915460010125) (lf 954857684640153644) (lf 936853181466984510) (lf 103915460010125)) (node (lf 1744981) (lf 1117010363385823290) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 137998641971220) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 116557292978260) (lf 8781559983183671934988) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1116987273641803820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123160269340878) (lf 1117015860944044096) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 1130496976098770982) (lf 3309887) (lf 3309887))) (node (node (lf 156132597514252) (lf 7527046286976412385308) (lf 765699907918315546) (lf 156132597514252)) (node (lf 97322144410151951708749891) (lf 9150548929844295155764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500755017) (lf 8486529206778466173004) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244399) (lf 1130534361507938372) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597579) (lf 954862086377865268) (lf 738665110377365512) (lf 1597579)) (node (lf 15503646887) (lf 9150548916650155622428) (lf 101166210400294) (lf 15503646887)) (node (lf 936861435992506508) (lf 1008906380545622070) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 1130500272620437512) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 116553870213131) (lf 666609717644263436) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 94566456229932) (lf 909834883848290372) (lf 7449600047)) (node (lf 52232641372183) (lf 125352782102586) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522841) (lf 1130514567211335702) (lf 3522841) (lf 3522841))) (node (node (lf 46732801187861) (lf 1117010364392734806) (lf 828753600833699860) (lf 46732801187861)) (node (lf 135802102669479) (lf 98960878813236) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304993) (lf 1117004865827602504) (lf 15101304993) (lf 15101304993)) (node (lf 3342663) (lf 1130534359494672422) (lf 3342663) (lf 3342663))) (node (node (lf 6936696433977169445004) (lf 8486313007608072929308) (lf 855768598575562778) (lf 6936696433977169445004)) (node (lf 117111747289283) (lf 1026919679543509044) (lf 117111747289283) (lf 117111747289283)) (node (lf 827437) (lf 116556688998484) (lf 827437) (lf 827437)) (node (lf 3539321) (lf 138002668781648) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 98965107228724) (lf 7010555456314998652936) (lf 10000343173)) (node (lf 101166211170440) (lf 9150620974244193681436) (lf 792726997603581994) (lf 101166211170440)) (node (lf 14966989007) (lf 125351036977210) (lf 14966989007) (lf 14966989007)) (node (lf 2007261) (lf 1130485979237498892) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 9329164352) (lf 909815095054909452) (lf 1433745)) (node (lf 11879702701) (lf 8486421102795223040044) (lf 11879702701) (lf 11879702701)) (node (lf 16644833492) (lf 8456306752) (lf 16644833492) (lf 16644833492)) (node (lf 3211559) (lf 1130517866014703642) (lf 3211559) (lf 3211559))) (node (node (lf 5838659603) (lf 9329164378) (lf 936830091722801172) (lf 5838659603)) (node (lf 1414164371814629402) (lf 1035926877187342388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 126450683035720) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 1130514568956166192) (lf 3490133) (lf 3490133))) (node (node (lf 123156108116112) (lf 85766202408988) (lf 101166882226224) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 100062672142390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248690353) (lf 117656200626262) (lf 17248690353) (lf 17248690353)) (node (lf 85771235573788) (lf 630578721601978376) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1368199) (lf 100064618856502) (lf 8781505937789120135176) (lf 1368199)) (node (lf 1417261) (lf 9150395803058917769260) (lf 104465953521726) (lf 1417261)) (node (lf 15101206735) (lf 1008918473160097850) (lf 15101206735) (lf 15101206735)) (node (lf 3293443) (lf 134699570495500) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 136348770959432) (lf 7010555458514021908492) (lf 10805715085)) (node (lf 12148170899) (lf 963864886713696300) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1117009263874179136) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 138004682506350) (lf 3424565) (lf 3424565))) (node (node (lf 50029859676187) (lf 1117019159478976523) (lf 87970997403670) (lf 50029859676187)) (node (lf 69823216705583) (lf 918833286070501428) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 8486457149184428113996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 16845832296) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 1026906483658850332) (lf 936856485370658884) (lf 1351717)) (node (lf 50033081294923) (lf 100061598515254) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 125351439925338) (lf 2007219) (lf 2007219)) (node (lf 85770362912779) (lf 828744803935240200) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 747685508200841224) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 918820094346887196) (lf 792723699068698660) (lf 1368103)) (node (lf 44535388921869) (lf 963870381855916086) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 1117019159881777254) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 126453166161978) (lf 720657313635139596) (lf 42334217805837)) (node (lf 846771849111306380) (lf 94565114003500) (lf 7674755366246876266558) (lf 846771849111306380)) (node (lf 1531270608053633044) (lf 126450683035706) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 134700107366420) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 116555346771979) (lf 738678309751390228) (lf 12013723795)) (node (lf 1499191) (lf 819754092523339828) (lf 1499191) (lf 1499191)) (node (lf 14967029966) (lf 1117018059967332416) (lf 14967029966) (lf 14967029966)) (node (lf 3440961) (lf 1130507971215212582) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397517) (lf 774704904928591900) (lf 909815095994433562) (lf 88521223397517)) (node (lf 14161633475) (lf 1035926877187555380) (lf 14161633475) (lf 14161633475)) (node (lf 1621361843598295112) (lf 1035940071595622476) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3359091) (lf 134705073340486) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 98965106933812) (lf 828753600028393480) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 1116978477548650524) (lf 101166210678822) (lf 12416508069)) (node (lf 1695823) (lf 1026920779055136822) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 1103489669972656136) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 139271) (lf 6040322059) (lf 7453160222693544607756) (lf 139271)) (node (lf 16040468655) (lf 94564040376364) (lf 111057654333510) (lf 16040468655)) (node (lf 12618104422856248573974) (lf 136347495776314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277083) (lf 137998776467478) (lf 3277083) (lf 3277083))) (node (node (lf 99516339626117) (lf 123151745499147) (lf 855785094202769428) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1026919677798334516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 116555346772040) (lf 17248821409) (lf 17248821409)) (node (lf 3195211) (lf 1130507971483648042) (lf 3195211) (lf 3195211))) (node (node (lf 8117414155484147122316) (lf 819740897981153308) (lf 84669375234074) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 1116991671688314932) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 9150593983432754987092) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 1130534363252768862) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 100064886734902) (lf 882806691161735176) (lf 11074117765)) (node (lf 32438747504683) (lf 1116978477951549468) (lf 7453340383171314171946) (lf 32438747504683)) (node (lf 16040845519) (lf 8456241210) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 1130493675819008012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433735) (lf 116557561364552) (lf 738667309400621068) (lf 1433735)) (node (lf 1450157) (lf 954857685043019820) (lf 1450157) (lf 1450157)) (node (lf 1558297154224275530) (lf 1008918473160097856) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 137999716450340) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546408279781031942) (lf 1117015861950873696) (lf 909808495569223700) (lf 84023517546408279781031942)) (node (lf 12685058205) (lf 918833285130944564) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 123152416637000) (lf 7047258149) (lf 7047258149)) (node (lf 3424599) (lf 138000521297968) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 85767947239452) (lf 107764488863812) (lf 2885984291)) (node (lf 44535120453701) (lf 918834384642506806) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753461969072) (lf 8486529212276024311894) (lf 140753461969072) (lf 140753461969072)) (node (lf 85771235688476) (lf 6124985639985762959368) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 9740205138888510980100) (lf 9328656442) (lf 8191237149027105013768) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 819749695013699628) (lf 107764488405060) (lf 24741897609229)) (node (lf 15101206673) (lf 1117004865827602490) (lf 15101206673) (lf 15101206673)) (node (lf 3514795) (lf 1130488178797658132) (lf 3514795) (lf 3514795))) (node (node (lf 11879456905) (lf 963882479503720524) (lf 882806691430170636) (lf 11879456905)) (node (lf 1482805) (lf 94565114265644) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 1035945568885194816) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408183) (lf 1130496975964553252) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707987) (lf 126453166358630) (lf 101165136658454) (lf 50031738707987)) (node (lf 1564854) (lf 918833288486420532) (lf 1564854) (lf 1564854)) (node (lf 108203214782563847118798886) (lf 963882476483821644) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 134702925660222) (lf 3539297) (lf 3539297))) (node (node (lf 10773348923200854310916) (lf 85770363207708) (lf 114359947362374) (lf 10773348923200854310916)) (node (lf 50033081278531) (lf 1116992771199664182) (lf 50033081278531) (lf 50033081278531)) (node (lf 2023603) (lf 126452293746778) (lf 2023603) (lf 2023603)) (node (lf 819749693805658123) (lf 7453160220494521352200) (lf 819749693805658123) (lf 819749693805658123)))))) (node (node (node (node (node (lf 90117) (lf 94562295316491) (lf 6125012661583527231496) (lf 90117)) (node (lf 125905692565667) (lf 1026906483658915868) (lf 999913477223727184) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 8412634131997808754742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 9150612004428334268512) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 117653516009483) (lf 74773770584072) (lf 221195)) (node (lf 3288702989) (lf 8412535047308448284716) (lf 936859785516154954) (lf 3288702989)) (node (lf 6107619411) (lf 116555346772026) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 1130496974890811412) (lf 3227913) (lf 3227913))) (node (node (lf 7674638256168252833928) (lf 112159515033676) (lf 7453340366678639755276) (lf 7674638256168252833928)) (node (lf 103915996995749) (lf 1008900881645305900) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364451415) (lf 125351037190208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 1130507971080994852) (lf 3391803) (lf 3391803))) (node (node (lf 10470252682) (lf 9329164394) (lf 882787997316579350) (lf 10470252682)) (node (lf 21475369022) (lf 954862084163272756) (lf 21475369022) (lf 21475369022)) (node (lf 1108016365720846502) (lf 963882478899740748) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3228009) (lf 134702925938750) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597573) (lf 819754097556504628) (lf 87970057601032) (lf 1597573)) (node (lf 10847144912192639614982) (lf 954848890023739420) (lf 7010528451209908797478) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 1008906378532306998) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 1130485978969063432) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 136348502523962) (lf 828743704692031500) (lf 95118293082253)) (node (lf 4228259887) (lf 954857684640202796) (lf 8781650082664010203198) (lf 4228259887)) (node (lf 117112149942421) (lf 1035951066443415610) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 1130494776001740822) (lf 3211543) (lf 3211543))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 855771900063236116) (lf 1220629)) (node (lf 11437512780695877238806) (lf 819754094268170292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 23623114832) (lf 136347495776320) (lf 23623114832) (lf 23623114832)) (node (lf 3227973) (lf 1130514568285077542) (lf 3227973) (lf 3227973))) (node (node (lf 103914386186381) (lf 810733699665920028) (lf 855785094605422618) (lf 103914386186381)) (node (lf 46734412161093) (lf 8486511179185817124916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181262891) (lf 1117004866230616140) (lf 7181262891) (lf 7181262891)) (node (lf 3252619) (lf 138004682096710) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 1035926879402246196) (lf 747672311913824264) (lf 4630585349)) (node (lf 12416589989) (lf 9150593952646429409308) (lf 8191210143922015158310) (lf 12416589989)) (node (lf 5302214727) (lf 1116992771602710582) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 1130517864806744072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 385035) (lf 7114063883) (lf 7453178237092054122508) (lf 385035)) (node (lf 16040452263) (lf 1116987273641525292) (lf 936859780147445834) (lf 16040452263)) (node (lf 15101255893) (lf 117653516124224) (lf 15101255893) (lf 15101255893)) (node (lf 3440925) (lf 1130496975293464602) (lf 3440925) (lf 3440925))) (node (node (lf 954848892909928580) (lf 126453166162010) (lf 101165002719252) (lf 954848892909928580)) (node (lf 12416639157) (lf 98960878862388) (lf 12416639157) (lf 12416639157)) (node (lf 7181492323) (lf 1026938369496236104) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 1130525563669954602) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 819740900128636956) (lf 765703206855852070) (lf 4228112407)) (node (lf 1026932878448541828) (lf 918834384642457654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503584176538449985582) (lf 1026937271729553492) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539327) (lf 5682227753418909384712) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 963870384875814966) (lf 101164197412872) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 7527082324569524437036) (lf 855785096081817648) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 125351037042746) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 1130500272888872972) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 123154362794056) (lf 7010528436916257636364) (lf 1140957193)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 112158642372672) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 134703329050692) (lf 3178801) (lf 3178801))) (node (node (lf 117659959222406) (lf 1035953267949748324) (lf 8191048005539336503318) (lf 117659959222406)) (node (lf 35738356244527) (lf 1026919677798449204) (lf 35738356244527) (lf 35738356244527)) (node (lf 134155788370116) (lf 126450951569480) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490139) (lf 16845832262) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 85770363158556) (lf 12349341800) (lf 15235063971)) (node (lf 57729259986953) (lf 1026920777310011446) (lf 57729259986953) (lf 57729259986953)) (node (lf 811091) (lf 1035945570495938646) (lf 811091) (lf 811091)) (node (lf 1026906486276390940) (lf 7674512142180183867400) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 286727) (lf 94567328710700) (lf 7010456377123196321800) (lf 286727)) (node (lf 15369347237) (lf 85770363273244) (lf 7010510435711887654948) (lf 15369347237)) (node (lf 927853687049044106) (lf 918834387998048310) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 123153758896224) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 9328869434) (lf 909801898499457032) (lf 1269899)) (node (lf 95119232770189) (lf 94562295431212) (lf 7674728344649111994430) (lf 95119232770189)) (node (lf 14295916691) (lf 1008923970718318650) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 138001058529300) (lf 3195149) (lf 3195149))) (node (node (lf 5570207763) (lf 112158642372619) (lf 909804095509413900) (lf 5570207763)) (node (lf 101716973625493) (lf 1026915281496997932) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424664121374) (lf 8456454208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 1130525563267301412) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 6715389547731715719196) (lf 82470351978518) (lf 15944730714125)) (node (lf 5033730115) (lf 8412679166894570913844) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 112158642487372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 1130517868833275972) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597575) (lf 98965375221812) (lf 87970057879560) (lf 1597575)) (node (lf 15503515811) (lf 8412679153700431380508) (lf 8781442903887011250214) (lf 15503515811)) (node (lf 121510062301381) (lf 8412724203990356328502) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 1103473177297993736) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552835717) (lf 8456192011) (lf 7453151215494289850380) (lf 112711552835717)) (node (lf 7449468971) (lf 1026915279751872556) (lf 999906875724578884) (lf 7449468971)) (node (lf 121510330671253) (lf 1035953265466703930) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408153) (lf 138001058545686) (lf 3408153) (lf 3408153))) (node (node (lf 5704491029) (lf 1035945571099918422) (lf 999887088139354132) (lf 5704491029)) (node (lf 105015777091751) (lf 819754095341912116) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321377) (lf 1026932871938015304) (lf 15101321377) (lf 15101321377)) (node (lf 3227975) (lf 134701315325990) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682645) (lf 810733700873879580) (lf 855768596293861402) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 8486529193584326639668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876621) (lf 1008922871206723668) (lf 876621) (lf 876621)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 1116991672695062580) (lf 7453250292487068925960) (lf 2483200005)) (node (lf 828759099600830600) (lf 9150611967044938924060) (lf 8781559997477323096102) (lf 828759099600830600)) (node (lf 7449731143) (lf 117653516058682) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 1130534357481406472) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 136348770959424) (lf 101165808320524) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 918828888023990316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034138836) (lf 126450682888256) (lf 15034138836) (lf 15034138836)) (node (lf 3195173) (lf 1130511268944838682) (lf 3195173) (lf 3195173))) (node (node (lf 954862087519248516) (lf 8456454151) (lf 7674728321559367811092) (lf 954862087519248516)) (node (lf 136351858475188) (lf 98962086821940) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369789603) (lf 117656200593480) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 1130507971886301232) (lf 3375445) (lf 3375445))) (node (node (lf 10805805200) (lf 819740901202378780) (lf 999890387479543846) (lf 10805805200)) (node (lf 56630687899719) (lf 1008906378532044854) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 1008923970718351446) (lf 131407076245678) (lf 131407076245678)) (node (lf 810733698323546123) (lf 630578719320277000) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 581639) (lf 100064887128118) (lf 7674701293364533772296) (lf 581639)) (node (lf 95669055742090) (lf 8412526040109193527340) (lf 909831590682116158) (lf 95669055742090)) (node (lf 12396644407632502259728) (lf 8456306746) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 1130514566540247052) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 9060565064) (lf 765688909446594572) (lf 5435957257)) (node (lf 3959840803) (lf 8486466138791496826924) (lf 3959840803) (lf 3959840803)) (node (lf 14832803997) (lf 1026937269984591936) (lf 14832803997) (lf 14832803997)) (node (lf 3326257) (lf 138003608764510) (lf 3326257) (lf 3326257))) (node (node (lf 18790645768) (lf 126450951569419) (lf 909815095725998102) (lf 18790645768)) (node (lf 69823350956079) (lf 98964502806580) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 8456585288) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 138002669437008) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 963856087936139292) (lf 909831589071503422) (lf 12013887651)) (node (lf 57729796874249) (lf 100064014368822) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 1035951066443415642) (lf 2023669) (lf 2023669)) (node (lf 85771235967004) (lf 5682272789415183171592) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 286739) (lf 1026915279751708679) (lf 7674539163777948139528) (lf 286739)) (node (lf 125906229502117) (lf 8486421093999130017820) (lf 765702103586127908) (lf 125906229502117)) (node (lf 1679437) (lf 8486457137089800208438) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 125352782151780) (lf 8523817079) (lf 8523817079))) (node (node (lf 24740957921293) (lf 125353654517818) (lf 1071931485487693832) (lf 24740957921293)) (node (lf 846773498580123812) (lf 94564040261676) (lf 999903577189695550) (lf 846773498580123812)) (node (lf 46734814781461) (lf 117656200593466) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 1130514567077117972) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 1026937269984591883) (lf 7010438369321756573716) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 94566456573996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034212566) (lf 123153758814272) (lf 15034212566) (lf 15034212566)) (node (lf 3350935) (lf 1130500274633703462) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 7822194192156302082076) (lf 101165808435226) (lf 1279038238836817932)) (node (lf 13624713411) (lf 963869284760207412) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1026932872340865100) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 138002265882694) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 963869285364187188) (lf 7453223270889304653832) (lf 1335443)) (node (lf 127005875298467) (lf 1008892084881145884) (lf 909828290939273254) (lf 127005875298467)) (node (lf 990906280989769868) (lf 8486529194683838267446) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117028512710705334) (lf 134702523547656) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7527046280383705464964) (lf 117656804573248) (lf 8781316788803793485836) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 918828887084433452) (lf 8191291225207982391364) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 126450951569466) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162395) (lf 1130517865746268182) (lf 3162395) (lf 3162395))) (node (node (lf 99516339626131) (lf 117656804900950) (lf 7674593213570546450452) (lf 99516339626131)) (node (lf 105015642742935) (lf 954862082686664756) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709890896033) (lf 112158642372680) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424585) (lf 1103478677137915946) (lf 3424585) (lf 3424585))) (node (node (lf 8117288054694580748428) (lf 810733701947621404) (lf 7674728324857902694426) (lf 8117288054694580748428)) (node (lf 125907840311491) (lf 1035926877456089140) (lf 125907840311491) (lf 125907840311491)) (node (lf 630829) (lf 8412724220483030745172) (lf 630829) (lf 630829)) (node (lf 3187075) (lf 1130534362313244752) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 98964502642699) (lf 792708305905909768) (lf 11074084997)) (node (lf 101166882275464) (lf 1035913684658733084) (lf 792726999885283370) (lf 101166882275464)) (node (lf 16040730831) (lf 126450682822714) (lf 16040730831) (lf 16040730831)) (node (lf 2007229) (lf 1130488178260787212) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 112159246352456) (lf 87970326315020) (lf 1695889)) (node (lf 11879702701) (lf 918828889097732140) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 954875276826345536) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 1130525562596212762) (lf 3227943) (lf 3227943))) (node (node (lf 3691241495) (lf 1026943869403299936) (lf 999880487445512212) (lf 3691241495)) (node (lf 1414164371814563866) (lf 98963160563764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 136347495645256) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 1130517867491098672) (lf 3539285) (lf 3539285))) (node (node (lf 15033704592) (lf 85766739279900) (lf 96767761514544) (lf 15033704592)) (node (lf 98531217821732469624815622) (lf 1116992771199549494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17181819088) (lf 8486511197877514797142) (lf 17181819088) (lf 17181819088)) (node (lf 85766202163211) (lf 5534689829625983565832) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1122313) (lf 100064014286859) (lf 882780298453483528) (lf 1122313)) (node (lf 26941055131685) (lf 810742499382820908) (lf 107764488126532) (lf 26941055131685)) (node (lf 15101206733) (lf 1026932871938015290) (lf 15101206733) (lf 15101206733)) (node (lf 3318163) (lf 137998105378828) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 8456306695) (lf 792710504929165324) (lf 11879456909)) (node (lf 12282388643) (lf 1008900880974168108) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 116556688949312) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 1103473179177041956) (lf 3506485) (lf 3506485))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 828753600967917590) (lf 50029725442067)) (node (lf 69823216705567) (lf 8412634130898297126964) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029808365607) (lf 954875278302806092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 134706147819630) (lf 3440993) (lf 3440993))) (node (node (lf 55528894341157) (lf 1035913683047809052) (lf 999906880153960516) (lf 55528894341157)) (node (lf 58829174317131) (lf 1026920777310076982) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056439) (lf 1117018059967332442) (lf 2056439) (lf 2056439)) (node (lf 85771236130844) (lf 7010438362724686807048) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 765699906710355976) (lf 1106053)) (node (lf 56628540137507) (lf 954848888949997596) (lf 792723701350400036) (lf 56628540137507)) (node (lf 42336231399437) (lf 8412679167994082541622) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 136347898544234) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 7114014727) (lf 6051198665889813790732) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 1116987273641410604) (lf 909831585313407038) (lf 846773498580074636)) (node (lf 1531270608053633044) (lf 7114276922) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 137998642249748) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 116557561544788) (lf 747685509006147604) (lf 14161207443)) (node (lf 34638307581975) (lf 819754093060210740) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 125352782102592) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 1130511269750145062) (lf 3506497) (lf 3506497))) (node (node (lf 103914654638235) (lf 9150359765465805717532) (lf 999887088542007322) (lf 103914654638235)) (node (lf 15235375299) (lf 98963160776756) (lf 15235375299) (lf 15235375299)) (node (lf 7449960523) (lf 9150621000632472748108) (lf 7449960523) (lf 7449960523)) (node (lf 3391859) (lf 138003608223814) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 98962086723595) (lf 7010510420318724866056) (lf 1089541)) (node (lf 11208532105) (lf 85770363420700) (lf 1071957877524906022) (lf 11208532105)) (node (lf 5436465227) (lf 1035927976967716918) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 1130511267736879112) (lf 25233924214) (lf 25233924214))) (node (node (lf 253969) (lf 123151745286155) (lf 720660612170072076) (lf 253969)) (node (lf 11745452199) (lf 1008900880974020652) (lf 1071967769371164742) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 8456585274) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293467) (lf 1130534358420930582) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670533) (lf 125351037190155) (lf 882806691967041556) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1035926877187293236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9445746397716005126304) (lf 1117009263874179144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244363) (lf 1130511270018580522) (lf 3244363) (lf 3244363))) (node (node (lf 8117414157133615890572) (lf 819740898383806492) (lf 7674755346455666966554) (lf 8117414157133615890572)) (node (lf 125907840311429) (lf 98964503085108) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324303) (lf 1008922873220038740) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 134706147213416) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 100059853537291) (lf 101164197134344) (lf 13221601413)) (node (lf 58827831877675) (lf 6715425585324827770924) (lf 855777394668585002) (lf 58827831877675)) (node (lf 1071978771065200842) (lf 116553870278714) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1720444884563640414) (lf 1130494775330652172) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695879) (lf 117656804573256) (lf 738667311682322444) (lf 1695879)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275482) (lf 1026932871938015296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 137999850668070) (lf 3162411) (lf 3162411))) (node (node (lf 118209782145171) (lf 123154363039840) (lf 936830093333495828) (lf 118209782145171)) (node (lf 12684992669) (lf 954862082686779444) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 123153758814280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 1130534360165761072) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 1008892084880883740) (lf 12349341766) (lf 2886000675)) (node (lf 57729259987013) (lf 954863182198341686) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181573296) (lf 1026938369899003990) (lf 17181573296) (lf 17181573296)) (node (lf 918820095219302428) (lf 828743704423596040) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 9731907717) (lf 9060286522) (lf 882780300735184904) (lf 9731907717)) (node (lf 3020251173) (lf 7527091331768779194412) (lf 111063023042630) (lf 3020251173)) (node (lf 1008921229322190992) (lf 112158642372666) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3547567) (lf 137999447916564) (lf 3547567) (lf 3547567))) (node (node (lf 14026940553) (lf 112156226453515) (lf 101164465569804) (lf 14026940553)) (node (lf 169328347856932) (lf 1116987273641672748) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701911) (lf 117654858416192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 1103478676735262756) (lf 3424567) (lf 3424567))) (node (node (lf 85231410240267290920763402) (lf 136347495776267) (lf 936849887629803542) (lf 85231410240267290920763402)) (node (lf 1564846) (lf 954862083089530932) (lf 1564846) (lf 1564846)) (node (lf 108203214755541699262988326) (lf 8412679180088710447180) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 138001460543550) (lf 3391845) (lf 3391845))) (node (node (lf 10773348927598900822020) (lf 918820090991411228) (lf 122056528871494) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 100064014434358) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 136347495776346) (lf 2056419) (lf 2056419)) (node (lf 819749699509993516) (lf 7674521149379438624776) (lf 819749699509993516) (lf 819749699509993516)))))) (node (node (node (node (node (lf 155653) (lf 94562832187399) (lf 6272586614173472079880) (lf 155653)) (node (lf 125906229436579) (lf 1035913683047874588) (lf 114359947558992) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 8486421108292781178934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 1026943868799320160) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 117657073008698) (lf 1071931485487415304) (lf 352267)) (node (lf 3020201997) (lf 8486322023603420708908) (lf 114361558171728) (lf 3020201997)) (node (lf 5839151171) (lf 1117009263874179130) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 1103478675661520916) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1117004865827602443) (lf 7674701295563557027852) (lf 1204243)) (node (lf 99517816152213) (lf 8486529189186280128556) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451407) (lf 126450683035712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 134701180829732) (lf 3440955) (lf 3440955))) (node (node (lf 85772310036618) (lf 136348502573176) (lf 909809593067552790) (lf 85772310036618)) (node (lf 21475369008) (lf 9150539922645040398388) (lf 21475369008) (lf 21475369008)) (node (lf 130857387704486) (lf 1026932871938129996) (lf 130857387704486) (lf 130857387704486)) (node (lf 3309929) (lf 138001460822078) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1138823) (lf 98960341893131) (lf 909815094786473992) (lf 1138823)) (node (lf 10847144912193109417990) (lf 9150539909450900865052) (lf 765703200816054310) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 1026920777310224438) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 1130488177992351752) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479126669) (lf 136347495383051) (lf 7010429357724455305228) (lf 112710479126669)) (node (lf 7449485359) (lf 963864884029161516) (lf 1071961172301643838) (lf 7449485359)) (node (lf 14832804037) (lf 123152416636986) (lf 14832804037) (lf 14832804037)) (node (lf 3227927) (lf 1130496975025029142) (lf 3227927) (lf 3227927))) (node (node (lf 3556941843) (lf 1008923970718318603) (lf 882793497827508244) (lf 3556941843)) (node (lf 11437512784544503480342) (lf 8264961099116549947444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321437) (lf 8456585280) (lf 15101321437) (lf 15101321437)) (node (lf 3342661) (lf 1103496269055787046) (lf 3342661) (lf 3342661))) (node (node (lf 121506572230797) (lf 7527082315773431414812) (lf 101165405093914) (lf 121506572230797)) (node (lf 55530505183301) (lf 1008905279691817012) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 963886874530332756) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 1130517869235929162) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 1035926877187244043) (lf 8781397851398063046664) (lf 1409392645)) (node (lf 11879620745) (lf 1008892086894460956) (lf 855775195645329446) (lf 11879620745)) (node (lf 6375989323) (lf 4832362554) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 1130525561388253192) (lf 2105595) (lf 2105595))) (node (node (lf 647179) (lf 9329000512) (lf 8191048000041778364428) (lf 647179)) (node (lf 16040583343) (lf 94566456295468) (lf 1071967769371410506) (lf 16040583343)) (node (lf 16711868629) (lf 6040387648) (lf 16711868629) (lf 16711868629)) (node (lf 3490077) (lf 1130500273828397082) (lf 3490077) (lf 3490077))) (node (node (lf 954862087519248530) (lf 7114276875) (lf 855765300040679444) (lf 954862087519248530)) (node (lf 136901614297269) (lf 918833285130879028) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181459523) (lf 1035945568885194824) (lf 7181459523) (lf 7181459523)) (node (lf 3211601) (lf 138000118644778) (lf 3211601) (lf 3211601))) (node (node (lf 6375596055) (lf 8264961085922410414108) (lf 792724804620124198) (lf 6375596055)) (node (lf 1026937276495052932) (lf 954863182198292534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538181550126) (lf 1035944470984310868) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 117656804573195) (lf 720652915320127496) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 73735) (lf 1026920777309929483) (lf 7231979435594699227144) (lf 73735)) (node (lf 90068884532267570048622602) (lf 7822230229749414133804) (lf 101166881488944) (lf 90068884532267570048622602)) (node (lf 53331750363153) (lf 126450682888250) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105569) (lf 138001058463756) (lf 2105569) (lf 2105569))) (node (node (lf 3288473613) (lf 125353386082376) (lf 765688907164893196) (lf 3288473613)) (node (lf 3557187619) (lf 954857687458938924) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 963886874261880896) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 16845635654) (lf 3211569) (lf 3211569))) (node (node (lf 1543675913) (lf 125353654567012) (lf 792721505414152214) (lf 1543675913)) (node (lf 35738356244511) (lf 1035926877187407924) (lf 35738356244511) (lf 35738356244511)) (node (lf 134155788370084) (lf 1117019159478976584) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539291) (lf 134703731900490) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 85766739329052) (lf 130854233047150) (lf 11476983971)) (node (lf 57729796874309) (lf 1035927976698970166) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 1117010363385987158) (lf 811059) (lf 811059)) (node (lf 1035913685262712860) (lf 8191020976244990836744) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 155659) (lf 918828891312324652) (lf 7231817306008113594376) (lf 155659)) (node (lf 12148056197) (lf 7896125283639350624284) (lf 828755800930730020) (lf 12148056197)) (node (lf 113263389532298) (lf 954863182601158710) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007253) (lf 1035953265735155812) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 123151745237003) (lf 8191291192222633558024) (lf 1400971)) (node (lf 103915728511141) (lf 94562832302124) (lf 8191237178713918963774) (lf 103915728511141)) (node (lf 14430134467) (lf 1026938369496236090) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 1130507970007253012) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 112159515197516) (lf 8191264172823892541452) (lf 1812127763)) (node (lf 103915996881045) (lf 1035922479409578028) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658223678075989245982) (lf 1026943867054456896) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211583) (lf 134701181108260) (lf 3211583) (lf 3211583))) (node (node (lf 1279038238836817932) (lf 774704902110019612) (lf 8191264178321450680342) (lf 1279038238836817932)) (node (lf 5570601027) (lf 8486466143189543338036) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 1008918473831350348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342701) (lf 1130525565414785092) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1204363) (lf 918833289358835764) (lf 1071944681372106760) (lf 1204363)) (node (lf 12282355879) (lf 8486466129995403804700) (lf 855785095410728998) (lf 12282355879)) (node (lf 114912724033677) (lf 8486511180285328752694) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 1130494775062216712) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552966797) (lf 9329164346) (lf 7674512144379207122956) (lf 112711552966797)) (node (lf 4228243495) (lf 94565114052652) (lf 107759119417412) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 125351439925306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3424537) (lf 1130507970141470742) (lf 3424537) (lf 3424537))) (node (node (lf 3556941829) (lf 1035945568885194763) (lf 87970863185940) (lf 3556941829)) (node (lf 105015777091735) (lf 819754096684089396) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025113761) (lf 1035940071326974024) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260743) (lf 137999850209318) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638221) (lf 8264952078723155656732) (lf 7453340374375221149722) (lf 103914654638221)) (node (lf 97926681079912863791333380) (lf 1026919678201331764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876589) (lf 1026937269984641108) (lf 876589) (lf 876589)) (node (lf 3473785) (lf 1130525566220091472) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 1116991671687872523) (lf 8191120055436793167880) (lf 4630814725)) (node (lf 101166882275492) (lf 1026906485403975708) (lf 828759099868315690) (lf 101166882275492)) (node (lf 7449862223) (lf 6040322106) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 1103463281961631756) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 9060728896) (lf 855771899526365196) (lf 1187979)) (node (lf 1369121227842879504) (lf 8265060173910305767468) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16644751572) (lf 7114129472) (lf 16644751572) (lf 16644751572)) (node (lf 3227941) (lf 137999044624410) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 9060728922) (lf 882786897804951572) (lf 1237015)) (node (lf 34638576050203) (lf 1008905279020466228) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 123151745499208) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 1130511270421233712) (lf 3391829) (lf 3391829))) (node (node (lf 123156108116112) (lf 9150404801462079504412) (lf 91270203375654) (lf 123156108116112)) (node (lf 56630687883331) (lf 1026920777309962294) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248936145) (lf 1026938369496268886) (lf 17248936145) (lf 17248936145)) (node (lf 810733704162213916) (lf 7453115184498247565320) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1122439) (lf 1116992772206690358) (lf 8191210127429340741640) (lf 1122439)) (node (lf 94569476931722) (lf 8486313016404165951532) (lf 936853188446388286) (lf 94569476931722)) (node (lf 123709085573325) (lf 954875276826345530) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227907) (lf 1130517865075179532) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 7114129419) (lf 8781415867995595816972) (lf 5436219409)) (node (lf 12282405043) (lf 963864885371519020) (lf 12282405043) (lf 12282405043)) (node (lf 14832738461) (lf 1035944469373550656) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 16442982504) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 126453166194790) (lf 936836693490270230) (lf 1269787)) (node (lf 69823350956063) (lf 7822338320538517733428) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616135) (lf 136347898544200) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342687) (lf 138003608961118) (lf 3342687) (lf 3342687))) (node (node (lf 15235113123) (lf 85767947288604) (lf 999903581619077182) (lf 15235113123)) (node (lf 12101532526851584983048) (lf 954863182198407222) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2056437) (lf 1117015860944044122) (lf 2056437) (lf 2056437)) (node (lf 1116978477548142603) (lf 720658412878348296) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 548883) (lf 1035922479140667403) (lf 8191047997842755108872) (lf 548883)) (node (lf 125906229436549) (lf 918820093004709916) (lf 828759099465662500) (lf 125906229436549)) (node (lf 44535388921925) (lf 954863183674900534) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 1117018060370149476) (lf 8121147495) (lf 8121147495))) (node (node (lf 42333143965709) (lf 126452897726522) (lf 5534689831825006821388) (lf 42333143965709)) (node (lf 792728653582860428) (lf 1008900880973905964) (lf 104460584534078) (lf 792728653582860428)) (node (lf 186922681647172) (lf 123151745499194) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162383) (lf 1130517865612050452) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 720660612706942996) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1116987274044571692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034212558) (lf 1035953265466703936) (lf 15034212558) (lf 15034212558)) (node (lf 3375425) (lf 134702523793446) (lf 3375425) (lf 3375425))) (node (node (lf 156132597465100) (lf 774704903854850076) (lf 855771900465889306) (lf 156132597465100)) (node (lf 14161584323) (lf 1008905279020679220) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311524) (lf 9150611993433217990732) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309935) (lf 134704133701702) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 963869282075574283) (lf 8191093033839028895752) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1026906483659063324) (lf 936849888703545382) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 1026920777712959542) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 138001058430984) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980976582794) (lf 117653516058635) (lf 720658413146783756) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 954857684640268332) (lf 936856481612562500) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 1117019159478976570) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195163) (lf 1130525562327777302) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 117656200593419) (lf 828755799856988180) (lf 117108525670547)) (node (lf 135801968320663) (lf 98962086772788) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821457) (lf 1026937269984591944) (lf 17248821457) (lf 17248821457)) (node (lf 3457353) (lf 1130500274902138922) (lf 3457353) (lf 3457353))) (node (node (lf 8117414157133615939732) (lf 9150395794262824747036) (lf 882790196339834906) (lf 8117414157133615939732)) (node (lf 125908377182403) (lf 9150620987438333214772) (lf 125908377182403) (lf 125908377182403)) (node (lf 1639368545190641708) (lf 8486511196778003169364) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 3219847) (lf 134705073422430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 98965375664180) (lf 7453277314084833198088) (lf 13221568645)) (node (lf 101166882259080) (lf 1116978477548781596) (lf 101166478835754) (lf 101166882259080)) (node (lf 14966972619) (lf 7114063930) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 137999447851020) (lf 1810621) (lf 1810621))) (node (node (lf 1433739) (lf 112159514787912) (lf 828752500785184780) (lf 1433739)) (node (lf 1450159) (lf 9150503889449974857772) (lf 1450159) (lf 1450159)) (node (lf 52232909840411) (lf 963882476215304256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 137999044902938) (lf 3260711) (lf 3260711))) (node (node (lf 5838725143) (lf 1035951068658057312) (lf 81370840350740) (lf 5838725143)) (node (lf 1414162721943142426) (lf 1116991671687970868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806309) (lf 8456454216) (lf 6778806309) (lf 6778806309)) (node (lf 3359063) (lf 1130525564072607792) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 918820090991296540) (lf 1071953479075741744) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 100064014319670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17181819056) (lf 1008923971389489238) (lf 17181819056) (lf 17181819056)) (node (lf 85771235622940) (lf 5682263782215928414216) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 4899020805) (lf 100064887291958) (lf 7453367386077380771848) (lf 4899020805)) (node (lf 26941055131661) (lf 819749694074175532) (lf 909834889216999492) (lf 26941055131661)) (node (lf 123709085556881) (lf 1035940071326974010) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 1130534357749841932) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 9060728904) (lf 792710507210866700) (lf 14026940557)) (node (lf 12282388627) (lf 1026915279752085548) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034767) (lf 117653784674368) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522869) (lf 1130494776941264932) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 126452897923174) (lf 7010510428015306260502) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 918833287144243252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 9150539935839179931724) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 138004682702958) (lf 3490145) (lf 3490145))) (node (node (lf 55528894275589) (lf 85769021030428) (lf 107762877792324) (lf 55528894275589)) (node (lf 50032947060803) (lf 1035927976699035702) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 125352782102618) (lf 2023651) (lf 2023651)) (node (lf 810742494416699403) (lf 7231799291609604079624) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 101165808287752) (lf 1138821)) (node (lf 56628540203047) (lf 8265096193911231774748) (lf 855785095276511268) (lf 56628540203047)) (node (lf 5167996941) (lf 8486466144289054965814) (lf 5167996941) (lf 5167996941)) (node (lf 8523800663) (lf 1130480481410842632) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 7114014731) (lf 6124985642184786214924) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 94566456180780) (lf 8191291221909447508030) (lf 1433647)) (node (lf 186922681532436) (lf 136347495645242) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293455) (lf 1130534358286712852) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 116556688949259) (lf 765699907515662356) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 7527091336166825705524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556818512) (lf 126450951569472) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522881) (lf 134701315047462) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682651) (lf 6715425576528734748700) (lf 87971265839130) (lf 121506840682651)) (node (lf 1017928978064244931) (lf 1116991671688183860) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449960491) (lf 1035940072937799756) (lf 7449960491) (lf 7449960491)) (node (lf 3424627) (lf 16442523718) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 98965375369268) (lf 747672309632122888) (lf 872488965)) (node (lf 12416589991) (lf 8412724189696705167388) (lf 7231979452087373643814) (lf 12416589991)) (node (lf 5436465223) (lf 1035927978309894198) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 134699301781512) (lf 25233924200) (lf 25233924200))) (node (node (lf 385041) (lf 125353654517824) (lf 6272586616372495335436) (lf 385041)) (node (lf 12819226795) (lf 1026915279751938092) (lf 999913472794427462) (lf 12819226795)) (node (lf 14967038103) (lf 136347898544186) (lf 14967038103) (lf 14967038103)) (node (lf 3326235) (lf 137999447965722) (lf 3326235) (lf 3326235))) (node (node (lf 117110136348821) (lf 125353654517850) (lf 101165002440724) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 98963160514612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 116556688949320) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 138000118366250) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 819740898920677404) (lf 936833391868379162) (lf 2080595991)) (node (lf 125908377182341) (lf 1116991672091082804) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438291535) (lf 8486529211176512684116) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408255) (lf 138004682096744) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 100064886784054) (lf 909828288926007304) (lf 11074183301)) (node (lf 58827831894059) (lf 810742494819418156) (lf 8781505956480817807402) (lf 58827831894059)) (node (lf 1712209) (lf 117653516124218) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 1103475376589717516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695919) (lf 117657073008712) (lf 828753600296828940) (lf 1695919)) (node (lf 1450129) (lf 8412670155297269645356) (lf 1450129) (lf 1450129)) (node (lf 1558297154224209946) (lf 1035940071326974016) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 138000119103530) (lf 3195179) (lf 3195179))) (node (node (lf 100065692762246) (lf 123153758814219) (lf 999880488116797460) (lf 100065692762246)) (node (lf 103915929829532) (lf 963869282075738164) (lf 103915929829532) (lf 103915929829532)) (node (lf 6778560549) (lf 125351439925320) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 138001461477438) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 1026906483658801180) (lf 111063023747146) (lf 11208532131)) (node (lf 40136939708425) (lf 963870381587300406) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 9150611998930776129622) (lf 974947) (lf 974947)) (node (lf 954848892238331932) (lf 7231790284410349322248) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 79174032212100) (lf 9328721978) (lf 909801896486158344) (lf 79174032212100)) (node (lf 3020251149) (lf 7822239236948668891180) (lf 114361557975110) (lf 3020251149)) (node (lf 1728595) (lf 116554273030202) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 1103472078591655956) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 112159514902604) (lf 909828289194442764) (lf 11879587985)) (node (lf 169328347856916) (lf 94566456442924) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701903) (lf 1117010363385823296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506487) (lf 1130500274499485732) (lf 3506487) (lf 3506487))) (node (node (lf 85232590831888008332066826) (lf 136348770959466) (lf 999900282413105174) (lf 85232590831888008332066826)) (node (lf 12819284142) (lf 8265096207105371308084) (lf 12819284142) (lf 12819284142)) (node (lf 131407143526567) (lf 8486466156383682871372) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 1130514569895690302) (lf 3457383) (lf 3457383))) (node (node (lf 11611185315) (lf 954848888547246108) (lf 10738270278) (lf 11611185315)) (node (lf 58829979607107) (lf 7822338321638029361206) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 8456585306) (lf 2056403) (lf 2056403)) (node (lf 94561892663303) (lf 8191029983444245594120) (lf 94561892663303) (lf 94561892663303)))))) (node (node (node (node (node (lf 286725) (lf 94567060275244) (lf 6493947543058389352456) (lf 286725)) (node (lf 12148121765) (lf 85769021095964) (lf 122056528953438) (lf 12148121765)) (node (lf 113813212455107) (lf 918834386655871030) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 1035951068054077536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 9060433978) (lf 7674755336560062316552) (lf 614411)) (node (lf 97318390292645) (lf 819749697295401004) (lf 130854232637544) (lf 97318390292645)) (node (lf 14430150867) (lf 116556688949306) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 1130500273425743892) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 1117004867103031372) (lf 8191210129628363997196) (lf 1543675923)) (node (lf 103916265447589) (lf 1026915280154820652) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418639) (lf 7114276928) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473723) (lf 137999715713060) (lf 3473723) (lf 3473723))) (node (node (lf 10403070090) (lf 136348771008632) (lf 936831191234428950) (lf 10403070090)) (node (lf 1597507) (lf 954862085505450036) (lf 1597507) (lf 1597507)) (node (lf 135255434215590) (lf 112157300310092) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342697) (lf 1130534361105285182) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1204359) (lf 98965375156276) (lf 936836692550746120) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 954848891365916700) (lf 8781415882289246978086) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1035927976699183158) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 137999447818248) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552868493) (lf 136348770959418) (lf 7231790286609372577804) (lf 112711552868493)) (node (lf 3154468903) (lf 94564040310828) (lf 909834881834991684) (lf 3154468903)) (node (lf 14832803989) (lf 1117015860944044090) (lf 14832803989) (lf 14832803989)) (node (lf 3277079) (lf 1130500273559961622) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 1008923973604081750) (lf 87970862907412) (lf 29139004465171)) (node (lf 101717107957927) (lf 8412535051706494795828) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321425) (lf 136347898544192) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 1130517866820010022) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 7822230220953321111580) (lf 909828290133966874) (lf 88521223348365)) (node (lf 55531042054213) (lf 9150593965840568942644) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164155175485482) (lf 8486466160781729382484) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408249) (lf 1130525565817438282) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 98965107064884) (lf 7010528434717234380808) (lf 2483134469)) (node (lf 12416491657) (lf 8486529180390187106332) (lf 909818389160575014) (lf 12416491657)) (node (lf 7449731147) (lf 112155286831162) (lf 7449731147) (lf 7449731147)) (node (lf 2056413) (lf 134699302060040) (lf 2056413) (lf 2056413))) (node (node (lf 647199) (lf 136348502523968) (lf 8781343810401557757964) (lf 647199)) (node (lf 8781505959783715651750) (lf 7822338316140471222316) (lf 999913473465630800) (lf 8781505959783715651750)) (node (lf 16711950551) (lf 123151745351744) (lf 16711950551) (lf 16711950551)) (node (lf 3522845) (lf 138001058578458) (lf 3522845) (lf 3522845))) (node (node (lf 954862087049461892) (lf 9329000538) (lf 882786895523250196) (lf 954862087049461892)) (node (lf 16711622839) (lf 954862082686713908) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 117654858416200) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 1130534359763107882) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 8412535038512355262492) (lf 101166211137574) (lf 6375858207)) (node (lf 1026937276964839556) (lf 963870381587251254) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911055) (lf 1117009263874359380) (lf 16040911055) (lf 16040911055)) (node (lf 136348770959367) (lf 828739306377019400) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 188423) (lf 1035927978913873974) (lf 855758700689211400) (lf 188423)) (node (lf 90068884532267569981440010) (lf 810742496966901804) (lf 882809992917844030) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 7114129466) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 1130507969470382092) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 126452897726536) (lf 7453250294686092181516) (lf 5435957261)) (node (lf 3557187603) (lf 963864884297777196) (lf 3557187603) (lf 3557187603)) (node (lf 15101304989) (lf 116554273030208) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 138002266587210) (lf 3244337) (lf 3244337))) (node (node (lf 18790662164) (lf 1117018061242564708) (lf 101165808402454) (lf 18790662164)) (node (lf 69823350956091) (lf 98963160629300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099004218327990436) (lf 126452293746760) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211615) (lf 138002266783818) (lf 3211615) (lf 3211615))) (node (node (lf 12013854883) (lf 918820090991345692) (lf 882809991307231294) (lf 12013854883)) (node (lf 44535120437257) (lf 100062672191542) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 117656200757334) (lf 679987) (lf 679987)) (node (lf 1035913683047514123) (lf 666607518621007880) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 286731) (lf 963864887586111532) (lf 693629114103578632) (lf 286731)) (node (lf 15369412773) (lf 918820091930968092) (lf 7010528450110397169700) (lf 15369412773)) (node (lf 112163810721930) (lf 8265096208204882935862) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007221) (lf 1035953267077333092) (lf 2007221) (lf 2007221))) (node (node (lf 1663115) (lf 123154631229498) (lf 936823496263729160) (lf 1663115)) (node (lf 97318390243469) (lf 918828887084318764) (lf 882809987549134910) (lf 97318390243469)) (node (lf 14430134419) (lf 117654858416186) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 1103489670777962516) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 963886874261880843) (lf 909804097522712588) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9150620983040286703660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162959) (lf 1035951066443415616) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 1130534359360454692) (lf 3277119) (lf 3277119))) (node (node (lf 156132597514260) (lf 774704902646890524) (lf 936831192845123606) (lf 156132597514260)) (node (lf 5033746499) (lf 963869283418030132) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 1008918475173527628) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162479) (lf 138001863475268) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335435) (lf 954862082686615563) (lf 7010501413119470108680) (lf 1335435)) (node (lf 15503581351) (lf 963856089278496796) (lf 882806693175001126) (lf 15503581351)) (node (lf 990906280989769924) (lf 1008906379203444790) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781943) (lf 1130496974085505032) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 9060286528) (lf 8191020978444014092300) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 1116987273641459756) (lf 7674755369545411149892) (lf 7449468967)) (node (lf 1761367) (lf 1117018059967332410) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 137998776188950) (lf 3490073) (lf 3490073))) (node (node (lf 5704687637) (lf 117654858416139) (lf 7674584206371291693076) (lf 5704687637)) (node (lf 101717107859607) (lf 98960341942324) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305041) (lf 112157300195400) (lf 15101305041) (lf 15101305041)) (node (lf 3293511) (lf 1103512761730449446) (lf 3293511) (lf 3293511))) (node (node (lf 121506840682637) (lf 8412526031313100505116) (lf 8191210137324945391642) (lf 121506840682637)) (node (lf 97926681115943860034904068) (lf 9150611980239078457396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827469) (lf 1117009263874228308) (lf 827469) (lf 827469)) (node (lf 3506553) (lf 134704133898320) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 828759097586614280) (lf 9463472261)) (node (lf 96768164659336) (lf 1035913683316555804) (lf 7010555475006696325162) (lf 96768164659336)) (node (lf 14027448523) (lf 123151745286202) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 1130484879725854732) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 8456241163) (lf 87970326036492) (lf 1187975)) (node (lf 1369129474381430800) (lf 8412634126500250615852) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16644833494) (lf 136347495497792) (lf 16644833494) (lf 16644833494)) (node (lf 3162407) (lf 1130514567479771162) (lf 3162407) (lf 3162407))) (node (node (lf 3691175955) (lf 8456454155) (lf 909808493555925012) (lf 3691175955)) (node (lf 1414164371814629418) (lf 1026919677798383668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 125351037190216) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 138000521019440) (lf 3424597) (lf 3424597))) (node (node (lf 15033704604) (lf 819740902544556060) (lf 101166479573034) (lf 15033704604)) (node (lf 98530627489893313900199942) (lf 1035927976698921014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040730801) (lf 1035945568885227606) (lf 16040730801) (lf 16040730801)) (node (lf 85765799510027) (lf 8190984947447971807240) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1237127) (lf 1116992772475125814) (lf 855758702970912776) (lf 1237127)) (node (lf 95668988559498) (lf 810742498040643628) (lf 999903583229689918) (lf 95668988559498)) (node (lf 14027448525) (lf 112156226453562) (lf 14027448525) (lf 14027448525)) (node (lf 3252619) (lf 1130525561656688652) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 136348502523976) (lf 828759097855049740) (lf 9731940489)) (node (lf 12148170915) (lf 9150548925446248644652) (lf 12148170915) (lf 12148170915)) (node (lf 1008927826794610844) (lf 116555346772032) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391797) (lf 16845635688) (lf 3391797) (lf 3391797))) (node (node (lf 32437673631771) (lf 1117019160485757030) (lf 999887088273571862) (lf 32437673631771)) (node (lf 69823216705591) (lf 7896125296833490157620) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 8412670172889455689804) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 16443179112) (lf 3375457) (lf 3375457))) (node (node (lf 8338730055520019054755) (lf 1008892084880932892) (lf 107762877513796) (lf 8338730055520019054755)) (node (lf 1663051) (lf 963870381587365942) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 123153758814298) (lf 2007251) (lf 2007251)) (node (lf 1116978478823964700) (lf 6272568599774962565128) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 693629116385280008) (lf 548899)) (node (lf 8412526040113556504708) (lf 9150503880653881835548) (lf 7010555471708161441828) (lf 8412526040113556504708)) (node (lf 5436448843) (lf 954863185017077814) (lf 5436448843) (lf 5436448843)) (node (lf 8121147479) (lf 1117019159479009382) (lf 8121147479) (lf 8121147479))) (node (node (lf 42333143932933) (lf 126450682773515) (lf 5682263784414951669772) (lf 42333143932933)) (node (lf 846773498580123788) (lf 1026915279751823404) (lf 1071961172301365310) (lf 846773498580123788)) (node (lf 186922681647124) (lf 125351037190202) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211535) (lf 1130525562193559572) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 7453178241490100633620) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 819754092120686644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123160269340878) (lf 125351439925312) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408193) (lf 138001058676774) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 8412490002516081475612) (lf 87971265560602) (lf 88521223397525)) (node (lf 15235326147) (lf 1026919677798596660) (lf 15235326147) (lf 15235326147)) (node (lf 1621353597059760200) (lf 1026932873683042380) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3482023) (lf 138002668585030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 963869285632622644) (lf 6272640657369000624136) (lf 1597603)) (node (lf 11879637157) (lf 1035913683048022044) (lf 999900283486847014) (lf 11879637157)) (node (lf 990906280989720716) (lf 9150611981338590085174) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 1130507969201946632) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7527046286980775231620) (lf 117657073008704) (lf 6272568601973985820684) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 963864884029227052) (lf 999906876395864132) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 126452293746746) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244315) (lf 134700241584150) (lf 3244315) (lf 3244315))) (node (node (lf 117110136283283) (lf 117657073336406) (lf 7674638249566820237332) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 1008905279020417076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206689) (lf 1035944469373550664) (lf 15101206689) (lf 15101206689)) (node (lf 3162443) (lf 138001058709546) (lf 3162443) (lf 3162443))) (node (node (lf 8117414157133615939724) (lf 810733703289798684) (lf 909811792090808346) (lf 8117414157133615939724)) (node (lf 125908377247941) (lf 1035926878798266420) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 1008922871877861460) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 138003608305758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 100059450884107) (lf 855785093397463048) (lf 10000375941)) (node (lf 1400875) (lf 85770363551772) (lf 855777392386883626) (lf 1400875)) (node (lf 16040714443) (lf 136347495432250) (lf 16040714443) (lf 16040714443)) (node (lf 1153058959936684220) (lf 1103472078054785036) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1695883) (lf 116557292929096) (lf 7010501415318493364236) (lf 1695883)) (node (lf 11879686289) (lf 918828890439909420) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 112156226453568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 1130534358689366042) (lf 3309863) (lf 3309863))) (node (node (lf 5838921751) (lf 1035951066443415563) (lf 7674755343157132083220) (lf 5838921751)) (node (lf 12685058221) (lf 98964502741044) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1035951066443415624) (lf 7047258181) (lf 7047258181)) (node (lf 3408215) (lf 134701986414640) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 954848888547131420) (lf 104465953980478) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 100060390490166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973613744) (lf 1008923972731666518) (lf 15973613744) (lf 15973613744)) (node (lf 85770967253020) (lf 720657313366704136) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 4899086345) (lf 4295442443) (lf 7674728314962298044424) (lf 4899086345)) (node (lf 3288703019) (lf 819749694476828716) (lf 936856486981271620) (lf 3288703019)) (node (lf 14027432081) (lf 112157300195386) (lf 14027432081) (lf 14027432081)) (node (lf 3449251) (lf 1130485979774369812) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 8456306699) (lf 855785093665898508) (lf 10805715081)) (node (lf 819754100241744018) (lf 1035922479141044268) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701915) (lf 1026938369496236096) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 1103475378200330276) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 126452293746699) (lf 855785094336987158) (lf 50031738740763)) (node (lf 12819284142) (lf 9150503893848021368884) (lf 12819284142) (lf 12819284142)) (node (lf 108203214782563847118798918) (lf 954875279644983372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 1130511271360757822) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418740527108) (lf 1116978477548437532) (lf 111061412429894) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 100062672257078) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 126450951569498) (lf 2023635) (lf 2023635)) (node (lf 810742500255236140) (lf 675614715594063880) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1204357) (lf 94566456066059) (lf 855771899257929736) (lf 1204357)) (node (lf 10846928735012479320070) (lf 8412670146501176623132) (lf 855774096133701668) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 963870382929657910) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 1103463281693196296) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 9329000506) (lf 6272559594774731063308) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 94562832351276) (lf 936853183077679166) (lf 3288719403)) (node (lf 14295916741) (lf 8456454202) (lf 14295916741) (lf 14295916741)) (node (lf 3326223) (lf 1130488178931875862) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 117656804606038) (lf 792721505279934484) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 7822239241346715402292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 23623114846) (lf 1117019159478976576) (lf 23623114846) (lf 23623114846)) (node (lf 3547567) (lf 137999849930790) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 810733698726395932) (lf 828753601236353050) (lf 86322065875085)) (node (lf 1613893) (lf 98964502954036) (lf 1613893) (lf 1613893)) (node (lf 7181459531) (lf 1117004865827848268) (lf 7181459531) (lf 7181459531)) (node (lf 3506547) (lf 16845176902) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 7453232278088559411208) (lf 1409359877)) (node (lf 11879637129) (lf 8486511165991677591580) (lf 855775193363628070) (lf 11879637129)) (node (lf 6376005711) (lf 1116992771199942710) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 137997836664840) (lf 16712130745) (lf 16712130745))) (node (node (lf 647185) (lf 126450682822667) (lf 828747003226963980) (lf 647185)) (node (lf 16040452267) (lf 1035922479140896812) (lf 114356189265990) (lf 16040452267)) (node (lf 16577650839) (lf 112155286896704) (lf 16577650839) (lf 16577650839)) (node (lf 3375389) (lf 1130493676758532122) (lf 3375389) (lf 3375389))) (node (node (lf 117110136283269) (lf 126452897726554) (lf 936849887495585812) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1116991671687921716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 117653784674376) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 1130514568553513002) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 7527091322972686172188) (lf 101166076919844) (lf 4228112411)) (node (lf 1026937276964839618) (lf 100059853570102) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438291503) (lf 1026937270387376212) (lf 69826438291503) (lf 69826438291503)) (node (lf 3441023) (lf 5460866824533992112136) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 100064618414134) (lf 936849886690279432) (lf 13221666949)) (node (lf 58827831861283) (lf 810742495222071340) (lf 93465468256298) (lf 58827831861283)) (node (lf 44535523156041) (lf 6040387642) (lf 44535523156041) (lf 44535523156041)) (node (lf 1720444884563509310) (lf 1130496974353940492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 927837190414745734) (lf 9060433992) (lf 7010510422517748121612) (lf 927837190414745734)) (node (lf 1466419) (lf 8486457131592242069548) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 112157300195392) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 138000521756720) (lf 3244331) (lf 3244331))) (node (node (lf 117657878806662) (lf 1035953267681312868) (lf 720660612841160726) (lf 117657878806662)) (node (lf 1564735) (lf 98962086887476) (lf 1564735) (lf 1564735)) (node (lf 13134550210374361710628) (lf 1117018059967332424) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391835) (lf 134703329247300) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 85769020981276) (lf 114361558630480) (lf 11476967587)) (node (lf 57729796874311) (lf 100061598449718) (lf 57729796874311) (lf 57729796874311)) (node (lf 974931) (lf 1026938371241181270) (lf 974931) (lf 974931)) (node (lf 85767946993675) (lf 666607516339306504) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1138699) (lf 112155286781959) (lf 936823494653034504) (lf 1138699)) (node (lf 26941055082509) (lf 7896026213243641315372) (lf 12348883014) (lf 26941055082509)) (node (lf 5839167571) (lf 1008922871206674490) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 1103473178103300116) (lf 3178761) (lf 3178761))) (node (node (lf 14027071633) (lf 1026932874555457612) (lf 936849886958714892) (lf 14027071633)) (node (lf 1387137825643986964) (lf 8412724198492798189612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701855) (lf 117656200593472) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 134702523777060) (lf 3522871) (lf 3522871))) (node (node (lf 85232590957989897477251082) (lf 9060728938) (lf 101165136936982) (lf 85232590957989897477251082)) (node (lf 12819284142) (lf 8412670159695316156468) (lf 12819284142) (lf 12819284142)) (node (lf 135805726941351) (lf 963882477557563468) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539303) (lf 1130517868430622782) (lf 3539303) (lf 3539303))) (node (node (lf 12148056227) (lf 85767947354140) (lf 999910178688843850) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 7896125297933001785398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 136347898544218) (lf 2056371) (lf 2056371)) (node (lf 94561892663307) (lf 675614717875765256) (lf 94561892663307) (lf 94561892663307)))))))
set_option maxRecDepth 524288 in
private def p39034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50769d785d8a8371a543d98688a833016c059541781ca09fc16654158112013c057541380de01f4a08c6490c8e013c02881b8a75f113c9d753d1888e112c7c946758e62032c33a869e8ce71b3c36b86690ce619fc39793d0a81f19bca06c6990195502e06586950d3219a4337867f0e564f469e88078a813032c1e88699280f1e8c395428b851609aaa02c6d70ed61cba374c6e90599500e034806b1e3d500622a8518a7ff08849fec1d504dd4e9e9d38f6ca7f7076c11053af81124eba9fcc38f09620f5a9fbc03304dd4fd69e38edea7e715bc7ac53f181fe4fbe29b81d2a7db14ac28a53eb8c8a17629f4c0cb0d2a19a437182cca7cf0414086938d1d854f96076844127414f8e34593e18f6a1b929efc08f27bb113c06f53db8f461a929ecc6a527af1e8c34c46e98ce61ba29ead2ed0bb14f4e0de81c11d694f4600483d0a79f169475853cd81060214761539f8112069c9cf46a18f661a829e5c4b102b11ae63c986b8a79319142ea53c583ca09ba7bac32b06f1158e2b193971eb5158e7ba85630c920b2414993bf857a0dea9afd35f0d9d3dd61bc93bf278a392c77893bd0396069c74e8f7502ca0cb475d53c783324e529e2c2471ee94f0e3d986cea7831ed435a53bf8ac64e5c32482970536023415e93b8a77b03441bd53bb85364ee60ef826ea5eb104c21484251f463e447d9806b087a0e241ec93b51f72115428a85190a3612bc97a53b78f661c9a9dac43d00d6070406586950d3219a433787430e56119c27983cea7531ad49ccc7b50d2d4e5e15b837a8ac7158c7ba53958116060a2b1c37b06f2034406a93ab1e8e158c15b8f5b04e63c3c13a8e7500b202bc1968ebb1de2069c9ca46a78d4e1e4c36a53959d3a091c0b28e4aa6bf1ecc33f456386f24e542b18afd06f60b041bc939727563d1c2ff85f306be3aec19e9399068e187457d865d25b24b5296fc04f2611158e1bc939527563d1c9d4837b05820de45898a9d272e158c9af85ff0be63aec19e9399068e0d0c2418b1514e6185c96a82e325be1e943dd8798a75702349d553b3809e01f29d7c42508194ea69d493971d764ebc7dc837b01ba0af428c8f47095e4e669d98105021a4e62987c08f261d4ece033837906f60c6414e82c102b23cc435481db043e4ec633986d6a75f140c278856326be17f42f984c10b522bb29d6c6d7019619cc34e53ab857a09aa9d4cf75274f0cb41bc5397a72e0dea9d1c08b27454e960ed821ea72f035406e93a51f724e5c28a45638ac60de29d2c1c503823aec76b93a3822e061a9d0c2cb01961b8c3d98694a73f015c057539d88923e8a9cdc0d906fd2ae6068837e8ac7158c32285f30bda0d1c32147b98952051a33ed2d90c6d158e32285fb0bda0d7c2b28563273a4e6c2e9845d08122ae45628ac11f56184c1fb865d15661ee4239867d15761dbc27b851ca73b17ec2f6856515864e6e7de86450baa09147d183e31c954e6676b938d8116061a96ec61325b94d7e1af8b0b26be2c24309865d0f7219f43d2938ca72b0cb47ba535fa6be4e547dc93978a563bc29cacaf5272a2c2a9afcaf516162bfc27b935f1f714e5628184c715d14d2e162837a8dff17542ed84530b9519ee33d86fe83d34d2c38041e783ce07a43035393892e4e463a8863b0cf319e43d7537d8c264e149aad37d0f711d769aa867d0e021d749c7c3510bce136a9c6d36b16154e2e30a85910c6d4e260ba818ea70f1d4417186790de60bf29c2c6130cbd4cee99d8700a7070bf49c0c7a70ddf1edc377537f8f4e18ea9b9c60f26e519de3d486770e320e029bec67d0f4a18ea9bdc6690e8611a29bcc47f092d4d7e1af8aff09e24d7a9bbc621079612ca9bac45d0bb14dce1768310a6e3048c17e536f8c121984321535fa6be2aaa9b6c5e705f94dae309863aa6d3078401c53678cfa1c529b2c51f08fe1dcc9b1c74f092d4d8633c87750a3d4d7e28f935d8eea19e438d8382a6b7120426d53598c3e197a9abc67d26ab1c541c153538e2a1bde3dd86f6a6a314749a7c74d0f6e1dc2378c6f1070619dc38c534d8f724d2e3dd86eca6930b8417e534782ae0c823cec79d0bd14d16361874f8f561d3a9a1c75d0f761afa357c6790d5d4d063b187770e114cfe3a5933d8f761d7299dc7bb0f494ce633b86fb06414cde3a587558f761d5299ac6c326671eac3785331806600d42a8532f8c4a4cb60ab84b4a6570aec134532989d20edc21753278a3a4c963d487ab0ee54c8e3058562a643187c1b4831ea63f11fc24a531d803e00d41e0531b860a044c0a05319859a4c5e36787b30dc54c5606981cca6271cb4988c7930d4d07860f081e30c0d4c3e22a8410a61b18a4289530b86160502984c06d01fe01f2983c0f703954c162e985db05724c0e22c80dea603139421952ff81ee073297ec0f725f701b403e52f9a5da4bc297bc4e5086d4bd61e7846725e71c9c3d98742a5e3390426a8e44a5df183c10785688813023c1c98408a5db14b42288514a5d701b4974c0fb00f91026211844f08114b9e276835b0cad4b9627686568ef71edc3bd52e389ca195a970c3f709bd4b7e2a085e8a5bb18e496dc65d25b31e9496bc7bb0f714b5630b863aa5a7186431d52d18912122c01c52cf8c76178417d52a385d20d841a75243a5464a4c2ba9242a59b079415d8234a59713cc964c48309b1) (ReplayFast.packedGroup 6 0xb2c06886ff1d8a51d476482a304b217fc2f98319045a3b0419c8069068e0d0ca118257057e3af476b8ec50546074ca4a94931a4a0dcc32c8ed325da3b4446193e4a92b3b5c3228cbb0cb24f54769549386ce2eec70d82e306aa1c043dd86ed0f4a0bf496a812f1bce130c6e4542380d23b0c9e681db28464e92165d4750dfe09641658ec91cf24f14a49947fa8fe2a62a49c649052608e4763548da912315273cc649011a022414b881885973b0403486ff1d8a51d476482a304b2192475e82cb1976326c54c889f113a31541b48bd1291e3b1c36b86d306861dac3d18b3d0ce21b7c1328ec304de00dc0ea81df053603c40e581a7015a39e42078c77025a049476783f500310b2e75e9475291a3b0437f8ec51d92096416580e101d252460e594131c490b2ea44831905460b2c1b389832632523e034948e859701a446282cb0dce1e8c369948fa74a087c9fe8ec2a91b3b0476485ff0be63a7c1a0831b29122f4244dc23905251bfe12c947505b2226c76486ff28ff2c4c1b38aac91371bfc2ff85f32746226c11e834128fe5226a448c4106ce2f9aa3fc5fb0bda226c1218565274617fc2f9823d06823c0c7c2947f291a156461a548d8dfe0b24174936706a151fe16c8aaca6cf0e049b3870091374e8c2ff85f306761bfc44d8be71a4a0dbc7ae489b8bfe17cc19d86ff1eba0d9c1b08c408dff0b6454c4259a8ea1bfc12c8cbb0bda17ec44d8ec91d8e090c75f8565195a07cc59e834318aa51f61b48bd0913732ec2ff85f3274651fc9d18cbb0bfe17cc11e834117a231541b4947c8dff096465d85ed0bfe17ec2f9947511364e8ca4686ff1e9631541b48bd106820d0c11c8b3d1dfa15940f98cac8dff1bfc62a5477a7020bea37fd48d274632ec2ff85f30c8a51dc1b48bd1068208c411686fea8ef09c433493a31d5a3ce413982751e06399c123819f28ee38daa46d3a3197617fc2f9947f867631545e883691eb9226e7638ec504b251d4764889f197609c4a3f80d101ba226c75f827304fe3b0c729826d057e008476b80b30cb23b4c28a8645290711cc2ec489b84b251d4762889f04e208e41238e2501d2520c7608ec91d8a0a8c44e889b19765234761547f8546096444e889f113632ec138826b1d8609cca3f8ebf1c4a08e40748ec1291b076c13386df0dba1e8c3da86d30dca521e9d28369059d51ee30e84fb0cbd0966a3a82591d9209c4334947b1e71520617182faa8fb0c64a3e82710cd23ce47ae948704e609e47a58e670492520471b548b9efa111c7c34669811619a2a43cf5d011609c47818247048638dc7a594811cce09d479c948383be09b2a40d3a31d5a067ca3b547da8e60dfa12cd48904b119a613682eb80664e3212cc25906be51f438087bb0dda17fc2f982eb29020d9ca4186692746521a334c2711d8619a4046948aa90309641af8271130652049d18ec30cd2522e0ea826ca90717b42fd8be706862d4c17d81f10aca523a175c25906be17fc2f982eb290551f62ff85f328fa0d7c12c835505d60ba4a41c2e30cd24e8ca4083672906522c9d1808b0c9217b42ff85f306762cac1888111030d520e32485ed0bfe2d4c5f38343061d19a613886451d860234136826b004200dc0ef81e501a2037414e82b3057e104475f8ec11d8a3b5c767827f00d2087c04384471ca61b5c059876b08261cfc200838b1d9610b42ec425984b2520ca44948d06ce5244763947f0472090c7128ec11d8a019407493a50cd21b3aa48cebf1d8e17b42fd856517ce523e1a18b5303e6345aa46c5ed0bf63104a478ebf29220d0ca4654918c9217b42ff85fb061e5232a47cec7130609c432282431d8a09d47298ebd01e201642ed80b308e6074aa46cbbb03e615947095483a90652261b783611a49520e9d1835f0bfe17cca40836729065224a45c23906822f9aa44d3a30bfe17cca43c33b17cd521637a871f0f6218eaa41c5ed0bf615942d88d16a90317b42ff85fb0be6310419d8341047215942d88e12a8fb0d4ca3dd47b28ea51f2a3fc249048e3b141398ebea8fb09c47648e3728fa399c077941503323b82a3ec27904ea3c0c1228f4aa8f751d4a3ccec901164e8c7568187022251de0b28e8c833f022c088819f030951d61bd9473858a51c615b93c8a8df0ba41b78350a73f03c49cf546d82ca39ec9e38e4ea8d73b0c2d28ecea5e34bc4712546995f6140c57754678c8a519697685daa8c717ec2f994618b0e172aa2fc45301bd517622c8514a7cf4d2c9e453cb80ce3d0c79e93e7038a4f2aa2dc38f00315166196837ea8af03bca0a54559cf63af40c58e54a8a74d2c16493c8a88b0b8ca22543ba8763a82a1cc0cb27321b7277ccef92872397aa28c40d287e104c01e809ca89f032c9eb93a4a89b1e8c369544b81d2039470e4ef984fe09d477c46838f461a0aa24c5a51e454f6603380cb27b20562334c6690dc60b3aa23c0ed0195511617d81e906a1510e3dd8700a88315bc2ba8f9e8cdf1b4c33787910b8150fe047840d1cd210947cb543da70218e2a1dc1bd1d794f8636e93e1059950e61398e58a86f014497e538385c64e0c31c54359e4615d47c95433a7c6027aa18c7b50d1550be18c93a4a85b3b042ba8ecca85715b4796542981ea509e02c80aea84b021403481db27f6508e13186d128431ed436e53d7a7ae1b4aa0fc06927f5)) (q (ReplayFast.packedGroup 6 0x5e4324806f1136114c2e7954f2a923cfc7a8955b01be20060448e6b052e09d4400555b81fe3b9aaa4c08f2a921032aa7c649011a09ac13780df03be550a44dc06f02f2191ca2d82a92a9e023c22b840d0822037c1c9889b086d553e26a81c1010601947d280eb087e032c34a86990f661e8c3a1872b2a9e55662e5856b1f26555e21f80eb00ca0f8423584f307a9553e04184d51f4a03ac0e08065087e032c34c87a30e561a5c3da86dd0d6a1a543d987430cfe01bc06b80d31f260f84a76826129c205ec08280152a730f3ca9ac4af02bd53b603294eca9c30624323827129c202bc05a805b085d53867d2843f0c8e10cc735809918f613dc233545b89aa070404193b52a823cf4a9a9538a76b3e9421f95331f2505e60bb8179276a538406c82c528b63e02a70d4e129ff0dec7c054e1869a516c7a18029004a09ba9dac17502ee020c03294ff276a1174aa7829d05720b1415f94ef1e7253847a580e3007a09d4a0d809aaa9f4ed4229954f2aab023caa9c40d082211dcaa8c02b01bd553ea7f954d89aa54fe1bd8f7ca76b53fc04186472a7e023c22b840d0822104c1c38393086e0244aa6829d058a53bc9da8f7aaa9b54fc0478457081a191caa2c411072610dc01580df113703cc44d553fa9fe13549a58f7ca9ff13541a6953f0052009401580d901b609bca7f544f854e513aa2dc0830c920d347a1808d28fa0afc135954104de3ca47d381d503be0ab4785804128b63eb42299544a8b70194075843b01961a5c3da866b28b63e6aaa5c3330b0d551e7be82c52a8d552623b80deaa8f51647b3553f89aa0d34a9f8f3d2a823e4aaa2c0df0b9e550e07a829aaa83023415f826f006e115c208553f869a13540ba81770106019422495392a6a117407f84532a763cfca93808f081a038c01e80df0826027414e941aaa6b112426a80830c8e54cc0478457081a10442098037070e0e4c21b953501e254dc06f82bf1e8154ce0328f3f1f4a0234a3e82bf01d654caa9cd5392a763b72a9ec2a32a4954ee22985fb0be60234a3e82bf28c154e626a86471dce023c22b840d0822104c01b8387072610dc04895352a6e549c15f826eaa6f020c9dac0eb07c24ed2a9ac29d0546037c13780f31e6954ce13783e11e46077c1568f092a2b032c0209514aa633d3c2e78f96aa5f3ee42588ebaaa5b17f42f984c11e723a947a18f47096219646e8552b9cde4ebc7d655299cea4ebc7d954ef9f023dfc73384d529dd549e7a18e5f1e8213549d78f3eaa4b3cd42e78f40aa470d340c0469f8d3e032aa90c34d29f31694a7b94f8aa3f3ad426a8eb0aa3b1e8c336551ba9823ce41558f86aa071044a8183931eed4e4e9e6951b193e06040869392aa3752c41a68ea51e861964258850caa3319142e955178196545634a87b30cfe01e2a89c4a909a15446209840caa1f104c233550d87c608f47b8550b80ca00ec03c550984b251ac76b55078b4a1012a60c2a92981541606595038d2a1ecc33f80652a03010c1ee8078a9ff104479f54fd9eea3db2a7dc6830e8d53e613285b3080153de154834d002a005c0c083fd04cd53d61f1940b80ca502aa79c4b127b14f469e88fa308863eaaa78c695019553be9d78f7ca9db001c03c54eba98a0a8c79c54e9a79a3b0ca73c1db275953962248ecca9c70f8423554e188923deaa6fd4df055e0ac478c54df9e620ab47c354dd9e723cfc32c84d51bf152fe2ba94bea9b719641a6859d19754eb69d68220a9b3112c77254bba976032aa6bc5a51e711e6e3db879b0bd1535616c826aa9a7076c1a6827104c152f6a5e94d186c20da464f54cf97be342c1b78c4ca617017498554cd895e146c28954cb8ad6172aa64cf47050e3c3aa63c0851db95316154829f1e95530e2d28fa6a9830ac47a354bf87ba0f429cec44d27394f5e9eb8224a97b30a41b38bc8a9771a6c3c9870ea9733d2c18d8ea6a96f0adc1bf53998032032c9cc866aa96b1a7413086e18ed61b829dcc08d277152ce15c85caa96352c476b428783be0a1aa58c34d1e8d1c8e3d18722a95f0acc78854ad8e261cc2144c089051209aaa0dd41b019552ae34b80caa7530d3406593a902f552a615c85d2a94f3cd41a68f4aa94b0234a3e54a3a8fe0e12143c08d050e09b2a50c6830d19527e1a68260a93b120c27984daa937021413054998b8e525e2fd85f30b0152569c681110375524e1b38380a91b0acc137546d8f7a1c0e3db87028307192404581830c8e4e3408881bb01224e8ca368ea0a9131c4c3495427811203cc1479426a8ff1bfc38c547d83ca0aec1375423a78a2e0c09589b2a78b04a40978a228ce31dac33853939d6a196475d5357803e013c0dd81849d1b12049c946798cf21d4273cd3250a3d1ea630986388ebf1ef43a6c7b70ebd1c069ab87008dff1eac3d446e58d3a032a1b9c7b70e990b2e17182fc84b3096437f947505960dcc3728ee09137191406f80f50bb51b9673c83731e96061c0c193c7006604440c48e671d1a0204072804501361a2c34487b50f661b9436d889b04de0a74166489b9cce02047a58f39053e098c0ed81d91e323c0c11c8f5c86e74e8c1b9948d1cf219242ff85f306820cec11693c504720a4ca3f43739cf219242ff85f328fe4f941a0833b045a4f1444d42cba8ea3b24165837327cb5224a3e8cba86e751d4764948d0597) (q (ReplayFast.packedGroup 6 0x70404180650c8a032c34a87b30d1255722b1c5631f0d1a96387827702f24e740e0808300ca3d1c7888f39055e226cab0940f0d49226e0bc8f471e220abc79e8277011e0374206841108260e1c1c995372a991a96352837f06324f2c75294591e6d1c3e13b808f02f24e740e0808300ca226c06e829d08220e4c38794a5056a3cf479d8f3500860f7407495168e1f09dc047889b01ba104401b829d01b25264159826d0e1e03a407592f3aab24ebc7a9470f84e205e42f98277011e10441c98035081a4e740e0808300ca17f406586950d361ecc3c9867f0e1e540432c93eb08ba4ebc9798375063211cc65484f31926057426052f38106019406586950f661a24047840d082605d405094511cb615d4979550180ca3e8ca808f90a93309dc047889b01ba10441c3840d08260a740bc8f3d1e8e54dca4c80e32a4d226e13b81792ac2226ca528f3d294a4e7404181c100ca5304065869d0ed61e547a386590b8a15b47a255638b5611a2ab0c08f01c203a407180eb2a4e09bc01480df089e3d4c1448e6c913705e41af94df04ee023c9ce81c10106019432280cb0d2a1ecc344889b293209ac1378271006e1044207844f082655762ec82892aba557e01e809eaabb39b472d8e6907c2556e2ba940aa93319640bc939d010607041af94df00ca032c34e876b0f2a3cf478892f58aea171244dc08f01063d1c135826f04e200dc0ef840f1e1e104c97a8041013e39d213bc4d51136558426a94991e7e05e413b54db895e058aa4cc179273a020c0e0889b053a019426a82b31ea203a4a6d52f381961a743b587950b89226e44d817909aa3eac97994992aba3cfc1a68659115a22a4aad80dea93305e426a8fab25e63cfc155939d0382020c032955f019603a47a893971efa0d3432c8f9329323ea42b68cb6aabf05e426a92f31e7e5574a8ac69d0ed61e547d582ab273a19647c98fab0b8a15b47d454ff9f5617ec2f9955ea5e705e426a8fab273a070404194ff01d2038c7a882891cd5226e0bc84d525e6545479f889b2ac351cc7be555f8b1650d465b5515a73a020c0e08fa501d6019414e94db81961a743b587951f560af41598f7d1ea219642e185ad27d14bce26a8fa501d605e47d5939d0382020c03294db29fe3cfc15580cb0d2e1a643da87a30dba1b4c97980712a2a55767be9553a72e4f22a8acfab0c8a0d3432c88ad01be3b9c07e85d8a5e70aac79195151efa0dfc18c92f2aa2b3c8c0ed82ab01060d34a2dd45b04c153fe032808d28fa09bc79181d5055e50d49d654db82f2116a979c0652749226e26a8277a9b63eaa0bcc08300ca05e444d8277011e115c206954108223e6c2098f43070e0e4c7c6804307ba4bcc7d693af1cde038ca0c829d05720b0c7aa8f2904ea076c13080790d061b7aa0cc08f08ae554a979c08300ca03ac21e92f3053a0b147c081bf2a2d4bce21e80eb0b9615ac23492f32a9d09de44d808300ca3e9c13b829d05720b0c16282bf1eaa3ca47c08f4301d2076c0df8f9b08864eb42b88fb684ef09dc229889b1f4e020c03985cf1eaa53847db8f43283206fc9e98f8128b20dfc1998252a8330a7c2e5856b1f364ed6074844329e909de44d8fa7010601947d680eb08764ed414e82b9058a0afc7aa8f811e8606fc13b93e8a76b226c7d693b52a2a3d0ca0c81bf29fd50662e5856b11363e9caae8f8128323e6ca9fc43b00ca0e3ca9f555d8b9615ac21d80eb0106019415480cb0d2e1a643da87a30d6a1b7439594f71f36553e032953f87c20f42a8ac645011a09ac137802901be0b6c2ed53b591363e9c7d693b529fd50667d3843b01d6020c032872b0f461a64065829f272e3d529dac89b1f360f8406980d7087603ac0bc808300ca06fc7c78f430552032c34a86970f661ed43a186dd08d2104c1fb8415083209947c68e6f04e250627c7c06528fa09bc79481df055a5454785489ba76a226c06e80d509aa07040bc80832a7e103421184732a9e3e3c7c483e91f3d3e3e1f183dd1f1d556607480e31cc555360e0808300ca549c79e8f3b01c600f42249558aa7f0b0c15c829d1ea23c8c7d48f932a0b03a4224857129e94ed644d82c5053a037406a84d5276a3dec7be8f7f081a104420983872a6d4ed644d82c305720a7406e80d509aa07040bc808300ca4ed4a9f840d0822104c1c383932a9a3d4c7cb8f8b01d21124a82555987ba545aaa6c1c101060194075843f2a6e032c7c4869507ce4deaaa2c3dd281554fe0328fa51ea23c8c075843f03b6032c34a86970f661ed437186dd059a516e2d682669137135444d945b08a65554a9f545b8c8e5514aa6808f28b5553e63584f718c1553644d954caa8f19142ed55459136551426a81c1010610e422b8f931efa551c7d2837f2a3e03ac18c810d09624f6414f93971ea1551626a953f2a820dec79c489b89aa05e444d845d08a6172c2e7856b29c25514aaa880188a6173ca70955b1002037c038946290033d443248800aa8b07040418f3d2a4e54947a2844901c60a8ca7a54e1811a09bc014954e9137191c44d808f08ae516eaa2840c91374ed4154889b09aa07040bc808300ca547c7d2810d01d610fc06586950d2e1a643d987b50f4619fc3a186b50dba1cac0bd95591f4a03ac06b80d31f260f84a7694e104c14ed626a81c101064ed4a2d808f08ae00ac208489b89aa) (ReplayFast.packedGroup 6 0x1a643d987a30e861cac0b994a51e7e3cf43dcd4a500ca0e3c1fa84511e820f8423594cd079d0fd603285190a2a12bc1e783e1274d05ce14582b1037e05e4a87817307ea06fc0418f1f0562019406587b901b2536e04686990f461b4c34a87b30dc60ac40328f4f1e0e09c4136803303aa087c18c831b02ba3aba783c2b105991ee6046826b04e21a543d986e305620b347a743f5811a0ac404181bf00ca032c34c87a30da61cac1fa8f23286a088411281d5002e0c6418d826f07ae3ac406c94da87eb020c03280cb0d321e8c395838f07ea1ee406e85190a2a12bc1e783e11cb3149c79347b9811a1a5c3da866b0d2a1ecc364867f01060194135826f04e2008401981d503be3bd4020801903ee01e408482f907ba3a043dc8f1a87eb0e3c046806501961a643d1872b0aea0f5c257851901ba09bc0ea93ac82e70234041806501960acc143828904d609bc13881d502e63e4c34b87b50cd61a543d98689010601947838e6900820fd20b9c08300ca032c34b87b50cd61a543d986891cb2010444a8f231cb60e3c0b9489580ca225272cc6970f6a19ac34a87b30d12020c0328f091cb20e3c01e817382e6026aa87c2b1010606fc03280cb0d321e8c3958f3f1e223cf4032838f0aea0f5ca9f84af1e82114428c428b82f24f4c7d5828b087653baa7ed2ed1de10a2e7a3808d28fa0d7ca6f81bf0106019406586950d321ecc3d1867f0e563e8c1c7828b07c253be7d984511e1f149c28a428b811a01941e78079095e00f402085191cea3c3c06e828aa7ff1a643d186d31e8e0234a3e8f3106be537c03294c90566075c137821f005200cc18c831b02ba3aea9e9c1bf0106019422c85150a364ffca528f3d29964f4c7a287270e560f8c3d987a30e861a64235953d01954ffe7c694bf27fe532ea658f931e7a10eca9d8f96a997110c21e8f3f2a763e92a5fc2a3055a3c4a9ffc459037e020c03280cb0d321e8c39586d327a63cf49ff82bf2995516632282bf29c2176a9ffc0651e3e3cf404682bf27fd4f4e22c8519095e145403292f3071e0f5c1e7856b07c2172c15f93a78a4e3d02979cf3f2a7654ca7c6c4590d4b17ec2f9869d8572518213bc10d06364f620bcc17904ee1a947cd94bf0d3a0b1c7c08f8d274e4f4a7c6cfb928b20aac225808300ca076c44ac57527590b1e34e8083037e0d34163469d81c603aca9542c79f720aac7cd844b011e019406586950f661a2434e8f5525e63eb49d7844f058e39ba34ecf8d1f723e6c22582ab00ca032c34c87a30e561b4c44a82b50d3922567dc82ab1f36112c03285fb0be63ca42c581db0aea089c44a83d506320c6c25781631d6952fe0bc82771f721a947cd844b011e020c7a1947d1e520abc2ba94ef277e3e040df94bea9df09dc7a186a501d255841598f54a97f3e34a058f9a9f1b3e6c1ee83e11f1a10247d646a582f209dc7dc85fb0be63e9c35280e901c63d5473793971f020a247a185a5069a3e6c2c08fb70ada32caa4ccf291f7217ec2f98f9b28e3162c9bac57519650a2615982888d4b09dc7d386a526ea3e02a2cd4fd1e514dd60bc95528d4b05e413b8fb9088e020c03281bf0562032c34b87b50d6a1b7439c86a5294a54847a146a582f209dc7dc8447010606fc03282b101961a5c3da86dd1e521a947a185a5069a076c13346a584ee05e47dc8447010606fc03282b101961a947aa808d05624fa4138826d03be0a0478546a5811a1a5c3da866b0d2a1ecc344827701060194159828904d609bc737827103aa00f41fad55f01360fd40b9c17300310b1e13a86a484ef05e413b9375058d22a61f0808f00ca22a27bacf7f1eea3daaa07c0cb0d2a1ecc3a186990f461cac04783e108d611a42798413079e0e1c2075375a6ea0ad49e453eb8ada3ec29bac69d281e4faa979c64526e922a6aa783d5070e13cc387d50f081d1a96a88955e8d3b19149e585d2858f1a9413b81790d3a0b1c38780e901c603aca7782b725e51c3e0bc82770d4a1a74163808f01ba10441c98387053a4e740e0808300ca032c34c87a30e5651c40bc856300ca3dec78c94bf1eed0b1e12b835f05aa0b1a34ec27711521a7407480e301d653bc9cb92f28d3b05e49e48179273a020c0e086a51152158c155806501961a643d186d30e561a543d9874304ee4f2ca2c870f0d394bd62ba93971e311a7604181c105560194065869d25e91c3e3878f86a8b351647cb469d8d3a3e1a97ac37b1e311a7634e876b0f2a0aac97a53cb811e4f2aa2cc2ab00ca3c9c7bf81db0aea0dfc18c82269f0f0dec7bd48a982f209dc35281c101060d347c38645281e22a42ec540f889e5552454c6591152023c323940f081a104406f955528a30e4c0798436a81f191422785d29f0f3e1c07180eb2a513e1e79881db055217cc2fd858b011e4e7403280cb0d2a1a5c34c87b30f6a1e8c33f87430dba1cac1308f871eb6540413a83931cea10a42074f879f46023c9ce8f870e1e3ecc9e5c44f02025544208470f80ca0f843874f87996e226e2b88fbc8e1f023c28184f7079e119c1c38413081d1a960bc870f0d4a5294aa98f388d4b05e4387856304ee023c9ce81c101061a9444d80dd053a0af415984111ef63c647a583930aea03a4aa28f7691371a940bc870f0ac609dcab0889b06f6537a44dc08f04de00dc20784130822113c1358271273a)))) (q (q (ReplayFast.packedGroup 6 0x3a8a75ccfb709623ae2a86c0db1eeb057c0df80dd01ae020c019810504de060444fc34d1db905e60df8173010600541c78181069a4bca0b9c17902e6227c07480eb274e4e5ca77489f913e3dd4a8081789f0f4d2c2b1489f9eea05cc44f950d05863e1a44fc89f2a1b554ca86489f913e1a94a90550d9eea05cc7bd4f75913e3dd40bc85150c8a149c2ed54618bf617cc14e9460a9b70e1c1c795331f493ea606586950d321ecc3d1867f0e563ea41e753a79efe4bb477052f5858654aa7bac179113e145428c81730106019497a9511056a549ca9b8f750ac64f449d382ab2876032ca8694daa87705b4a1d8ee12a7b0ccc1bf550d871e12bc03286990f461caca8683cea74f52949d385149eeb173c7ba5527a5ea05e444f85152a2205cca9393971ef9549e032889f02f2146425785150a360f8421e9526aa5710f42e5856b2a554bd60b9817925ea54dc9cb8ee0aa6f4bb49cb8f7e9cb3112c28c84af0a2a019472c8387071e54cca1a94e307a954ce04784109cb3112c28c84af0a2a01941eb85751cb14bd60b9889f0d4a158c97a8065113e05e428c84af0a2a146c0b986a50ac60f84225952b8e4e0f52a93c38f079e1c9e39387b30e8611aa44fc17908b21144a8c47458c8e024420c843318ee31ec2dc8c7484cb00f41c78419013a1a3434587a30f6a1cac3a2828a82e705e40b980eb04ca540234ec4511f2d09960bc817301c603aca93808901d253bca73834d01c21a7428a952904ca4ebc44f552980e20ad406f469d82f2115434e55279cda4bb472a42658bf617cc352858b04ca4bb47738ef11db616949ba42659f4a3ecc2d28264a9df3b7c9768f52a9cf51c49768edd05123952a38ce6d05123d029f5cf47051239d234ec17301d6038c07480bf02f201942288f071f4a3d4c736838f05123d0434e87b50e5251c49f583d0a8e303ac36dc3e31f611a7635a86dd0e721a72132c5fb0be651c4793417382f205cc154834d04ca115428a94ef0db65444a7355218c8a543e22e85da8db7023c0bc845508220e4c7c480831e3e54040ed804300ca0f9c03c867f0f661b6ca2d550b8b5a0982a77d50b02f2099422a851502e61914225843d29de3e2c16195112832176a7c5c08f08aa10441c98387006a00ac28a840d08e60aa404180651e4e3e2c0ed804307ba01e433f87b30cce1b3c00c93a5021a0c640ae8eb2a9df53bc0bc550b82f2099422a85150a361464257808f08220e4c1c3840d082605cc15481bf0106019406586950d321ecc3d186890e861caca858f890086543c78f95111e9e5484a1f8275013d54861f38466aa23023c20883930056103415a93cb01be03cc97b550f84ca023c0bc845508220e4c28a840d08260e1c28c84af02e60aa404181bf00ca032c34a87b30e861a643d1872b2a1609de13b84bd1d5d542e032828b079e0f742938f8a84cb05e413294cd1f2605e413294cd087654067cb94f9a5da3b92a76c4730bb5533621c8515088610f4a6d426582e60aa40df808300ca032c34b87b50d6a1b7439c8265299a1a747c954cd84ca05cc1548083037e019406586950f661d0c0bc94331f46145428d94cd29cf519c77254cd859254c423583eb1f3d09de0df808304ed50ce22c8fa284cb05cc1548083037e019406586990f461cac34b87b50e721b7435a834d02f2099434e94330a32145425794e3299a0f3aa71c3e129b7149c7d254cd8dba020c00b859d04cd50ce0b982a9010606fc03280cb0d2e1ed435a86dd0e72099434e86950f661d0c33f834d02f211447d283e129da558c13353d380ca3ea600480789f2350d4a73469d869a0aa40df808329f109960b9834d0c8a1a747c882651f560b0c40085da84cb05cc1548083037e019406586990f461cac34b87b50dba1ad40bc94f704ca037416185190a2a12bc1e783e11e353e460b982a9010606fc03280cb0d321e8c3698f911e464fec2b88fa89f2305cc1548083037e019406586990f461cac34b87b50dba1ad434a87b30e860d340bc94f71f223c1c28a8527113f14ac774469d82e60aa404181bf00ca032c34a87b30e860d340bc869d056a09947d58459100214547d2851b29c509960b982a9010606fc03280cb0d321e8c39586970f6a1b7435a86950f661d0c33f834d02f253dc79d83e105160f3c20983f7083212bca85889f04ca146413880d308b202cc73a469d82f217ec2f993d31f56116434e53d382e60aa404181bf00ca032c34c87a30e561a5c3da86dd0d6a1a543d98743069a05e4a7b8f911e0e3cec28a82b91e353e4603283e105160f3c1fb84af04ce14640ed84591e613cee0328f070a32145425783d70ad6172c78dc5271f653c1e22884591f650a2e03283e1079e53342334173837e05e40418173011e11542068411082600dc1c9828b07ea5504137826d056609c478d8fa31e9e3e242208043287e50cc7834f1b889610f47c895292a02010ca50809e87eb3cf421e8f4125da3b72145c4550a3212bc047841107260e1c015803706be0194145947d2a8209bca6f82b301961a5434c87b30f4619fc395950107ea536c78f43f580ca0f3c1eb83dd0aea3c6a145c4550a2a146c047841107260e1c206841300ca3cf479d83f507ba1c9c39587b30f461d0c34c846701963d0414e9419298105ce0bc93d327a20a2c15881bf02f2020c03280cb0d2a) (q (ReplayFast.packedGroup 6 0x1ee479f472784ee52940b9845908ae34143938f7b1e7a1b6c7c94d05837e07047c047278106019468280cb0e4e4f4c1548f5ca7a709dca5287271e6d341639383e108b209dca5286950f661d0c2358f6d08ae0f8479b8f5d02e654841a684fb193d1c9e11e827682f31a643d1872b0d2e1ed435a953f2a9e05e47be4277a72e09da1e6d3d7019509de0b98277079a3dfc080872708723412393c277079a1c9c78dd3a71f011c9e13b83cd1efe04040b981c10e4e34162e789431ef52bde04694d7128d250e2b18f190bf617cc2ba858b127e250c6fb8c9901be0acc79c82d304b62bda393c277079a3dfc78c808300ca113c2298f7d1ef6537c2b1838f0aea032c34c87a30e560f441f18f84879b09dc0b983cd08721c9c3528d051cb310e49e94d05887214542258f1a8e4f10e4393939d1f72112caa9472788721a921e6c3cd04ee1c9c0df808300ca1a94a6f80cb0d321e8c3958d051cb24f4e28a85271f2d341678d85148e4f05cc2fd85f308a21164783869d1e4e162c2ba8c991bf20d9c68243cd84ee05cc1e686a50e4e3ca47938f310cb2040464f894d12a2037c1a694ae8e4f06fc0418065079a1a94a6f872701953dd67d68f4302023dd2393d4df02e617ec2f9858b2aa61c9c2ba893f193237e41a686592aa23d0a393c6970f6a1b740b9808327fe0d340ed950b19350f3613b83cd29be52240b985fb0be6162c3938f291e621964a158df88e4f06fc041806501961a643d186d301ba035c0b987270aea32646fc834d06de19647a193fd044d1c9e0df808300ca032c0b98fb91f664ffc22795150db70d342d18c9a879b06fc13b808300ca115c2298fa51e4e3e5c1c782ad01961a643d1872b05161b6c1e8428b8ae23ec213bc28b04ee3c641e693d30a32145435284af0a363dec1f0872708054f4e0b9808308b211547bd85631efa15d41c7953f29aa4e4e3948f898f6a1ce213bc277051710e421e84410d4a3e8a13bc3cd05161a94a6f82769eeb023415980de84ef146425786a5010606fc03280cb0d321e8c395840304ee3c7a387c08f0819100e03283e11ee90a2e0df83cd02e6020c032845908aa537c06586950d2e1a643d987b50f461d0c39c872b08063c7c7918f31071e55141454403810606fc03280cb0d2e1ed439c86dd0d2a1ecc344845501ba035c0b9939307c250cc7c9870f08060ffc2d280091f114e4e04181bf00ca032c34b87b50e721b7434a87b30cfe17cc22c85fb0b16115406d817327263e4c38793d307fd4e4e04181bf00ca032c34c87a30e561a5c3da86b502e64e4c1a681811932041400a810d0aea0f3ca9a8ebaa727020c0df80650196556c9ff43cd879a4e4c7bd5561887e3e6a9c9d393079a05cc3529552aabb03f406f555581fa072aaa9cf9b1f46196464f894d069a3cf4aa8c2b32a3155361a68c5eaa4f019406586950f6619fc03c800727595466046826b29ef0b6c06f5393879a4e4c7bd54d5aa0e0ffc79c84190512399a9c9c3cd00ca05cc9c994d388ba5462a44c0dd01ae05cc7cd8fa30cb2327c1a694d51e794e4e0df843901ba035c04184571f263c7c15680cb0d2a1a5c3d987b50d121ad436e87390e1e0ffc00494f71f133cf4144826b1cd209c404f470f855a034c06b80830826105420c8f891cd20a2402d8f3d29a602ca1e6c173010601942fd85f3087a0f8438786a529be162c1e68f811e32158c0e08575019637e434a86990f661e8c3a1872b08d613ec7ba43cd8e1e1a94a6f83e1087a05cc041816d00ca06fc06586970d321a6c3da87a30f261ad439587691eea12bca4480fd079a023c208802b006a037c159815f27250f3634c87a30e561a5c3da87390be617ec2c5843d02e6020c1e6954f2a4e50d42ba83ff2a8b541c20c952b9e220a2472d55278d321e8c395843d02e617cc2fd858b079a553ca86c89b1e610f361c783cd1f4e3eac32c8df8a91310f41f086a50d321e8c39586950f661d0c7789489011e10342098468a91310f4a44954f0aea3b6aa44c38f1dcd3dd61e783d5070e0e3ca9994351f551c3e1f0843d02e6020c03285fb0be61c3c7c08f1903823dd42b194df0b1615d40658df90d2a1a643d987a30e861cac23584fb07a93dd621e81730106019422b8f7d071e3dd4a9f8f8f8ae23e127bac7290e561ed43d187390d320ffc0658419054e1cc673382891e711c3e1f0843d08ba020c03281bf0e62537c22d80cb0d2a1a5c3d987b50e861ad4a4484af1f1e3dd406d80d702be4bcc01a851b0e1d3dd606d81731ee93e3e04181bf00ca032c34d87930ed21a5c3da86b501ba035c0b9816d272654bc7c7826f0962075444a8ea2a9131a643d1872b0d2e1ed435a86950f661d0c0df80d301ae0f8421e8173010601941e783d5070e0054207818102fa104c1a6818908ce4ffc28d8575039a3b6a398c1bf01ba036c06b843d0106019439884af2912032c15482ad1e523c44258826f1d4600cc0af5489aa1a0f8421e86950f661d0c235851b25e7034c0e9473188ae06fc06e80d707c210f404180652a42032c15482ad25e63c441c7828904d60f3c72d82710e621064a44955eaa43019434b86990f6a1e8c35a872b02f20f3aa86c1bf087a020c032950d01960ab476d550d88ae0f8421e817300ca1a5c34c87b50f461ad43958179079e553c257950d1d733ae42b88f290962) (ReplayFast.packedGroup 6 0x326c64f85bb29fa3ee21f9c01504ee4e7457b85631cb23e0213bc3f5002a09dc7a68071058650641f98f7b08863df21f9c439283205cc1a688011936222c1f980df08ee31ba7a6cf8b1ef63e2c13b94f91e9a3e2c7cd4f4d82e605bc57b801508720fd47a682771f160d349d082570c9250fc9d78275052e2a4a9d0c015088a3e4a7d8c76b03961aec0c4817e9f1709dc7a683f5002a10e42248f8b1e1e3e027c5c0150892110c57b816f02e60d347d88f8b29993ec612b86491f4e4ebc14b8e6f1f0f09d45494f4d802a2bdc0b78f531e9a0b0ca98941908863d427a6c16f1e960fd47a68f4e9eb352f4a674f4d802a2bdc0b7844308923d447c58f5487eb005421c83f5273a396c739844b1f364bb4a6c4e739e1e3ee272dc015273a2bdc7d98fad1cb3112c72c43f5802a05bc72d8f3d08920fd47a14e5b88725162167cf531e6a0afca70401582de4f249a58e5b15ee3d640418065002a05bc16794a529d6032c34b87b50dba1ad41618f4d1ce63dfc22985cb0ad63deca7a8f849ce70b0c038816f02e6020c1a6888b0302004c13082752a8e114ca0c85cb01be20042b580f51ce64ed47344f4d858652947a084530b9615ac79e94f51e893bd6a248f30859f0b3c72dc16f27910b3e57b8f5902de3bd47a694c5059e3dec041806501961a5c3da86dd0d6a00540b9834d193e222c0c0817f00260624130827104ea09cc72d806501961a643d186d30d2a1ecc3719486859f2bdc7ac808300ca05bc7a694c501961a643d186d30d2a1ecc371801502e63c9c7bf93a5063252f41674f4d9e9a2bdc7ac8ef504ca05bca2c93f11db93d660df93a71a093bd67ac8f8702de531400a81730106019406586970f6a1ad436e8fb11e320d34445818102fe004c0c4826104e209d41398e5b9cb650a477a4fb18d321e8c36986950f661b8c03293a527f60c642b882cf297a3e127c3c16f298a2bdc04180651e4e3dfc0ed81bf05164eb27acc0151e9a114ca9d94611e7206fc7d883e31e893d3600a8af71e4e3d047bf82ad011a0afc137826b037e075413893a0802b05bc9e4801506be16dc7c3401582de4f240b78f4b037e2bdc7a694a52a623cd400a83e31eb13d360b78f4b037e020c03294bf01961a5c3da86b51e9e05bc7a581bf15ee3d4c0b980832a763cd4a538015030205fc1ee8105021206247a68e8700be12a40a153ff869a0c6c5e453a18106019406586990f461b4c0b993a129a2087a9e9c6590aea37e200ac08300ca05bca6280cb0d321e8c39586970f6a1ad412b8173294e221c0c08105002a04341e795351d4d3ec6041806501961a643d186d30d2e1ed435a86950f661b8c33f81731e223ce403c8005000e060410f8361059d3cee7aa84b11d4d2bde22e827782de551a0bccf4b0e4e3d6a0b7c2c904ee05bc0bc8af72a624e74a808f9a95ef05e421c82b5088611243dc93cb0b9e4f423dccfad1f4a544428a4179887210f421d95610a2a54447c9416f84ee0ad40b78179037e50ec9cb95371a0905e69cb817902de09dc15a94a500e20b240b982c72a621ee4a1993d30d391ee67bf856302024f2c57b80de8d3b3d1c79c8f410cb204044a880de858f1a7479e82c71ef63e6c393c34d0cb2327a163cfa304cb114c7cb4179a72e05bc13b82b5294a05cc041806502f23ec4a8d80cb0d2e1a643da87a30e721cac393826528560b1c28a95110f72538c1c793fd1e750996041806504ee529415a816f02f23ec4a8d80cb00e205cc13293d3869a327c445865901be04047d94fb1859201942e585cf2a4a15ac7bf94db1f620aa41f1940882f305bc13b94a5010601940bc86db2a36032c9e98f7f08a23e029e9c6970f6a1ce40b786db04ee52940b9808327a60b1c22884551e0e4ff47d246db88b2114c7d6417982de09dc15a94a502e6020c03281792a36032c34b87b50e721b6c393cf391efe158c9e593fd1ef91b6e041806501961a5c3da86dd0d6a05cc132834d19360604009950a84cb05bc13b82b5294a05cc9ff8f410cb24f2c6fe859b1e7d05e622b84531f4a3dfc36d8f4082df09dc15a807102e6020c3938179037e50ec9cb80fd1a0a037c044808f11163dec7338f7d02de09920bcd39702f12bde57b8f7ca86752940b98f9b0a2a3e8ca888f3d069a326c44fc5a51f2505e60bc872704ee0ad4a52807102e63dec79e834d1dca222caae41798e4e09dca528173010601941f08179113e546c06586970f6a1ce4a158f390ac63e049fe85152a223df2a15c6990f461cac34b87b50e721ad413b94a502e6020c03282c70a3214542579511079e1ee400a9522858f05cc0418fb91e860b1c9fe8fa6913f0f8413b94a525ea227c7c052f587c2019428c8515095e146c97a489f82e655347a141798e4e09dca528173010601940bc951b01961a5c3da8739113e3ce42b193fd1efa023ca81489f8e4e09dc15a94a500e205cc0b6889f01fa037c44589510cb252c244fc277294a05cc7788659113e327a0bcc72708ba09dc15a807102e6191c0bc8ee101fa037c044808f1cce10cc7be88fd883223f20bcc277056a1c9c2e5856b294a01c40b9808300ca50ac07e80df011e222c4a8817906e2032aa15c3e102e6553476e4727a72e1c9a9fec38f2a0d4f5e64f8c9509f63222393c72729a54f4ea528f4308aa1ee634c87a30e561a543d98743294a))) (q (ReplayFast.packedGroup 6 0x3c4e04293d89e0f005412c8ed11dae4f2ca354895802a39d477a80dd01ae05cc44a8ecd2746061c019811104de24fc9e58f969deb037406b801504b2114478384551da23e940c385a5006609bc7a048958be605cc2fd858b1cea037400a85fd112a4f2c7d98ed11e4e3eb42ba93a30cb23acc2608e9d8962378a44ac01502f205cca6f80dd01ae22549d181870066044474bc26f127d1b6e2f985fb0b163d0c44386da912b10e406e80d7002a096476b8ec11d9e51ac043828904de394c0ea80e3112939d60b994d2927f005412c8e951912169447e427781ba035c0c3803304de04449d1801504b209dc22a893f03863aec7588e598b4a3a9249fd4c1002a096449f88871dea15d4644cebb15ef059474e493f81d610e405e88fd927e3ac213bd3a30bfe17cc1a080dd01ae061c019826f2982044401a83e101d6117421c801500ca05e422d840f0826226c13b952d010a05ba454cef1278e39d244dceb502ca3a5a13bd4c101d6019413b8887010a503a443cf470aea3c4213bc5f30bf6162ca6080eb00ca1b6c04282768db73d1c7888ea50ceb196418d8c3c86e3005476b8ec10aea17cc2fd858b056203ac22e843900ca05e422d8ed30cb225dc13bc0cb0d2a1a643d987a30e861cac454417395ee173c15c80150c92191c0b9889b02e609dc2e780150cea0dc435246758c8e022c044808f1ca610cc47e8ece86e30b74a94417384ee173c73680150be617f406b843908ae11640bc867502e63b4436d8fa52746061c0438eb3098204142588dd119120dc4443467581ae39620b9c01508b205e422b843901ae09dc2e78e6d057217cc2fe81730cea3b3c7d3808505524e8c0c38eb1098204142588dd11912221e1b793d882e7221ca52801508b205e421c80db01ae173c73682b902e64e8c0c3803302223a442b580bd05523a563dc8ea49d2317fc2f98235047a0cea0b9c887294a005422c81790872034c06b85cf1cda3b0c15481730826105420c8ecb1ca6016c16c80b2910f005422c817908ae10e406b85cf1cda0ae47488f230cea3b3c7d382ad010a221a748c01508b205e421c80d705723a449d18187006609bc74a82a91d730ab47884e95871e021c1f085cf1cda019405e80cb0d321e8c3958eb9079d3a4600a845902f210e42e78e6d1d820ab405e8e838ae23b5213bc27715ef0054a3c42778b9e39b415c80150c92191c57b827711373b44145c08b272a061c01381111136037a13bc5cf1cda2bdc00a86490c8e09dc1458ecd01164e540c395290222226a145c5cf1cda2bdc35242778572173c7368af70b9615ac14582a9010a0054032843d07c21a9497a8179019609dc34a86990f661e8c3a1872b2aae11a47698fa70826022c2064e6d802a038c0758ee91cda4f1c7684af7802a11640bc84570872035c14582a90b9e396457b8ed12746061c75981111cb7059474a4e59802a37de7668d51a746061c757811102ca3a4257bc01504ee3b3c9d181871d62044449fc1651d25221e9d181871d62041418d94f28517173c14594a5110d226e07980fd0375221e00a8ec310034e8c752808b030e04443dcc1651d051a769db867e87eb022c1fa428b8d4a200415c801501ae115c22c869d0f7219d40bc82ad0515200607180eb28e10a2e0438439002a019406586990f461cac13b8ed10db60a2c9d193f91d651ee600a8ecd07ea3cf234ec0151d820fd47884675802a3b3c79f83f5a7ee061a13bc01504b20fdc0b941798386071c75a93a31da505ce04383e100ca05be065937b0d2902f603280870cea54fa00ac01527ce4e5c00ac01501d603a40b980bd04ee05bca7781791ea905be13b8173002a03a407180eb017a05bc2fd85f307ea0ad49e5869d0ac63df47bd85a51f0a16042b68df68d3b05cc00a80e901c603ac05e816f07ea0ad49e5827701c20d3464d888b2a52114434e872729851a760b980bd07ea17b42fd85f30c8a08dc11e85651f7a16043218c971932163464e43f584ee05cc00a80e901c603ac05e816f07ea399c2b193af1efa16942ddcf190ac617ec2f9858b1ef615d46fb43f582e609dc1a680bd193e326c2fd85f30b1632642dc82cf9e62226c7d1427782e6005407480eb017a09dcaac94ef1e963d6c79a80891eaa51f432c8f13059e4fcc6fc42cf802a03a413b80bd2ab2022479a947d0bf617cc2c1427782e6005407480e301d602f40b785fb0be64faca73873104ee01c4a5282b51e864f2c34e82c71e8a16042b694dc84ef0054071952b01d6539c05e93eb02e609dc167955287e70b5406f42cf8bf617cc2ba858b127e37e432c8f7484ef05cc05e85fb0be6162ca4485751bf2354432c83e31f6d05be2fd85f31ea63dfc7d99471069a1c9c64d8c9f1f5a16942dc8fa5193211543dc858a817b0054074816f0b9e3d3c0b784530b9e005407480e12ab202240b980eb059e3d2c1a6888701be0b0c78993af1ea202fc05d808300ca0e3c05e8bc92972058c0ae84af00ee04141e7818104cb4f0439440bd82de114c2e7801501d603a41678f4b069a05cc07095590112221c06f82c31e263b7c05d80bd0106019418c93a51f621b5a0b7c01501d6038c07480e102e63d4c7bf8e6d28e20ae41a68089110e037c0b7823d1ed505be13285fb0be63c9c1458587193100560b793c9269600540b983f504ee4e7472d83f3069a) (q (ReplayFast.packedGroup 6 0x3dec1c783ff0832399c395c04f25f91b4e22c86dd0d6a13541a681830b5a326a0b9c6dd002a38b471b81db069a168c13340bd9d7a1a942e7841106e24f3421c8459017a3b847738eeb069a500c32286470a7613540b98c9f192a1ed427d87291dca3ba41c786cf88ca0f3a0b9c6dd0d6a0d340b9945a8d3300547134411802a38bc1248f3686e30dc415482a71e310dc675c8f38817b4f3400a8edd017a0dc4201ce2504923b1a1b8c4392806032c34c87a30da611641b88f191ef63e3c9fd4371863200547ac92f104923d9c26a8f6c817b10e4a0180cb0d321e8c36980d7057202f4a478ec0817b10e4a0180cb0d321e8c36984590bfe17cc05e8339274a3c647918f2904ef13547ac418382e6098205ec4392806032c34c87a30da61a5c3da86b508b2005405e834d02e6092410f8e2c82e7004c0ed81811e46135479440bd802a092471b4015802a51cc1bd8015802a51e405e8015030609dc03894a50516100c1b8808f002a19140b98ecd030e00d4367841082e7023c03288010e56061c4ba8035022210442078439089e104c0b980cb010a020472f93c7298d05ce34a87b30e8605cc1f084688e5700540328ec51d3e4f3476b80e90896032c34c87a30e561ee4a99838707263b2c1ee83cf095e12c428c8ed29003005403293a31d8a4f3476b80e90896032c34c87a30e561ee4a998035070e0e4c76583dd2a711ee632286cf889e1762201c07108ae0b0caa4954684ef060c00a827706e305e422a8519097a39b213bc183011e00546fb80bd030652fc201808f0bfe17cc2fe83712746061c1a08035082209dc22784551d663c9c7d98fad09820c6c32c84b118410dc6a5f8403002a019476b8ec51d8250b422580e929d20dc4a9983931d960f74a938673001e08821b8c0151dae112ca168ec10be617ec2c5844f08aa227c76883711281100e00a806508ae5504a99803507264e347658ec51d9a3b04761804307ba03a403c867f0f661b3c74193fa830722540c194a51cea022c0c38111274623f444a8183294a39d4045818702224e8c00a8259294a1ee20c1c183112a02f400a864508064e8c40081c302f24f5475048018306100c045818702224e8c47e889529be02f40c1840301164e8c0c3803302223a04400889b088a111c21d8e731f65226e334808b030e04444ba93a31152021c44d48a99d4e059474348018116061c08893a3115232220c1c8950306529473a808b030e04449d1893e8f731b6c3dc85a515ed1b6e72c8eba8307225405e801529be35449d1818302f239b413b8ef4830702f444a94df1aa2022c0c3811100664e8c74086db0306145236dc89529be02f46a8808b2746061c0888e5b112a02f4a6f8d5127463a440458187020a17fc2f9834112ea4f4436d88010cd2226e138889a9d2317f42f984c10bf6162c0438fab1d623e9ca1a84b11259226e03293e890033d44a5c8ea71e76021c9ec46db9aa24e8c4ba93d100ca200436d889b010a3e42740c0dd1d2d35469e880150c8a3b5c7678ec11aa205e49ea8ebc9aa315d404380151d8a03a4a7a8ed4913f023400a806501ba09bc0ea93ad044205e433983e11de9225605e8895113e3a040458d509d030054767801528b239de76185a304b1227e44a80bd0c92191c44f808b272a061c01381111cee551c16180df01fe03d40dd4e77912a227c9d18e6d017a25d404581870222518c15f880111f939b600a81c302f24fb4750497581d24fd4aac4801871e110c04394bf0116061c08893a300ca032c34b86990f6a1e8c33586d3100225d472dcea302ca3a024bac08b030e044408293a300ca076c00c803f1cee0c6c9d2489f912a02f400a8ec51d9e0a8c043889f2a8e0b0c2e5856b1daa4ed40bc92ed1d79227e05e80151d8a227c28a852b1d79227e00a8ec1010e0a8c0bc8ed32a0a3b5244ac0bd081b114caa3428ba98a53ac79a41739cb63aca05ec01528f205cc3238895017a529415a828b1e0e39d422e808f081a1044a289528817b225400a80bd113e023c2088ecd006a061a44fc0bd02e6225400a82590806022c9d18187051604441598c89113e3cfc454c08b030e04449d1801504b2169474a489b8116061c08893a31911100e00a8ecc817b05cca6f8895002a019405e8519095e100c0478411006e00d41c3938d1dae3b04a16844b07ae1cbc3b586d7291a005403293fb1d85100e44a80bd0a3212bc28a817329be100c0c1c52b0305100e9e8801500ca3b5c7608ecf1cea15d41c7828707ae3afc39781d70ed61b5c11040bd8be605cc2fd858b29be225400a806502f202f40478411006a0e1c1c9938d1d963b5c769942d07ba112c32c83d112ee1cac3d186990196038c73693af1ca502f62f981730bf6162ca6f8895002a09642ff85fd27a202f420193a305160d0426082b30db6021444d85a5286a3e9c75886591d39226e0458187020a4e8c00a81791d7654bc798831b27b2038c45444038be617ec2c580151da23b5c7608ed31cea040432c8575011a0acc4ba80de817b05cc9e8801502f2537c44a825900ca17fc2f980eb017a022c9d1818705160d0408882b30db6226c04280cb0d321e8c3958403191212c49e740bd81d64f4400a8ed71d823b3c2ba80bc85171924323828a9ceb0054a8448959cea225406e80db02e6529478393a301ae061c01994971d21) (ReplayFast.packedGroup 6 0x3a4a130cf3f1ea2192432382971cd609d40728a9304c22a7436e87b50d2e032c2828fa725da3e942198a8f08be2a320b9c0bd082210ec976850904ee0a2496f92ed017a52fc04180151c5a4bc403481730f6a1b44a178f5885130d3405e94bf037e020c32482970ac60a2413a80e515261ff454c84d507f63ca406581db2969158e00a92f11f0e387213bc34d25da00543248e311eaa135413b824705263bf4549827925be398a284c0ff25da52fc0df80151c5e3cd47888f4300da01a422284d504ee4ecc00a8e2f01fe020c72f80e501961a5434b87b30f6a1a2435a85090a6e0732284c0e5010606240be8247000a3be404d443b882210ec2298f0e88b71a6c065443b817a1a6421d804f25d510ee32482971dba0d3476f8509152609d472a4411817a551a201c45927d90b3e21d9446821304240bd42898c920a5c7318e6f09aa2a4c77c824704ef17fc2f983391eb107565e88bc907ee2f0a05ec0bd002a100a05ec0bd04ae0a2439882871e06011c78c806904ee522c2b18f7d0106537c04682b304de07547bd838f0aea0b3c756810d037a006433587b50d2e1ca406593f901ce3c6a167c0151c6e02f404682b30d9e09ba144c1bf010609dc05e808d056609bc01482890c8e17fc2fd85f30b16116c1a082cf100210cc2088f231d623eaca1a831b187616ac60244118c8e0a24219808d050e0acc135827104de00a404181bf0b7617cc2fd858b2806075412b84110cea1a941248f168d4b191c219831b1d66394475784190e8a15d41b78d9c8ceb0a2412b86750e4e54ac3528f268ceb19d461347278aea3e5c73486a58832301c2dc8c0a8ceb30ec1fb8c048823020c75d8fb327d653247d1810d0e850b3e2ff85f3010606fc22d834104ee17ec2c582cf1e463ac47d594350cea3e9a167c277010606fc2f9845b0bfe0d0416785f30bf6162c2088f311e3e3ca479684d50ada309a208c5fd0be613042088c2718325104a978fa2882313547dc9441082116ee9e89403002a39042dd88010d49116e2f9827727a2500c05e808d056609bc019802904d609c414482870bfe1d9c400845b0e4d200608087b988a2037a3b3c277017a0234159826f0d9e1a962f985fb0b1600547168e4b1c7e4bc49e98e4484ef02f404682b304de0a2400a86470bfe17cc2fe85cf08661a9422c82771da63b347648ecf1c4a3b047688e530d9e10641a08e9f09820c6c2588bfe84ef02f435284590c8e0a242e78433011a0acc1378257002a17cc2fe82771c6e3df47bf87311f023dec367841909aa3ab426084b11af11a9604682b304de00a4a8c427781061a942e780bd011a0acc135827104de0a24143825728063e34a6587270d9e09dc7918eb11f263e947358fa7055a0c6c08687398962039c9ec42779f1a17cc2ff83412806020c14485cf011a0acc13781d504d609c41438739021a09dc7d68f9b1e1639bc3a1c38f008e1064073809f0032547434647398c8e10cca8f8eb31ca210646378d8b06de3002393c0150b763902367c033005217fc2f9845a8b7700547168e431c52387415680470832039c0bbd41b013d02f62fd85f3017a1a94a8481bf1efa3c6479c85630b4a162c7bd85bb0aea05dc65946a58d4a3b247c681788d4b3e3468242cf9eb21354a8f831b1e5102f600a80bd058f1b3c71b40bd8be60b1c2fd858b0d4a54242ff80bd06820d341678f231d623eaca1a831b179d0b3e35282c72a1217fc2f980bd06820b3a369c9b906d22742167c34d059e17cc2fd858b0da63cc42d293e518a91b4e18d8eaf1d761b6c9ba42cf8be617ec2c58bd1179e169416746a5858e17fc2f980bd06823ce479f8f111d4a0c6c7a385fb0be63cf42c588870823166c61d42c7858e39dc76742c7817a0b1c2ff85f306823e3420886a50d9f09247ae46a58bfa17cc7c684c10b9e0d343528f592a3e1b3c7918f931f4e0c6c2588bc68d9f191ca8f84d51e520c6c5e883f717861cac21946a58bfa17cc26086470c8a14ec35285091dcd1a965e493d71e520c6c75a450989aa3baa208c5ff0be60d0400a8e2d1c4638dc97893fe858f17fc2f983411e723cfc7888ea506363a942f985fd1f1a3cf42608f430962135460c40bd882202f4a8482c70a1203e43528f7d1ef6250c26a86cf1f011a962f985fb0b1603e4037834d0d4a3c8c7c98fab0aea22641f946a58d4a1b3e25e85188d4b0d3435285a519761964a4c46a58be617ec2c58fa31f72135435242c7817a104436785090e86034c163850f03a51b3e77385f3017a17ec20885090b16034c3678f191ef6158c2ba85a50b7632cc0ba9413149d1b3e1a685f30bf6162c77885a519663b6c2ba8ee488b71ce40ae42c788b611741638f7d1f4e3eac1a6865929fd0b1e1638f811f720d342d29498858f17cc2fd858b09aa0b1c35285bb0b4a158a352c34d0e4e543464c4509802a17ec2f98e2d1c6e3904725834d0b4a162c9ba8e3e817b1a9405e80fd002a524422c80bd01fa005436985090d9e3912369c0fd002a3904367d413260d1426a018439017a03f42088371279a135436987b50d2e1ca4368876701961b3c3a184af0a12146c0e9474380de17fc2f981630e73092419c46cf89aa500c21c85cf00de00547168e371c8638fc1a6838f193e1b3c28484af285e058a367c4fb0d9d1b4e26a84390b9e1ce40b986d31efe))))) (q (q (q (ReplayFast.packedGroup 6 0x87a04fc081013d098e042826282fb020c0be4181810606021e9c06b07a50f4603583d08137020404d4401810e10021e7c06b079d0f5e03583d687ab01ac1ea417f810605fa111c0690445089e0348226844b01a4112415980ce05621ffc08707fd0276040809c814302040504267810a099a202c08708091d463d5879c8e931eac3ac47338f561cca37dc7ab0df51ab63d586ac8d831edc36040198f4600623a2c7a30f051b363d186cc8e871ecca7846678f66199a39bc7b30f1d1c7e3d987368e3b1c7c38e470b8e3e1c2a37ac71f0de91b1e38f86c68d631c7c35847418eee1dd239cc7770ec51cd63bb875a8e631ddc3a846c58eee1b12395c7970f151c9e3cb877c8e271e5c39a466d8f7619b21c8c7bb072116d638985b48e4b1c4c3c347218e261db2388c7130e911b7638987248db71dac3ca46d78ed61e12367c7930ed119ae3da866a8d971ed436545e98f4217a235ac79f0bd119b63cc85e88b6b1e342da43918e420e4200cc66d003119ae33580188ccf199c00c46b3857a09ba352c08d26551a6e02e931a816f022405b40b3811202ca2b2c60b0ac90c4e3078312862b183c18a440b811e102a207c08f081d08d6038823484df02341374269811a09a2135c08d04d509b6046826c82c701bc0b140b1811202c2057c089015d02d604480b482c301bc0b0415f80de057a2b4c60b0ad1159e3058566895b183425643118c1e0c4218bc60f062d0c3e307830e8c87182432141858116061234bc3ef01951a5602a92fc8d2301c4966468b802a391233ac0151c8519c600a8e408cd3005471f45ed802a38ea2ddc0151c61158e00a8e2e8a0b00547164501802a38a222fc0151c4510ee00a8e208807005471243fd802a38da1fdc0151c910dc6162945e859f043c0ae42c78cca176a0d9c0f1039506c60d9865503610a2e868818b22510576037815c809f013c07792fa85130a249ec81590a0a1aa40c383748513140c28094bb06e9096629b81ce844314ac0e741878ed61c420bcc4fb15cd0426389874081974e5c03e40bd8f661aca03ec1091ece01f40848f5c80fb01f405e9395032e4f1c043816d0bfe17cc9d18109067609640bc80cb1eb20fec1fb8187294a0a2c75580670386088411d8ef91e023a2c732804b01ca05da110c17902123d220c3c0bd02da17fc2f993a302120cec12c817900fa032c0458187003e4f1c323822105124c24219407d817a0424284843b00da022c3248647272a061c08881bb01de01f2084c179017a4e8c00a81091c823df47a88eb10482091ca5f80671e463c2418d81d7043e1b5c3b58691058e4f1c9ca8e6b03120204072827f008e026a163c0bd02f23b9c084c08b058e01b41208247021203dc0c3801f00f9042677093a30bfe17cc1a0808702da09647ac83fd27460424a5f82cf0116061c08281111db63b6473d831b03ae012c10f80190ce21b5a167d3a31d410b1e00a8e371c4e032e0439395032e06249e393a3002a38c4711944b1c3a3884151806703860114163809b0d161ed434b82cf0196390c22292ed1c890b1e00a827104ea19a47174179802a05e411e823f1c690756045880082f302f49d1808b002a17fc2f9834108be061c019948d06e20b1c04581870066523400f80fd278e05b412c93a303aa142411081792612191c219840283ab09240ea41798116061c082802702da09649d186470572173c06f8433087211640bc82891e7e3ac47d28e6b1f4e3e4c042873885130a247ac422184423aaa284c0151c6907567ac80150c8e38b47208e231c5e0c6c1fb85a503aa392c2e7843288bf02f434c80f925f610ee028843a8807100c7b3443b81161924323935688073d6436d83f703aa0c6c78885a51e610a261fb81d484430c6c78b41d583aa2f62084c06700d23a8a05ec015017a042471282411d8d042605e80150512042405e94a50c921914201843b0442090411d82931ece51941a68f491eda135454982731e01088621d834d0806042405e94a5002a117c11082391c69088600a8e310c9238a4149822088bf005497c9546887702f4a5280151c5e090479b4403817a08fc00a823d1c69042608480bd002a0a2671b82411eb9042677380bd0d32529403881091dba0d34974864700a2013ca08805528aa10d44ec89df07ee2752084c1092a8d0986a1c8266821302f411f8698817b191405e826128ca09840848ecf010e02f49e48ec92a8e3b1c7608ec508a63b4ca728179002a3894a5f82471d7e0a24072872b1ca50a260eb8069275a4fa42b582730b960afc76142619d7a042605e81091efa0a249e484031f0213547ae80151c6e03dc03685ed0bf6091caa384111eee159c1308f031e96192479c829304e62bd42ad8f8488230154975440d84e64fa2144c1091dc109de15f85ca84c3023415f826f004201f20eac1d506ce302a110c2731525042605e81092791060e034822082e7023432493bb04d5042605e86490212023415f826b04de00a40ef829b030603c40b94183817a0424324808d057e09ac13781df053600a434c80ef02e7103406f4109817a52fc0df808302e63c8c79f806903b60d34773826128ce0054720804f069a3c8c0348f51297e06fc0418fa702121ed434b81831f4a00549848e40830703b421f80ca8213005472080f701061ad436e818304e250549cf81890212) (ReplayFast.packedGroup 6 0x23c04493009f6704ac9bc4fb1903a3eb62d6897c9f5716c44b3492784fe4382490c921124e13dc49b4fa7854e1d0a7d2c6270c853df62728f7c8d6b1ad439884949f4713b421949038b66240a7cdc5b70cb93e5e10785649f271e9c37782ca901b20644064f91825e3e3ea4282fc903316ac40c4f8d84160a527c5c2e102520bf27c3d10904f2487a7c2c27904e643c27c0c7a70dde52027bfd0d704ea485a7bec08f011211cc2194f4d811a3d347be818b22393df6044808d2191240e2d689029ef7120424b48319ef604ac09488309ef71f3409787dc9eef18949a34f75890204bc7b6c4971ed70bf47adc6f50ea53266044802d003a022c64c81b09eab096c4be4f538112023414b4f518112023414c4f4f89064b827a4c3571e913d36046808b23213d2e7a5887506ce21727a5c36106de2342728c4431ca11fde3fb85ad10913d2610382989e8f4654891818b21993d1638186f89e834ce43df4f3f8f2a0c8279ec02d02b93cee3a887be9e7313dc4454f3780b602ca79ac5dd0bc612ca0f5c1eb03da181a798c443071e0f5c9c984049e5b14ac28b466780d2075c3334f29888e0e3c2ba83d69e4f03947e24f23882a107c8814f1f8c36197278dc3830e2e1c6437786ff259d3c6602992fa9e23106420a90a69e1f3a4c9694f0b8a7e150c61a475f8ebe136a784c0ff01e242b2192c43d07c21a741ea431d863a17841924f0780ba051a781c6630cad05ee0de810d02f53c06a7d84689dfb023415e80de9df304749c64ef58cd61a02778c06100713bae0ec827929353ba62a68ee78c5e181a772c44b0ada0f42770c2ed06b20c4276fc4c307813b7607980b29db74ccc38c4ed589da02b40dd4eb1a5ae196a741c4fb28f625de28f89718e821f024abc207061d25062718656925b18ac9b749178c263a320a5c111030905160a5801f028922fe0958192912f0e7c24a47e7928222fc3f3897112ee020c0438e8312ae131c264892d122e18742818e6d0e721f0432f8367112d3a0e4bb8083010e13dc26e874d1d031dc428f4e7b8c1239ea1e3c0ad05350efe1df8023078d39ee33086569cef03d4059496b8bea15924b0c6030acd240627b851e8fcf1f9c4b044e18a06138240ac37309291f9e76a89570cca1f9c75887a70e9a3b544ab8e8312d6240473b860b102a195a73bc083010e3a044a083b71cf5205675887a70e0639dc40a4ed986ce0d4a740c083010e17f42568e809dab3ac43d3874d12ee020c04384dd12813b4e1db84ac9da318c42604ecb8c620cea764c4fb0a3d3b1e170836906413b163008565264601841ca83c09d7f0bb41894ebd876e159a75dc70526660b2a74ac6650cad1f9e09187e71d2a245a422c7710a391f9e0918083010221143f381930d861bfc7584845824625dc309813d108a18ec3d386ef0596225a75cc54b0071137627b84dc9d6b4d8c3b04eb38bce0d5274ac083010a3ac43d3870306e6125c2f38e949d634dac4bb4eaf9d4e0bf2756c13b09593aae2a5854900713a9e2f0863a9d4b117428e4ea3892a0e7c21b8ea188ba148a74fc60b0cad39de041808506ae39da74ec4730ba53a5e16994f69d2b0d5444b4e93a8fe0e0a0e4c1c901bd3a4609e83149d0f04c40c94e838106021c2718e8092d716ac4b54e81928239ee736891692c325842d4896a902b20542d6896a9cef225c4228e7585c60d52739c1df04d139be0418081032139b624084de9cd30af41bf4e6780d21cbca0393b1281a003c0c14e65811203c406f4e638caa10ba72dc05b01613966387953307264bda72ace59037a395272cce5922c207148d74e59838606fc0e391629cab07040df91809ca750c43944e51871e0f8c725c3d10d3b1a7403c47b981fe1ee2724c06709621da498981589c8b1a843444e43808603a41f480789c83139c0dd4e3fa04a038c8684e3b822e057271bc56d0b8138d608e81849c63181c0f080390a92085a0d5c1ab03521eca717c1ad0cad38b622885169c5315443034e27835e06b43d94e2589d6195a711c0fd27dd3886a5683ce9c3b021415493a89bef0d641874261810a0aa41a682609aa313942174d05872e0f0264cc14709d606da644d35f043d31562fa8642984f0bb4187466f8cde507a600c06f01bd17462e8865695ef037423d4af589d2195a4eac34d037e05ea4bac35b05311b7e15b880084c7076413186df03f1250e03083c086e301bc1b8493f872e0f1247ec2c5260522a6171834e913f107c04e489b806e0f0a44ac64f0bb5221e25881588ffb00cc10b45c38db6170a3ddc4bd02c51ede0f082168f6b1a0c03c47b38a72195a3d5c60f0c120d2a3d1d44d0e8d0a4602c80f105221e860d680ae8f3f0b141bb479d8e6a1ad22f4c67b0bd11ba607a842d01651a1637486848f331c741c14397872e0e543034797863e1e5637b86ec8f270a7c13981d927c2098a36fc6cd0dbd1e3e3a0851c8f1b03fc23d433f867e057a3c5c481074612523c3c0e50542011c0eb827f043e1b44a18809b03124c1a3c2c10f26150cfe3188338866f0cdc2fc833e8513071c1444177810205da3c1c06927590f3603483cc8efb014497d4777810e4ed23bac2a12a0919ce03586728edb0214a4f476b810e4ff23b4c44527f11d9e21e954e8ec70204aaf475b854e50923acc01525e101e6032807882f7020c0bd421f80d2)) (q (ReplayFast.packedGroup 6 0x19a448885351e4e12a44ac4f278a6e449a488c14b00da19a406d80cf08f650cc41cd5130c8219d20a5c525073e0054038806d0056006c284920320ee4fbc1e083c508463c9c89e88390296499241cc06d24f601c48d284d5122209440f8820f093a20e4827c7530dea0c02793d07727de480c036801527f63f6c036802b00360f04211905d085a104c2929063071e01b40378ff1038a01c481c84490a12018c01385710ed21ca47c483ff09aa40240a581850ba2065c8278f2726854fee83b802b00364fbc1e0806d0a1250b49fd86750cc213429fdc53512b14fbe03684a9285e3f6a9dacfdb255744f41f0913ea0ef01b495593b520ee417a9dad2ab07c24f82955c06d20b649f41f5927ea40701b4284864d094a4aac901895922794aae0368509094a19344ac8fdaa40700ac00d84a5078210ac1f0907787c64a1233cc6790929410e06d80d9005654cc1bd807c9f27076c3c149559f264e2a4a9c2a7283d0c26013801b061206a40a0492384fe4fa234bc37720cd1496015801b0c1a182c1e240159246254c036802b0036005429285270a6a1a2c840909107b6255483c467589525102292c0151246254c03692030cea42444a98923002a480c33a85250a5241dc1ec806d07f601b4723904320f519c634b8670a08712a482150779246254c00a92030cea01b4847467580da00ac00d83df07b641dc33a908d09520f042949440a4070054491895300da00ac00d866920fe4204294920307ca25548395203802a01b48414015924600541f383dd2406149c29b91faa4074af429591f8802b254c00a8922a3e352141655093a3be0f848ed495589522552821d3b50cad2566015801b12ab51041e04015802a00ac013801b12aa12a41e283c1028e050c30592e50a7214d4294920307c247ea4aac95507c24aac29591ee92ab2554959852b23e12556293853723e5248e4a993fb275a50e4a08895512460f744ac85912a26511a491d3fb287250444aa83cb12464eb44ac859112a601c4036951320c6410c83d857507b21344849908f094e4fbaa08c95327f650e4a1293ad12b201c403685852a2650fc26884cf094e504483d83d927de423aa1fd06307b64162a1cc953284a4fec9d6895900da133c84194118b2251628aec7a70dde4d224a9d15d12a6454403691539fbe0fac8aa4953a7f645748a980db22aa149c9d689590b22164c4aa89532822145a8aed43f07c20f8c8ad915d0a4e50e2a1fc06d287e3f92a2cc59312aa50444a9543f80da4ecc29393d71fc54fee28d943f27f651629f9c3db20ed4fbe9f793ad0c1a036c06c807100da009c00d80290b9e173432b830902820d6c9f98631049e085c9b185caa8b31484a2ac7730d5a05aaa28c5470ac9257e2c8859312bd5106013801b028e050c30792e4a84b50949d6951328920f74a23542587d20f8ca12543fa87e5104a2483e9284b4eb4a12544ba2fa47baa24d17d23f951061ee83e32882511e8be91f4a88350fc9d69512a87f50cca1dc3e3287345f489654358dde0c02a19d17d224d16261db84d08b0b16242fa8584a85f44f4a16c3e3228550ae1ee9276a85300441eb52658ba2094a92ac16522f1465e92a827524c9433e8cb818b219d50662f385e109654fee9fd83e727fa4eb4a0c9425a2fa544c8f75419a7fa4fec8be941580de4de2a09c48709d23b4aa08c62d26c5503e309865aa813033ca01c1d320454ffe0568436a7fb0f849fdd17d228d4fe61c783fea7ef009c9c653f586c60d3a9f9c30906954fbe06d806d0a2a1a2a9f6cf930c7940067eb8fc5031640029f5c0cf03a64eea9f3d3cf20b54f9637882caa7c301b482d83df20c54f5e0368fe707be3f7a9eac3472751392e00b80071c954f4e037806d1ffe0f7c7fb53d187c247f28a3c06d20560f7c811415382a60f841f3914682a701b47ef83d91fb9053e0a9814f27314f3e1f083e724e5394e729809ca79b0f841ef9090a79704bc24e53c986be0d029ddc06f22ce01b480e53b5804e006c0a18359028d459e890816522cd4eb69d993ac9087089c35381588fcb210c97287e4a767036c28a517b82ca45ea9d6d3ad27661314036917d20524ed490391fb07c6236c0ab834710bd4ece8be91e0a75b132c314936f22fa4ebc013801b276a4eb49d953b580de45ba9d9c16522554ebe0369028a2fb033c0e95141a0c245f40b29140a75b0d240a347c18c4e4dba3c7c78f0f814ea606c807100de0dec19b53a787024e9638e87c2a73b0b841b4861f0cbe1ef43e186ef0e3a0bec9ce83809dab0d6c76a53a18dde0bf29cec1f10592093a9bcd37922d14dee9998772a6f30594893537587c6463a972c35925c94d8e03893578a8e161a9a3c12f26f14d0e1508e668ce719cc0c15339a6a60e0a995c1d726370abc0c147b588ce1ed43a35309858254f236dc3930815100620085c10db61cfa981c4d503014be60de810d02b14bd624692f18736181a975c2a7044d4ba60e181588cdf169433741a19d2618f20a5c1a102954b7e3a78718a59f115c1cd840aa59b0724884521fa43e04a40978a1ea43f26bc0958b7ea42f01bc0af802d01bd46be9a18190a2c7121c31886069edb177c2f08f6ca213139c29d50f18a8e4c8a86bc2f1026e0c52868c4f709b143361ad80ad052d43261b483829f7b016c05b4fb98112023410982989f6f) (q (ReplayFast.packedGroup 6 0x120c270476d85521db23b5c4430ed51da603587689d8713b49ff4ec186d24d623b1c0e30ec5162e04180871d9e3b340428ec3294a3b04aa08ed70bf617cc2c54fb986ae3ee240cc5b3103145ee12485d6a2db15d433951538106021473a458b8aea162c3f347a181e21e82725c6030b0d19ce7258672a28f076c97550418c42185c30e8e18a03f0f8441c4ffb96c634d40988a029fdb181c1cb8e278a9e00e233ec6130cfa196a352c1e50d49257e08f938c875b01341f2855b075924ae22a8514922b139c1ad8e9491f3077411a47c580b602ba014c57526350056037806d002a00a43e289151fda389c47c491587c601bc48a83e100de45f48b649159c4e45c23e2c01500521f1448a83e30a6e01bc8b849158f8a14dc037806d002a3fb23e2c06f002a01b43e288f9a7a63fea3f2c68d0d9a07e23e2c029002a01bc1f093748a6b14dc083c60d0c12134200ac01502ca041a0a9c4e90959041e0838153005114962f785eb09810c260cc80b082a701b40a9845d1c4e451c1ed9020860f120424a410791f20c24014801501b6033c038806d02ca451c3f2917b020e0c1c80c90270ae225bc4af83b708f6130c293892b09624eba183c07100da389c820857122fa130c295892b09624232083c16500e21614083806d0a6a45f42e69026820f05943f2917b094a410c292802b0036195c08383c30a8e4d8c2b2862f060e0d2a083c1650fca45ec24f810700de24543e284c3276613023e2c52502ca1f94821917b00da133c3e28473204d1f1606d802b1c4e1f14a999300922b15ac8218525019e18b431784cf273624540e592e506952456038806d2032409c80f84230a4e070c18d90251c924eba3f2d0430a4a01b4015801b078a0f0448a87e50a8e4d8c8a9863f0999245632084d10a6b14d429c90268fcb01c403691470fca15c48208e2720311f9648a812f02561f928bdc07100da132426293ad096245f41a3901910c64e6c18d901ea28f01b48478e272055205624088149fa34d5432d48f991f200a41ef83e10a4a01b48c590430f8a3f4247cc02907c245ec8c393fd0986451c295920307be0f84036908b279a106425888f8a407024422e9300a3170f848a351878056036ca99517b87c200ac06d80912a6600ac00d83c108ba033c8bd930109da07348a3517b8056006c21983c09fe3149c2884fa787ba4ad233cc4810cf114be3a0871a8613005409193bb00da00a403783091fe20f84713917a861301b400a816502464eec713905f002a05949f04029802a00a42978e2702ca01bc1844675899e13ac33a4e278a6e45f241cc83907ce0fa495f4929848615923e2c0cf22fa389c0e5452f802a00a409194148613461c1f5918a80c714bc901402980da005482d8063204645f4036806f1fee041c29b852b20fe42040e28fa700521f14498830920a6420c2c98591125224ac1219450861301b40378ff7038a10fc038903d01b20a8407693d90632052e18d8696805301b429b806f1fee14ac84081c51f4e41fc21f85390296139c261830900da38f4334802b00360f04972865706960c64014414b819e072a031c06d24ca41fc0a5806f1fee38f4334815702aa408c29885390a56420421f8657005301c4036903d01b2033c0318029039606b41ad8fcb04d20204073944f20913e9e036907f0a56420421f85390a6201c481e8e3d0cd2036406780630056006c01484c906120f0432b8413039606240d6835b1f9609a4040804501ce02748248fa70d1149960a5806d0a6e408a83bd32306171804256414b80da502200ac06d02960c2c00a940900da41dc8be9020a0ef01b41ed917d20553f7626884cf1c3f13a433ac48709590c26036815320e641fc1f2908282a73f5483d83d9211d0056185814b002a01b4932867520ee054c334902306123f7a0a9d0770cea01b470f81531fba0c24810415380da0f6c0a985372055054e1ec8e1f20ee19d403681530612409a932c30b029601b482d9059203a0f6429b905ea40714d432b515380e218b42c35077804e006c29784e309ce050c0a94fd587be4fca0a9c06d02a63f8a70fc4f101b601bc036802b004e17f42f9845f2a664e3426084b10eb2247a33ac06d004e006c307860d028e387a185c67507d20c2c7ea90770a6e47f283bc67507d20c2ca244fd58cea0fa41f3830b257d0c2618487b29dbf09fc04f46758616052c33a88389223199429d4839a5520fac956467582960c2ca25814b061614dc8f7430b87c60f841ee814b256a19d4239830a8ceb0f8c1ee814b288d0c2e1f183e107ba052c06d80cf256a11ec29b91f48297005406d80cf0056006c0a5883906160f04254867507c20f8c8ad847b0a6e44b233ac06d0056006c1e084a90786036c067807100de3f4c7ec93d71fce12c47f1857108f63b7c264892b26c6151c3178565041e0d2a185c14b002a13c401580270036244425483c5028e0c2c33a856492b30dcc24c4675895217ec4ac86750c821332488c83912223f5483b83e308e6456a83bc06d08e63f8a7eac911002a20e4a1d806d08261124038806f00c63f8c7e98fd908463f841c78fe70ae21da43948f8907fe13549fb8fd4922320e403683e107be3f9a41cc06d122220e48a99150907301b4334814b0056006c25483c10cea199441c4f2784b64a8a4acc06f0c0217d4260491180da) (ReplayFast.packedGroup 6 0x4e410a8314ab8f190c31484caab8b0e8c2319351a6a20c1aae1c05b0371570624184f3265d56fe11c8586ab7b186c6a2551b825e546aaddc4ed1cf556e622a840aab6f0e8c98f55b5825e3deaad9c22b0b0d56c6ad885b30b562a1aad8cc0729e716b453d5327a64e18ea6b9cd730b6616ac5704d739ae616b456354e7a9e6539aad7c1b5037203c40595593804200dc1e0537180aa093a40ac81526e13b9e30585471dcd4dc69b885ab0b5a2b2a581d593160556b61088568aab355646fd55ab85c2186418f48eb91d600542d68806ab5311dc21955a797722ddc1fb8b9cab4b03340e98c98ab47022c04481b8ab43074c0db559f836a06e407881d2908b0fdc42254afa95e10d2acec6131f1d566eacd85ab0b5a2b5aacdcb130b663682a7ec2390c8521162798845259553aea7e94eaab3318bc11885470b054dc657c85b31b0d11f623e85e726e1565e27d8cf4a74f4e9c32e55958a06503aac9c5ad0b562b329b8d371095956460b684deab1f0e6c991558d82520c023b0c7610e924cbaac5c393081d561e3a48760a7034e0418055258f4e1bbca9295870b6256267c58a86ab0f3e2c61a4d8d8b6e1752581cd8d0b662c0aac2c5b11559560e2a59322ab030da4a3d557f8252511aabec6610b92161415a85d4aaf7015c07980aeaaf34bec12a4e799cf218eaabbc123269155d62a582010ac950ce31d81f1286555ce30986151b3955c62a18576aadf18b4303556d8bc25122488c1cb122155ae030805d095919de33b8638aad316dc16485d8aacf0b241c25565825e125aab1c3a70929553e227954eaac316a46cb555f8b72186c32d555b85c21e6c9bf55598b5a2beaaabc5ab16e1554e2d58d84aaa304bca2d554f88e61c3a578ca8902ae2bc2aa6c5ad16155526a5494c2aa8b3dac24e46d78dae1cbaa9ec4fb0cb515de1e585910aed54ee12185da8aef18ec3d687270aed547e2d4951eaa730b84311866ca7e7150c2dc93f2aa6f16b46e4553599de54c62d68aa29d7315a42b283bb1d7136fea9895350b6236faa9ac5ad2a632b74a97c5a915c152a6a5485daa96752cc2ed552d931e16b4503544b88fe512c9a4552b94e616b45dd552794be16b45a955218b5a2aeaa6fc547149318bca6f4997932e16a4a904997932e2922a92c9990b622922a91c1f3297b52f496955218b622662a8fc5ad1555265e2d68996aa3b1984a85551b9ed64d1aa8cc4730a7554563a986b102d529bea848a6f0b622eb2a88c1572a1b1d4c358816687e70b741f9550b8c560d1c32155098b5216b4535550794ca16b45c155058b6e1762a81c5ad2a0316ac4c854ff83e64bc617082fa87330e6497854fd8b5616b456a54fb8cc2174aa7cc1f128a153de0f98300a9e716b42d58a62a9e308f42ea4f9b9f36174aa74c2c92a1d364e22b80de95a753a46c985b10b5e2b4a6c9cb070b66364aa77c5b3142953ae58885b31b3d53a62d585a90b5a2b3aa73ca6f0b662dd2a72c0590161535617094d4a9c716ac2d48d6ea9c304c4a2d54df8462161aa2dcf6d28b5530616c94c0a88f0da4a2354dda9963842a6dc5ab0b523652a6cc0f50161535e1cd8550a9ab07c417d54d3a8d6102aa68c44f0815533e5b985ab17594db69b6849aa99b0b642ed536589f64d92a65c5af1b3d336e2d58cdaa8c351845dd54c5a98a2eb42d78b74a99316a42d58a10a98b16ac2d48b72a987115c2e547998f321f0aa60c20b052552fea13856891c7005447154bd85c251daa5dc2c50bb152e697d824ea96b50cc31d54b1826a00e29c0d3810c7952bea99846f086d4c9628f93250c6d3ab627483b91d59529e1b08f0ea947005447748af802a22baa4fc3691e1d23ae00a88eaa93300cc01a826f01ba54ca297c52f070921163a68844a92f05b473a5491806a008c0a34ea39d4618f2a47c5a9175d52363098e8c9e071824781548ba94618ea746c12f1d1952262d48df4a90f0b6414d54858c3e0da432e547d824605b40dc5479873654ca751c4ed0f4e1ebc1b987411d4550e62398665287107a60f488a8a8e70d9c3d4933b11514d069a08e6ca8e30b2c9c087a8a8d70e6c1c99322a8cf07b40ef8564a8cb00dca995463822e0612a30c3691655516e31d94598f4e513e377837324c9512e7ad8496a89351dc31e54478de24d22a20d2f52a6550fe2a3943b8c4e1602a1cc2d90bb150cea1a87a6a85f123c303542da09e126a868c48121a24cfc24a4dd38a06374aa0fc48f02b63b42704d41f1c11509676d8384a83f13dc6fd54158b5233aaa08d33d0edd50262f58656a7ff16a45d053fda64a18f29fdce7503d252029f9c3cb0aed4fbe2a185b90b4d4f861b38caea7af0e9c98f515da2ba4b4a9e9c20b0acd20a600a8828a777082c2b453b9a7720a6a9d9c20b0ac94dd6105829aa6c704c49a15355a68a063a9a1d04f0939235e00a88d6a63716a467753038b52351a975c0d104de00cc0c242d785ae0a6a972c43f27d14ad66d985a91b6d4ab65d085a9174949eea36865ca4cb4db424b520391d616a4472518b8b522d3a3dac0eb0f69100622384009c3b06fc70e4261837e09827c2c4572a653dfe7c28f7e864b03ac1924e49838a392271bc44b1c6d461e07d877ca03f117480f516381fa074a76fc0471dbd3f561f18fd49daf07049814ecf8c1a458a44fc0e7113d3b3615b955c89c3)))) (q (q (ReplayFast.packedGroup 6 0x15241e046798cf25a74b4f881521e21d7c33285d50bb6171c2e484792cbe12a429b81b111d7022c9fb80de8ebf205447585c729a617242db90f10cf212a424f860b2d3a51440f883b50a8e5a7caba8e310c9e19242ed95972c2a39dc3c680cd007206c408e816d0ebd38c62a384eb0c1656bc0b6837b00fa4e3408e875f8c0e3b9c308862d29d61d7cacd863b2cee50ba475c81521e219e4254969d09d65a7c2ea85d70c9e39dc9f881ba902b5a7440a86650baa16dca75959b25b65a5cb414815ad3a55d440a864f2cd52056305867909d65a74ad288eb2cd61914b4f92d1102a15a499184ad0c0617d409a8e30902b5a7433c84eb2d3e12a4b4081bb2c86034440a569f877a56b2b4ec2c92b3653ac9b587b10e3a0e14b41d66f2d055a6e11e8340ad2b180c2fa833a902b02cc0e981ba8f170d2c97d82508cf3182c762878b2b5a43c42b493230bf6180c2fa8679102a5a5433285d50bb611c42e5965d01aa036411683411c62056c266569786ce59d6b3c9674ad2b1e2cad690f10cf25a042b4966b0c9a193cb4a8f0701a2590ab40c0b31cee493aae2c33d067608b41bd481583e2571433285d50bb6592423885cb05860d2cb0446798f1643c42b481f1059219e4acd94eb26d61ec438e83852cde5a022bfc57f0c0d1e2e1cf96968cf320543c58717070a19e2b4cc62d09995a5eacd8815a9d64dac3d388151ae55a560e98f06ab8b566ca75936b2b8a59dc3d396790dde5204a7356938c5e161ab48c82929460054a5e885eac730ef4b1c568f8a96080c2b2568da94a160cb45c5c904dd5a2606881d29e0f06ec0db81111e0d590e979878d2c855a1e02f8146ad0b11642e55647ac8e349ab0bc28704de034406e82bf08f6175ab0ac0cf01b611eaae2d61726d61e9c3779481189e313427b95c4a0834104b0a520dac921762169c29905360b4c137413386b206ec0db81332419459e8b3901cad072ab4a29c5ab154116eea2985baad032a8c54f83a3154159fe5db859116d559f61398380acf70ed424484acacf316cc2d68c76acef4dac3d292d70f4e1bbcb3a836729024e1453484f714cd59d654c85ab151d59ce13988a8acdf16cc2d68cdea85f1e9c377966ea49b18b4a17520d811600e2493d24d124e4832927d6490bad483e7bf924f21c609fc90755a1819a5682b33c08f2ccd59c61b4836714e959be545948114bd59b61b08b2cacd7565cb2485d4a4c75924acb521da4c643dc13f921cacd30184991489f8092227aa4ad495036d599e1c98038acaf103c2a483930acd1e2e37783730f165204b2b8b8716d60e8c5bc478b990e327c635878b18f55996a99807cacc71bc417d56618e061e6c2698350acbf11cc73b565d858a172ab29d6531629596e30f8ec6ac8f32f41b08c42ac5f0d9c1c1433f867e0cda33cd62f0cf1424e849901cac634bc43ca8ec6ab2f176cb2385d48ebf18ec3d292d72cb658c4acb875eacb709c4acd56599ad216ac69856258c5e59143034be9ac4a2fa25e0c3671781595e5c38307173d595608d8606aca7386c12d8cbcaca34b049e692c6ac9f0f7c1f5905aac9b159430185490a960c54b25c13300710bc617782f1007158e61ac83b52c71591617996448dd3016c374564981a2034c2e5564788a611eab22c2f50071590e2e585d6ac83199474a963f8baa58f69a5807ca5b7184c96d466f855e19ba7e8c6131fa158e609e90d6a8cf519cb1c85d697d3315c1b78be8ac77118c291563995ee09ba86bd0d7062a0bbc01c56379b1e0fdc6f7495b857e519c137493392b625342798932ac6b18c424782f50c0d58ce241850326ed565e32e865b06de565ab18c65d2c62196a74ac4e71d2958c6a428367179613dc5e4562f99a2338c1d18cf2ac5b02b47d1562b86ce0da45e346799a4e34846688cf31a1619e49c5562986ce0d3ab13cc4906de2f6ab12c36906ce2f4ab11cd0909ee34423afcbdd0ebe2f7a781c4e71e05044e08981150c0d4d960979364ac43189c2c3561f89da10d2b0ec2e305c22f2aae2cc45189a311cae28c48ac37074c0d85597ab2e313ab0ccf810f51585e5a68b4316962d145a384f72b89585630a8de2ac272c641b78b2eac234c0472c8407261d580e0169602ab0f189424183f70a064cb4ac384d8ac1f2f9c0ab8cfaac1b0054403560b83e2092ab04c2531e32093225ac61d09694cb6281932c9f37184c3de8f9aac0f57dc1875605890211fc67a532d89064cb223ac3a908e9580e00e81472b4558069d2865cabff0da4afec79929091d7e30e850309061d7c32d4475874e34c2236c47508da037a5b8c5af16e157ee2c98b42ab6718b43038e278a9a389a9e4c54f2b6512d63aa92d70906140c25a865f029a4f22afcc3b1095957de0ff820d00711d46170861f0ea157d62d68d16abe72c242d68e10962316c42d48b10aab71864aad552f8b6254baaf8c79505f957be30e84830a061d7c32f55ed98460da46f755eb85c204bc17e55e9aa9a384aaf3c9770cbd579609e831089b7177c26d417989ee05e2af1c61d0c3e2c82acbc4f72b2d57861d38306abbf0e0c76dcedb05f9577637786aaabb700840198146abb313cc28f4761890613cc3b0949c9ed704bc7b555d7825e4d0aaeac2e11ee9574e0979544a5b74b6c31d55d1ab0e4b2aae7c4550e1d5736227870eab9729842d68b66ab93) (q (ReplayFast.packedGroup 6 0xda473c56eb85aa08b412956e98c5e0d02b73d23922fe0c6c93856e581460a6a712c60d06b6389244dc02111355b8e1099450ac871164b2156e1869609328b7c1bd038245ba915c2e505f90aae15582a7053e48aab6fc4f7281d5b7632a8296adb7016473b56d9acca0e4c03e56c986de0ba41a750cbad92432a98cc27f01ca4c62b6bc6e705995b5627584ac984f0d0c6134d5188e63542b69c08d057e5a0ab68d2690ae248b2b67c62d27924fac01c56cd9a42314c1b78be4a2db112c8b656cb81c601e29d2c2bf04dd4d9e951836126cd136e27b92d7267a136c32d52c58df61d2495dc3210bce12da925d3a5219149269239249257215d49625247a576491c2b6924aa57715c42b792baad93062c8c956c792ce20740f9884ea23f447c88c87e5808e09fc3f28edead8b00c41e156c1821a05f2b5bd08109aa41f2b05c01f2c155aae1748350a17b021404190bcac631584566560b806a0f0aaf8d35901f603e42ed5517806e00d417b839693ff282c50084f713fd54560288146a9d303dc0e9532b8ade4cac36c87250b2d1e0e00880170f0517062d685c0a7bb0e4cadc4ec780ce01a41914ad5809e092a131c5a104c52b3e09793a092b34f74531895915aa2acc2c98acf0cf2264456b86132cee2a3a566c061042d25665668ac912b24f74531834714f62a841708ad706d2577c09784c5158d2b364ac93dd14c62b34563834714f604bc3128ec715ad2b36a7484c915993b1e1708aa102ae57c476354e992b253a41a38a7aa9d3055c9ee8a6305c22a8456b836910d925669ee8a6315ae1984321862b0c5229ec56482e112b22b1c2648acd02ae21b41b78a8e92b3198432186291592189c568862b14f618442fa93dd14c611fc5598157025e163c1e58acf096e4c8c3ab839f12b14f769ee8ad50cc24f7456a94dd159e0d24321862715a2163c55954dd8692083ca6e830f0c9e315662a8564a9bb180c2b2549b825612729eed49b27ba2b42a4dcf9715a54fae2a68586a7bb164455953af827a3b8279dcf3b0cbd4eb63a983730e3a1dc4428539daa2a12729acc05525f5472e0309666a2fb187cb184f418aea15bc93f4e798c3e3d049ac4e2fa9b6537207fc08b01fe4f724c2c1af1c5d25be0cc8185004e3992050c38f088601ac04381bd0d3e52ac084942128620ffca4d8175014124ce076846892630194a8b491f81da0b3423487110dd5236e221838f079d221e0e28886919b5b0438b48c781d201e2459c4f10a3d036e06d88718c6a133a431c35f2d55212e2d0827b04c7155413140db81b624c448f93ac81b7238c00a96b701b6238c459898481b7212c06d851711c6218c43880cf00de074c9d7912b114705948b7486391c64eb4431834727d5212e47188db0246238c9d689851096228c16586ed25ae51ec1b388c69167212c170815710da0dbc451486d8c3a3d04a3d48219042233449980db095e145c8be91fa9043233449980db095e145c06780711042074c8e54821926623349d68821130a22cc471896f10da25de1b48e8292df1844317896f0aea25dc32d4933904222cc46693ad109601c403689310c6221b49ce8984919b208447194a30c52236a459c8e3118e4eb431488cd09f622ca410c8af1cf224cc30888210c761ec438e863500e201b41c282c906964fac091960b296924ce318891e90a30e14419d4e90a45208673c88e30c6a20cc428882101b2033c1b4837d03a60d2c8eb48338c6224cc41956c381da0e1273cc6111cf2238ab60c7032d795afe170965ead7b0b8c1a856bb88fe12cab5cc157231124ce27d8850923f238c49984fb09ee247a46dc01511b55ade9d688db91b613ec47a4871930a13ec498486390c613ec43856b582621272b59c16520555ac6038806f0c0617d419e56af85c619b277acef500f15ab61748361063d5aae038806f0c5e5a4c3018340ac43151c0389620ad530afcb53c1eb04dd587e056961eab930d64ae44edf81ca3b7ab52c10f02bd053e033814e8513019c1445425a84a0b2ab51c2d9040e09527b5d34705c63daab50c1290595255e1ab8956ad3b04c4165569786ae195ab48c05f07815a0e07f945ea66b4e2499a82caad0304ac24b4e939d2618e2b3bc2e32cbf04a47c754bb856e52ea9a2c4810256125c9a29388ac870ae4aae4edb9db658baa59d4b30ba53e5e2a38f96ab4313dc9ac551380b6017c0d8450f8c16143c1ac92ef041e15942fd86031d2a544c18a481581160224ad0478b86b602b410594868a1f19e427696430cca11cc2ed85d3059216dc3c58815076e143a40ac8af2946005447a887b0c260d9c9d3478b8cca11cca5485d321e2530c217450f8cf2590c2398f7d0cca176c16e94a90ba6182c1dd9575076600e426680df0a1e171ca0f878b0cca11cc2ed82dd2952174c7be80df0a1e115c8849301035a2052b21c679077613b4aba84d1076e4fdc2b4932303e2180430185f5095a04d4abc803900de03641bd833b2d2155e6044808f08691e2e1a5878b01a20b54abc478b869608d43c5961b85ba0932b0ac15b06790cee19d8239068156be0458089019a586aa33c2d50b92175aa17c5f70bf204824adc3b726450eee1dd95ac8cf3182c33c835b04160b64a608565053617ec0518e9512b6519a9fbc549076a4c8a718c25b11512056b208e95048a19c23afc5690aca) (ReplayFast.packedGroup 6 0xb8c76d48398062007406681d3098e13249f88fb707821f4443e882b11b23dac46e47d187c620e204bc0cd0396035c06a80cd0fa220c404b84c5242d025e04b808f02ca228c8b5916909aa3bd23e8c01d005a0504047808901161f44050828b01aa022401790992242038c01e83471ca215ac2b8823522351f4600e802d02821f4406a8f3106ee251a798c08d068e05fc89a834d22713bd61f188e0928f251c046911c9dd7018c2ed4e4b819a023404581890252072c88a911d128f0d34891480f8ade5c1a03fc065011e022403f808d0116488c8d090df248245d491f920b03b2038c01e810d07c60e3c77a409781ae132426285108127025ca8e80928f8f222c12d894683ef203c2b7856d2449024e04987c70e7e07dc06b80d512fa25cc40e88a704b6172c45388cb01aa02344c3837b0b720d9c92e480fa4c215c491347fb8ae242123e3c0972a3a0b647d8469786b632620fbc09729be024a04bc093012e07dc34b824528a11a5e39694510486258c43788cb0ff6261a0fbc72d0126025c3e380d701aa172c34b81f7287d1f1e12282490aca17d49b780d506ee00bc11a886f1196229c4b983612da1097e8cb90fa8143433c89340978e5a023c044807f011a022c1328e4b0f8e21bc4be88cb1e7a229c40783612016411c7e4906920a23fcc12e825b04be0394221838f037a0434050845b27320fdc35c809702f9392e04980d701aa258c2e589798cc2175234bc0d501ae172c01782350d2e5c424b1c661124107de0fb869712d9203e046808b2092203c80746978ae21a5a490c5470c4e161ca7e945091ff0224046920e91ab055c28191808e7f02240468f8c81270994049472d81aa0dda394c5f91c950996066801d25f5052e84d855b214d024e1328093029654744b9414b84ca024c0a5856d2a3a261c45380d701aa0dec46583670b9641c2132c0930296099434b46cb81aa035c2e5469781aa00bc11a808d011640dc801837f20760d3443c885906d222b2132c57112c615c42d4896c83ef3cf406a802f046a035c04685cb03ee099434b857110d225e41b788988d2f40dc2d2904484cb411c2d2907083ef03540178235011e41a47fc903f248e0c6c4344093812605fe06a837a829f12bc0af409589520f12049c14b00d6023c044807f00620074046808b03ee1a5c79e814f02f6395404a8feb1f823fbc7fe8ff909aa11241c7809307fe104c20d83c31fe9024e15484d5069a1cfc39e81090dc21ae434f8ed702fe024c009876c82f7035c28a84c70a31025634b87c11e7a053c2b58089005a023404580951f9e4054826834d05520994394942127823bac0bd90350312062c9858fe484cb023c844838f08860334018801d07a20f6c83c83c50992074c8144095838615ac0478031003a0234045844909620254808904b069a0aa413283d7071241d41e284c9098a2482132c08f011a412c0448fcd089201ac03f8729280e5084a068eeb01ca40cc1219054812b15ac044808b0ed21ca49e08265012a3f0c1a6810d1dad09963b4872d0d9e4c442588449038602340459005021a135497c826506de143204ac56b0ed2501c22481c300d601fc04582a9012a503407280e7200e404c11e85cf0b09053e2b5808f011201fc046808b1f9241a48059047029e3fcc04a906c829f023c83480891f9200c400e814f09920f142938fd520ca10c420d88d4829f035c28a4095837a04341c784430962135472487691e621ca49e08f891dae05f41ff825d04be025404b814e8d2f189c1a3869683ef15ac0a580d701aa0334047808d130e07dc31788a704625a4c465860306ce0d0483490472076485c221838f12a612bca0241f791fe261c2b5814b10de232c1b4834b011e41a41c78443011a411c0448fc910de0be479e8ff302ae0f5c394872f0d964ec44a9903b047208f48178f7f008e07640fb48ff930e23fc317869691ff21bc46587fb86d2415a34bc2310b0e180c19c4265811a022c8028fef209a1da41328ed68297052c34b87fb12f9203e1a690668ff7023c83e96b71efa5c4a34bc62726de0d241a387fb0ad6022c807808d2092035400e802f207a076c4a986d12842203c818821704e21a5a407c08d2092076c045900f01123f2c06a82790d2f1db434b47fb805a0d1c0ae8ff7011a41240668089047a08e48298295206209cc3fd8157101e131ca01414b819a00c400e814b11fe408c0e98f7d078523fe04780891f9641f4839841b11fe10c49f8902291ff23fc2c788d4ae27241c1fb8948ad6f035c28a808b201e023cb5b8948ae2342142b7903c829725cc06a802d005e547411a8869207a05740a58ff6a87f0234824808f20fa42142d2897d287e25b217bc037006a0bdab45c23105b2093c027829b052a193c2ed85d501f65a2c01092fa861713a41db830b1d795c3e14c970d81e602c2b85c54b04063af2b84c357040e0a4ab83c3672c035804b17412785ce049c17e570586ce2334b1756fd9c8e5bf47d7570381ee3c62b80c6090c1a1332b7fc64b0bb55bf61f08f9cadf713545ce422383ae088aa1ec619287a4bc2b7cc55f0bca0bea3c3cf571e1a39c43c38f2aa80b50141eb56f78542060ab7ac42d1cb5394e07388db0832394ab79c6191d251f6e2d587daa60b192c2289304ade3289409789b4addf048c32886530c1a183cad18830addb))) (q (ReplayFast.packedGroup 6 0xe3c27d8413215656e485748d5a1420a9407683e122da427446a88d98472428a46ad0a121620f84152843d01da426c02080790cfe1a1c39b87111c6e16ac49948d182ba045c0b190970382232e25e90ae918338ec84b48b7805242a2453c5750712112c1eb48999d765af2449c2dd0bb603ec12a488b942236146b7934518e522162d78b7890f321e4415487d85b25c2243cc5b1243d21d6865912090df4f8468c486999d60d9c6404855908221542d8885890bb5b3465b83611879216661c8d1b06c232c242ac5b1109f213c5f1836f18a1213e1b4836717991a5eb6683690d2d21064208a7715160dbc5584841ace22a241b08a9c907b23e412a483997d2591a41bcbe106de313a418ccf113ee04c45aa482b9056264c0978988905704a40958a6490473c448a548199032455c20d90ac9033107c20a90aa902f05947544811902215bc2b88fa090233cbc2b68f1c90170aa40b745338a661e323fbca21025e26c23f5c3e3104d1f8e097812b136d1f762408eb509b11f6e1b3836917951f6630d97068f9b0da45e04785982e321c1b08cf28eb7324c610836119fd1cfe30e95bc8a5f14bc28f469786ce2f3a349c3e107b241ea2dac021006e0f1220ed08d07c64af2099c4872add035609e835909d6568a03fc4812d01009620e869300fe007406a8089005e0094018841d026613b439f441d81aa01fc20e86970fed0a2e969933b254501fe03f85b505151a4e044808d1e9116d6044808d1e921cfa145c07f083a0354016801d028209f641e87cd105a21241fb828a80ff107403f86351efa09f434985b510811a4e20e807f0b2620aa33cc63509a109f603f863504fa23842c98679127909f606a8089011a022c34987d910fa05d48c890bb04fa3d24405469380fe035431a808f011a022c2c986790fc6224c0ba89652332168c8c846799efa16d62dd84d0883b19e4094801d005a0be40c4814101aa0a2c7a680890f0a448484c827d083a1d6c2da86930ec605ac7eb86ab048e0924377922b223d1d6e7a68089213209f403f858d0ab21d6c88c823922351e1609487848517023c044808b0516466233cc67901aa022404587dd0b7620440d887db0fd5204633c87dd0b760be406a802d003a050434b873e8fbb19e417c80d50112022c3ee81b109d61a5c25495790e7d1f763f185a90fd519e603f82f901aa0224045801d005a051c0d888310cf2022c17c8089003a00b40a381b110621f74a2d891a8fbb0be400e802d028e022404581b110621e163c285a31e991e16047808901160a2c88b4679a8b61f722ddc4e9076e55e206ac0cd01aa074a065c07d019616ea06ac0d5019a3df433c81cb0f0a1f1c39f880f811202344ba47c7803a00bc0fb4785819a072c33c80d5003a00bc3c2821706b63d4a3c2cf7d0112023414a873e8cf303340e58f7d01aa01fc31a86788e7f240c40c895881ab035c06a80cd0062183c0e981cb06b20decb328e948e5b492c76041f785b2085a071c08f011210ca04bc2d90ba9024e0ba91a680ff025c03f951d06860bb44ab8fb080ff1cb404b80d5005e08d41bb807f114e21e444c8349115a2164b68407f812e1cb4049807300fe232c0fb88c080ff1cb406a802f046a025c79e809300e60ddc07181f710de0d84311873f00fe203c4c3473f812e083c42a896683ef03541bb802f046a035c047808d01160d241288f4b040e20dc33086430c5214642e5924903ee490c26a87c71021038e06a809706ee1cb40178235012601cc4b9886906920d8412880e3040e205c12d896c8e5b025c39683490f81038e044808d01c51cb62b580970126022404688a70e7e21bc3c285850fe6208c40e872d11960d844be825b01c7438c01e80e3011e023492c8e5124ad208e044808d040e255c11e82948fe717e430185808f0b025c39f8089011a3d2443788a7103a232c2db897d130e096cb64946d29091cfe1a182ed12ae3e5c41c40978fe6024c04b884f00e60224046882305b23d4c39f829506b6259c3c2897310ab163c47847858fde229c06a862f04621ca4129837b06761e1472548238126025c411881c90733eac40e4827807a1664b6587258e4a1a1a411c093012e3eb23f9c093012e232c3f988a710de0b6440e8f5505924d9a3f9c093012e1fcc427886f11960354044808d114e0ddc1b08823052a0d6c0f887ef288a05d44a4482386c2213c40e88ff03e24bc44be86ed04b6510c95147f38126025c465886f109e03547a9881d114e0ddc1b088ff03e24bc4376897d0f2b510c718417b82ca44e204bc795005a54740ae809701aa033400e808b06ee05ec0a081cb10461fcc42c816522c11fce00e802d028221544568e4b0fe5208e045911482f70354a8e83770f2a00b40ae80970112007404588390362048c0a3817b098a208c4568875126e0d840ab91608f2b00b4a8e8097011200740458827107206c40918795028d209e41380cd005a0074045814103961f54094911490b30d9c1b48858906f46ac2b891a0812f0354044802d003a022c04b8839193206c43278123028e542c1bb817b098a1e54411887510aa24dc45682e906c20b2c31281571e7d208e411802d02ba2164442888b06d22352411c02d02ba20dc4518822906f0d9c451883d11aa20da3cac82710ba21e446882e305961e5430f836f064213140ab88b69147) (q (ReplayFast.packedGroup 6 0x24c20e0c8c7000e087a08cc6a7228d045e2e2909c817f0c6c10f4069a15202fc0e090b30586427403482bf213e076c14e893d030501a605f81c121660b0c84e8069022e425c15c90a112ce046406e8083053a00d4a26876d2819070613086d1017e070485082b5213a0acc84f81db116d098608b9097017e070485082b7214a0acc84f834d056a42740ed80dd053a00d4a1082670b4a1b820e0d0a9038242743b38fbf00ca045c84b80bf0582429415d909f12ce0344082844b1c3a06240e590988383259c0e090af089a04640348117212e020c14e940d280e1b949d890a90aea00a41e6801706320f5c257816283830cd44b38119022e425c041829d215215d42024119817e034408b9097053a009c01680bb038206fc8579099214a23f403682c121663efc84e90a914ee45b205fd0a9017e42cc016802704c2037c08c909d053a4264070806d1e121436470916d1f7d11a622d86cf0a1902fe016802704c2037c07080bf214a046484e829d006a59742b590a921621eec855840b082611dc1bf90ad063210f41ef84690f4608923ddc02d004e098406f80e10232427414e8443213201b478488e10ce63efa202c3cd06321eea130d0a91dae42b408c909d11a23cbc84f843900d2045c84b8083053a0984859845908ae42bc85581c109aa0e3c34f81090b461012130c1db0872045c84b829d003e00a42ba86d90e8a52b40e08261215e0e3c22a90aa9daf2344797909f0872034c05f90a50232427408b9097053a00b41b88451215242cc857857503821d12468c9470ed742b49f890988ecf01b484c426181a61d9c97d8fbe817f045c84b8105006602fc3b586b904c2116422b8ed7215d1db622186e1aa6642aa130c035017e1cec08b909701060a740df8119213a01a4016802701be234437286e1006609bc84f81db0eda16b41304ed7a1563b5c1a6833291a3234485784451f0a42aa468d0a9087a42b446884432155234623b95b88ed702fc39d8117212e06fc08c909d00d2020c14e845b0ed610f4854476b817e045c84b81bf01060a7408c909d00d21cec22d802d004e10e439ec71101bd1cee013802d01c2251c06f8453215902fe08b9097037e0414013802d006642cc39d80e1128e037c8568451089e42a485790ab0cb2135405f873d0ed60cca05fc947215a1144857844f2156135405f86b90d9e05f428581890a364c5484c473ba166046484e873b0ade42c239dc117212e06fc08c909d053a00cc137909f0e8a0cd622590a882331b5c08c414b8896089c7df83e12816046e2b690b0823342a47268e4f0236046401982350afa42cc08b9097053a0cd40a58033128e42b42278451215642bc85884d50e760cce137909e8297052c1998fbe866b3934727811b023200cc11a857d2166009c01680df066a3efc11380fb21590cd6016802701be038408d8119006608d408b9097053a0cce7268e4f0afa42cc225856b010642c41f188d128150a9e4438159215e12bc28b852b21310a76153829d21660a9442142a9866a056214ec2a7053a04140198f3108a6116422b90ad215242bc85582a9046a0c644b28333212a12c44438335a626236a199c033054e0a7415482351c9e393408d833506664294b548eda85533cc42b584572156116485790a9054e0a74082803304de427c15490a506fe4c2418c8e4921293cc614e8027005a00cc06f826f213e0a7c2bfc2dd214115f62be857e854f4274153909f053a3cbe019826e9e23071c468832d21493bd606f8ef181fa42625f4c2af096215d45f44edb8552427a75ac56b0ece42a2754c2b928bd1036042840c9c974ec48a34e3787d642c24a3c0eb128d38c6143909e92cf03a44a3d09900da3efa46ec3eb01d610fc4984843a142171611e90a287a303ac498438981fa3002113c23f0b8a4282036c06d02970904851406da152427485885710d2a429c1ed838912ce42bc22483d10e5e4ec44a9909f0296428c1238249213601b4850414b8d2a42cc85390b1213a5c0c0a583db2151052e84d814b265501b615f808d01ee01b4b6990ad128e037a009c1c300ce0c6c421940d27b2513400982269087003400788428dd703b414e82c1057a427484f86eb2136254c98b88dc99ff0a7415a82b7213a42940ed831b17d3089c35392f88cdf111c3374bc1a12a0ccc8524ab1853e237254ec1192ca92a2e9af8078918307140e088c08f234edc3c88691215215ac1ea8a7787c642c2532d0a30472426a4c9c3e10a4e42b24c3c085055250324bac4531fe125ce1cb8ef092db428c197909492cf14aca74496587be42c24a3c1d7054203b422c8457215e42ac84c8087087a01ac47089470e5e501c9d8940d043e07140e083191183230484a4947871e0f4449ec571216124de07b8f091f7e2384020891b81d601e22cbc59707a123fe076846a91e315c40c148e187c20f647df8695214d237613982cc8daf0cbc85145978dae165a39dc38f0ed61ceca038ee507b60f8c85384111f7d1e4619590a28e8b02147c946eb8dd61cde07682af07c245b2388cf0921311bae7df824721451b8e1bd90a5037e070c84b93a32129171685885c1854a03b42e282cd0ada10f437187910b811b8e15280ed0b8a0b342b683df0e8a16c42cb45c58ada0f7c15280ed087a1b9c37186eb280e1cdc3888ee507aa1714499846b070e) (ReplayFast.packedGroup 6 0xa42e090b308ae42aca9f94070e8e23fc28d81d32131046678881c5212900a601490a0822f0f8448d4029a162045c0148571215100a63b38fbf023201bc038909511a2427485483e3023e052c433831b214a428c121909b008201e433f80290f3e42ca0a5c1190ece3efc85483e300e2427446883190296426c12190a2823f1d9c7df811921520f8c038909d00de2344394811f063218bc19e82432136052e11180411515047e08c939b0ece3efc038909d2152234485282ad023610f48568e232131046608b811921661d9c7df82af11a242a4225811b87c619ca08cc0250ece3efc03482b9215a037c4a38457215242aca9f872f27623944020909b046e42744a98e3081ff42cc22c90af00d6251c21c81dd03ca426c84f829f081a230405dc1c5038e2f02014d3c3276e00a400b8ee480d304047544027804a42c2009c0352152004c21c876c8027009c01680ff215e004c05d90b308b2037c3888069213101b649e822080d342a447080ff215e01b47df8069212a0a74033811f0026046419986e31f5102ee00980ff215e009c0ed9097017642840ea90ad2152046c84e8119053a4264036850c817742a408d909d01fe42bc0098027005a426403687b91f7e1cdc8564013823e046c84e90a900d2425414e80bb029642cc2ba8013214a0adc15e90a1213e1bac4a990ad0db252b479488a72156102485340bb81ba047c08d909d01fe42bc8548069212a041405d894712ce42b4850826705720acc0ac90b3213e1aa42ba8e4a8297047c08d909d00d2425414e8105058a0afc852909f03860c6c789411fa15212bc08d909d01fe42bc013802d213201b429582c11f7e42cc08f87b9215a1cdc85092f32ab9047e06e8f2c823742640368fbf02360ad416190b301fe42bc85488d5023b4bb4856411b81fe42bc0ed9097023e04740349095053a04140198e4f1c9a04640a5811b216615f4199823506324f640e1837b2149046e08d82271f7e42a42e288d48297046c07f90af023242a40349095053a12bc0aa82a72166426429582612156021c0a542a780d242540aa815701fe42bc08c90a900ce0a74082833308b2116c98882a6844f089c85442c188b23cb2130c4550a21046e07f90af004e00b485687b921310466013802d01c2251c06f8451215903fe08c909d01fe259c42140ff83b6425c130811b063200cc08c909d058208d47268e4f023e04742be8e69213e0214859856b00d242540e290a900ce0a74013869f029652b48568769215603fc84c411b8232427413082c100d242540e290a909620a74082811b27b20214a52909e823742a439d811a84c3046484e90a9004e00b4130833501c2251c4b390ad21423aa415a811ba166046c2264335a14a42a40828069212a098444393db023242740e284b100ce0a749ec8987213e0aec1994261823242740349095038a42a4258829d0632171485090a312ce090411c83351f7e426c02080790d0e098449894ad0ad650a219ac24121620f8c7df4119869a428485483d7216615d408c8069212a0cd41bb844c823342a40349095020a0acc15b909f214a0c6c08c888687af0d348508069212a071485484b1053a041415c873b06664f641bbc31906ed0cce019808506650f3e2ba8220869b259c19ac069212a071485484b1053a00cc110857521660cd404293a5213d0cd60349095053a071485484b1020a4f6418c83348443399c3c183d683b708840ed90b3004e00b415c873b1dea076c8598069212a06f404190a900ce0a7421c845708b2114c34f90ab215e42b4a56838f096225941e7422180d24254202909d069a0c6c8528319214208841bf434da14208848548027005a1a9c850896703b642cc0349095037a020c854829d020a4f6425784b1215e11644ba85170a52176a110c96703b642cc202909d00d24254854803501ba0b1415f90a5213e0c6c3b6822083b7101484e8069212a06f4854829d0aea112c22781db2142259c367831b069a42920edc44f01ba42a4202909d0aea01a484a82b3056e427c85281db19fe0c6c5f484af0d9e42bc4a38ff12159113e8548405213a15d40349095089e1b7c226837786360ddc85246dfa152112c202909d0aea01a484a81bd0106019c14e86e50d3e4ec4a5686cf0052005c0ab83d68d9f42a42258069212a06f414e8083080a42742ba83cc889f42a42258405213a15d40349095037a020c14e8319079a11368548069212a0414013802d01c2251c06f90ad08a2113c8578e49215510168548069212a0414013802d0066101422680e1128e259c85690a1056a54a47548801046a113c85990af063242ac858856d1c9111362268069212a06f404190a9053a1b3c85990a3048242c47df856d29e91b3e0418069212a06f414e8067080a113422d93112152041401982c3046a0c6444390af08b20a9a226d0a9004e00b4225843d216642b416196832131101620290b0844342a40349095010606f4082829d27b212c4857806729564f044ea818904424262202c16d215201a4013802d080a0b0c22686a7887210f439e444d80d205b420282c30e7615ac0349095037a020c854829d21460904a7a8fbe880b50bc3f985810c0204821a6c2b7057a428484f89670e890cd618d879f2149099e0349095004e00b436f8101214a54a418d909c84c30a74348909f010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac15b42c18252059caee934885770d149b942b7819e0aa427484e31c1636846fe8e1b098a35ac6f3846309e614843b8874d293a05d465d40cf8552129c27484e3056e382c4bf8da11bfa260c15d87710d8232ec9c485af2b3604a470980cf17750aeeb1d8d6a856f0aa425284a709d2138c15d96370b56362c69982b70c7a1e9c3d786c10e82147c26a956109d22434484818f2b3604a40678b78856f164c15b8d96857713a415482bb0b5634ca15dc4a5094e13a427186470b56362c6c78909121a16a4acd8d97019e43c415b8b792ae618dc3d387af0e9a1abc3a092cb1b06597cb5f81290a460b7c605816b1d9e0f9c14f9148856f164499185471b39033e10980ce855313a450c85ab14ad033e32a80cf12c20c52153d62b17b90a9628f941109b10a7e1cd840e853b13a473d42678cca4b8a130c6651281089e2d785a91b0d088e104948683cb0d84b7941dda5e24d34a4241db8772054a0eac1d50c2607745cf81db1bea18546fc8619185235542c9956d03e207ccb458afc83bb184c30a8df90c3230a430881dd03c9088631e8167043f1abc3d741e585da08c40e0834315fa0ce46fb93bd06f64efc0e582b723a2473c13991be83bb184c308894d0c2e374430c8c290c2a37e44a882ed03ba08c41a196152bed07762a6858083b7184c30c8c290c2a56646fc41d58c2e185430c86130bc218444a68dd1185237e44a881d5173e37f40ed945121e207c40308231002608049f58afd007259140ad82fb06761bb41af8795193d076e309948883ab18643098c290686184c30a8df90b8e172430c8c2912a2185c6e8894d0c220bb4118833d27d6056c60095f72c3507061ab8207184d05f614a829b0caa5504219414f886e10cc0a5c3932a65047e01a802302810476095812f1359046e08c8a1b02522dea08cc12b025e26aa08bc08f00e20b0c6c94007800e43d486d827321d504266e784fb1bd5040e09880ffa70e1272067c3b5077a12ac86b40c98c1e5a5a063c3591d2102ee2d48ca480db096cb64403b80724b441d896d4805303d4057401384165142008c14522cd003e214958a801310fc073841909aa05f435e86b902121a3c1ff80090139001e003925304f2486a003c27f04ea484a002c4251cee008ca684003a132000c00280fd21420a8c852829f213e0a9485982a1213a032401490950ece3efc85480070cfe1e4425784b1058242ba003c00501fa428485480030542427449b8a648007000c8548005087a1c42001c003277a0012001c0050afe001407087671f7e01940149095214a070c001940d289a1d0c33f8007213a0c6c0e0876b00ea02ea003c0070052425485281c30ece3efc032800501c2000c3a1867f0022429c007803b0082426c0ee800501a2033c3b38fbf002608d42b59667215642a43bb90b0801f00a484a90a503861d9c7df8065000a038400187430cfe42640638f08800742940149095000a033c0098085010e003c84f90ab0006426c0ef91cb214e004433f93c3017e236484e4011800a1d9c7df80270e21000e164876703e2093c002800721323c243b38fbf010a427c008800301c21a4485883eb00f219fc9db8eb4800f42940028007213a01b43888087215600140068003063200a484a876708ba171408180c70cfe1a8497484af2152221c857852b04c1031e3b38fbf017700140708e3700f101b601490950386001407087671f7e01943a1867f0ed601b401390a680db00a484a81c30ece3efc00280e1019e03340098e4f1c9a428c193833100da426c0208e37126101b60ee8972800f0c640149095214a070c00280e10ece3efc84c8f0901fa428485483e1000e000c0078c89118d00a60028ef12152031c33f80bb213a00a4257893d097a01b485740c78026057485080bb213a00a4257831911960a843b38fbf000a112484c8f0911c2045c0e080091c421b6205dc0130dae0572036c449276e00143b38fbf07aa0f843884005800a42a2014c01302bd009e02183e7123500160098005018e009a002c005213a24f43b38fbf00520a844b3811b2161009e05d814f017601bc0368443089242ac01390ae80db00a4002909d0542259c0364027804e42b422887671f7e4f7c08c83dd132603fa08cc029000a427415087671f7e259c8b690b321620afc2b8909f12a61b649e194ad0cfe0f4c00488c6817700a4002909d05421d9c7df8967017615ac858811b089242bc84c8027023902ee84a8029000a42741508967017642cc2ba844b079e1f9c0ab83cc8177009c8568029000a427415087671f7e42c4229857107c61f9c3bb8775215642bc84c852d0176427c4a993c30cfe390c07fd0a7084611ea05dc8e72da5009e0148005213a0a843b38fbf12ce0f8421e893d0ce5001e032940d12623ea4a26800702ae087a002c02905921d9c7df8005058642cc01390ad11aa42a2013c0050576427c16190b30052259c3b38fbf2162236484d87931562169437390ab0d06102472190a6800b01c400290ad27be42ac8548005215a01c405d90af08a2009c06f40bb800a42b403890b100521d9c7df802501be114c859856d054a1ddc08c90a2800b01c401487671f7e42c401283eb01be047c85485c1216603fc22c8457046a42bc8558319017625b425882a911b60014a568687022d047e85890a90ad610e43b38fbf07d6) (ReplayFast.packedGroup 6 0x51fc3d44993973a4e244da47e38fc6289c0948b86930f32bc2d48cb89307180c300897f82b604824baccc912a316a46664933998a164c68149178b520e222e0cd0b16ae33cc2e089608da71f7436948d183fa082401c47dd926627e41b789ba8cb72d2c9a28b46888f04a40958b3286db282c2c98a4c82330d6c1ab84c70986254408c836d088e196c51c894d144a25844f0465b8e2223444eb4447936a1c444cf436d823225442638357098612bc1b684470cb62cfc48b8b348cb74d143888b9c888f2e143888b3286db04a445189752afe0dac1b6865b190a220463e86130c765674a4587a70f4a1ebc2f382e70d821d3496b86af032a059c072828927b2503c22384d88cb70db41b5957f0252228ca2d8f6d114a31a464e8f7b0e961d4c96b86b10dea05ac0b3812700ee0a249ec865b088e1f724bac12912ea25b41c18c9d0e2e259e1b98f7a8233130c26383570232259c4bf813128b632f49a28dfe92ff04a464393351b6125d6094896d190a4cd46d7496d87061c5c38c86ef0dfe3aba4b3cb87168225969a28b9e82330d6c1ab89b706ae131c1ad84c3144e259451c89d903aa04648f8496592ca23444f0496592c255444a64961a70e3dea4a8c4c3098e0d6c1ab895112c227a44fb9551134125862618b5712c253846794961898e349a4a8c35706b625444b08b4b168e2d5448bc12b122d25864a889611a1233c49a28c5692c32544309812923e2516c624495193da27a44fb948d13412536b78812b02522e124a3c36906ce2c5a49fd66d168124f6722809e926f0d84b55493386ce0d844e7493199b20e8c6634923a25a5acc8b84103874e040a486c5a91b4124261cf93ba91ff278c64394e1197923661bc8145039e103c46c8bd5195231ac478d349225a238646a86f291b3103c891912d0f9a0da43ed8bc511aa1bcc17e85e7275a125a46ac6af0e8205ac1f5852291a3103ca2d485990b22ce2465d4a5049d231e9758294817f0a840eb9319017d23061cf810285ff3d6c17f48b786ce4df242cc8b71761213e4278858916f1c445a748a786ce5af2443c5f90be217fc30296a690cf180c2fc85ff0c0a07acb4644b38906140c25948498c32184c61045c58c361712067c4eb019d02fe15680be908f1874a9e469387be1a4a099c60d0265210e2208932907b0354ad2480188864fe23fbc4e92bf1078e0f196308fe700f4b6547bb8c5a4faa3c1c6350f051ee604090bc8f4703d4b7a479f86b259320efc1df2c2d1e5630b85768f271924a4a47918c3a4cb23c1c61320811dde69f8d5509f635323bac83d04a50c2607883088edb01749b4476b854223c23b3c05b072610a41e1474581ca248a39ec2bf1ce51cee9f3927c8e6f04ec09a8e268e5f4ff428f4711ac5e51fc9b546eb8ee2148a372c3610d3d1b8e1b38e8287132cf41c48ba516a62eec1b383830e361d0428f84f717351b861db93f7264618042a596d51d5a52c236fc3a729351b6631a850e8daf077c9d246cf8c4e514411c93568d4f4dac7e887af0b6e1d0475285d6846708cc0f7469f85d23dda1c4cb3d16a62eec34f83890d4e2ee21c4c38916ea2d9c26384c9171e2e0cadb92df2c5d1a7e5dd836707122dd45b3869f1772131c2648b8f17061874adb874b25ae197c2818b9a8d3f2eec1b38b670c6a143c5d6859303410e265b386cf07122eec264869f17711b3e36b86cf17711b5e2638b8f17662d9c5a983cb0c425474595946102ae4b1433fc71907050e2633f869d0cca11cc5c1884710921b3c5dc84c70ba652a42ed8b8f0b8e0e2476692cd2a3a26cc0a28b2b0256055c5a9946122251b3e5dd8b670c6a1a7e3538b530a1e2eb42c9869f0f511a9e33f86650d4e2dd4239869d039603f42ed46a78826539c5dd8b530d9e2e0c59e84c30d4e2e3a367c6cf13662d9c1d1949a8d9f2d4c5dd8b3d06ce199442388490e620dcc3d78f9b0f5211c474b86ce84c3183413046cf8cca211c42485db0baa2d9c23c84710b22037c2e48bb28d4f4b54350d47f2c5d1a7e3d8871d2c5e2cf234ec66509ca546233fc5270cca174c33f8bb909e216dc7e88bba8d1f0edc878467f898e13c43328b8f0a4e13245c18b670cfe174c5dd85b70d1e1d2c9eb931f175a0e7c878468f8c3a3ac233fc5270cca53ec22c94b28ce70efc1e2805b26010cfe19f815c8c2316a4ac245c58a8616e42bc45c199e604c44fc45a58a9e09ba2bfd3a5052909de105945104ee53022bec4a907a9153629b878c812b017c04a452d82ae0c8a160c157058114a602f84a9263a051a288c5a9158114369a9831e89570ba43cd44a594fe5474577444f80ce01940b4444d8f861c74b17444b9f024daa212c129025e27a2207c129025e275a206c11f0aa24cc40108140812f198404b44058f7a1c0c3a6938e87af11540a543d580be52441e243d3812209d449343cf804200cc0a143cd81a2072a1d4c033006e564c75c83c487372d8c1bbcb5907522d6a1a6c41f08364a6219ac7f7025604a45c0433380b624fa198c36106de3342193c3dd062b1a7446d41d1819a0742162c5af0b56384a15dd0d3083647d215bc05729b10aa602b80b0819f0adc27480cf055216ac6d184c51b050aa606782a9094e13a427184af0a260b146c58da31b1e120c27982bb18164cbc3a487732bb10aee32a82bb16f204a40e7912a858b)) (q (ReplayFast.packedGroup 6 0x28e44f689ab05c6542c4e184c506c2046caef417d823a04641ad864f09b205f4a858a4289b7292c2d48a5482fb193c1ab835b023a05f426c84db0b460e14164852f0ee20dccada85df098a2784b178a588bbf275cb178a268b471c5c38d83730e8256d44808a59098a289a26dd50b136913661ab835b023204740be84d909b6267c4ce836107061c5496b95a1136d136e1ab835b023204740be81cf09b627844e6834b06c214761bc91d689b70d5c1ad811d02fa004c26284db137257544eb44db85c63dd450f89c106c2577c2d4942289b3276c4d68a43098a0d4650e8221825e25820bec9d1134227dc17189a11eea052e26289e8823b0d6c08e814b02fa0d4411084d909b6004c4f8859327d9136e4aa89f289b308841a8814b02fa047426c93ed0b22164c28e85a102ea136a2d0c0131a0514761ad864f14ca345226dc64f00260b6468d85db0baa13dc22e85b70a3a136c3b744d984420d440be814b023a046426c85910b26343c0098d0c89b351c468942218c9e04740a5817d09b2168416586ed28864cf408c91f10bbe07540ba8e7509be168c11045a185961bcc3a08833284913660a5811d02fa0b2c37a87b106a20d6c9b5863d2716164c529835b002629321a8c14b02fa04741ad835109b20b2c377871707060d9c50544d985961bbc38b86f30d8a58bc9c48d54882f4c6c675435186b6105c0be811d13ca0d4466244178232331c0a5817d05c6047420b85a102ea13622d0c11906b6280226cc1d51f1d105e0a5811d02fa0b2c3769443114e04646ad4221914e382a0bec17d0232318411085910b26328c0098ca08443052c08c817d189e0d6c4ed811d044232842d7863d27021e9c0d086c1082e065415183f19dbe4f8ca0b4221829604640be8c4f192a0d6c08e8553111a276c257863d27021e9c0d082210d821bbc3a68417031e065415181bd26920bf4915812701ca179c14493d90fca0fc426c417d829604740be85a122ba2efa2d0c35b023a052c0be89d1095e09c418c85a118a61854a5a863b0f4e1ebc36086af0d4f1d042f0c16b02ce063c0ca852301d6010497c8421127916860be8c4d188a16840098c508b43164c39784f718b105f61ad814b023a05f44ec85a11f1e184c4f145a18bc218ec3d787411202278a0bec14b023a05f420bc38529161c5c2f093a082fb193c164817d082e0c0437987410a5f543c291441792da0a8c2ac84170c76178417e86f30d8a1d040c781951cde147c29181bf087e10843a2800b0fc9105e3d387af0d821bbc3a081952456148c21087e482fb25b415182c90c9e09c431e93810f4e1ebc0f886c10e82063c0ca851f0a4606fc048804701ca117421f842102ee21fc0be85d886c71f3463543559ef64cfc9ad414b86ae052c2978b2e8297052c08c8357023a0d545a68b9527121b1438d962f17510d560a58357023a0d445a58711173d0d460ba93890d861afc36386ff0d5a4cf4a2187790c7618f4227816b0a3e148c2ef85e107d603ac27c84f509be0d441aa8087082e202a0a5c35b06ae26ac08c89ad13460d8c0a587af0e8224044db436386b60d5c2c98591135e004c4d8414b86b60d5c3d489b6823b052c1ad835706c6047408d436386ae0d8c0a585a1168e1c445c3411d86c60d5c1ad8119029604742d0812b13421a9c4db411d823a2df20a5c6490caa0d5c1ad81190c6a048c0a585a106c609f442cc3890b5221623eac5ab16e5170600e96c484fb073c4148487095a59eca0983bd0b8209f44d945c1839e2c8c1a5899d02ea17021b1c14b02460d6c32a864906c622dc4668487095a59ec1de87d5115e26cc09489ba8fab04a43ea49b3ac8a3b3c7559395130523361ad8363084922de1b1835b116e04a44f848b786b60d8c2d4812913e9225e1b389b28d4f13dc45b4365919a0e0a1b1c5a106b609c435381290e22225c1b18f1b0342156452643638e220d8c1b6863c86c70d941b187a70f5e1ec438186af0e821c748a9844f0a46147c4f38384912f04bc35381290b4209c444b86150c76522c3d387b10e061c748a9838306c60d9430a863b0f5e1abc22787410a46147c4f3c0ed25c9225e1ad8123112e504c0098a130b56293a44bc35b00262882353c35b0232168409487111489168608c835b06ae134c29785a10252276a2d0c35b06ae134c297812913b2168428f87730dfe4dac4f145a189ee278a297c35702322cdc59a83570b3e14bc16486a71681167e27b8b4082970d5c1ad814b09a6167ca4f89e28b3f0d5c1ad814b09a60c640948f0f293e24fa269c9d102522cba255c01319d5052e1ad94a70c320d5c0a584ab13da268424094bd2ab618ec0f885550a7a1e9c4f88373112e159a255c131169605d424082e90c3218ec3d3870309560d542d08388829704641ad94a70c320d5c31d87a70e9a134c255814b19ce27a40ba84df0b3e33ba0a5c65506ae18641ad8119294e0ba4243814b0712597c4fa44d38c3218ec3d7874105d20c6431a81cf0696134c2e0d3952325134e2e089ef13da134c28f45c182ea597c5a5414b8c6a048c30c863b0f4e1c0c2d485ab13ce052c0ba8ce719ae504c681414b86320ba41aa946f0b3a168c2e084ad039e0d2c8f291dd08ae052a4f3c9e913e23b4c4f34a6584160b642b485d5144b5a3c2ed87a30afd27560ba9704939f52ec1bd49b38706) (q (ReplayFast.packedGroup 6 0xcde1ad83c681b30364a5188af002a21fc038806f066e5ac41af801500e20e0c38c86ff2d2618ec30a88e690ff217c00a8849a94e21ea06cd3a901b1036e26484c501b5036606c837d115e01c400a885f11ea0da433088490c86189cb6888e6909301c403796e69063017cae147498e923cd2349c693211e3e9c95f480b9aba16b455e4693a03e1a4c841480198e216cc54a47dd85d20b8c59247d9876e13a483b41138c1a044c251876c8ebb10643b1474589da10da397d4a505250e6e1cd8b7f07462dca369c27321a90bfeb5a813105fd1ab6040808721851a9e52c8a390a0628c2342c1752bdd196e30b884888934b44256444388864614222918888871124221918c8bc3120c67345df829a45bc0e2919a8bb311e42ec417b8952051203cc17b20ad00fe03c87f3007e000a2d0cd2d1ae20e9c6c8450d81d21a1472144db8da61f744f144d989ee13cc6a5449b8c1a2bd2207d2d325b252121fccab714f22984160898e86cb4e8c0d84355810a0204872435190024e4c46d42a58cca139423981778bb610cc079817685130d0c770427d8c0a122424595f7018d05f62fc86030b0505de21987c5085d05c658895f282330d6c08c414b876e4eea081c16d06c9011e081835b023a011c08cc4db01cb193c1aa404782320474081827d008e329c09488b6812337ec2d58d88808f011c048811d020609f4094888c808f040c08e8c9d012209f425782710296179c17082e505ce04a40be8301008e0d4438d4047825205f418088a1114a0e0c1c282a302ee1dc43b986c10d5a063c0ca816702e2039402392f927b20a2435182a507f219aa1a8c6af0d8a1a9a0bec6f30e8205de4808cbc829704a445082fd2bbe1bcc37786af0d8a1d0438b818f032a0e140b880e5054631a4b1d851f02d613d403a81768207024413e811906b60d5c262814b02fa040a131c50d070505f632781cf028a04a4890834702fa167c5e2957f190d05f69a288d88207052c081811906b60d5c0be84c5012209f413881cf028a0d441708f751442275c311836109360e0caef96630e061c6438d812d25461bec3a096ad0a3e0874131966086a30d44a8e89c086a33dd417189b9081e0d4224dc7170bbd052e048811906b60d5c262827d029627641718a1b039e051409795df22420d841a389c282970d5c1ad84c5012209f408c814b18fa073c0a2811b0b420d461a3912082970d5c1ad864f098a051413e81310206024408c81cf22420d1c39793bb073e4eb4b5a410382320d6c1ab84c504fa052c5198dab192a353408184d91bd1052e262814b13b631fc09881cf028a44841a3961d088e0bf20a5c59f06a1024613e811d02320d6c32a814b189e34044f78d1102ea1314674969d0262120437686f3267a1b143988e6d1d0e126c1f78091073e10d4498414b86b609f408e814b1a1227b462684c519ce17846818103198917860a5835b023a34242628ce7189a27b413e84d991824eea0a5c64f02960d5616c83550ba9052e08e814b09a734642d48d228297134c327835b098a312408e814b04fa0b642ed845d02520b2c9bd85228297052c4fb44d384e20d5c1ad827d044212bc2698f7b0ea60dcc35887712baa56d43a986c70dea04bc16583010bc22742223cf5b1ef509f61ab835b0232196c4d6827d1346193c26289a71356120422384d9275a558c24a8909135d196e327835706b609f4262844709b2046432d8b37166a2ccc9d6807e8cb70d5c13e84c5088e05d45bd835704fa111c0ba835b09b205f45cc80970b6e1f644b244d9969626840ba8b2e888f09f408c835b06ae131422389a10cb62cba223d395098a111c4cf87452a3a2672223c1cf028a445408d84472a3a202a13ec11906ae0d6c08e86550c9226d45aa8b9d167e05d426c83890eba1b04381874d132624dc9ad8123170a09f4a47475d823a0d5c08c84d91d022e9a0a7c655029d13661ab8119023a2e743ae8ba686ab0d6c327820b144a4eea0bec11d02320d5c26c8355174e2e740be875d89ee2ef20bec357023a13641aa8b3f02fa2e740ba8b550eba2cfc5aa836717790d5608c811d06b613640be835710fe315c6848175114e20c467883552c46349a453c11d09b221fc69185a90b5634643478ce090ff047426c887f119a229c5e994471979229e26c811d119a327408c8ca7114e21fc3248cbd11e21bcc3a0890091e3121c17e82df1dce261a466c87f023a136446688a31bfd23360be887f266922de99a8dec914f21fc08c811d06b613640be888d194e327464289670ee2327448088fe911b0b2c37986ef0d8a1c5c0c781752c5e37fa43fc12902f9167e094933489b313640be887f0b3e4cd40be81290b3d21fe2cf84d902320d6c1ab864f10fe1314a8588d890ff134c62784c518923164419cf7b269e24022cfc17d09b204641ab8833166e167c3b8837300fe1314599459f8b3e147a419c17d06ae20cc262865a90670d5c0be84d90c9e542c262880b82ea1d149a28b1e8e8b0d84380893689b3193c0be811906b60d5ca858013039e13140a2811b09b21cbc59a8b9516be2c8c1b0912d0706235438d472f8e5e325462f88f117911cbe17182cb0dde1c5c2d0872f020614bc5f8472f984a168e1b083828b430b8c606852f86c2577a26cc357189a2d2c66285a10206339a0bec11d06b60d5c327817d13b2) (ReplayFast.packedGroup 6 0x33422c4c635099e18d403d90f128a201842a3862f0c1600942c0858909a24fdc243840b12ca1914b6c93bd2b2e4bec33845898b1243c2599c66505b20d6c2ed954f2c81112e9b587b10e3a1e9c3818367089659cca494add95ba16cc6b74b2b8b52358a58bc66502fa11ccaa482a4956316b45824a598b56364227fcb050b5a383227ed3312c6903b628a945d08a2174a03dc07b0b2203b427e8d60805718ec3d8871d0f5e1d0428f85230056522a00dce6f003513f627e807b0b2203b43888c6289fb01ec2c880ed199101ee076807b195603b403d8d150e22383a076c07b0b1a164c6658d670e22319200dd36b0f5e1abc22787b10e3a1d04309851f0a46522c1c184ff09fa03b41b5801a944f121c26045818b8e1602499c2c51b2d21a609f8a26866710bc199843282fb199474e407b843e01ec5218af50e22274a03dc07b10d205f452c861312663a342618a9d9982164c675486994b208c4434858492e719342ea4869953a4dac3d292d70b6e5b7c499407b80f62c5a25ec2c90ba901ee03d817d0b6e12f496d83672aa2130c434859318b51ca623c85da897b130caa88a7680f708c42c2817d04621eec3178635004a16dc2e385c9097a4b6c1af966515625ba40ad80df07e62cac268860d12e601ec127876d11a21ca2595c6012d252ac60be936b0f4e1bbc30982310f7618d4012860505be23f47c782fb024607c4b4584d10e53076c56944bd8b9205f41188ab10e520dec25e96e88e5308c43944ab1846205f43dd85c71462554453b84870c1a17242e382310f7618bc012941f126e033c06f83f300f628741278a7f8eda12b250ec06126e105f60be821f143a290eafd8b4e943b05f410f8af5162e16dc96d836713a72cc42c98b38843f08c43178a4282fb087c5588a59046218bc9b587a513a616dc0be49d3a6d61e9496b8ab12b2a24ca0bec17d096a24ca10fc2311656087c4e985b7162d274e96d836706be4dac3d786af0c2628744ee859313a50db631a84cc843f0db453f812912da0d7c30b92d5043e2872595c8710cca2cac2e384710ba52cae4388665004a2c5c2db85c916563f44278899f08f2037a595ca7f1656164c4f34b2ba5aa1e9c3778e13196252040f8968b2a992c5e118858494870bb41a18a4296232d842c98ba095eb2dac2c98bb095df16a45c54ab199ee164c6614a9d9a1a164c6634a8b99ee16a467d4a7f9bbe164c6a54a779a7a164c6e14a1d8252597c0b382df1439296666885931a35293e3088a1294870ce49de93972c1128c6a3a9664944f04dc01c4a25826a112250ec14d2dd1284eafa8aaa91c304a447082fc941708a40ff8250940336f45d594e1148d1236246897293ef0e7c09196d4880b0dbcad084f702ea10124f7c88d13ad25463bb84f70a06350213ec0d504f9223644689e513de27dc388895093ef1c4466449ef98d6529c66849e986b602b427681b693cf16a46b549e597e622ce2d48bf68f9b055c436436389da22ca198c36317ae0d8c1988c4486c70d8c1b087cd17f527860f5826c93af21246af49d1a35e137a4e6c48712e526ee06882c32971106e06981ca86a313541a84415883626ec20c841521f126ee93a841f21f9106e87f9283083649da4dcc36126721a7a297c2e30a5d26d6ab3833690f70d6c43d49b384a209344d8c0f925f526be3008a48935b1a540278e40914f229c5b1411385b20cda00ac0150225112600a84488edb00543b6427d802a09f2468c01511a11cde00a87368dc3005437043f3802a0fca1d4c0150751267e00a92cc932700547134973802a56ca4b3c01512e501a600a80688077005401d4965802a58924aac0151d5524f600a9304926f0054b674931802a590a3cfc0150f3d242600a966685e3005417848ff802a58e2236c01508d923f600a964491eb0054afb48f1802a3fb2477c0151df9239e00a8ecc91cb005474b48e3802a39920e4c0150391237e00a88fc81bf005406f4039802a00e246cc01525a1235e82793468c4311fc310853f0d69217e2d7885e91a704a49f248cd8702095c16490cc918354745f948b78b5a35a2459c35b015a587c0dc83ef2b21202e40588af8b621442453cffb28b5223663185a918cd1e8602d87a090f702b414c486388ba05ba414c8291a56217e2d48d2e909316a46b448298b5e16ac6ae4821a56e4ac426a91b4900f2feca918ac488eb34ec23a8d5e8faf0054b03416fa6ba148a06dc0150272592a06cc0ad09da06e417582d2818f2a740af4071825e47c2037c13d018e1814b6a402b870610fc07682a3038e006e9f485b302dd005606c8015115e006c1a1834910be2124477401b80e2005447390431052036c43188a7024604a43eb801b104219942878e2511ca16c4b06401b8c1a005447786150c761e943d386ef00de21eca4082e303e2006c18588d3111a410c48a401b89d6183430a8015208600ac00d88e50a7e07cc336880708fa0d6c13383c280df005447786150c761ebc3a0806f11c6133c24388b30981229e00a807111ce036c47786150c761e9c3778829059621ea431c01501b623bc414955111ad036e414801527aa036c42f88d72bd604bc37987311ef6237a038c01500e2528cb10920280e3005447a80710b0a16dc00a88af081e4b6c431885e91430b84a8d488d8b66583243fc3612cfa4a8a1e3c35b0525)))) (q (q (ReplayFast.packedGroup 6 0x13fe11584ff22ba54b40988a5a89ff006c5f694e1137908ae00a822b0db213fa2bfcc3b0b5a2a1227fc5910b2613fa115c591002a08ac210c3890b5a29b2115c0150b22006c115833522b908ae60994e1139101c62c88593140100560388013002a29fa102c20511b101c6529801500e21a3c08ec11d156616ac560411d8b5a16cc6974015802a004c038860d002a047427186650b26006c31a8379109e0b642ea85db0b6e11e4126822b1e320d2c96d850918722bd448a865b084108ae03884e30cca006c1bc82d90baa093431a822a849b032443e954100f908ae18f834b0afe08ac126411d802a004c00a811d040e22ca4e6c60d139922ce00a811d06ae22ca43ac04f049d1f4627495a88b031f447ea907307ca41fa202d64f20be0f8c93e431f8696013c12a411d8c6a0474267413381ea539208ec593002a0b6431a801b00e20474243862d06f2213c306834b12863d7450986192d4e18ec14b87a5009e1bdc12982192b560c7c17489d2802b01c45029451002a083c9fb801b0c6a143c332945114ee171c1bc835d2cca098200aca0528a2083c31a8a050a1e01c4267801b004a0de431a834b039e43c42a3895b1f7a51440f893f70c5a1604b328133002a0b7c71a840510ea29344f194a713f1293660585b3151112f62db84bc940b164c502494397c630e43888bcc8cb71864b5f4421949a27741b792da85ff0514001407180e2004c0389451041e01c4a2882ff03e2006ca8394bd17b62f1453e844b182d0bfe0388f9705fd10169b5947729cd0bfe03882ff0cca18d4287945103e243c41cf801b08090bfe31a80710a1e006ca2881f121e20e7c4a1865b14ee16dc17f8ab5084252f423f8b92956b103ca5e9526953b16b41c44a778baa08dc2c249438c6a143c1ae837928a207c4878839f0a8e182c31685812db2545c4a182670809296e69c85ad1569262e5fe85ab1829101617f8405297a0e22202c5ad297a29cc5348a6714ba10144c442ff93162f441c482ff1395262e2d68a7514b6262c17fc2e305fd27ee33294ec80e301c41b6428b84b60a2a038c07114a60474465c20711670b6443e829b009e232a038c07114ee2bd44fd801b116630e24fdc01b0b262fec459c61905c23e42038ca53116601c44fd949f153927ee038936b05b21ebc3a089fb169e103c2db85d50bae199422e85231621290e37795ea80e3006c3098b27182201c45e648b394a6164c4598a4316a7527c6604a43916618d416c8a43081e16dc2ea866509a1290e52189fb825e27ea459c593003622ca55fc33719b529fe00d888c94a7294c5024a1381a208bcb044a05803628145098aab294e2a5a509c5ad1a2e529c656480794262bd4af4801b0b26201a529c593115d284e52988af1425294e2c98a1380362814a4f8a12940b2a0c2d68c3493f70b84ace49f38b8e161219ec23b048e0cf24c7c0e52981260e23785da92cb50cc2b448f7841e309a108d575042200e208ac1152d0d16262a4854b10d1064620d853a80f70d6474a401b803619940c894cd00f6162400d84e30506064431a850f08e611e405882d901ca4dd20c8c5890c6a01ec287801b0cca06442ed85d305ba23dc488c4e308b2244247bc66529be52ca141c01f077a23545a9419180f6006c31a850f0b1211cc0c8896503e2537c261878300f60644479859111ee52d4094828292cb15942fd895986ba0982479c8f3123f36642d98b0c91ef29842d98b5891c3358c2d68abe91ab4fdc3058025264618042fd85f514fd162631a807b0a1e006c3328a6506da238403d801b0cca2354a5485d30c6a143ca6f8b170422064401285cb08b2507c4aa85892645235603d801b0c6a143ca6f8b1711c2084433288f70baa0db423884790c16009431888d502b64bec06f895529a65bac991963d06530ca468248f788e200941f948f38b5616b44ac48e1803601ec31a850f29be2c5c2b481910b130e7cacd936b0b121e9a46ac4731d8a149c76844958f4612522c4cb3d0b111dce59b8367169919c69bf858986e612746b944959cb603cc9274421a72212521afcb6716f10cee0579427249d006e03d86350a1e16244b28191003619c4b3f833b11e6359c6ad88f70c2a00aa19dc5910842294c70387730dfe3a9c4704191aaea00941a182ed041e4bbc2b283130a9221a4b48401b8c6a01ec287858912ca55d401288d5123e19e49fb969f11b223f401c801b26d61e9496b86130c6a133c318815b16ea0d7c19d85690aca05ec4c1941f02da13c4aaf8a070322356200dd36b0f4e1b046ab801b1409247e65f85ab1999235631a807b0a1e1624aba80250b2213449fb969f11b223f401c88d50c6a184c267863102b62dd41af83671d960d0411e941f09e23f442db85d708ba4c9c65148d58b2227cc5a88d0f02524dac46a87ae88431644703963b1b390a0e4c785b313f506469b587b10e3a1ebc3a087a70d82064428f83832916148c21f836b0506108448f4b83940a34dca708b6496eb4df42788ed096cf16ac1c44943a646250c2b24b618f46175a5a9c0250ad215941de8954968f009459a4b3d905616b4a114b35807225541d9c3b3264525962c4863500f6143c01284d1099e4fdc1db87d90c6215a4991805d0d3607c42a5895510d2056ca0f84f106760d7c9be86711e3659fa237c47708de037a338cd210b22) (q (ReplayFast.packedGroup 6 0x54b223ec7a70dde1e9423e953890eb52f4092915c84b705a443a820f0b12096cad8428b8b5653ca12dca1510ea083c2c481690d3e13fc00a863714b6096c2d58cbe84b7083c2c4869f002a55d42d5828b188e09b45508cd504b60f2c92f4a5b8f621c742d5820f0b120054b4f80b72aea09b40f28a8f070a0b240034a158c6a133c43a820f0b1205a450a811c8b133af42dd858894a705a443a8a1510ce540a50ac69f09fe005431b87a50eaa1bdc50a8a5319f6583c25cc3cb064612e425b85e30aee19646924a53802a219c0f29679153116262c4830a942b378468e86e5196521d60b4807102d221d4505d51f13bb16a400a81e511db16b454b487582d2293c00a81e5153216c465641698d3e18d416c816901ca082c14d8679063d05a631a84cf14160b6434f84ff0c6a27bc0b4887511da27742d5866509fe59dcb2f8bcf17862f1c2f284732a0a1e524eec665164e2ca459085410b5e1e5450a8b1c91db16a44e348758712272cb3b8bd082d318d44f78a0b06961a7c27f80150c6e1e9437b88ed13ba05a40f885a910ea2ce45c586e5169d05a632d86370b560b643d786af0f5a1c9c529854314b6086412580732316068418d816894b719942bd8579079616dca418b6e94b30a6c130804f0a11294e5a881e5167527762d48a2b13e21b944ee48ed802a18dc3d286f7071223b48ae4a1588e65412505c635049b133c10382d906ae0a6c33284e304c20de403e824d2839272632d8a1490cf1b844e445d98686282a06cc35b01b112ce33285d88753187425942d18be2219a06ac02f075101be16880d500dd04562518114949b11cc97b493d81a624f23c9c6470f250ece2a483b28d5b020c35647f789121fda502c64905a5277e150931884ef039413b43278c4a4b12021c043064d0f4e16483d2875300841d446e18b761b8249ec0d7127923ce00a863d0f4a1bdc2d889df15591a7e479860d043e18d41a580151ee2133c48a850f0d3d280661a85b1150d278ea7c94bc824b012c37b82e11d8e04924efca8715da1b9454c49438b5a20aa479c36d0c6a133c10f88f30c6a0d2c00a84e312863dc4332899786ba3a7a4b2c5ab1689250e479894300e2457409489969287087c4799509043e23cc31a834b002a0e2431e891f0f4e1a3ca28969f0dde07c405b88ff25e244044e58099180d247e00a95250c7923feac4899891e718d4267821f0c6a0d2c00a82d90cca176c29b91e291db04a451789f50dca277a16bd27924fe0f6494242d181aa23fa117c22f05a2092a053c0a705ad23a601180ab00be52ba470d29520de0f7494748cb802a310469281e51975087e10f83571195087e7cb821f0a89122e302848b091223d4189469f86f2005442a92708bc30e9c1d28c6c8a8b005452780710a8a16c442081a08a8b213c787448580fa0f5e1eb84c086c70dbc34f432382ae4aea10ac5e119c9060e1cf8362824b049437b81571eee0c8c0eb82ad03061b443358545090a19b2102c64f052501be09e806f2daa0854102440f8b72103a147c28f1db9028e05180de801349b4935926f2346002487b487590ba1bd43d8863b0c321854619485da9024bc45e64809adc21a4414948078b52250a054c35b0152088a397c72f049d1a5e34b885c89ff185427f4805804a083c3cf4109821213dc6e9433b80b20cea0a5cce306c231ea06dc14b041a07fc06d414b86b237dc18b813905e1036e1ac80db05e20c4205dc0bb194100ae0158aa280e301c454185a9150d01c62d685b1186900ae624806d19dd005600d814b137a005403888070296047400a8071100e2c5c038814b002a201c470861510ea16b44048805157600ac54f487591da23a46ac802b1999052e00a8071100e00940a5887511ab083c453c79f0aca180cae44875802a01c45028807803619e61ab887d040e0b64348857f90ea0a6a27fc6170c3230720a5c0150b22006c2bf814b00e2281427483b70fb215a409b88d4884316cc2d58b0c851736641458c04829700540a5859111e5052e33c8015162d01c62108071002a052c5b2858d16c613fc9dd83b7114e125227fc4212b96052e210801b0c6a2234038801509fe052c2108a7e89ff108408e880709fe18544b244ff88420054470442180e2005431a85930b2213fc5d5850f0b2616445d5814b0b22108227fc5910b26005431a89e309fe143c70685910b26006c31a850f1866186431d87a70dde29642c88593003630cc16c94d5066d15fe2bf891f0b560a2e5688cdd051631d24f1c07109fe00544f1814b8296125616c80e52776082c24a829a93c716442c9801b1866196c52349c98cca11cc1db94ed297e4bda27fca05002a164427f861911e6259603883b70fb2048c4b244ff8b2213fa115c35b140101c603889c90455229e31a8b650b1a143c5b1422b80e2006c1158bed16a634f2115c22b00e2005400d86351706163416c88a701ca278a4fcc1312a8901c611585910b260054038835b14a627e45268baa94a70d6c2c885931b7a293616c820b14030cdc14d80a90ebd27e631a850f06b616442c98015003630cc70686190c761e9c377945b25e216ac09181f101b23642038c22b002a006c31a807101ca0b644f1c20b29821a44b7049d38746168227fc01b0afd08ae11595cb045613fc4e4c01b137b18d4446c50f111922ce5fb85ad14f1) (ReplayFast.packedGroup 6 0x3741bf455fa50248ec2b89286812b017c04a80350285150e31383490c8513fe4aa88fd1d9d11266a89533261e106c34e40f5861616ec1db84e92cf652bc02c84492e1602bc06980f52a664ca224ac6150c2e33e223ec6172ae1097612e93f4881f0b64118857e83073dec18381230305037e40788e52dca037a1fcc01309290b6e054875e842b581410a42038406159a145c16122cd08be09d813512a9029e06882db110e0a4a037c0a700de2f9c620871117a101be117847d00de0c7c053828a863f19942398f7d054a27ec0be94a905ba115c06f406f87f218d40378047045e029c00a863d0f4e1bbc207831e88fb029c31a84ff08fa0a2c2a18545841e162426845438a8a13fe1fc847d845e005431a834b0a85103e0f8820b0b52271cac68b26845f18d42878545014e01bc31a840f100d029e053822f293e232a117c47d045e005430c80a70c6e1e9c1b98aad09fe27d42af8cef025612741cf85b125de345a2afc22f014e2ab423e8a4f041e15a41db966e89ff11f4053822f118a2354527447d845e005430c80a70c6e1ec438e87af0e821e9c38186ef00de0e24170934905f6048c23e84ff0abe21fcaf58c828abf57ac57044ff898613fca7f887f195a329463394132c7631da27fc5a3153111f61c4934902462ab4af594ff19de345ca09966e845f0fe40378047002a186405386370f4e1bbc31a838925e207c418f40a78c3211f411780a7041e15a41cf821f0cf213fc00a855f0c6a16b42d58577162e13422bbcd730ce204ac4c8455f841e16242d685ab03ca2a3a27fc47d045e029c1078569073e087c33c861909fe005431b87a70b5a0dcc551949b131913fe10f8679041e16242d69452845f18d41a5801508fa08bc03784ff0986150e0e791e289ff05144a19142845f029c03786350416004c117447d8db2029a207c20b00260934117c04708f9029e11780a7043e16a452785ad160a103c58544b98ee62ea2053c0150c3218dc3d386ef045e029caf59508845f0fe42d484b925a61e9c37780a70922005427f921f269208ba27fc0a7002a18d41a584911ede3dc448a84d08973029c30c80150b5218dc3d687a50f5e1c9c96b86af0972087c68a84ff13e204ac68d85b90b8a3c7c18d816689ff081c16c8abe8973005430c86370f4e1bbcaf58b4e88fb0b6440440a7814e11f41fc89dc88fb293c1fcc21f0cf10b5e2d58c72814f282c00a86190c6e1ec438e87a70dde029ca0a85a916fe4bc49a481f1243e26d4a7140a780de005430c86370f621c743d386ef0c6a0d2c1fc847d0b5212e4053822f83ca2ce2053c4870c1a011c978934903e2048c05381db25f614241c282d7059218b411796a7052512e63ea865b299111f61fc806f002a11f425c806f0c5a121c30680150c6a0d2c16c90cd14263dc4b5344b98b52011c31a834b0c3218dc3d3870305b20b5c86681f104ae50f49518b3888fb005403785a9008e186431b87af0e8218d418f81f1287a2d8c5b9963b09862e821fcc0150c3218dc3d386ef07f201bc0238635063f0b6418f829a87f307c42d4885d169d0b5e16c82d680df01bc1b6427d8b523042126cfb9114d092e095812f134505a615a8234824b57243cf407b8c1e01ea037c1690c6a22340b481250c6a01bc125824d0a1e01c431a834b0c1a16a460d83cb1ec62454267424d849618d4092806f02d21a7c1c4850f10d613fc00a86370f4e1bbc3bd8a011e1630d42d78c0701520b6419b81f103fa0c042af88d913ed092e09281690d3e1b64125406f82d218d4037824d00e1092e61985a91875049631a8169111a04940b4869f09fe005431b87a504960fe413e84b908fa0f2c31a834b02ae058c8bc447d8b5a2a9213ec06f0b52345467b85430aee16e468d424b82d218d4287863504fa0d2c47988670a8604940b484eb0d3e13fc00a86370f621c743d286f70f5a1c9c38987a70dde247c1e5857b043216a44de92f108fa07c41cf83ed00e6559c12549bd8dca2ce248fc5a910e909f64798867024a05a431a827d027a0d6403796d5099e16a44d68875079619a413048758b5a2ba2433c8f3024a05a434f84ff0c6a247c28780150c6e1e9443385a90fce21d45d5491f80de16a455848f3824a05a434f84ff002a18dc31a88f30a1e1e9437b8ddb0dca32b2037c20f00dd049609289bd02d104960b4869f09fe005431b87a50c6a04941fc824d0a1e247c4e485a919ed247e27f80150c6e1e9425cc7e716a221d467c43f989fe005431b87a50eaa1bdcb078cfb09723472092c16906b61a7c27f80150c6e1e9431a83f9049a0d2c16c850f024a247c57789c987961d5437b8157096e0c8c2418f58923f1e9c37792f103e2296426748ff971616bc5b741258c6a143c27f87e70c6e1e9437b88670dca049459d48678b523762092c7a70dde1e94978812526910fe60b4835b0d3e13fc00a86370f4e1bbc31a82d9049a0d2c1c492f103e20b5e149829b0d222b5212dc3b70ad105a60b4825b0c6a01c4ad88867099d096e0b4825b0d3e13fc00a86370f4e1bbc50a88ff05ae196c2d68a5e85af18d4267869f09fe005431b87a70dde05a412d88ff05ae16b41fc42d784b61a7c27f80150c6e18d41a587b10e3a0e148f182c9079a14dc3ba869505ad23fe1c488ff123e52f48ae81f102460c2c2d989c8942b18d4267816914a6))) (q (ReplayFast.packedGroup 6 0x4bec1fd40959efa13942398333012a1a4c2244357824a229a199c63105da183c9b983490c924bd419943498c1e4dcc75f864909fa23d2189cad306da21c40378125275e2c5a188ce131c1e11f46ef43038c1e04fc09b8302861f0b74106430d846e1752181c6550c920c0c2a880390c0e128cabc430387620e643bb80291cc50bc629f857885df00a421740bd817a0602092c34300dd033609280cd1f2e19e2092c08b06920334107806f1072159430195751f2e0de4136812505de2c5ca754125841e0494ae4880501120c4440e42ef81160d2403794eb01160d242a280cc82ff09242ed40cd81160d24037883902fe0334177825710fa594a066c17f01160d24037883905e20c0c43e825700de0e0c38b87032d920332181c08b06920a72178c08b069201bc4c3417f81160d240bf42ef997a310c38092a285a31a7c3ed8836854b57b4680420dac9212ca103d4db299507fea6d8e10834335a469883f71aa505fe03784d2819b15dc61f40b7819a2382045c08b061a0b4405b835706b2193c0d0817f2b8e57c415281fe82ff0c34177817f060611cc05b83570342022c17887a126020e4c1e2801f041a0c4c30285f9040d0bc642a851c83430c3417782d1016e0de41ac81a10992073c18741a181160c34177817f07721fdc16880b70c92183c18184c31efa18cc24582f103410c0e05b830d05de0de41ab8359039e21548eb42ef841e1594301831283ff0c4c177816883430c4c30381ff0aa105fe04582d1016e193caf8817f077e564c107816882ff02dc32782d1011657c41ac830d0c92183c1e785c11136582c0b4830312ce068431484c902fd068604580b70c9e0b441e785c12be2226c0b4860f0c92582c18189670342130c31943cf841e5a7c1e741a1816e06841ac81cf0a390686037883881174bbc18680b706ae1954327808b26de18a42fb85f9095a0c4cae3885503ca0de40d041e59e32091439441a182c601e2066c0cd20ca0f8c94440cd87d20f6c833408b816e0d641ab82d10116229c4f780cd08e64bdca2b8580819b27bc42a8379019a499c163857f0b22274a066c85506f24a3c4f78855058e068424683a31115022e18680b706f20d6432a81e500de022c04480cd10721fbc0e58f4686233e1c92d430d8622017c05b830d05a20d6432783cf012b12a404a43cfaaea224c97d8168862302dc1ac8311079e0c34168864f11261df40b44311816e0c3416886490c9e183c09f83110992130c319889313664bec0b484a103cd0c4605b830d06b2073c2b482d106f20c3e40388f285a302dc327854306ae3e5c14e42a5841e08341df83c507260a92133c9092601081e266815d07ad079624584ac83430e942f083a70b2606840f28cd2834330240d08bd881b7036c1b78369188d036e5e1836717b102de05b82d10c1e036c10382670be617fc9b78311027a1332103c30f041e081c56940db816e0b44307806f098e20e41bc880d04ce3df4239807d07fa036c203804f1cb1203616884c7061e083c4f7806f1072130c1bc83bf058e499a187c0b705a2183c18785ff1d29002672a91772346043400442d1901a255c43e82d10cf1203605b880d0a1e0a72434d2a5252e0f8c838480da6de229c2fc95e48f0b4bcc79647758ade15b491f475b8b5237ea34fcca91a260d8461842a78eb60a9c1b7962b18950426084886a883b10741f593cd210115fe2c885931b79123656e85af0b622b1a182d06f253e0f8494a4293ae1e0a4a163c2c7060a37021cec7852c4e0d9c1b48bc482d309540b48250862f240c406430587460e9c6ca42c7874a0e9c6ba429d80de05c20bfc161039e459a05bc0b702fe21a407c80fb058d05feb5180b70c1e0a74298853902fe0c442ff865682ff02dc14e860f0a6214e429b817e853b0a7405b86630a8653741bc88d506f2201a14ec37900de20e48eb417fa73e0de420d869e816f02dc0bf80d7039e14548eb91e11e96223c79c88ac816f232c453831703fe083c106857f016e1fdc56940b7862e0834254829d28ae02dc05784770ace23ca14ec4a709520c5c18281ff041a15fc46c820f039e183c44691870d321744479848d099e0a749b786270bea1dd41ce891f81ba1c3a246c03506f21234403c80723ad223625384a9062e083c48f4807911a478a18bc3170952129c2b4880710d2013c07d891e900f0c3c18b84a90ad217fc253860f100e247cabd8254923f10dc569469f8d3e195a479c379039e235619891d69197081cb518869009e231607c829a914f132c268862926dd223634b858f109d04260848df909e6378a435c1091c0d21a678c92fb00a20c5a021c0e9008501e603c91768d3f191c03e96d90d3d219e26a908a90474f4490244298852526414b47fb8ff63ffa40cd24d091a00e2407c81910464522404c0350789201e2e882548ff7463c1f391828e771cec81c47d59b02368c2818d888f3f51a458a457f85e215fa3bbc4e908691dce3b9856f0ae24a023b9d2310ada48ea389c713207a15b4822475fa3ca3d048e3473ba4620f8491a42bf857e09a2389c56f0ff51a7e21b870e8d2700d4011814289b325443bb84d91ab516062c086928b4737746f985031c29101620285a28acf1cec2b3942b20bd19c60eb89df2ded168e831928507c249fa2bfc869062115de2d48c368acf4f3c1ec905886ff) (q (ReplayFast.packedGroup 6 0x55c18e867b0f861c9a2e2c661098a17142c78bb1169e2c9c5c583690796055c19387bf0e4f363478f45c5898a2ca45db8b51171a0da40ab831d0cf61f0ca3d84c917450c1e1a3823d005e171439387ad16522edc5a88bab17020e9c4bc85b7290a1ef41b9830717311eb639386610b1e17540178bb1164e2d3c30f82190b6e52143df86fb10f91c9e10c802f16d62d0c58d861f12f216dca4287bf0df65ab459845c5847215a433083470472035411a82c329e10f1624f83c485e300bc2e28bb7043221545d88615002a18e43d6872705e208f443789fb110921be2db8615002a18e43d7874117523a842eb48558c6a08e411e835f061e21ba2e2c02f0c6a2154309802f043218e43d68727111617141c4488b805e2d440178897167521f6b568b3890df27ec268486b8c6a215600d834a9047208c42a83e307be409a42ad1f907d6408a034c06908b214ea33bd6730ced1cfeacc806e83d307a416545fd8a0601b22c6c36f0f99122e1b986ef091501b66618d4b18ba01b439f83672c0201b46a285b91a8d160e2c6889680db01b49818d4282e705cc866406da9be151c9d98bef0b06352c30f8d470b6e2adc62e806d06de49ea2c1c02f16ba160c6a480150bfa4c0c6a19599287a2fba2fecd4703e251442fe45839a8e160c2fec5a91a85160e6a58cc30c4e00bc5ae8547002656642c18ab717de086417093210df21bbc97881f103e651446a144898bee13240e784eb25e6122430085fd093e161ca57878d1cf6193c321823d112920de0d4835c906318e43d486151acd208e411902a903317d4301969b2d29203622b83f290135344204958e837706ec0db81112a29022e030808a869b0d347919104900f417483084d520111ff63fe83db07d2408a402c37900f91a2e34584b108bd1ff68f783e320411f6e1bc83fd067619a23ebc3eb07be419a3dbd2f30f191e768b181ba8f2b007c404478381a22bda394d00923520f848d246a9a1f63f1c1f090fe861f096c187430b86160c3a34fc4e30a751a4ea8e84ce8cf3006c96e4633a27e44ec1ec913c8c0b4efc2fcd397052d080e2a582028b1318c42c4454385ea150a2f4c62b0cc6190a2f0c6632a1507060e08afa8bb355d41dd8b348b8716e41c445c1a66e3dea20ec41d2ca116ce13c925087df3b0cb16839f07de43421b2d6a506c9162617a9614823f047c3fb457f89d604ec41896d48af30e9c5b6457793f60efc2c0454f83e62c0224cc731093115160f5829285df13a41778776842f017410b4543891e25fa0fec1fd04122894468451da9421fca27fc5f3281113f694a85752489134e29f8794894301743fe814088fb00bc1af84a1096e2dcc26984b706be128400d8a1108fa31ca269c4b706be12845088b730cb6300a25bc4b709420d7c2d58933002a225c65644b7805e0d7c2508b4f13e204a432d8be300364fb462844b3808e0d72154c2a905a5128e1188550894312842d7890c894316bc037801b0f521ec438e85a919be1236b178c76891704c4180855d26d911f609493ec88eb02641fb910e889316c42d78a62849b04bc46b42078aa6081a119c54f0465084e109824c864718941914435805e5b82210c0d31221101e15c89ba87af00bc3db411b8312046a1e7c3f707110bde17b839886bf5144187434385b21cba16dce2505b5072622b81c8861f1b64187433382ca45a2154c05705510c3e199830f005e00543c186370f4e1bbc1a18c7b16f25a8450c43438f060d7c2d58a572cee32ea199c3f9002a0c3c3c186370f4a1d543d68727023a0f3c1a18332879f10842d585b315da58cc57c43438b5a2b249f98ad0866736646c396331afd0c3e18783f92b350c3e1fc80150686130c1e7830f160613dc19943cf861e2c0c2d585b309ee2be21cbc4832d5d0d0e1fc802f002a35cca738349068616b4a77422f8c0208bcb6a436d877a0ed427f423385e608ca1acc8190c0a13021abc02f29cd0d260988f6d28b218da1a1d50113310cee153833107961a5a154c293055203441374333959616b46c3431f8b861aa218bcd7501322b8a189c39705110c3e31e87af26c22c0a147cc7907ee3272144c1e11c51083e312820e80b3016414740f5824603d2107c79d2b81070604c8d88819b17a4372408b80b60b4a017c02f2a3a0332017c02f01160d6406681c111ee05c2045c20f019a0d0c0e0808b063e229a107c0cd0116083c0e08288841f083c2c44303abe2093a144c02f02e104fe3ab84b6824b08ec14492fa811704fc045951d027e022c0e08124843f0b1c23a414390de385209fc343019904e61fb9184826f000c7e281652169049601794ea80f7226c1cb8550805f00bc0e0806e805f087c017807b041e01bc1a1858905da37dc58b88a6812b52bc02b8029015e10bc069947880f700bc977802f041e01bc1a18ebf00be0bb46fb807b0286043c4b595c480f700bc107806f06863afc02f81370aca0c5c4aa402f843e01bc00d82ed024a2b4c189807b012a00bc01880d70aa228c47674095a75e13a431882ed0c1e025409f81370272461c0148303076210d41fd92f48607176401c4139812a04dc09f84e9275e18c41768139006e0ec418184370676309a144d3bd067104e631882ed00721f5c114864f139e0ce204ac7f7069101ee037831315a6006c0928357012a0a2403d8139061e) (ReplayFast.packedGroup 6 0xfcc28794b329be022404d403d8cca149c01e409b80de026a015c0090d3a11cc332802b007b53ec01e94a908b21b3c2e5402b8a1e00aca2884730cca038417f830d077602ba070c02b00121994239869d28a213942198455296500ae004869d08e61994b0894270bb5002633285370bb600ac1438531001200bc121898f048a142474f850f06b9026e012881d0fde25f448384751291002629b809b26461994a7d85db00124e5c03e84572db1002604d93230d2a14c429586650bb603f4a5494fb098e00ac73d82911252542c7d2816329660df40e58457080a06240cd83310011026e01586650bea190c29b953a8057199429b85db01fa072c10685650bf619942988e7b098e00bc29b85db064a03940b182c929f616dc2b48695073e514429e84c90352066c1bc81210d9617641bf833f0c4a0384170838b013608543a886b50e0a00aa1c5c2e10c4a0eb41c58dc91ed632ea1c5c38b07550eb610a86b519e50eae2d58c7a87170d842d681bf15890386312838907162d045ab80e114e50e2e04d8964867f0cfc1c485ab16390dfe1bc806d054e06fa19fc98b1ed62f442d58bc2864b1784106430d8cca1eb20c5c6a90e52062c9da420d841a03f428781ca841b5144287820d03950c1654d8b1506ce2aba17fc0f324190ae64b8865c8567253417f41fb825604a458f41cd809e06ea0dfc3050fae4a441f1906a835f5b0c29141ad8f1621ba0d5c6010ac212b20c1c48103050406aa88dc281cf13b41ad80ad110a21ea04ec0e70cc2040456d809d1b6a004c95a409d82022b6c16c85db01ce040456d809708a6040456d80e7012e09dc04e8db281cf36e40378c7f01ce33a46db8db9003636eca39859d021f0d9c33c41018b5a36da073c02f16f903863728f451e4d02766dd8ce901c2547404b809d181d03866748db90b0631fa04ec5b7290a1f0c38e962f18fd026e1b493a680d723e4161830c80a3005c7a0855e808b00bc0a0403da9f6198422c8fa52965005e8e3801727e248d2013c67509a1005e07091c70396471c07081d3002e471c0d681af0089005e00b922f007a009c8b991c701c23c5478b83ff2072059489881cb0356458a022cf151e2e1eca013c017245e00f402280512072117439d91c721ba057c01681fb02c6038491c801b004e48cc08087730b0a24b46b240518d2a471a013c419004d011686e91c700a200f40ae802d03f6039c918806b238e0b3c89880451c76467c0c5815d020a00cc04e922d037e387491082b3013502760ae802d06fe239a028c4af007a005c91790dd238e18c42c480512262011404e81892472009400d81cd11ce458c2639231021e0f7c9e48e53081648cc22b8772839b437400b922f007a014404e8189226201142c484af067e0bcc087d239004a038491883df1ca648cc484805520720c943b981018572115c600409da38e03840e54051802e48bc0178049821e0c1a01ec017245e471c34a8252804f00f448d86812862039c04e87b50312146c0e64017802e0f9491c4017a1ba107c024839f08ba005c0288101004e023c919843107160eac0178491005a00744168147025e44c2013d039083e039c8e381fb1e02009a080c0172072437436e810080a3005c81c922921ba1a0c20f868d0e8e1d8c76f884304e209d4904923b0e7a488200bd0dd087a00740298051241244c491c855b083e01248e380e12c1207ec21f86cd0e460eb400b83ae887f107c07391c70d1a1d1c44f84670312146c97f443d81c24bea0fdc441087e48ec4989236802f005c09781fa87ff01544d982452c110e3e01781448137020413493a504e248ec04d82b12835040634387f281c3223446590dd020248d4918843d20720384209838f119643740809235083248cc20f93dd245d03864548101246a038478087f2871f11ac91880d101a648dc8e388e321ba0e3c91988cd01a2034c8e388e321ba03f491488ad01a2034c8e388e321ba03dc81c88a90a3a1d8a1c7c101246a471c07e922901a2034c47190dd01ee40e421f88a9071e1064449875d0d1a1a24a03871f11b613cc1ff489381a222b2235d237112611ac86e48cd820248d40698413083e1b6c917489381e603bc129446b9126040491a843f115211ac3a386838d061fca465c0f1238d11ae4548101246a038423548ad84e209fc13a92091ce64882454c101246a48e41f58893a072223607b91c6820303ec080825291173a6c74c8656910b06e412b94968e4f0b8c31e94490e4e1ec243ec02f16fd21be105835e8daf0cdc36b90cc8497189cb4c4191849627f40948b5a829f1954b088191029d1eb63c58a648817102c65a472783e21c744da41038206048c16586ed0dde510c38b88cd1151040e27680ad06b6040c0dc440b9c32102c39394810dde1eb2393cd1f06ce1c9c45487030f5b1c5c437472783e2095c13d8b0f0e4e0be443d87ac90df58bc68f47ad9a3e0d9c3d68bb490ab0d9c056962f0e2e1bbc38182cb28fa5af23d6c8d314a11c9e6cd85ab1c2d102e0178bb483ef115c967840b264600dc01181f68b8b13ec3c78846863b00bc1c441218c02180c090430789525a1a178c2f1005e0c1c5aa8bb5177a186c1c485b92e0e2cfa183c23d04720d1c1838219005e198418e85650ad2176c2a584c9076e1e0c11a431d8cc213142e28b6b16862d9458d806d06d2))))) (q (q (q (ReplayFast.packedGroup 6 0x280a0f2ccc91ac2357c30989ef003618e43d8871d0f4e1c0cb0c81f106ce51cca49867703bb095c16483c7157907060178b6283531984532820b0f5a0b6a0c1d68f012e4e944c7416d82ca463a0b0c3730e9a060a09cc38927fe05845d18013027105860b0816d003654745d3416d97522d3405d816d164a188cb83416d81761f745a68b251752188c0b0856f06d2098a0b0c161174e2ea430d8b4d09723a4a0b0c6610272025c16c85db08a609dc956403d81f600f209cca9d14d1009e01381ce826f1fec0b2915b07ce453205dc0bb026e04e404e802f166e04bc9a1839f277605b209bc16103e204dc0b6ca950b5a329209bc0bb027204da0b0c161027202744ed813103e205b465386610272027405d8569073e5514a85961c82db04e404e802f002a0d2459b41398272329c05d8c61005e2cdc0b68bcb0c3206a465185910c6e1e9c37794d52aee0c2a0d4c02f13c62cda0b6c0bb02da1a3c05d8013100105b609c84cf0176328c09c8ca70036185431b87a70dde0c3c0f8802f166e0c0409187d918e20bec2f3888f27ee08443a68543194a05b49708c9483233b7c0c0818c82f70e9c9e541398176131409c4161805e2cda09ccc8b18c21984a8e8bcb02ae248465183cb005e2cdc0b086ed1f16276c37094d518e254746528c952cae058c09c416199162f2c37b875505a20c8a0afc3f9026f0b6411540e194e204bc57140af884a268204dc015081502668fe91f507ba40aa03fd5d12b8100fe20984b6807b104478c8568805715a499185490421002603f81a9099201fc2f0866500fe00fc2b28099005601ac09b958b01c2026c1e0838702be05ec2638635015e00f40048553005e14a40b081910b2a1e049db81c107c63f847f287691fa507062cb8bf502ae110a0c8c5712235058603683e31fc23f642b8819080d7542c035413780fe0264004803d015e131c015958b263a026c0b081370246191c324938d0eb206d4017811b1451026e98e809a82c305ec057803d0d1604de03f8099007e0384091802b078202bc004860b026e459a0afc03f01c200ac04c807f015e002430583fb02be1324491931d098e05842f4862b065106a6332892082f701fc2f0803f01c200ac305807f015e19a4264809902f618fc0179517078105ee00491da82bf0264015802f0a5104de01785e10c7e545a01fc02b013201fc26384c9263a00fc2f08160807f00fc04c807f099200ac30585fb0c0617d4682805b0cca1524b488547098e152c31a80af007a002449181370006449c0af8fe51fa612c40c885710ada3f640bd8fe8832337846e783f71af9057e2a987ea826f002405781370666408a09bc553001200ac057807f0c6a026426485492d22182c2fd86030bea341402d892302be0f8c413813682bf1994004802b015e01fc2a58547013213242a496911246057c2b8856d203240b40bdc2c32a1608d20afc07f0bea00bc04c84c90056182c2fd86031a0a4c742a38009066a02d69c69512807f01fc2fa8099099200ac30585fb0c06341402d931d0a925a44ac58635015e00242a9809b007e248a04dc4c702bd00fe71f902523ee0f8c01f87250b31026603f85e12776199403f856921e24c8c2fa8643098e00bc04c82430baa11c4b2e80b50b6e1324015829f0a7a07c431a80af0aa65b6c04d817b073a0cc415381a90d2d05ee94d9069016e209c88140b5a776199403f856921e24c8c2fa8643098e00bc04c82430baa11c4264853d03e202bc015950b0b6e597404d80b502f616ac60f824d182905ee97882e10dda1bcc398817b042a19b4a9c95650c3e37120bdc1dd2b3502d61c483f7173e2d2c5af80b51645026e04d8b1d16f22d145ac80b586d202da04dc09b17fa09345ff409ba5e20b8437686f30e62026c0ee861f042a19b204dcd83268e35da04cc07f098e1994991802f099200ac14f856903e202bc01e80090bb644242c08059028a0644036880f16b2235c694407f8056026c3328009007a01fc8848099005e14ec271894d016a16ac5bb8d89038235d205ac94d071237ec05a8dc6813300ac017866500fe174c2ed817b001200f4884809b0a76138c4a68145015e0264b2c417bacae562c0fb4099a2b2455c1f58fe080ff143c04d802f005608340f2807f0252569a03fc02b041a11e40bd807f09c60a0c058802b01360684004802f015e026429487fc8133002401e84c30056026c001912b07f2026203fc4cd001200f404d820d005600bc0a2894d015e10ec0f284790c1601fa0e0c961051d02d64b08cb880ff25340a2912b00c6011c05a82b3062e070426a935500fd0836057802b101208340049024841b05ec0158809013600bc01e800923fe083426191f707c6354c2fe8d6c841b05144a6912882f700240158809240202bc0bd8009205505ee015809b005e02bc01e800902f6048c49192070a1e518c0f2919d02525bea0bdc50f001244b404d802f00560adc0bd82bb23ea34c41ee91fc83cb295451c83f7142d026e015835f0416143c057801507f600bc04d89590289026e017850f0cca00ac1af80af002a0fec4cb860b0cca19542718eeb0486026c8a141a987460f2c95340e1acd21592057c03d0056002433281e50aca15a42a4805508221a7c1e040998d4e1e7c04c87d4813700bc59e403d8056573c33285270ba6176c22c82d9007a) (ReplayFast.packedGroup 6 0x8c424380270c1a00c4318804d03c200e4022802d02b60cf402b805d027627cc3068631004e056c1a084e90b12130c0e7804d090e090c023849b03c20c643598111020a15ac13884af2882145421785cd00f645bc2ef915e80f701ec8169019204a19bc80d407b80f6470c8e491cd238a0aac286407b80f6089436a944d26221b9c0ac916501d20b3203dc2a1055e475202ec0270c62121c01c8047008a08c40ad834109d212b4302837b085a519a02bc4e9026a080a022c031008e00e427480270c1a273407185d11ea500e624380270c1a00c47748631009a029c02384c3078600e425680570eda20540224057898608c44f98515283d00e6275864d009a00e402c80b08073011c0268487004e18340188ee9046218c40f0805d04863d4cb6e80570071017601382310c62011c30283388063013424386472ad60174018803500f6142411c804d0f76017203dc23b126d0176243807b0116130c02e408b8bf618c40698f190a12161c195832f090901ee32385fb0c62121c26184ad00ba034c3be95bf0a1101762fd86312cca1454aa58a26809b0134023840e80af18c40ad86b306810136026848700ae076c0994057808e009c02684c3014e131431884870c1a022cb6a84ad0c8e01ec767805d00ae008c3c196a7052501ee03d81c08117029c023889b011602aa03dd6d5033d015e05380270c621834767807b004e3b3c02680a70c62011c243860d2daa1604146802300b9013619480a7004e18c4243860d009a3b3c086805703ce128a0cfc47d1091015e02b8631004e0d040268ecf021a011c05384870c1a129c32b81b303d6067a0d9c40f0aa10436013804d00ae011c318860d006e129c32b810d06821acc0cfd39704090436306804d094e011c32b94a505b20812026c057008e0a342548319095e14042f6845f009a019c0d98037070e0b4c0cf858b08064be408686a30cd6075c0ec8505294a158a0d9c1b3261e51d403e41b38c62289a09dcecf0e6e07ea02bc0470276015c32380ab004223a415440578276056c3188047090e183402b81b30089015e02b82a8836713a447440a7814e082c0238f510366056c1b685688367009c0538ecf0a9606cc359898e8367011c01380a71d9e082c9dd83bd051a206439740a78bf64eca02ec5510512015e0108544804f180c02b93d3098a029c091802705ea0bb402e81b303e24e344f481b5003638ba0dace2f270253120d9c0a700ba04ee09d8133808e02ae16c828d0e5d017605382ed05ea0bcc0a0869b00ba11f471740a780ae130c1798047090e5b5470f84ad0c9a029c10480ab2e1a02c609985da814f0b4c027834280af0bd40d980890bfe0db4176857d004e011c147805709d606d202bc05705e60bd40d980890072013c1d885ff06da009c30180470f4602c406880d3014e29242e58325212620a20d9c4c305e6015c176804709520b4c0d994130fee23f43e38f528367011c17982d301570b640ef405785e6011c045402785e606cc26284c3008e022c1118057004d017602384870156076c02e82d2836717fc023860d036625042ff81b303a338940e741b38986011c0d981d111f906ce02381cf052e069c0d942978c9a073c02387f72b3e0c240d9c1d322c603440d941d1907a07420efc1df052d0ca602b804704450a3e17a938c851b013c46292fa8407121c25684c3008e02b4ad78ed500764fc48b18429086507ee254838e8367221c14b41a19d123a2c32b418b85964d2453a414f83f62704097899c823316a46f040fd805e2e32064d43701ee076c97d40938c9e19247128093039e14dc14688948127193c3248e25039e06cc04980c9029e55540e784c9079a11f414a826f040638ba064c64f0c92389412c40938c9e192471281cf0a6e193c3248e250d2a06cc20d83cd01fa073c72c814f08fa024c264864f0c92389423e86550192011c08c82ff2cb206840c580908343324465c828f167e04a40d083cb2d16102a0d0c4a9229d062e0ba818b034204a41e78b76834340448dd83e1236d062e0ba818f266a1afc5bb8b9107124cf47a740938c9e1924712814f0992046404984c90952062c08c4093834231a40498d528367193c3248e25036503f6475896f01fa231a192c2430bad0c8e0048828841f00bc09c407f8ec201fc26b820e862f1984a66430d874e575a185c2e10f2e4d2217fc02f06950b6e2db943885874db409180d903e25be215dc01b0c710ade00d863c85671314349429faa160de2148c2d913f50a1e2d481c08507185c31b87af0e823b2204cc7fd013109de223934884af04ac419424d872a0f12115c1bd2d810496316835880a7014c09240df86b6037a10ac4530841084600481c0823b06a408e81c083cb19349318972823b547428780e5023a43c42b481f1042207945614211802a20c43d386ef2902319c2d68a8c83cb547445b411daa3a143c0728009023a0edca8e84d081cb55d410593bb131e039416c82d3274a2d820d4c1c111664ecc2fd81a900de2fe20afc66104161eb40af41c18382318a0eec01b0f5107060e081e5118233246b081dd0dde083638b962e83bb07940ee8d611d8257ac69a84c500da140c6a741dd9ac20c6410687bd0f861bbc381871d10ba4a8ca4981f110fe0772106cd61140633240fbc36711a507966b08d5f13de006ca3881e50252)) (q (ReplayFast.packedGroup 6 0x21c0408053129e1fc402e891d0902274202ec04d00a600343f8894f0106021c04084c5126a120c4e8405380a601340418087015624e4060809d00ba1afc99e84e1098a249202ece6f00b9030624880e2816320948a988768157017402680ab0182002405840c18106021c4a28e6d09c22464261892e8163020c04385a9127639b4264891281570134006808301021d94363870b001202ac2d48193099200bc90f40ab8106021446180a79db22272029c00d0106021c05387f10fbe13743b2870b00a5029e73780b10d7d01760068083010e02143e787e900a61c1c39585a927de1f843f394512dc607c49fd87ca80a7003404180850f9e3b643e9404d801a1fb473786bf2886014c452400d801a229400688c9005e2134026881b010602148a993fb0e0607c438b89b5120a16ac4bd404d809a003602e800c811704bca23407d825e0272006c00d00fa0d1c041808701023d9c87e80c3234d003603e800d0106021c040880506f2022c05388ab10ae0da48d69103034606943308e9f2b762b4a053c07d01160de44028083010e0204053887306c246b488181a3034a198474f80ee814f01f40458379100a020c043808106ce46b406191028117020c0438877119e22ec42d946f0e121ce426e88b880fb24ac042808b00fa029c04090e9034a3d0c055407d801a020c04280c100fa200c3ff8ed90e06083203ec07d0b5a227203ec00d00fa0304041808506a61c0c38b85ad2c5e230a060c81f0b5a260203ec08b014e0304062810500fa03a2082c36906de21da074c85b06ce215a03ec081010a01f2060c081010a0314074810521c601f406041058102021403e837881d322ac4678081010a43b49a590e306c201f443940c58332531c061c1a50155022e04580a68183196446788ab06c221ca055c1a31cf5029e00680a704d609b406e9464814f198430487b90b16020c0428985232101f61a390e0801b04cc03e80ab0102021c04290e7001a440c9de88ee801b021c055808100fa029c888813b0d5a4e8c85c8105221a003406280c10186043432c84af119e22ac485836102b216ac18f40a780fa02ac35693a3020a029c03e8081010e02ac356934b22064e8c85c8105221a03a4258910a8277021c055808100fa39ac1ad95ba826701f405586ad010e020404290e701ba0fd2055c10500fa04cc09d8081010a4d2c871808501021ee49d190b721d202ac1aa84b101d104ee03e835b0bf2020403e808521da041487487b921c602ac0864133aa824efc045810500fa020c0438081218a431c860810d0cb2131446788ab129e24741b08e6d10e61d9438590bf22a60d14429410d8cb203a44ae84f3129d041603e81052b9e4c343048087010239ac3568ef912be181c28a8081010e021487380dd08b21694888910b0fce15b488741058a2a11542288fa281df25a42d4898081d322d449a8367110501f603e858b0cc238940568083010e03a4455894f1216247473687650b5e1c2c4b491530426214a074c07d0b16198471280ad01c602c43b7890111f616ac4a240e38106021c04288bb127202ec04e93411db101f6330807c8163020c0429443016222e44a78ed9111102c6a21933d0106021c04284dd09be3acc45540aba746029e314895f098101f60d2835b0c1201f432b405d80ba0d6c781807d810e0204042858b00fa397c0458e6a80fb162c17580ad278e531c359826f123e01f202ec02f0cc61324263805d015620ba02ec05d0012245c41f405d825e01743ff8009014d02ae458890f1102454c38286fb0dca542c43040a7825e16c402e8890811752649c6407b80f61b0c999874f011604c4932408b9f6620d203dc083010222fa029d15300a5017675d915280af1f242d687e880a700bc426404d8b5a25ea022c3c90801010e73787ca8063010c01884eb008e06e405684c5004e01bc0228e2e8087009c1bc84a9008e13ac01884870afe010c09e8123098a009c17f806f1072499c82b804d07ba49a2026cccf1ada2fe4a238b68808750dc97d80ef036d00c60188135271900c60138e3b0062009c03784eb098a130c0238839008a010c0568ed50f3a5a249dc90cc808b13142874043804e0de426282ff090e5b541e1805500f100c6262806f090e5b543fb83b51c5d009e0298031009a029c0138631090e1834022807b0486010c18986450f261d9cb1f4043808a013426280a70062014c12180430c8a00e400d840b0baa1b5c02b404380a618342758631004e1314053804d006201ec023802f193207f41cc961f00ba014c30684eb0c62009c026804500f6011c0178c9903fa0e641218247095e010a03dc0450062013405380270c62121c306807b0626191412185db0baa1024b1e407b808a014c2758031009a009c3188047090e183426196d5107a5a2497981a703fa090c03d839902e61c3a03dd61f0f1a172c192404580a600c402680a7004e18c4243860d008a3b3c0f0831329ae130cb6a961f00f650dc979878d0b0220a203dc053009a029c243860d0c62009c02281e100620c4c76794d72c3e13148f1805d8036102c02bc1ff0b1e5962029c031009a029c0138631090e18340298ecf05120c4c261802f081a047c25682d903c9010e900902b23ea47f402191d280a718c426181cf008a091c34c404580a6142201ccf71048e0fea018c04d0412) (q (ReplayFast.packedGroup 6 0xbc1c482b70f4e0dcc377877b002a02b405b8d3928b6020c75140b79ad601bc00a8027050601b2059c04f0efa3902041c493058501ae6348d53005e2da4667806b141205d4b828d6c80d7143c4eb40598ab2155c9b1404988da267c8848457130a3e8a021c92701061b4c877403d82da423a007c00f0cc20024076400f807a1984004802f05ba0b54a8e8043095e1314314806b2b8e090c49485690c0217ec26080491c760df479e80b70166003c0d884b31cf613bc213841308560422007c0b3001200f416e82d50cc2010c31484c52b8e24a43008243098254741be8f3d016e060c71d856900d612bc3748059001e104c084c109083a0cc48f64109821206fc8f58351232902ce004803d05ba0b5433080430c521314ae389290c02090c260951d06fa3cf405b81830ad201ac05986e923d204264118330816f4bcc60040b3807a19840218009098a571c49482432a3a18a430084c11c760b541be802f0ad201242fd806b014206c405984db252502ce004837d13fe12cc26d8e7b037e10ac277406b8cc209141248c54808701aca8e8963008655d401e82d5046a0b7400484cb2d3e4bec05985cf02c647ec084875f048615a4254892326f202da059c03d05ba0024265969f25f65474021855302c6208c03681a909b25ae2035c661007a0b744b1806b0486190c2fa866100124bcc26594b312b611ea035c9630cc200242b492f3099652cc1db847a808700f4004916300865474a5b803c8087060caba803d0086090c2b4824905aa54744b1823505ba18d4004855309965a7c1db80b3067601aa05bc713021240a2021c0b7008501ae0a981bf0b9e21a40af810900d5054e26c8172822b0c1c14540b7807a198432185f50aca0914991951d0952058c8b3406ba0da0f8c95040438012132a01ec6610bb600f433085db016e51aca6880b7011e19842ed80090846010c03584ca808755d40c1969f11b213a40218152816f198449081152b5a4c8c2ea8183001201ac26586cb2c9208bc177959680d719842ea85db2a3a248403593f1264618040c180090c7e1174260819108ee3cf41b88193016e06640b795211ab1066666685ad153d064e04c83308323198449080092cd5045633085d52c7a19842ed93f1022901ae330825300d6095208ac6610bb617542298009022a1e0c2e54115801219842ed83b7099610ac73d81830dd254740178115059e38ec0d884b2822b00241db84cb0c520eecaba802f0982123c08a8b47124505ce883906d104e4a8208cc98f05b2082ca52843481fb03f40c88d7c81fb03f408c8dd902e61e2c51681931b4e0664a7086610815066608c8dd90f5a05ca0c9c1191bb2096c08c8dd9041605ce0b98aea832316ac6f041738b5a37820afc77509f903fea9a8173013a33cc07f84f719cd03fe0af82d919e203fc6768cf30c3605cc04e8fd1264e16dc22e85d6808f198416c8317008e550cacb415fa63633ac677815f2a6105ce004841681ff33bca9885a9095503ce04e8139017604bc07f405980b203cc79b8568801b00341e84161801a237209ec00d0ccd04ee006845a826700343a14019801a0062086c00d27d104160178917064604140f989e70a2250e42d485b718ce043c6664105805e04143d382b6820b1bbc48b85a92902319a07ac4cf004e1342077c009099d03a61bb83a50af1038e23f8498818b36142d58df0818700bc5b840c18c721e9c37780c1060203d405840c18c721e9c377948113b2538463e40b1802a18e43d386ef2902326c055c5ab18dd02566aa8d0b005e2e7c0558dff03aa18ec3d387af0f621b0437786af0e3a025451d8f8b0252049cb3b948b02ce0e0ca5a81c3054607c41ba803f0e1a4f04a188190812b02ac04a850f1be902560558dff0b2602540178b9f0b622bf42d48727197502ae68580ab1ba2547461489b9193d02ae00684af005e2e7c4a584c71a1637bc2628db1025e029c35587170ee2059c1c28383035e148c28f81c50546118423440a7825e513a04ac5af1b15021e13a827f24210216042827904fe3cca042cef704ea3bea041c92707a609e490a4081897e058a02ec4232d21015e09180e680a705841f787711d49010e1db93230dc20ecc04a400d801a16a402187a700a5010e017870300ad0036006804300de01740418085130207743d38703014d0176006801500ba1e2437f863c80bb0034037805d0fce020c04380810bba178c2f282bb0f4e1bbc381874d015651440f884df05f600bc41d40ab808602144b4962911210206006806f00ba1f9c04380850b4e16dc040896901561e9c0ee40ab8086020c04287031db22242040c73f001901760068087010a18549f782bb12d21e9c2d685ab0d82207c485878b1cde1fc202bc38922a62272021c05300861e9a029c00d009b005431e40438e0600bc058400d801a00bc4128057009a010c36193331f16547442d4043801a00bc412808100ae04a40418192801b014c0068043005e1fd2021c00d00a6015c0268083010204a40c686c326663e2ca8e87f8801b0174017804d001a02ac09c80430cc21b1c36287790e362142055c05701060204094818d0d861b14999871b060201ee140838480bb017402b804d0106020409485b1031a1b0c9998f8b2a3a0024432405d805e015c02684c700f613244174057801a015c029c00d0106) (ReplayFast.packedGroup 6 0x1d613d96c880e75864b3a406d812200643ad8df30f165562032c3a700d5006600c806a807f003c612401980e6019400c8d09010604a464e88a301290066039808302520754042806d296a25b4a45863b0cb659dcb2f81f105461e9c3d287af05ca0b9c01f86c10eaa1abc227816b02ce1f9403a8077038606340c086b70d761ae49ed8019030e04ec0ac83c906ea141ca0c406d80da0024681408583aa01cc041812900de164c15b93830f4e1ebc36086ef0b6250d4357812703e207d401f816b02ce01dc0ca818f013e06f405e8688810701940178b4b173a0754a4582c901062e5c06189fb00d901ce0398065147200bc4d5806f29be28d42d8899500da0754b4582d903e227ec058407380ca01cc5148a39146e01b40418a350b6216bc269899505b6283a041c00900d901ce03984c300d901ce0328a39005e26ac041945b14350196042806d0992020c0178145098e026c0328da5014e1aac0b3816b029a01cc1a38c1905c255141cf83e9225a096409b4065805e01b42648145010a020c04d851b016e019403a8077068e02cc35587170eae059c0ab815102aa2f7c60689c31ed64d1ca8d8f6d08fe1d2c3a985e505ca1b1c0c781810d6e1af435c80190e420f241d083912d761114285813b06d60e0a05bc06d09920214041866302d61aaca8580b381061bbc9a48373268e303204dd12104b24aac7ed86950c650216a8e802f010a2e244d5806d1646055c2648b7b023654347d94085898e01b60178085001e02cc03689ab02722e5c04a809b164643244bb871717120dcc03584c50dbe2dea036c0852a3a02cc042809500da28cc4e182e106d2511c3e68083098a28a2036c095017e02140608c2300da30642628c0d09161c5c05b406d825201b2060c0952afe02ca05fc0b3010a003c51a957f184902de04a80b32c5e2f22059c0b301362f7c04289ed005e2d2c16084c519e902ce04d8bdf012a27b40178b4b01fe04c40e7814506f231341b7912281375474042c0851a1200bc5a589ed29c203fc0378d07002a16ac2d685a919ae2a9c68180270d1e0c3c24a81f101810216042809b193616b40728a928137021464d85a9192d0216017809b010a2e7204dc085147207dc04a408580de0adc3508094810704a40978a1a80db0b0476487710dde0b2c5e44041801e3732019c2c5121a365a016c02f176100360068040803b05ac05386aa801b0074036802d0066003432886530c961824306860f048e013c0e6894d010609041818084803b01b40168033001a194c304860d0c1e03dc123943725f6013c01080550536021407082bf00390216006865305361944305864b0c12222c73e8e851d1e000c2ad827f161101b60168033001a1944329864b0c1a183c0368247013602cca1b804f053639c47ab8f0d111609fc04240b38c1e21aa04dc5b7005a4b6c019806d048e03dc97d804f003e090404d815d002a00347388f571e1a3cac05f8eb6813700cc006831900361e1a042cae5025e29ca036c015010a01b427885b70cfa00cc32886530c1a183c0e687e2810b00b4019800d0ca2194c306860f009e091c0e6803f01063a140018e7d048239fc15083f081071834307814480db041c01680330ca2194c325853b01f6091c059869d08f900b6083860b0c121834016847300d63dbc1df8f5f002a0b1a019c60d0c1600cc304802d01060efa019c02d0a6a01ac019806d07d23bb2041c47309a101b629a8ee28083003432585d4806700b430586090c1a041c23983bf1c72087c00a8e46805b0034b7f401d801a02147308e5704e63972006d7010c16182400682d90539003600686510ca6192c306860f046227cc1f9801d005a0094b7796030292222a006c00d006618241248f6f1ec2005c2b8809a801b00cc304808300da102c05b81f104a21eac0758f2b1c8e010472385ef07e610e449e8fb51f3a3b442ba832d1f763e0c2e782ad038e5bf40068fae81d700cc304808300da102c05b80ed1c5601042578f1d10220f8c2e78f2501d60c544068f2081db00cc304808300da102c05b81f104a21eac2b8856f01da0cb41f9893d1c7a01047d08f791f32173c15681c702c23e52076c6090106102c2b7857100660b7403680b703e209443d585eb0be20d047d088df0a4902de05b80ed04863bcc2b88f0481db005c2b88f608107020c00a80b79e1a090c7b74083806618240f882510f56006c306808309a214dc7764083adfa01aa036c2d90c16182430780250f8e5b1c7864033847a08fc15a86510ca6192c306860f1c6601b411a80210066051c0d0815d102d01b611e823f0c1238cc11b8eff00823dbc16e84af0036102c7b0856d07c63dcc2e781171ed23d94075831480a713dc029406b81da01ac036897480d704140358083001e2792041c0b701060da400981c10b52046401783891052040c63341198b5200bc1c4957f140d020e03681c101062caa084c5a90639020e0768105016e01ac0078097038216dc2d48bf701063332082cd6b00da0a1a076d51d00d502de035800f1015020e1b487991e3d01b6007806b80d601b4108810500dd01b6041806d016e0c6401780ed0b5a047453040ed823a0e2205bc06f00d5020e03681c101ea0462036c06b00de00bc15b87a70f5e1d0442f88af0b5235646b583890106281c2458d39004e3b24036408380de)))) (q (q (ReplayFast.packedGroup 6 0x32094c03308e61b64037802f00ae2d3c0848bb0821b04ec03d41018db2015c08740a5808a1b6409380330772050c03d806f076223f400c8231056e1e9426184b5025101ee36c8057008a01bc15b87b10e3a21c40188101014a345c03d8b06814b16b436c8057008a01bc05288710062006415b87b10e3a1ebc3a087a70e06006c035802f14d6204c5558aff160a2a5c30a82e3264a148c1c2825d09ea13e408640a5808a21c4018810103e201bc1188033024e0ec41dc89f32a66029497d824f05921b6403782b70f621c7402b810f2bd2524c5274143828600cc33284730ba6011401985f304c2015c36c806f0c5e18c409383b100d613ac2db814709e23f44188414788e6199405b8f7d0d3a00343d080dd2a6610ca0a1c06f0c6221c2092c1251bbd049e022806f0066050c70f812300621b6402b801b024e4fb4087414390e200cc0358473149a013c2c0413b9efa00ca080c6d900ae01bc15b87a70dde00bc08040338c6a143c00c804500de0adc02b8ad3006224cc01985ab1a2e1a84656403380de0adc0358057006635ea09bc06d023b01bc00d80388203043ca408a6e808b011409d8136808b04740228057020104760229551023904ee0d680e4826f01bc09b9551008904de09b953715c904de15b81370b5a03fc3508c82826f0adc07f87b10e3a58bc548412980ae33dc2258c8c808b00bc42c812701ca00bc03782b70f621c740224127805e015c0938b39005e06b41c485ad14b9049e0178057024e00b40d6952a824f00bc02b8711169e06b4a93411d80ae320438880fe808b0e242d68a5d14be58bc53940338f4a4b5c3d3874d008a140c964859b2b29005600a8057299e00ccb0c82d71959043e4768cac8213199408740578b5e015c2d48cdf00ae243400a87a90f621c7402b85a90919015e084806f056e1e9c37787a50032049ca4080570aaa049202bc06f056e1e9c3778109024e1c0c08e805706e601ac00c95e1025201bc15b87a70212049c37796a0825304742d48a23004e28ba093c11d00de0adc0938027003201ac20985a9191e011465d412780de0adc3d3837300d60064af085a91905043e15b87b10e3a524cab4810e824b185c1cb410d88ca043208ec06f056e16c430885a916261a8454c40a5814a1f42022c7a50eaa4b5c3d3874d2b2a140c02282b12709011624183a926ee0114964411b8632036c0a54107874601aa082cd19020a38546578143020e37742d1861d089a197a083ccaf0032385408389d51495041e08d8e15020e57ca08dccaf0032130c1108dc0823304aca888fb2822f1e6432f41079c5e00c470180191b82095c0298a4a820b00bc5d7406380d6101403184ce81db03b48fa83df23dd03b61f283d923f903ae80684d520e9039e1ad8f0681c30efc030879504cd03662c0806a818f28342d78a2a80932a2c007804919f9015ea4082cb03e2015a024ca8b0db227ac037802f00362d2409493ed189500360068048818b003417b40c3801a0492060c00d166502fe00689e0817b003406340b7801a2452058c00d2a2d02ae00692e6813f00344c2409b801a3a52031c00d00c5025600688f0812300340f34085801a07aa041c00d0cad01b60068606808f1894296403f801a55ac1eb401980da003c01f8d03003201ac01f80ff074e020c5ef8c4d05d200bcae98b4a803300fc6818095010a00bc01f8b4b00da01ac00c84c5098e03fc18685b103e22a9c0898046810b020c01f8bdf19ea00bc5a582e100da1324041803f17be34042c68c4c8083159c035403f808200fc036802f001e2e5a020c02f007e01040418b228083003403680190082021433092e7007e030a042c041063201b400c8805062e025c16c86d72b99010601f85b1005e299a01fc0850b6200fc28d809500da0244170836901621f3426280408123020c04d403f807e024403684c9015601b201fc091010601b405b800f007e027c6d640b7810602540588c22813f01b40978091098e512c020409b807e01b2048c5b1010b025403680190122021404d809f006202c405e80b72a3a308a05ec083184902de042809b0032027c0188095016201b403586612a3a30349d6817a813f020c05b8095013e07c40598c190dc62f22059c2e106d2598a04fc019010a02dc04f84eb01360d6c0488095017a30646e69447024602ca05ec0b7012a13ec371872d179102de0428dcb0106308c15282e126723dda059c5af1af202b43ce8336813f02540588c0d26ca306204dc085012a2bcc04d8ae702f24d943968ad915020acc036409b812a01b4262951d013d021603680850136131c573409b812a02140418a8106d20b840368f7709921be45678ad8810b024400c84e7012a0be404d80b30b520212059c2270137025404d80c4816302c41b4806d07061c5496b94850b6e05bc22e94fa81630da404e86f12bd502ae0078de8813f2a040458ad8813700641ad84e710aa325a048c00f00d9020ea8e806d812a01b403780910b5a024400c809b013e020c64b878b0155020e04f8019013601b415b87a70dde02c4a4082cb03e2048c06c835f010502c604f802f0136024400c8b970f16555a04fc5a90121026e5498aa700da006c44b409180da006c68388971935021600c835b193621541c4408380da006400a8df10f5251c4b0c87a7024607c438180e72aa5) (q (ReplayFast.packedGroup 6 0x476a05ec197039d023618b800880c3003c004c0610012006c04640b5820e4c7a051c5c10f210026030800909a1028608092552279015e02b80ed020a417a02bc11f20c50136170861f04c5006e00d84c500c100e68de92c709aa4b0a018cfe322b603b48a8401b898a143c00d941301ca00e200dc4c5003612a4004850f05fe073c8ec91db0212040c0189187203900c617f81cf23bd009e84384d52119006e262801b2d3e006c0189413004e00e2018c0a1026a00c401780270b5a015c02640a1803600bc287814080371314013801a81130224051407388ae1c3a02fd14300be44ec89e80ed020a3f6c208913e80bf033489e405580ca1882022d09110ce405a012c02523f248140769026804b009408081052055009681180ef23f9005626480728027004c007801309920acc0098015008a189c012802f019e01541e1405ba0da03b49494055aafa11ba00ac0130cc2542c009804509920ee402f84c5003200bc02d8055003e117409187b7043202d40c280a1002a26944d489b7133a561c1c44015818e005405e40a1a00203b405040bd938a26fc42289ca802b0b8402386f90dfa1bbc39a8f8b2b821e445224013824a02f400a8045002600e2092c3b700c1048e2c285cf1439033e20488050161011609180cf076e011401c41238cc213140078125024611740178411024e04dc09d8b4f176204e45c583692b0202640ab83270f7d04ee31182e1027601246ef836904c615bcaff413b813204ec68d89b9196104ee0ab813b1a1a0da4193867e8277055c1708319109e21b209bc0fd1c1e38045d58d1509f60b840ab96ec824f00a407e83190fb6049c6908129937232da093c1271a1e04e4abf8157147e45f4712854e824f13ec18c86970f1e51ea092d51d0246049409384c5001e04a45f18c3918361b8c5e6412980520492093c00f005230aa092c1232a3a30b461e8661098a03f427d845d17ca14843b7877925ae1c7442384bd0709048e2648009019f033c0148014823f0404942411d899a198c086c4cd0496190a035c3ed00d504261ec806a820b0f7c035410387ba01aa080c3e100d503d61f3806a80ef01dc03540ef87d601aa076c3e300d5035e1f2806a819b0f6c03540c387d201aa04cc3cb00d501761c9805c811b003c07740878aee01aa034c9930185018e06b8068809b00c42d685a9009a011400a4057811a015c07688d300c501ee03d808721ca09cc8794087810e16ca04ac3a500d5023e04c806a810b1df425684ca80f7484486c8275243101ce004806080df1894066406d88c601aa030c0310b520052022c50f01c900c6018804501ca143c022c101011e00c403d804500c20d9c03680f5010901b600c804500f601841b3803100e61a1403684c3004e025403741018b5e005204ac07b008a0254396407380320c74039822100c103d6081831c802b005408240ed802a0c12067c015081502f600a8206814b00542524095802a3822047c0151b3d023600a899a810b005452a407b802a348a039c0151b8d01be00a8c3e80db00546f24063802a2aba030c0151971015e00a8a9a809b00545384045802a386a018c01502e2143c0184039802a53aa018c015197200bc00a838914aa167c00c40298b1e01aa00dc171002b0114018803908fa096c018806f003601840e791e3002a00c403081cf007211f4037801b00d618d40768099240a461c7ee401580c200543b38029008a00c401c847d0772108c0e7806b104645ec20394c280530114018803908fa01bc017811f0772023c47e81cf003618d42b5862f046247344d78eef2382434c04a84cf0ce2056c8e993972dd100560228031007211f41dc8061039e015c02687af0e8201bc00d80152382018c22e802921a6148c1428afe80c70114018803908fa01ac27480150866515c4114061806200e423e804509d20054332847302ee0114018803908fa00bc08f817d042a54ca01cc06100de006c01780150062011401c895880c301bc0318015006200bc250806d005e018c00a8acd05e6078c030824d10e218c409b406d80c601140368e1f10e101b600a8ad280c707c400a804500de006c031807b010a4c8c0d580cf00e601b2042c06f056e1e9c377801b03e2011431a8561010a0bec16f80391d9e133a042c06300d901ee031806f056e1e9c37781f102460c04036c01506ad018e037804527ee5a7c01886350b760edc07785d900d623f4318815b039e0cf404c40158062018c23e820b03e200bc00a406380de18d414880f4806746c495084d5253500c601980450c6a01b4018835b015a01ec8668299048a090c08e806280f700cc036807b023a044a03dc06d028601140938e2500f609bc24f808480f701140378033024e0ee41d8808d11fa01ec03680ad0062050c11682bd068214e41b2406d828600cc022812707620ee4037810d11fa01b413686a504d64eac0f680dd2db20d0476780bc80db0114019812700f6130c03683b101ba28c4275826102fa14640a3406d808a01bc019812707720ec408688fd020201ec0a186d9056e1e9c377805708e604a4a4082cb03e2048c09d88d9024a01b40528aab02122c2a092c07b024e01bc00d8649135a0fea052c04500f6040403782b70986015c36c8033024e0ec408687a50a7a15440528125003104ee3328229046607bc2fd817d2d0a) (ReplayFast.packedGroup 6 0x7c1368019271a009c4108125020a0032013c01102760de40178177069a483c02f402380220014003853701b2090497e858500463e12006c37900f6210494440078022001429b801500c2056400385b5077e02ac05680e11409001e008806102760564006800700a10036008815f000a005403083bf005e0f5429885370276009c00681b92602037432480b12a65009e002801500c21e549c6400d8022001400a8061027614dc1df8fb7005e0f54298852b02b2009c324800d02f9009e04d81b9000f1d9c4024005800a006c0308007005e0f54ad78011003601841df968902b2458c4c14007800e4bb4a7480d8800f00449798159000e13b400c8533033a1c3c0bf8038800f4fc4008802f000a4bcc0ac80072b5e00d4013819b1462020a013c02f000e4bcca998026806b004409d8037006a008c3dd815d00d208f4aa340278022006401c804f049222540dc400780364bcca489533003202f4a1b8038800b004400287b7099613ac979813b00c2145c00386950db6582c00c837f02f64e340138041258e03b495e4007899601e406c80f702ea0212002c011099613ac979815902be001c01d80ad009e01e404f8005019500ee008813b005e10dc3bb95330fee03148c383fb0cd203342f6400780224bcc28b813b02a2056426584eb02c600bc030815f09525b64058849f0772027cad7806f015600fc05f803b03360064090953302e23e8c2e780130066001c4204079809e036202bc003092e1d4c358816b00ae03d48a6405f94f62b5c5648ac7031a028a02bc00301de05aa028c0f1013e1f12021c0110276154c0388011027600bc2d485af012e02342db845d0712301c1488c2f0b8a148c60f87710036029c0a34011824e004404081728083009c08080ef25724b0426a91b8805700e400c401180c2010c00884cb00560044017805100be015c2be94370081015e03e81cf014203940b985db0bee0b74b6a839f26b2015c0c0405f8022073c275815100361e1401787b701ca05cc27f85f70032024c41b80c900f2450427b82d080a3014402f841123b6476406691e280bf01f48ed810523c5014601791670afa476406791e2805700ac02f809900a230e4014927e80bf004401580e502e6229c2f981611bbe00a42d8917f23c6074457840518132055c8bc402b805602ec0178c3d1c1e2edc170812901fa006c6e280652ba500ae0158049008705840b9402b97d602ec008802f1a42344c5ab8d1b05c214fc03f8018802f02b40738112802301440488017005e00540158145002201e455c81ca802f0054017802b00be053c3f180910282010c00b80a9005602ba021c04f005e1a4411d823f00860a5441540afa4d22ae40e591da81530cd404c85752bfa012202fc02f002a00ac0a2805e812300bc00a802b028a017c02ec7e3029e0da4057812b01fd00ae01580a9012214dc2938141002a00bc8b3811523c601740888019018e201a054c051028200ac3ed801502da00bc054815b0bea02dc99191672bb6085c0b440a9805614dc020402b815200ac208935900fa2ae4934810524e102a60a08051009e139c00a802f00564d6434a80d101f206ec1ad88410676097c06a826880a300540a0811c8057099400a814102da0de405489b1021a007c015805100fa042419d817724e501460a0801502da043411f83790a6e173c028869723ad02a61bc804f09ce005401780a90a6e03ec0dd92fb1e320d6c010818523ad02a60a0816d01521df4a1b80d30a324422054c04f0e8a02a2084d267021249a2054c04f03065c0c027818325fa0084054807d06f2013c00a802f030e499c87b9139243a107c0c6ca63025e2b1a0c3c04f030b2104136804283070de40a0816d2212475ca00841501b50606939935920b5054655c81d28237054449f8b5681ab03542da40db8236036c605417b89e6140c00741798286288206ac20101a905de1ce8065109d049609292b280130a7c0044175891200220b9d36f001105c6a1d8008812f025c004416d8cc600220b3c63f00110586314800882bf189c004415b8c8600220acc6410011040e2ac8102800700c403e82412266091c89781d702b244dc150915b009e000c98c876b22a1056603e8249006105560a18a1e82a751542914151928e584a0a6c0ff06d22c7a0a5c143134d0396330800881771f04004407d80fa039482f407da3be03dc9ac927724fa0334942406f9cf60022007c0091a2619840078e052a1600bc7058c3102721504170807d0036375c05d806f0293120c00c407d813a019404e813900fa55120a3cc150012003c13e41438012050c09a80612a3a30420a1c135001203fc0a1957f001e370a0a1c009001e21f20a0c4c7001104ee1a38008826b04d409bc02f024e03fc5c38c170fc614bc6434135805e03fc09385a9071230549e29446824f5474004412381ea0072075c2e305c22f52022c0652a89009e02280eb020a009a075c0eb2101035606a958281d741f426a900e81d303a41cd407d80fa04e2048c057024500e601c809101d604940618027804e404a092d2af09aa46ca075c0ef01ae03aa048c09101de035c83c4091a11a030c9594039808a208407a8038807700ec4c980910b0d048e82d80e580ae039493f411f81de1baa00ec12f0039040e2ab934281cb03bc93e40cf819a030c82d40c781da))) (q (ReplayFast.packedGroup 6 0xb84450802b009100460c48029000a00445278017801613b400b402b801603fc01d95448053002c07f8001001a314c09382e31a422f9434b861f025e57ac44c830b03d21bb44a986f70da20c849e0896104550086a7b818a8023003c00885a919bd00462d7800f9a3603940008d15000a22f40078a4f002213944fd817d00c62392008c00b1a1a003c52780ff00023454006812f000a029c3b88011028a148c00e80ef225900460298018801f336c68b4001801a0084170800100220154005853f05c2003c2d8802915ca0064060807f0139004600080210056002c07f85b1024e00446d48ae50282023404e845d073a05ba015c0010042003400ac12f05c20112007c00b002203fa000c00b0042018400080ff0022370a000c00d00420b84030812f005a00046ef8141001e551405387710029000600680a700c20004093802a805b188c170847f02ae0264567813e8043002c0938061004230e40068c110002029c015c7bd109e3c7a010c00b024e051c0068065024e04bc9e587530dea0b2c0218bd480230004aff400d824e0044030802d0066003409c811b02de11742d8808d14e500460308a6f00560044006813900c2023400c845d00a613dc01093508057002c0068139024e2e1c58f814d0c3e00c4af340118016003409c814b039e0514008912d004e030c06b8152804f12749ce8373023d0046005814b001a04e40938061243e1f8c0a7812b00ba16c430f8989011a025c22e85b70572148a006c00b004e00340308011077e008412c8145224a002c030800d006e21e2013c00b00c200441df80e500550046005800d028a049c019817d08e627ec2db802300061f8caff814e801b002c093806101ca00447be817d08e627eca5480270046046c1bc83fd001a02c433981c900490046005806100420efc01b812702360de49478039002248f4944857108922eaa01cc00b00c200840938379077e046c00291e6806f03040058141024e052c01b8b2d172604644db40378522050403088ff0016049c0a095e30522052c0308021012e16dc98f874b25ae046c32e403590c60232019d527001603fc01a813900c22d3c019809716ae16dc2e280490076006427b9350806b002c0938b1901fe2d5c0a0829100922d1405a874b0dee0d8c597403388ba0232014c00b026d008600580e88037002c94783d52289005609185228027030c896400b824e006c1bc800b0a36004c00a92f30a2e0084014803189ee0062010c0130016146c00d92f30a2e00541bc8021005213cc00c4029806e4a4c9508695019a4a32010c00b002600bc00d8015000a012407e8c2119262e4c1c182e90c46098c29787170e36598c10e812d0e061d0400c834f0a3e212cb304015802a018442740158036004c002800b0a36005406d833b0d2e00a40e780e51f3e02ac01040158026001434b800b0a36006c209801525e6058c2a684a90d2a00a4036803d00610056209800b0a36004c002801b067601b404a87b72551004e005801508ba006c0098049054e05ba009c0150026104400c8035001613cc8fd9207019a47ca009c035002a006c0058379011e12a40098923003238ec2048033054e13cc903403780b64a8201ac01b0016146c7168015804a039400a402b81b2005601185da8017002c00a82d08017006c0158049002a002c6eb402b805600541bc801b006a0064289817b251a4a840669292806b006c0098e2d254205ec00c402b802a083c00a802b2c3a0de400780190c3a120c0bd8f3b25424a7432f81050e921efa015c4f12c3a00ac6898be102ae39e2015c4f1001e187408b400b8016025c2db95ff00c2006c0218c1a801700540058061003621d400a85a90017006c60f8dd506d21e64ad08018800f041cae940018b6e025c030812700e200bc2e18035005615d400580010a7e0b8430d85b7006e196418d80390f361d5c25d8049003600ec00380fe807300e407f847f009200ec0034039803605240244037806a000401b82e10df200e401d801b01fe0b84ae94037806a002c2db80370cf61f0c52180ff00360054024947b012e2aa201bc035006d00ee00d806501fd00de17086ef269200dc00d80399eee012201bc12f01fd00d601585750ade00041b493392cb60e0c38b87190dde1ccc97893490aba0594035402b8056002c00082e10b6e00d407f8065000f0be404b80072a8900d600080290a7e0b8430d801b009202642bd877f0cf6011a005c5b1000316e400080611a2d000603083690e02000405985b900ea32b2000c5b70002018404b8aaa80030b842df861b06d200d40338001001602e4763917d0df607e438c86cd2dae0e0201ac36905c216f42df861b26724c84b2d8573043615bc2ba872d038a0e0c38b87190dde1e6c39982fd25e2042c02581f90d9204cc09e8077071a01aa015c369009900461788010804f059c008402384920042010c5b11081007e3878804800f04bc52f40038006001c08280ef1fbd001e00f8fe6800b00140e78259002a01840038695010e0014aaa401f82024552003c00504b24c1c06c4005800e001429b808c801b007c00680d701ea41ba006d06b01864a7a003c011000a14ac29b80070276008c402800d0056066c04d401fa5164194077928e801b004409d8023000a001c29b81410a560054030804f0492091c97e84310042) (q (ReplayFast.packedGroup 4 0xaa000c0150002004c00e800f024e0094aff85b7012e16c40114015824e00340078001002a00c40458c3280630054021800f002a022c0064015801a000470780151879002e00580f280130394004402d80160272015c00b1b7d00a6005952e804b002c609402380162b7a00ec00b1b7900660058c108027002c6e2401180163722003c00b1b85000e005800700060efc00681450022050c098806502064532008c0070006003c0938011001a04bc2d789bf288e2862008c00b0269001e0058003001a05540088a11000e0b8409389c68023002c0a2921f00060554008800b028a487c0018155077e00344fc91250bce096402b40118016000400681070b42007400280128007002c00c8011000628f40008a47000a00340aa921f028a007489680c3004d000e005801108e627ec011921f00050066093800b002205540068131004a00a40068131185630e44198018804b002c000801102aa11cc0158c33000a0092015c00d026200a613b80188023004401481cf001600040bc800d066a0514081912c805300440058473000227ec0118335000705140014011800a0044239802593f6008c0124011801604d4002800d00ca00442d48059001629049e28026802316a4005800d278a0514896400f801e0044006800b01fe049c21285a917ce) (ReplayFast.packedGroup 3 0x178061001a003c0038009000204bcaf488a3021d0006001835b00020014093809705b2005c2e385c900e6201405b80df0112077a004c001000e000c00680650012025c2e385c901be07c4aeb4009801e00440038065001a049c00480130b622104097800b004e006a009c12700ca050400981f3025e511ca1685a908fe307a009c12700ca04bc01094470de6038c0524011800e0034032812701d6574a003c0010006004c00385a90021004e0078013002a00b4014803506d2010a00ac1270052025c14880b70b8e007a009c00f024e0064aff85b7012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39034 : (runProg 6 (evenMask 217) (s39034,get4 s39034 0) p39034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h96 h99 h100 h108 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s39034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4200 u93 93),(R Z6764 u16 16),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R Z4995 u100 100),(R (R Z7477 u16 16) u116 116),(R u84 Z894 84)⟩,⟨Z1894,(R Z5456 u109 109),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z5838,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4383 u93 93),(R Z6866 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1089 54),(R Z5214 u109 109),(R (R Z7753 u28 28) u99 99),(R u54 Z1089 54)⟩,⟨(R u57 Z2089 57),(R Z5545 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6120,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z370 71),Z4535,(R (R Z6999 u28 28) u116 116),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5293,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R (R Z5625 u96 96) u109 109),Z2412,Z2412⟩,⟨Z3589,(R Z6364 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z625,(R (R Z4719 u117 117) u127 127),Z7262,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5377,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5723,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3793,Z6592,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4254,(R Z6785 u16 16),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5016,(R Z7568 u28 28),(R Z940 u20 20)⟩,⟨(R u54 Z1940 54),(R Z5480 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3032 57),Z5960,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z271,(R Z4413 u93 93),Z6890,Z271⟩,⟨(R u7 Z1135 7),(R Z5236 u96 96),(R Z7794 u116 116),(R u7 Z1135 7)⟩,⟨(R u108 Z2166 108),(R Z5566 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3422,(R Z6176 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z436,(R Z4592 u109 109),(R (R Z7072 u16 16) u28 28),Z436⟩,⟨(R Z1364 u28 28),Z5318,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z5646 u96 96) u127 127),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3621,Z6426,Z3621,Z3621⟩⟩,⟨⟨Z684,(R Z4939 u96 96),Z7323,Z684⟩,⟨Z1714,Z5397,Z1714,Z1714⟩,⟨(R u54 Z2726 54),(R (R Z5749 u117 117) u127 127),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3841,(R Z6650 u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4292,Z6813,(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R Z5038 u117 117),Z7599,(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3116 108),Z6008,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4452 u96 96),Z6923,(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z5254 u100 100) u117 117),(R (R Z7830 u99 99) u116 116),(R u71 Z1172 71)⟩,⟨(R Z2241 u99 99),(R (R Z5588 u96 96) u100 100),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3452,Z6244,Z3452,Z3452⟩⟩,⟨⟨(R Z487 u76 76),(R Z4631 u109 109),(R Z7134 u28 28),(R Z487 u76 76)⟩,⟨Z1393,(R (R Z5339 u93 93) u127 127),Z1393,Z1393⟩,⟨(R u57 Z2512 57),(R Z5673 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,Z6476,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),Z4956,(R (R Z7409 u16 16) u116 116),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),(R (R Z5419 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2848 u56 56),Z5777,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3885,Z6714,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4331,(R Z6845 u28 28),(R u65 Z71 65)⟩,⟨Z1044,(R Z5196 u100 100),(R Z7672 u99 99),Z1044⟩,⟨Z2035,(R (R Z5525 u93 93) u100 100),Z2035,Z2035⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6058,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z334,(R (R Z4484 u100 100) u109 109),(R Z6972 u28 28),Z334⟩,⟨(R u57 Z1239 57),(R Z5273 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u61 61),(R Z5606 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,(R Z6316 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R Z543 u76 76),Z4675,Z7179,(R Z543 u76 76)⟩,⟨Z1554,(R Z5356 u100 100),Z1554,Z1554⟩,⟨Z2596,(R (R Z5697 u100 100) u127 127),Z2596,Z2596⟩,⟨Z3737,(R (R Z6542 u28 28) u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),(R Z4977 u93 93),(R (R Z7450 u16 16) u28 28),(R u65 Z845 65)⟩,⟨Z1825,(R Z5436 u96 96),Z1825,Z1825⟩,⟨(R u57 Z2941 57),(R Z5807 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4099,Z6742,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4207 u100 100),(R Z6769 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5000 u100 100),(R Z7491 u28 28),(R u84 Z902 84)⟩,⟨(R Z1919 u109 109),Z5462,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5848 u117 117),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4391 u93 93) u109 109),Z6871,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5221 u127 127),(R Z7769 u99 99),Z1105⟩,⟨(R u121 Z2117 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z6130 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z4550 u127 127),(R Z7007 u116 116),(R u1 Z392 1)⟩,⟨Z1326,Z5301,Z1326,Z1326⟩,⟨Z2423,(R (R Z5630 u96 96) u109 109),Z2423,Z2423⟩,⟨Z3595,Z6380,Z3595,Z3595⟩⟩,⟨⟨Z652,Z4921,(R Z7275 u99 99),Z652⟩,⟨(R u1 Z1663 1),(R Z5382 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5730 u109 109),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3805,(R Z6604 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4266 u100 100),(R Z6790 u16 16),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R Z5021 u109 109),(R Z7578 u28 28),(R u84 Z945 84)⟩,⟨Z1957,(R (R Z5487 u109 109) u127 127),Z1957,Z1957⟩,⟨(R u121 Z3047 121),Z5976,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z290,(R (R Z4418 u93 93) u127 127),(R Z6894 u99 99),Z290⟩,⟨(R u7 Z1143 7),(R Z5240 u96 96),(R Z7798 u99 99),(R u7 Z1143 7)⟩,⟨(R u108 Z2177 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3428,(R Z6194 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z452 12),Z4598,(R Z7076 u16 16),(R u12 Z452 12)⟩,⟨Z1370,Z5322,Z1370,Z1370⟩,⟨(R u108 Z2486 108),(R Z5653 u100 100),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3644,Z6440,Z3644,Z3644⟩⟩,⟨⟨Z690,Z4943,(R Z7357 u28 28),Z690⟩,⟨Z1729,(R Z5402 u127 127),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5760 u127 127),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3860,(R Z6668 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4300 u117 117),(R Z6822 u99 99),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R Z5043 u117 117),(R Z7621 u116 116),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),(R (R Z5511 u93 93) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3199 126),(R Z6024 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4463 u96 96),(R Z6934 u16 16),(R u7 Z316 7)⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨(R u108 Z2280 108),(R (R Z5592 u96 96) u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3488,Z6260,Z3488,Z3488⟩⟩,⟨⟨Z491,(R Z4644 u109 109),Z7146,Z491⟩,⟨(R u84 Z1435 84),(R Z5343 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2541 121),(R Z5678 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z6496 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z799,Z4961,(R Z7415 u16 16),Z799⟩,⟨Z1767,(R (R Z5423 u93 93) u109 109),Z1767,Z1767⟩,⟨(R u120 Z2858 120),(R (R Z5785 u117 117) u127 127),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4055,Z6722,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4352,Z6850,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5201,(R (R Z7734 u28 28) u99 99),(R Z1072 u117 117)⟩,⟨(R Z2053 u56 56),(R (R Z5530 u93 93) u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,(R Z6076 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4497 u100 100) u117 117),Z6979,(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z5279,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),(R Z5610 u96 96),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R Z6332 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),(R Z4691 u127 127),(R (R Z7195 u16 16) u99 99),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44)⟩,⟨Z1560,(R Z5361 u100 100),Z1560,Z1560⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z5703 u100 100) u117 117),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3754,(R Z6550 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z853 65),(R Z4981 u96 96),(R (R Z7454 u16 16) u99 99),(R u65 Z853 65)⟩,⟨Z1834,(R Z5441 u96 96),Z1834,Z1834⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5817 u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4107 u117 117),Z6747,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4224 u109 109),Z6773,(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z5006,(R Z7505 u99 99),(R u84 Z906 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5467,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3018,(R Z5858 u117 117),Z3018,Z3018⟩⟩,⟨⟨Z247,(R Z4399 u93 93),(R Z6881 u116 116),Z247⟩,⟨Z1119,(R Z5225 u93 93),(R Z7777 u99 99),Z1119⟩,⟨Z2136,(R Z5557 u93 93),Z2136,Z2136⟩,⟨Z3378,(R Z6144 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R Z4558 u109 109),Z7026,(R u65 Z418 65)⟩,⟨Z1337,(R Z5308 u117 117),Z1337,Z1337⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5636 u96 96),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3611,Z6404,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4926,(R Z7295 u16 16),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1680,Z5388,Z1680,Z1680⟩,⟨Z2674,Z5738,Z2674,Z2674⟩,⟨Z3821,Z6628,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4276,(R Z6799 u99 99),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z5027,(R (R Z7590 u28 28) u99 99),(R u84 Z952 84)⟩,⟨(R Z1973 u118 118),(R Z5493 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3060 121),Z5988,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z295,(R Z4431 u96 96),(R Z6899 u116 116),Z295⟩,⟨(R u7 Z1149 7),(R (R Z5246 u96 96) u127 127),(R Z7806 u116 116),(R u7 Z1149 7)⟩,⟨Z2207,(R (R Z5576 u93 93) u127 127),Z2207,Z2207⟩,⟨Z3439,Z6212,Z3439,Z3439⟩⟩,⟨⟨Z459,Z4614,(R Z7097 u28 28),Z459⟩,⟨Z1376,(R (R Z5328 u93 93) u100 100),Z1376,Z1376⟩,⟨(R u108 Z2493 108),(R Z5661 u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3651,Z6448,Z3651,Z3651⟩⟩,⟨⟨Z699,Z4947,(R Z7368 u116 116),Z699⟩,⟨Z1743,(R Z5407 u127 127),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z5767 u109 109) u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3864,(R Z6684 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u127 127),Z6830,(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5049,(R Z7636 u99 99),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2012 71),(R (R Z5515 u93 93) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3205 126),Z6036,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4468 u96 96) u127 127),(R Z6940 u16 16),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),Z5263,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3500,Z6276,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4648 u109 109) u127 127),(R Z7153 u99 99),(R u12 Z497 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5347 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R (R Z5682 u100 100) u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,Z6512,Z3713,Z3713⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4966 u93 93) u96 96),(R (R Z7434 u16 16) u28 28),(R (R Z808 u79 79) u96 96)⟩,⟨Z1788,(R (R Z5427 u93 93) u117 117),Z1788,Z1788⟩,⟨(R u120 Z2924 120),(R (R Z5795 u109 109) u127 127),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨(R Z4068 u93 93),(R Z6729 u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4366 u127 127),Z6855,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5206,(R (R Z7739 u28 28) u116 116),Z1076⟩,⟨(R u120 Z2064 120),(R Z5535 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3325,(R Z6094 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z362 71),(R Z4508 u100 100),Z6983,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5284 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R Z5615 u96 96),Z2401,Z2401⟩,⟨Z3566,(R Z6348 u16 16),Z3566,Z3566⟩⟩,⟨⟨Z603,Z4703,(R (R Z7200 u16 16) u116 116),Z603⟩,⟨Z1568,(R Z5365 u109 109),Z1568,Z1568⟩,⟨Z2623,Z5712,Z2623,Z2623⟩,⟨Z3759,(R (R Z6564 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z864,(R Z4985 u96 96),(R Z7463 u16 16),Z864⟩,⟨Z1873,(R (R Z5446 u100 100) u109 109),Z1873,Z1873⟩,⟨(R u121 Z2953 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4119 u127 127),(R Z6754 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),(R Z6780 u16 16),(R u1 Z18 1)⟩,⟨Z917,(R Z5011 u127 127),(R Z7515 u99 99),Z917⟩,⟨Z1928,(R Z5473 u109 109),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z5868 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,(R Z4404 u93 93),(R Z6886 u16 16),Z267⟩,⟨(R Z1127 u118 118),(R (R Z5231 u93 93) u117 117),Z7782,(R Z1127 u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5561 u93 93) u109 109),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3385,(R Z6162 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R Z4575 u117 117),(R Z7068 u16 16),(R u65 Z427 65)⟩,⟨Z1341,(R Z5314 u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5641 u96 96),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3616,Z6416,Z3616,Z3616⟩⟩,⟨⟨Z680,(R Z4933 u117 117),(R Z7301 u16 16),Z680⟩,⟨(R u65 Z1703 65),(R Z5392 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5743 u117 117),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3833,(R Z6642 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u109 109),(R Z6808 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R Z5034 u109 109),(R (R Z7595 u28 28) u116 116),(R u84 Z998 84)⟩,⟨Z1977,(R Z5498 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z5998,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4439 u96 96) u109 109),Z6911,(R u7 Z303 7)⟩,⟨(R u71 Z1165 71),(R (R Z5250 u100 100) u109 109),(R (R Z7821 u99 99) u116 116),(R u71 Z1165 71)⟩,⟨(R Z2214 u44 44),(R (R Z5582 u93 93) u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3446,(R Z6228 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z483,(R Z4623 u109 109),(R Z7128 u28 28),Z483⟩,⟨Z1389,(R Z5334 u93 93),Z1389,Z1389⟩,⟨(R u108 Z2499 108),(R (R Z5668 u100 100) u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3663,Z6460,Z3663,Z3663⟩⟩,⟨⟨Z703,(R Z4952 u93 93),(R (R Z7381 u99 99) u116 116),Z703⟩,⟨Z1756,(R Z5413 u117 117),Z1756,Z1756⟩,⟨Z2836,Z5772,Z2836,Z2836⟩,⟨Z3880,Z6708,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4316 u93 93),(R Z6840 u28 28),(R u65 Z67 65)⟩,⟨Z1025,(R Z5056 u127 127),Z7654,Z1025⟩,⟨(R u71 Z2023 71),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z6048,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z328 71),(R Z4476 u100 100),(R Z6952 u99 99),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5269 u109 109),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5601 u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,(R Z6296 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z519,Z4666,(R Z7161 u116 116),Z519⟩,⟨(R u126 Z1545 126),(R Z5352 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u54 Z2573 54),(R (R Z5689 u100 100) u117 117),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3719,(R Z6528 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4971 u93 93) u109 109),(R (R Z7445 u16 16) u28 28),(R u1 Z817 1)⟩,⟨Z1819,(R Z5432 u96 96),Z1819,Z1819⟩,⟨(R u120 (R Z2928 u118 118) 120),Z5802,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨(R Z4076 u100 100),Z6735,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4372 u93 93) u96 96),Z6860,(R Z164 u20 20)⟩,⟨Z1082,(R Z5210 u100 100),(R (R Z7746 u28 28) u116 116),Z1082⟩,⟨(R u120 Z2076 120),(R Z5540 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3337,Z6108,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z366 71),Z4518,(R Z6993 u28 28),(R u71 Z366 71)⟩,⟨Z1288,(R (R Z5288 u109 109) u117 117),Z1288,Z1288⟩,⟨Z2405,(R Z5620 u96 96),Z2405,Z2405⟩,⟨Z3574,Z6356,Z3574,Z3574⟩⟩,⟨⟨Z618,(R Z4708 u127 127),(R (R Z7250 u28 28) u99 99),Z618⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5372 u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2635,(R Z5717 u109 109),Z2635,Z2635⟩,⟨Z3764,(R Z6574 u99 99),Z3764,Z3764⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4990 u96 96) u127 127),(R (R Z7469 u16 16) u99 99),(R Z887 u20 20)⟩,⟨Z1882,(R Z5452 u100 100),Z1882,Z1882⟩,⟨(R u121 Z2957 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4195,Z6758,Z4195,Z4195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4203 u96 96),Z6766,(R u1 Z4 1)⟩,⟨Z897,(R Z4996 u100 100),(R Z7480 u16 16),Z897⟩,⟨Z1895,Z5458,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z5841,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4387 u93 93),(R (R Z6867 u99 99) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1092 54),Z5216,(R Z7754 u28 28),(R u54 Z1092 54)⟩,⟨(R u57 Z2095 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z6124,Z3353,Z3353⟩⟩,⟨⟨Z386,(R Z4540 u117 117),Z7003,Z386⟩,⟨Z1319,(R Z5294 u117 117),Z1319,Z1319⟩,⟨Z2413,(R (R Z5626 u96 96) u109 109),Z2413,Z2413⟩,⟨Z3591,Z6368,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4720 u117 117) u127 127),(R Z7270 u116 116),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5378 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z5724 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3795,(R Z6594 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4256,(R (R Z6786 u16 16) u99 99),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z5017 u117 117),Z7569,(R Z941 u20 20)⟩,⟨Z1951,(R Z5481 u109 109),Z1951,Z1951⟩,⟨(R u57 Z3033 57),Z5964,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,(R Z4414 u93 93),(R Z6891 u28 28),Z287⟩,⟨(R u7 Z1137 7),(R Z5237 u96 96),Z7795,(R u7 Z1137 7)⟩,⟨Z2171,(R Z5567 u93 93),Z2171,Z2171⟩,⟨Z3424,Z6184,Z3424,Z3424⟩⟩,⟨⟨Z440,Z4594,(R Z7073 u16 16),Z440⟩,⟨(R Z1365 u28 28),(R Z5319 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z5648 u96 96) u117 117),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3635,Z6428,Z3635,Z3635⟩⟩,⟨⟨Z686,(R Z4940 u100 100),(R Z7353 u28 28),Z686⟩,⟨Z1723,Z5398,Z1723,Z1723⟩,⟨(R u54 Z2729 54),(R Z5752 u127 127),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3854,(R Z6652 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4294,(R Z6816 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5040,Z7602,(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),(R Z5508 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u116 116),Z6012,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4455 u96 96) u117 117),Z6926,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5256 u100 100),(R Z7835 u116 116),(R u71 Z1174 71)⟩,⟨(R u108 Z2269 108),(R (R Z5589 u96 96) u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3454,Z6248,Z3454,Z3454⟩⟩,⟨⟨(R Z488 u76 76),(R Z4632 u109 109),(R (R Z7135 u28 28) u116 116),(R Z488 u76 76)⟩,⟨(R u84 Z1422 84),(R (R Z5340 u96 96) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2518 57),(R Z5674 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z6484,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R Z4958 u109 109),(R Z7411 u16 16),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),(R Z5420 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2849 u56 56),(R Z5778 u127 127),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3886,Z6715,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,Z4334,(R (R Z6846 u28 28) u116 116),Z88⟩,⟨Z1046,Z5197,(R Z7688 u28 28),Z1046⟩,⟨Z2041,(R (R Z5526 u93 93) u100 100),Z2041,Z2041⟩,⟨(R u126 Z3302 126),Z6060,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4486 u100 100),Z6973,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),(R (R Z5607 u96 96) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R Z6318 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4676,Z7185,(R (R Z544 u76 76) u79 79)⟩,⟨Z1555,(R Z5357 u100 100),Z1555,Z1555⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z5698 u100 100) u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3739,(R (R Z6544 u28 28) u99 99),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4978 u93 93) u127 127),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u65 Z847 65)⟩,⟨Z1828,(R Z5437 u96 96),Z1828,Z1828⟩,⟨(R u57 Z2945 57),(R Z5810 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4100,Z6743,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4208 u100 100),Z6770,(R u1 Z10 1)⟩,⟨(R u84 Z903 84),(R (R Z5001 u100 100) u127 127),Z7492,(R u84 Z903 84)⟩,⟨(R Z1920 u117 117),(R Z5463 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z5849 u117 117) u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4392 u93 93) u109 109),(R Z6872 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5222 u93 93) u96 96),Z7771,Z1108⟩,⟨(R u121 Z2119 121),(R Z5552 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z6132 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z396 1),(R Z4551 u127 127),(R Z7016 u99 99),(R u1 Z396 1)⟩,⟨Z1328,(R Z5302 u127 127),Z1328,Z1328⟩,⟨Z2425,(R (R (R Z5631 u96 96) u109 109) u127 127),Z2425,Z2425⟩,⟨Z3596,Z6392,Z3596,Z3596⟩⟩,⟨⟨Z657,Z4922,(R (R Z7276 u99 99) u116 116),Z657⟩,⟨(R u1 Z1666 1),Z5384,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u99 99),(R (R Z5731 u109 109) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3806,Z6612,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4268 u100 100),(R (R Z6791 u16 16) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),Z5023,Z7587,(R u84 Z947 84)⟩,⟨Z1961,Z5488,Z1961,Z1961⟩,⟨(R u121 Z3048 121),Z5978,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z292,(R (R Z4419 u93 93) u127 127),Z6895,Z292⟩,⟨(R u7 Z1145 7),(R Z5241 u96 96),(R Z7800 u99 99),(R u7 Z1145 7)⟩,⟨Z2180,(R Z5572 u93 93),Z2180,Z2180⟩,⟨Z3433,(R Z6196 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z453 12),Z4602,(R Z7079 u16 16),(R u12 Z453 12)⟩,⟨Z1372,(R Z5323 u117 117),Z1372,Z1372⟩,⟨(R u108 Z2487 108),(R Z5657 u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3645,(R Z6442 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z691,(R Z4944 u109 109),(R Z7363 u99 99),Z691⟩,⟨Z1734,Z5403,Z1734,Z1734⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5761 u109 109),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3861,Z6672,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4306,Z6823,(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z5045,Z7622,(R u84 Z1017 84)⟩,⟨(R u7 Z1996 7),(R (R Z5512 u93 93) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z6028,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4464 u96 96),(R (R Z6936 u16 16) u28 28),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R Z5260 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5593 u96 96) u100 100),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3489,Z6264,Z3489,Z3489⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4645 u109 109) u127 127),Z7147,(R Z492 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5344 u96 96) u109 109),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2542 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z6500,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4962 u117 117),(R Z7420 u16 16),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1773,(R Z5424 u93 93),Z1773,Z1773⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5789 u109 109),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4059,(R Z6724 u99 99),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4356 u117 117),Z6851,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5202,(R Z7735 u28 28),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),(R (R (R Z5531 u93 93) u100 100) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3319,Z6080,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4498 u100 100) u117 117),(R Z6980 u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1253 57),Z5280,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2393 126),(R Z5611 u96 96),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3551,(R Z6340 u16 16),Z3551,Z3551⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R Z4695 u117 117),(R Z7196 u16 16),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨Z1562,(R (R Z5362 u100 100) u127 127),Z1562,Z1562⟩,⟨Z2613,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2613,Z2613⟩,⟨Z3756,(R Z6552 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z854 65),(R Z4982 u96 96),(R Z7455 u16 16),(R u65 Z854 65)⟩,⟨Z1837,(R (R Z5442 u96 96) u127 127),Z1837,Z1837⟩,⟨(R u121 Z2949 121),(R Z5818 u109 109),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4108 u117 117),Z6748,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4229,Z6774,(R u1 Z15 1)⟩,⟨Z908,Z5007,(R Z7510 u116 116),Z908⟩,⟨Z1924,Z5468,Z1924,Z1924⟩,⟨(R u57 Z3019 57),(R (R Z5859 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z261,(R Z4400 u93 93),(R Z6883 u116 116),Z261⟩,⟨(R Z1124 u118 118),(R (R Z5227 u93 93) u109 109),(R Z7779 u99 99),(R Z1124 u118 118)⟩,⟨Z2145,(R (R Z5558 u93 93) u127 127),Z2145,Z2145⟩,⟨Z3380,Z6148,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),Z4567,Z7044,(R u65 Z421 65)⟩,⟨Z1338,(R (R Z5309 u117 117) u127 127),Z1338,Z1338⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5637 u96 96) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3613,Z6408,Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4927,(R (R Z7297 u16 16) u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5389 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R Z5739 u117 117),Z2680,Z2680⟩,⟨Z3823,(R Z6632 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4278,Z6800,(R u65 Z31 65)⟩,⟨Z958,(R Z5029 u109 109),(R Z7591 u28 28),Z958⟩,⟨(R Z1974 u118 118),Z5494,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3069 u127 127),(R Z5990 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z296,(R Z4434 u96 96),Z6900,Z296⟩,⟨(R u71 Z1158 71),(R Z5247 u100 100),Z7809,(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),(R (R Z5577 u93 93) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3441,Z6216,Z3441,Z3441⟩⟩,⟨⟨Z472,(R Z4618 u127 127),Z7102,Z472⟩,⟨Z1384,(R Z5330 u93 93),Z1384,Z1384⟩,⟨Z2495,(R (R Z5662 u100 100) u127 127),Z2495,Z2495⟩,⟨Z3654,Z6450,Z3654,Z3654⟩⟩,⟨⟨Z700,(R Z4948 u117 117),Z7372,Z700⟩,⟨Z1744,(R Z5408 u117 117),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5768,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3866,Z6688,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4311 u127 127),(R Z6832 u99 99),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5050 u127 127),(R Z7641 u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2013 71),(R (R Z5516 u93 93) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3206 126),Z6040,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4470 u100 100),(R (R Z6944 u16 16) u116 116),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R Z5264 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2308,(R Z5598 u96 96),Z2308,Z2308⟩,⟨Z3501,Z6284,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z499 12),Z4650,(R Z7155 u99 99),(R u12 Z499 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5348 u96 96) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R (R Z5685 u100 100) u109 109),Z2560,Z2560⟩,⟨Z3715,Z6516,Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z4967 u93 93) u100 100),(R (R Z7442 u16 16) u116 116),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1789,(R Z5429 u93 93),Z1789,Z1789⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z5797,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨(R Z4071 u96 96),Z6731,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R Z4367 u127 127),(R Z6856 u99 99),Z141⟩,⟨Z1077,(R Z5207 u127 127),(R (R Z7741 u28 28) u99 99),Z1077⟩,⟨(R u120 Z2070 120),(R Z5536 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3326,(R Z6096 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4509 u100 100) u127 127),(R Z6985 u99 99),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5285 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R (R Z5616 u96 96) u127 127),Z2402,Z2402⟩,⟨Z3569,Z6350,Z3569,Z3569⟩⟩,⟨⟨Z606,Z4704,(R Z7217 u28 28),Z606⟩,⟨Z1569,Z5367,Z1569,Z1569⟩,⟨Z2626,(R Z5713 u117 117),Z2626,Z2626⟩,⟨Z3760,(R Z6566 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z882,(R Z4986 u96 96),(R Z7465 u16 16),Z882⟩,⟨Z1874,(R Z5448 u100 100),Z1874,Z1874⟩,⟨(R u121 Z2954 121),(R Z5826 u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4120 u127 127),Z6755,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R Z6781 u16 16),(R u65 Z19 65)⟩,⟨Z932,(R Z5013 u109 109),(R Z7520 u116 116),Z932⟩,⟨Z1931,Z5475,Z1931,Z1931⟩,⟨(R u57 Z3029 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z268,(R (R Z4405 u93 93) u117 117),Z6887,Z268⟩,⟨(R Z1128 u118 118),(R Z5233 u93 93),(R Z7785 u116 116),(R Z1128 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,(R Z6164 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u117 117),(R Z7069 u16 16),(R u65 Z428 65)⟩,⟨Z1358,(R Z5315 u100 100),Z1358,Z1358⟩,⟨Z2454,(R (R Z5642 u96 96) u127 127),Z2454,Z2454⟩,⟨Z3618,Z6420,Z3618,Z3618⟩⟩,⟨⟨Z681,Z4935,(R Z7304 u16 16),Z681⟩,⟨(R u65 Z1704 65),(R (R Z5393 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2722 54),Z5745,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3835,(R Z6644 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,(R Z4283 u109 109),Z6809,Z35⟩,⟨(R u84 Z999 84),(R (R Z5035 u109 109) u127 127),(R Z7596 u28 28),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),(R Z5499 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6000,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4443 u96 96),(R Z6917 u16 16),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5251 u100 100),(R Z7822 u99 99),(R u71 Z1167 71)⟩,⟨Z2215,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2215,Z2215⟩,⟨Z3447,Z6232,Z3447,Z3447⟩⟩,⟨⟨Z484,(R Z4627 u109 109),(R Z7129 u28 28),Z484⟩,⟨Z1390,(R Z5335 u93 93),Z1390,Z1390⟩,⟨Z2504,(R Z5670 u100 100),Z2504,Z2504⟩,⟨Z3665,Z6464,Z3665,Z3665⟩⟩,⟨⟨Z704,(R Z4953 u96 96),Z7383,Z704⟩,⟨Z1757,(R (R Z5414 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2839,(R Z5773 u127 127),Z2839,Z2839⟩,⟨Z3881,(R Z6710 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4319 u96 96),(R (R Z6841 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z1032,Z5193,(R Z7658 u116 116),Z1032⟩,⟨(R Z2024 u99 99),(R (R Z5522 u93 93) u100 100),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6052,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4478 u100 100),(R Z6957 u116 116),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),Z5270,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5602 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R Z6300 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z535,(R Z4670 u127 127),(R Z7165 u116 116),Z535⟩,⟨(R u126 Z1546 126),(R Z5353 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,(R (R Z5692 u100 100) u127 127),Z2576,Z2576⟩,⟨Z3722,Z6532,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),(R Z4972 u93 93),(R (R (R Z7446 u16 16) u28 28) u99 99),(R u1 Z823 1)⟩,⟨Z1821,(R Z5433 u96 96),Z1821,Z1821⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z5803 u117 117),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z4080,(R Z6738 u28 28),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4374 u93 93) u100 100),(R Z6861 u116 116),(R u84 Z179 84)⟩,⟨(R u54 Z1083 54),Z5211,(R (R Z7748 u28 28) u99 99),(R u54 Z1083 54)⟩,⟨(R Z2078 u100 100),(R (R Z5541 u93 93) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3339,(R Z6112 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z367 71),(R Z4523 u109 109),(R (R Z6994 u28 28) u99 99),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5290 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R (R Z5621 u96 96) u117 117),Z2407,Z2407⟩,⟨Z3575,Z6358,Z3575,Z3575⟩⟩,⟨⟨Z620,(R Z4715 u117 117),(R Z7252 u28 28),Z620⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5374 u109 109),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2637,Z5719,Z2637,Z2637⟩,⟨Z3776,(R Z6576 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R Z888 u20 20),(R Z4991 u100 100),(R (R Z7471 u16 16) u99 99),(R Z888 u20 20)⟩,⟨Z1885,(R (R Z5453 u100 100) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4196,Z6759,Z4196,Z4196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4205 u100 100),Z6767,(R u1 Z5 1)⟩,⟨Z899,(R Z4997 u100 100),(R (R Z7481 u16 16) u116 116),Z899⟩,⟨Z1897,Z5459,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z5842 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4388 u93 93),(R Z6868 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1095 54),Z5217,(R (R Z7761 u28 28) u116 116),(R u54 Z1095 54)⟩,⟨(R u57 Z2097 57),(R Z5549 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z6126,Z3357,Z3357⟩⟩,⟨⟨Z387,Z4547,Z7004,Z387⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨Z2415,(R (R Z5627 u96 96) u109 109),Z2415,Z2415⟩,⟨Z3593,(R Z6374 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4730 u127 127),(R Z7272 u99 99),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5380,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5726 u109 109),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3799,(R Z6596 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4263 u96 96),(R Z6787 u16 16),(R u65 Z24 65)⟩,⟨(R Z942 u20 20),Z5019,(R Z7571 u99 99),(R Z942 u20 20)⟩,⟨Z1954,(R Z5482 u109 109),Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z5968,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z288,(R Z4415 u93 93),Z6892,Z288⟩,⟨(R u7 Z1139 7),(R Z5238 u96 96),(R Z7796 u116 116),(R u7 Z1139 7)⟩,⟨(R u108 Z2173 108),(R (R Z5568 u93 93) u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3425,Z6188,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z443 12),Z4595,(R Z7074 u16 16),(R u12 Z443 12)⟩,⟨(R Z1366 u28 28),Z5320,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2481 108),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3641,Z6430,Z3641,Z3641⟩⟩,⟨⟨Z687,Z4941,(R (R Z7355 u28 28) u99 99),Z687⟩,⟨Z1724,(R Z5399 u117 117),Z1724,Z1724⟩,⟨Z2735,(R Z5753 u109 109),Z2735,Z2735⟩,⟨Z3858,Z6656,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4295,Z6817,(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z5041 u127 127),(R Z7603 u116 116),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),Z6020,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4456 u96 96) u117 117),Z6929,(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5257 u100 100) u127 127),(R Z7842 u116 116),(R u71 Z1175 71)⟩,⟨(R u108 Z2271 108),(R (R (R Z5590 u96 96) u100 100) u109 109),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3456,Z6252,Z3456,Z3456⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4635 u109 109) u117 117),(R Z7143 u116 116),(R Z489 u76 76)⟩,⟨Z1424,(R Z5341 u96 96),Z1424,Z1424⟩,⟨(R u57 Z2524 57),(R Z5675 u100 100),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3690,(R Z6488 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z723 7),Z4959,(R Z7412 u16 16),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R Z5421 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2850 u56 56),(R Z5782 u127 127),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3939,(R Z6716 u16 16),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4347,Z6848,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,Z5198,(R (R Z7690 u28 28) u99 99),Z1047⟩,⟨Z2048,(R (R Z5527 u93 93) u100 100),Z2048,Z2048⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6064 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4490 u100 100),(R Z6975 u99 99),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R Z5276 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z5608 u96 96),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,(R (R Z6324 u16 16) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z548 12),(R Z4680 u117 117),(R Z7191 u16 16),(R u12 Z548 12)⟩,⟨Z1556,(R Z5358 u100 100),Z1556,Z1556⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5700 u100 100),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3741,(R Z6546 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4979 u96 96) u100 100),(R (R Z7452 u16 16) u28 28),(R u65 Z849 65)⟩,⟨Z1830,(R Z5438 u96 96),Z1830,Z1830⟩,⟨(R u57 Z2946 57),(R Z5812 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4102,Z6745,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4212,Z6771,(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z5003,(R Z7502 u28 28),(R u84 Z904 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5465 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5853 u117 117),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4395 u93 93),Z6875,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R (R Z5223 u93 93) u100 100),Z7773,Z1113⟩,⟨(R u121 Z2123 121),(R Z5553 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z6136,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R Z4552 u127 127),Z7024,(R u1 Z398 1)⟩,⟨Z1331,(R Z5303 u117 117),Z1331,Z1331⟩,⟨Z2427,(R Z5632 u96 96),Z2427,Z2427⟩,⟨Z3608,(R Z6394 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4924 u96 96),Z7280,(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1668 1),Z5385,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,(R Z5734 u117 117),Z2668,Z2668⟩,⟨Z3817,Z6620,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4272,(R Z6792 u16 16),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5024,(R Z7588 u28 28),(R u84 Z948 84)⟩,⟨Z1963,Z5489,Z1963,Z1963⟩,⟨(R u121 Z3058 121),Z5980,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z293,(R (R Z4420 u93 93) u127 127),Z6896,Z293⟩,⟨(R u7 Z1146 7),(R (R Z5243 u96 96) u117 117),(R (R Z7801 u99 99) u116 116),(R u7 Z1146 7)⟩,⟨Z2187,(R (R Z5573 u93 93) u117 117),Z2187,Z2187⟩,⟨Z3434,Z6200,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z454 12),Z4603,(R (R Z7080 u16 16) u116 116),(R u12 Z454 12)⟩,⟨Z1373,(R Z5326 u127 127),Z1373,Z1373⟩,⟨Z2489,(R Z5658 u100 100),Z2489,Z2489⟩,⟨Z3647,(R Z6444 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z692,Z4945,Z7364,Z692⟩,⟨Z1735,(R Z5404 u117 117),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5762 u109 109),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3862,Z6680,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4307,Z6826,(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5046 u127 127),(R Z7633 u28 28),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1997 7),(R (R (R Z5513 u93 93) u96 96) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),Z6030,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4466 u96 96) u127 127),(R Z6937 u16 16),(R u71 Z318 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5261,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3491,(R Z6268 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z493,(R (R Z4646 u109 109) u127 127),(R Z7150 u116 116),Z493⟩,⟨Z1461,(R Z5345 u96 96),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R (R Z5680 u100 100) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z6504,Z3708,Z3708⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4964,(R (R Z7421 u16 16) u116 116),(R (R Z806 u76 76) u79 79)⟩,⟨Z1779,(R Z5425 u93 93),Z1779,Z1779⟩,⟨(R u120 Z2912 120),(R Z5790 u109 109),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z4060,Z6725,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4362,Z6853,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5203,(R Z7736 u28 28),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2058,(R Z5532 u93 93),Z2058,Z2058⟩,⟨Z3321,Z6084,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4499 u100 100) u117 117),Z6981,(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),(R Z5281 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2394 126),(R Z5612 u96 96),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,(R (R Z6342 u16 16) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z599,(R Z4696 u117 117),(R Z7197 u16 16),Z599⟩,⟨Z1563,Z5363,Z1563,Z1563⟩,⟨Z2619,(R (R Z5707 u100 100) u127 127),Z2619,Z2619⟩,⟨Z3757,(R Z6560 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4983 u96 96) u109 109),(R Z7458 u16 16),(R u65 Z856 65)⟩,⟨(R Z1842 u44 44),(R Z5444 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2950 121),(R Z5821 u109 109),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4115,(R Z6749 u16 16),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4235,Z6776,(R u1 Z16 1)⟩,⟨Z910,(R Z5008 u117 117),(R Z7512 u28 28),Z910⟩,⟨Z1925,(R Z5469 u117 117),Z1925,Z1925⟩,⟨(R u57 Z3020 57),(R Z5862 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z262,(R Z4402 u93 93),Z6884,Z262⟩,⟨(R Z1125 u118 118),(R Z5228 u93 93),(R (R Z7780 u99 99) u116 116),(R Z1125 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5559 u93 93) u109 109),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3382,Z6152,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),Z4570,(R Z7053 u16 16),(R u65 Z422 65)⟩,⟨Z1339,(R Z5312 u127 127),Z1339,Z1339⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5638 u96 96),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3614,(R Z6410 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4929 u109 109),(R Z7298 u16 16),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5390 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z5741,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3824,(R Z6634 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4279,Z6803,(R u65 Z32 65)⟩,⟨Z969,(R Z5030 u109 109),(R Z7592 u28 28),Z969⟩,⟨(R Z1975 u118 118),(R Z5495 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3071,(R Z5992 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z297,(R Z4435 u96 96),(R Z6902 u16 16),Z297⟩,⟨(R u71 Z1161 71),(R Z5248 u100 100),(R Z7810 u116 116),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),(R Z5579 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3443,Z6224,Z3443,Z3443⟩⟩,⟨⟨Z473,(R Z4619 u127 127),(R Z7108 u28 28),Z473⟩,⟨Z1387,(R (R Z5332 u93 93) u109 109),Z1387,Z1387⟩,⟨(R u108 Z2497 108),(R Z5666 u100 100),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3656,Z6452,Z3656,Z3656⟩⟩,⟨⟨Z701,Z4950,(R Z7375 u116 116),Z701⟩,⟨Z1746,Z5410,Z1746,Z1746⟩,⟨(R (R u54 Z2795 54) u56 56),Z5769,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z3868,(R Z6702 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4312 u127 127),Z6833,(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5052 u117 117),(R (R Z7645 u28 28) u99 99),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z6044 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4472 u100 100),(R Z6949 u28 28),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5266,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2310,(R Z5599 u96 96),Z2310,Z2310⟩,⟨Z3503,(R Z6288 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z500 12),Z4654,(R (R Z7156 u99 99) u116 116),(R u12 Z500 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5350 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2567 54),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3716,Z6524,Z3716,Z3716⟩⟩,⟨⟨Z811,(R Z4968 u93 93),(R Z7443 u16 16),Z811⟩,⟨Z1790,(R (R Z5430 u93 93) u127 127),Z1790,Z1790⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z5798 u117 117),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨(R Z4072 u96 96),Z6732,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4368 u127 127),Z6857,(R u12 Z156 12)⟩,⟨Z1079,(R Z5208 u93 93),(R Z7742 u28 28),Z1079⟩,⟨Z2071,(R Z5537 u93 93),Z2071,Z2071⟩,⟨Z3328,Z6100,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4510 u100 100) u127 127),(R Z6990 u116 116),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5286 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2403,(R (R Z5617 u96 96) u109 109),Z2403,Z2403⟩,⟨Z3570,Z6352,Z3570,Z3570⟩⟩,⟨⟨Z609,(R Z4706 u127 127),Z7218,Z609⟩,⟨Z1579,(R Z5369 u117 117),Z1579,Z1579⟩,⟨Z2632,Z5715,Z2632,Z2632⟩,⟨Z3762,(R Z6568 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z884,(R (R Z4987 u96 96) u117 117),(R (R Z7466 u16 16) u116 116),Z884⟩,⟨Z1876,(R Z5449 u100 100),Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4191,Z6756,Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R (R Z6783 u16 16) u28 28),(R u65 Z20 65)⟩,⟨Z935,Z5014,(R Z7522 u28 28),Z935⟩,⟨(R u54 Z1934 54),Z5476,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3030 57),Z5956,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z269,(R (R Z4407 u93 93) u117 117),Z6888,Z269⟩,⟨Z1129,(R (R Z5234 u93 93) u127 127),Z7788,Z1129⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5564 u93 93) u109 109),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z6168,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),(R Z4587 u127 127),(R Z7070 u16 16),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),Z5316,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5643 u96 96) u117 117),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3619,(R Z6422 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z682,Z4937,(R (R Z7305 u16 16) u116 116),Z682⟩,⟨(R Z1706 u99 99),(R Z5395 u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2723 54),(R Z5746 u127 127),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3837,(R (R Z6646 u99 99) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4284 u109 109),(R Z6811 u99 99),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5036,Z7597,(R u84 Z1001 84)⟩,⟨(R u7 Z1984 7),(R Z5502 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6002 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4448 u96 96),Z6920,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5252 u100 100),(R Z7824 u99 99),(R u71 Z1169 71)⟩,⟨(R u108 Z2222 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3449,(R Z6236 u16 16),Z3449,Z3449⟩⟩,⟨⟨Z485,(R Z4628 u109 109),(R (R Z7130 u28 28) u99 99),Z485⟩,⟨Z1391,(R (R Z5336 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2507,(R (R Z5671 u100 100) u127 127),Z2507,Z2507⟩,⟨Z3666,(R Z6468 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R Z4954 u100 100),(R Z7390 u116 116),(R u7 Z716 7)⟩,⟨Z1758,(R Z5417 u127 127),Z1758,Z1758⟩,⟨Z2842,Z5774,Z2842,Z2842⟩,⟨Z3882,(R Z6712 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4320 u96 96),(R Z6842 u28 28),(R u65 Z69 65)⟩,⟨Z1038,(R Z5194 u93 93),Z7659,Z1038⟩,⟨Z2030,(R (R Z5523 u93 93) u100 100),Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),Z6054,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4480 u100 100),(R Z6961 u28 28),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5271,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5603 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,(R Z6304 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4671 u127 127),(R Z7170 u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5354 u100 100),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u54 Z2579 54),(R (R Z5694 u100 100) u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3733,(R Z6536 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z4973 u93 93),(R (R Z7447 u16 16) u28 28),(R u65 Z840 65)⟩,⟨Z1822,(R Z5434 u96 96),Z1822,Z1822⟩,⟨(R u57 Z2939 57),Z5805,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4084,Z6740,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4376 u93 93) u100 100),(R Z6863 u99 99),(R (R Z189 u76 76) u100 100)⟩,⟨(R u54 Z1086 54),Z5212,(R (R Z7749 u28 28) u99 99),(R u54 Z1086 54)⟩,⟨Z2083,(R (R Z5543 u93 93) u109 109),Z2083,Z2083⟩,⟨Z3341,Z6114,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z368 71),(R Z4524 u109 109),(R Z6995 u28 28),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5291 u109 109) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2409,(R Z5623 u96 96),Z2409,Z2409⟩,⟨Z3578,Z6360,Z3578,Z3578⟩⟩,⟨⟨Z621,(R Z4716 u117 117),(R Z7254 u28 28),Z621⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5375,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2652,Z5720,Z2652,Z2652⟩,⟨Z3789,Z6580,Z3789,Z3789⟩⟩,⟨⟨(R u84 Z891 84),(R Z4992 u100 100),(R (R (R Z7472 u16 16) u99 99) u116 116),(R u84 Z891 84)⟩,⟨Z1888,Z5454,Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4197 u93 93),Z6761,(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4206 u100 100),Z6768,(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R (R Z4998 u100 100) u117 117),(R (R Z7486 u16 16) u116 116),(R u84 Z901 84)⟩,⟨Z1898,(R Z5460 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2964 121),(R Z5846 u127 127),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4390 u93 93) u109 109),Z6869,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5218 u117 117),(R (R Z7768 u28 28) u116 116),Z1103⟩,⟨(R u121 Z2112 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,Z6128,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),Z4548,Z7006,(R u1 Z389 1)⟩,⟨Z1325,(R Z5299 u117 117),Z1325,Z1325⟩,⟨Z2418,(R (R (R Z5628 u96 96) u109 109) u117 117),Z2418,Z2418⟩,⟨Z3594,(R Z6376 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4732 u127 127),(R Z7273 u99 99),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1659,(R Z5381 u127 127),Z1659,Z1659⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5728 u109 109) u117 117),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3800,Z6600,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4264 u96 96),(R Z6788 u16 16),(R u65 Z25 65)⟩,⟨Z943,(R Z5020 u127 127),Z7577,Z943⟩,⟨Z1955,(R Z5483 u109 109),Z1955,Z1955⟩,⟨(R u121 Z3046 121),(R Z5972 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z289,(R Z4416 u93 93),Z6893,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5239 u96 96) u109 109),(R Z7797 u99 99),(R u7 Z1141 7)⟩,⟨(R u108 Z2175 108),(R Z5570 u93 93),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3427,Z6192,Z3427,Z3427⟩⟩,⟨⟨Z446,Z4596,(R (R Z7075 u16 16) u99 99),Z446⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨(R u108 Z2485 108),(R (R Z5652 u96 96) u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3642,Z6432,Z3642,Z3642⟩⟩,⟨⟨Z689,Z4942,(R Z7356 u28 28),Z689⟩,⟨Z1726,Z5401,Z1726,Z1726⟩,⟨(R Z2745 u61 61),Z5756,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3859,Z6664,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4298 u117 117),Z6820,(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z5042,(R Z7612 u99 99),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),(R (R Z5510 u93 93) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3198 126),(R Z6022 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4462 u96 96),Z6931,(R u7 Z315 7)⟩,⟨Z1177,Z5258,(R Z7846 u116 116),Z1177⟩,⟨(R u108 Z2274 108),(R (R Z5591 u96 96) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3458,(R Z6256 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4636 u109 109) u117 117),(R Z7145 u99 99),(R Z490 u76 76)⟩,⟨(R u84 Z1429 84),(R Z5342 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2535 121),(R (R Z5676 u100 100) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,Z6492,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),Z4960,(R (R Z7413 u16 16) u28 28),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),(R Z5422 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2857 120),(R Z5784 u117 117),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3966,(R Z6721 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4350,(R Z6849 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5200 u109 109),(R Z7733 u28 28),Z1049⟩,⟨Z2052,(R (R (R Z5528 u93 93) u100 100) u117 117),Z2052,Z2052⟩,⟨Z3317,Z6068,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z4494 u100 100),Z6976,(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R Z5277 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2390 126),(R (R Z5609 u96 96) u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z6328 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),Z4688,(R (R Z7192 u16 16) u28 28),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨Z1557,(R (R Z5359 u100 100) u117 117),Z1557,Z1557⟩,⟨(R Z2611 u118 118),(R (R Z5701 u100 100) u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3752,(R Z6548 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z851 65),(R Z4980 u96 96),(R Z7453 u16 16),(R u65 Z851 65)⟩,⟨Z1831,(R (R Z5439 u96 96) u117 117),Z1831,Z1831⟩,⟨(R u57 Z2947 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4103,(R Z6746 u116 116),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4220,(R Z6772 u99 99),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R Z5004 u109 109),Z7503,(R u84 Z905 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5466,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5856 u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u93 93),(R Z6876 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5224 u93 93),(R Z7774 u116 116),Z1114⟩,⟨(R u121 Z2125 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,Z6138,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),Z4555,(R Z7025 u116 116),(R u65 Z415 65)⟩,⟨Z1336,Z5305,Z1336,Z1336⟩,⟨Z2432,(R Z5633 u96 96),Z2432,Z2432⟩,⟨Z3610,Z6400,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4925 u100 100),(R Z7285 u116 116),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5386 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,(R Z5737 u127 127),Z2669,Z2669⟩,⟨Z3818,(R Z6624 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4275,Z6797,(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R Z5025 u117 117),(R Z7589 u28 28),(R u84 Z950 84)⟩,⟨(R Z1971 u118 118),(R Z5490 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3059 121),Z5984,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z294,(R (R Z4422 u96 96) u100 100),Z6898,Z294⟩,⟨(R u7 Z1148 7),(R Z5245 u96 96),Z7803,(R u7 Z1148 7)⟩,⟨Z2189,(R Z5575 u93 93),Z2189,Z2189⟩,⟨Z3437,(R Z6208 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z456 12),(R Z4607 u117 117),Z7090,(R u12 Z456 12)⟩,⟨Z1375,(R (R Z5327 u93 93) u96 96),Z1375,Z1375⟩,⟨(R u108 Z2491 108),(R (R Z5659 u100 100) u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3649,Z6446,Z3649,Z3649⟩⟩,⟨⟨Z693,Z4946,Z7367,Z693⟩,⟨Z1738,Z5406,Z1738,Z1738⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5766 u109 109),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3863,(R Z6682 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R Z6829 u28 28),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5047 u117 117),Z7634,(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z5514 u93 93) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),Z6032,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4467 u96 96) u127 127),(R (R Z6939 u16 16) u99 99),(R u71 Z319 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5262,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5596 u96 96) u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3498,Z6272,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4647 u109 109) u127 127),(R Z7152 u99 99),(R u12 Z496 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5346 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R (R Z5681 u100 100) u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z6508 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z4965 u127 127),(R (R Z7424 u16 16) u28 28),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1787,(R Z5426 u93 93),Z1787,Z1787⟩,⟨(R u120 Z2914 120),(R Z5791 u109 109),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4067 u93 93),Z6728,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4364,(R Z6854 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5204 u117 117),(R Z7738 u28 28),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2059 120),(R (R Z5534 u93 93) u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3322,Z6092,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R Z4506 u100 100),(R Z6982 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5283,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2396 u109 109),(R (R Z5613 u96 96) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3564,(R (R Z6344 u16 16) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z602,Z4702,(R Z7199 u16 16),Z602⟩,⟨Z1566,Z5364,Z1566,Z1566⟩,⟨Z2620,Z5711,Z2620,Z2620⟩,⟨Z3758,(R (R Z6562 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z859,(R Z4984 u96 96),(R (R Z7461 u16 16) u99 99),Z859⟩,⟨Z1871,(R Z5445 u100 100),Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4116,Z6752,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R Z6777 u116 116),(R u1 Z17 1)⟩,⟨Z915,Z5010,Z7513,Z915⟩,⟨(R u54 Z1927 54),(R Z5472 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3021 57),(R Z5864 u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z265,(R Z4403 u93 93),Z6885,Z265⟩,⟨(R Z1126 u118 118),(R Z5229 u93 93),(R Z7781 u99 99),(R Z1126 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5560 u93 93) u109 109),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z6160,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),Z4571,Z7062,(R u65 Z424 65)⟩,⟨Z1340,(R Z5313 u93 93),Z1340,Z1340⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5639 u96 96) u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3615,(R Z6412 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z679,Z4931,(R (R Z7300 u16 16) u99 99),Z679⟩,⟨(R u65 Z1695 65),(R Z5391 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5742 u127 127),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3830,(R Z6636 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4280,Z6806,(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z5031 u109 109),(R Z7594 u28 28),(R u84 Z997 84)⟩,⟨(R Z1976 u118 118),Z5497,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z5996,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R Z4436 u96 96),Z6905,Z298⟩,⟨(R u71 Z1163 71),(R Z5249 u100 100),(R Z7815 u116 116),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R (R Z5580 u93 93) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3445,(R Z6226 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z476,(R Z4620 u127 127),Z7123,Z476⟩,⟨Z1388,(R Z5333 u93 93),Z1388,Z1388⟩,⟨(R u108 Z2498 108),(R Z5667 u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3661,(R Z6456 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z702,(R Z4951 u127 127),(R Z7377 u99 99),Z702⟩,⟨Z1755,(R Z5411 u127 127),Z1755,Z1755⟩,⟨Z2825,(R Z5770 u117 117),Z2825,Z2825⟩,⟨Z3875,(R Z6704 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4315 u93 93),(R Z6839 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5053 u117 117) u127 127),(R Z7653 u99 99),Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5519 u93 93) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6046,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4474 u100 100),Z6950,(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),(R Z5267 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2313,(R (R Z5600 u96 96) u109 109),Z2313,Z2313⟩,⟨Z3505,Z6292,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z503 12),Z4655,Z7158,(R u12 Z503 12)⟩,⟨(R u126 Z1544 126),(R (R Z5351 u96 96) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2572 54),(R Z5688 u100 100),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3718,(R Z6526 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R Z4969 u93 93),(R (R Z7444 u16 16) u28 28),(R u1 Z814 1)⟩,⟨Z1791,(R (R Z5431 u96 96) u100 100),Z1791,Z1791⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z5801 u127 127),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨(R Z4074 u100 100),(R Z6733 u16 16),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4371 u93 93) u96 96),Z6858,(R u12 Z159 12)⟩,⟨(R u54 Z1080 54),(R Z5209 u96 96),(R Z7743 u28 28),(R u54 Z1080 54)⟩,⟨(R u120 Z2072 120),(R (R Z5538 u93 93) u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3333,Z6104,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4511 u100 100) u127 127),(R Z6992 u28 28),(R u71 Z365 71)⟩,⟨(R Z1282 u93 93),(R Z5287 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2404,(R Z5619 u96 96),Z2404,Z2404⟩,⟨Z3572,Z6354,Z3572,Z3572⟩⟩,⟨⟨Z615,(R Z4707 u127 127),(R Z7248 u28 28),Z615⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),Z5371,(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2634,(R Z5716 u127 127),Z2634,Z2634⟩,⟨Z3763,Z6572,Z3763,Z3763⟩⟩,⟨⟨(R Z885 u20 20),(R Z4989 u96 96),(R (R Z7468 u16 16) u99 99),(R Z885 u20 20)⟩,⟨Z1879,(R (R Z5450 u100 100) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4192,(R Z6757 u99 99),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4251 u127 127),(R Z6784 u16 16),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z5015,(R Z7537 u116 116),(R Z938 u20 20)⟩,⟨Z1937,(R Z5477 u117 117),Z1937,Z1937⟩,⟨(R u57 Z3031 57),Z5958,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,(R (R Z4408 u93 93) u117 117),Z6889,Z270⟩,⟨(R u7 Z1132 7),(R (R Z5235 u96 96) u100 100),(R Z7789 u116 116),(R u7 Z1132 7)⟩,⟨(R u108 Z2164 108),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3390,Z6172,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u109 109),(R Z7071 u16 16),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5317,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z5645 u96 96),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3620,(R Z6424 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z4938 u93 93),(R Z7322 u28 28),Z683⟩,⟨Z1712,(R (R Z5396 u109 109) u127 127),Z1712,Z1712⟩,⟨(R u54 Z2725 54),(R Z5748 u117 117),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3840,(R (R Z6648 u99 99) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,Z6812,(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z5037,(R Z7598 u99 99),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),(R Z5504 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3107 108),(R Z6004 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4451 u96 96),(R Z6922 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5253 u100 100),(R (R Z7825 u99 99) u116 116),(R u71 Z1171 71)⟩,⟨(R u108 Z2225 108),(R (R Z5587 u96 96) u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3451,Z6240,Z3451,Z3451⟩⟩,⟨⟨Z486,(R Z4630 u109 109),(R Z7132 u28 28),Z486⟩,⟨Z1392,(R Z5338 u93 93),Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R (R Z5672 u100 100) u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z6472,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),Z4955,(R (R Z7401 u16 16) u28 28),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),(R (R Z5418 u93 93) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2843,(R Z5775 u117 117),Z2843,Z2843⟩,⟨Z3883,Z6713,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4322 u100 100),(R Z6843 u28 28),(R u65 Z70 65)⟩,⟨Z1041,(R Z5195 u96 96),(R (R Z7671 u99 99) u116 116),Z1041⟩,⟨Z2031,(R (R (R Z5524 u93 93) u100 100) u109 109),Z2031,Z2031⟩,⟨(R (R Z3234 u61 61) u64 64),Z6056,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4482 u100 100) u109 109),Z6962,(R (R u71 Z333 71) u79 79)⟩,⟨Z1235,Z5272,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5604 u96 96) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R Z6308 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4674,(R Z7173 u16 16),(R (R Z541 u76 76) u79 79)⟩,⟨Z1553,(R (R Z5355 u100 100) u109 109),Z1553,Z1553⟩,⟨(R Z2584 u58 58),(R Z5696 u100 100),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3735,(R Z6538 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4975 u93 93) u117 117),(R (R Z7448 u16 16) u28 28),(R u65 Z843 65)⟩,⟨Z1824,(R (R Z5435 u96 96) u109 109),Z1824,Z1824⟩,⟨(R u57 Z2940 57),(R Z5806 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4091 u109 109),(R Z6741 u99 99),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨Z194,(R Z4377 u93 93),(R Z6864 u99 99),Z194⟩,⟨Z1088,Z5213,(R (R (R Z7752 u28 28) u99 99) u116 116),Z1088⟩,⟨(R u57 Z2086 57),(R Z5544 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z6118,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z369 71),Z4532,(R Z6996 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5292,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2411,(R (R Z5624 u96 96) u127 127),Z2411,Z2411⟩,⟨Z3579,(R Z6362 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z623,(R (R Z4718 u117 117) u127 127),(R (R Z7255 u28 28) u116 116),Z623⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5376,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2657,(R Z5721 u117 117),Z2657,Z2657⟩,⟨Z3792,Z6584,Z3792,Z3792⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4994 u100 100) u109 109),(R Z7476 u16 16),(R u84 Z892 84)⟩,⟨Z1893,Z5455,Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4199 u93 93),(R Z6762 u116 116),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39034 ok39034)
