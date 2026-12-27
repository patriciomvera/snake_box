import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85766202163211) (lf 7305676342096147333132) (lf 90117)) (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724033677) (lf 1008918473160097856) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 1130511268944838682) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 106507) (lf 14228185172) (lf 972859988790083606) (lf 106507)) (node (lf 1417261) (lf 918828887755554860) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 1080980466318360660) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 138004279902246) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 128649974693899) (lf 127557845057568) (lf 1812111379)) (node (lf 8120705077) (lf 8265096207105371308084) (lf 8120705077) (lf 8120705077)) (node (lf 15034212510) (lf 1080990361923141732) (lf 15034212510) (lf 15034212510)) (node (lf 3309867) (lf 1130534361507938372) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539944263818) (lf 126454307012636) (lf 972891874627551280) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 128657088397396) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 1130507969470382092) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539291) (lf 8781505937789120135176) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204359) (lf 11275395112) (lf 8191210129628363997196) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 954855485751328808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 136347495612480) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 134703328296992) (lf 2023669) (lf 2023669))) (node (node (lf 112709673787525) (lf 16644104312) (lf 7010528444612839030810) (lf 112709673787525)) (node (lf 129753983303820) (lf 1116987273641639980) (lf 129753983303820) (lf 129753983303820)) (node (lf 8120967257) (lf 8855473099850629562452) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 138001460478000) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 126452897726564) (lf 8191210142822503530532) (lf 46732801187861)) (node (lf 105015911211163) (lf 9150566944242804670516) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958095064) (lf 1130480481410842632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227961) (lf 134705745313866) (lf 3227961) (lf 3227961))) (node (node (lf 120956816408724) (lf 1116978477548437532) (lf 7969885257028256448574) (lf 120956816408724)) (node (lf 5973270597) (lf 15033204832) (lf 5973270597) (lf 5973270597)) (node (lf 130307900334283) (lf 134700106776596) (lf 130307900334283) (lf 130307900334283)) (node (lf 3457383) (lf 5682263784414951669772) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 8781587004781436207116) (lf 2483134469)) (node (lf 2751782921) (lf 8855491090059883266088) (lf 2751782921) (lf 2751782921)) (node (lf 132505178579089) (lf 1117021358502264896) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007157) (lf 1130496975964553252) (lf 2007157) (lf 2007157))) (node (node (lf 90119) (lf 119852807749643) (lf 7453376403172240179226) (lf 90119)) (node (lf 16040452267) (lf 112162266251316) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 128649974808662) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 134706147213360) (lf 3244303) (lf 3244303))) (node (node (lf 1252017190627065862) (lf 6641584557038233780252) (lf 7305793449980110340134) (lf 1252017190627065862)) (node (lf 12819316910) (lf 116560715481146) (lf 12819316910) (lf 12819316910)) (node (lf 1603336999258325028) (lf 855758703843328008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 138004280361054) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 1080949679992897564) (lf 7969885260326791331908) (lf 12819095707)) (node (lf 58829979607107) (lf 102260353269818) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080994218401956012) (lf 134705744871444) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3424627) (lf 7010438364923710062604) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 98965106901044) (lf 8191210134026410508308) (lf 73735)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981901281160872082) (lf 1008918473428697164) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16645021926) (lf 1103512761596231716) (lf 16645021926) (lf 16645021926))) (node (node (lf 1140957193) (lf 1080976068271767563) (lf 122052099309600) (lf 1140957193)) (node (lf 3557187603) (lf 98962757910580) (lf 3557187603) (lf 3557187603)) (node (lf 15101304989) (lf 1117012562409193562) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 999903578733396030) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 98966515908636) (lf 8781505956480817807402) (lf 50031738740763)) (node (lf 13356277955) (lf 15704342592) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 666609718516678668) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 7969741112153366380552) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 7527082322370501181480) (lf 8781623065464292442182) (lf 2886000675)) (node (lf 44535388921869) (lf 8265123232001670463546) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 1130512368188047382) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506557) (lf 76969035431948) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 1008892087498440732) (lf 8191120057635816423436) (lf 286731)) (node (lf 99517145063587) (lf 918826688061112360) (lf 99517145063587) (lf 99517145063587)) (node (lf 130305886822541) (lf 1117004865827602496) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990160) (lf 1130517866014703642) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1155211) (lf 1138774) (lf 1044939577221431318) (lf 1155211)) (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 8634058127770183745620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986864191) (lf 855777395541000234) (lf 7986864191) (lf 7986864191))) (node (node (lf 5570256915) (lf 119853479051275) (lf 7305676355290286866468) (lf 5570256915)) (node (lf 171531867521076) (lf 8855392017465150701620) (lf 171531867521076) (lf 171531867521076)) (node (lf 53332690018337) (lf 1117024657037197412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 1130517868967493702) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 837755296893321244) (lf 1071975465952673840) (lf 18143888236565)) (node (lf 116561454579844) (lf 15033172054) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355080093864) (lf 1130512367516958732) (lf 136355080093864) (lf 136355080093864)) (node (lf 3440993) (lf 1044942874816839688) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 954855485616750603) (lf 7969876222341210996748) (lf 1335435)) (node (lf 127005338443943) (lf 92365688324136) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449862223) (lf 1080983764853276736) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 138002265882656) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 102258876825611) (lf 7674611231267590848538) (lf 95118293049477)) (node (lf 3288719403) (lf 8486511174787770613804) (lf 3288719403) (lf 3288719403)) (node (lf 16711950553) (lf 9150666041026793046100) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 138001997414448) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 131948912345099) (lf 7969885242734605287460) (lf 117110136283283)) (node (lf 1126004372998013082) (lf 9150593965840568942644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1103500669920936016) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 8634031075386093895708) (lf 7969903271426765963326) (lf 1302559)) (node (lf 5973270537) (lf 136354475212896) (lf 5973270537) (lf 5973270537)) (node (lf 129207851638955) (lf 1103473178103300116) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457387) (lf 6272559594774731063308) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 1008900880973791243) (lf 7010456383720266088468) (lf 4630814725)) (node (lf 3288670217) (lf 7527082324569524437036) (lf 3288670217) (lf 3288670217)) (node (lf 131955422757008) (lf 8486457149184428113996) (lf 131955422757008) (lf 131955422757008)) (node (lf 958517) (lf 1130507971080994852) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 128649974513671) (lf 8191291202118238208026) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 123157382692916) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410684874907) (lf 1080990361923141718) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 1130511271360757822) (lf 3162391) (lf 3162391))) (node (node (lf 86871553228934) (lf 8264898035527627112476) (lf 7969930279830390702118) (lf 86871553228934)) (node (lf 105015844126878) (lf 12483067962) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029808136231) (lf 1103490769484300296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 138004683096174) (lf 3457353) (lf 3457353))) (node (node (lf 14966841503) (lf 8855491083462813499420) (lf 8191291225207982391364) (lf 14966841503)) (node (lf 99740291233316286277107722) (lf 1035930175722225722) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856929871) (lf 1130488178931875862) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 693631310576697356) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 98962757812235) (lf 8191291198819703324692) (lf 1122439)) (node (lf 129204361732267) (lf 128654404042796) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 1035940071327170636) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933528) (lf 137999849750566) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731785) (lf 1008922871206674443) (lf 972881979022753824) (lf 2214731785)) (node (lf 12550824099) (lf 1116991671687970868) (lf 12550824099) (lf 12550824099)) (node (lf 8265136760400524181660) (lf 9150639022727563657306) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244321) (lf 1103512763341062206) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897477251082) (lf 8043591149838238384156) (lf 882809985133166640) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 13690912844) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1103466580496564236) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 882780298319101960) (lf 3473749) (lf 3473749))) (node (node (lf 11476967587) (lf 9150395800859894513704) (lf 1044953874362466378) (lf 11476967587)) (node (lf 1495237412451287052) (lf 8855419042361449857082) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913796782) (lf 1103500666028621846) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408255) (lf 1071933684510359564) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 1035913683047514123) (lf 909804095509233676) (lf 548899)) (node (lf 99517145063557) (lf 92365688143912) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132620) (lf 116554944118848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 1130534358689366042) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 1106020) (lf 765696601867157530) (lf 1155085)) (node (lf 1351104630041640972) (lf 954857685714108460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973401685) (lf 8634085149367948017748) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652350) (lf 1130512369530224682) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 8191120070829955956772) (lf 10403111059)) (node (lf 34638576115739) (lf 98962758090804) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315872) (lf 137997837049864) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 134705745281094) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635348) (lf 837755299309240348) (lf 7305793463174249873470) (lf 1279039888305635348)) (node (lf 6912925767) (lf 16107044950) (lf 6912925767) (lf 6912925767)) (node (lf 61030076604459) (lf 1103503963892465676) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 1044943974328483848) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 92368037249064) (lf 8191246158425383026700) (lf 1597603)) (node (lf 1035923583082487942) (lf 981877084455125032) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510223437) (lf 1117015860944044096) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 134704670638112) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 981886979388424203) (lf 972862187813339162) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1053936877919043628) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 1080983764853276758) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 134704133701680) (lf 3293449) (lf 3293449))) (node (node (lf 12147925125) (lf 1053968763756265483) (lf 891803990382477350) (lf 12147925125)) (node (lf 35738356244527) (lf 1116991671688265780) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806307) (lf 1103472077786349576) (lf 6778806307) (lf 6778806307)) (node (lf 3162431) (lf 134705745363024) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 981870487385358364) (lf 1044949475510583358) (lf 6375612447)) (node (lf 5973352457) (lf 16643981412) (lf 5973352457) (lf 5973352457)) (node (lf 9224435015574619766954) (lf 137998641790996) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375473) (lf 7305577262904345001996) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221568645) (lf 1080958476085461003) (lf 891794094777696276) (lf 13221568645)) (node (lf 128104447385737) (lf 8486313016404165951532) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 981896874993303628) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1103492970386636836) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 136347495432199) (lf 909817289648668704) (lf 1433745)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224362949183415074970) (lf 1008926170010091610) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 1103492972131467326) (lf 3195163) (lf 3195163))) (node (node (lf 14563844233) (lf 6641602571436743295004) (lf 8781623047872106397734) (lf 14563844233)) (node (lf 4362477601) (lf 136351925076026) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777123) (lf 1130517864806744072) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 7453115184498247565320) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 774711499179786280) (lf 1044957172494745668) (lf 53330676293661)) (node (lf 129207314784459) (lf 918836584336949306) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 1130494776001740822) (lf 7584210991) (lf 7584210991)) (node (lf 3506553) (lf 7010456379322219577356) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 1080962874132037643) (lf 693636808134836246) (lf 1122313)) (node (lf 102816082649251) (lf 8043618180232095678508) (lf 102816082649251) (lf 102816082649251)) (node (lf 12544308434414017740820) (lf 9150621000632472748108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905574121688) (lf 1103490771497566246) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 5436088337) (lf 1035944469373550603) (lf 891820483057057824) (lf 5436088337)) (node (lf 3557072917) (lf 8265060178308352278580) (lf 3557072917) (lf 3557072917)) (node (lf 6510338135) (lf 1080987063388242016) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 1103496271069052996) (lf 3211559) (lf 3211559))) (node (node (lf 120407194837147) (lf 8633886960198017777692) (lf 999903577189630000) (lf 120407194837147)) (node (lf 15235375299) (lf 128656551526476) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 1103472078054785036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 127552476020744) (lf 3424599) (lf 3424599))) (node (node (lf 12013854883) (lf 116559507521576) (lf 1044957173836922968) (lf 12013854883)) (node (lf 114912724082829) (lf 1053944574500438074) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 7969732107153134878732) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 1116978477548142603) (lf 7305766414088694906892) (lf 1204357)) (node (lf 810740302977712260) (lf 7822338313941447966760) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436465223) (lf 123151745466432) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 138000118136864) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 15704612970) (lf 7453223280784909303834) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 981879282807259180) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120901719) (lf 1053958868151599188) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 1130525563669954602) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 1053965465221333003) (lf 127554355068964) (lf 14161240211)) (node (lf 1414164371814629402) (lf 8265123228703135580212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025212113) (lf 16845283376) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 1103496271471706186) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 85767678853148) (lf 8191237178713918963774) (lf 86322065875085)) (node (lf 126457193447558) (lf 126458467762266) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545428901930) (lf 1071933684980760588) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 8191327221019652587528) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 1116985074618007563) (lf 1044946173620207628) (lf 1409359877)) (node (lf 2751782949) (lf 1035920280117870632) (lf 2751782949) (lf 2751782949)) (node (lf 6510223377) (lf 136347495727168) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 16846225440) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 1080966172666970123) (lf 7674701303260138422298) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 9150638997438796218412) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 1053965465221333078) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 134705073340464) (lf 3260685) (lf 3260685))) (node (node (lf 117110136348821) (lf 1080992560946429963) (lf 127554489286694) (lf 117110136348821)) (node (lf 4228341807) (lf 9150639001836842729524) (lf 4228341807) (lf 4228341807)) (node (lf 15772442819) (lf 1103475376321282056) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 1103503968992739416) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 8486511165991677591580) (lf 8781623061066245931070) (lf 4228112407)) (node (lf 1477229061658411016) (lf 131957099724906) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 15906726061) (lf 1103490770289606676) (lf 15906726061) (lf 15906726061)) (node (lf 3482023) (lf 8191020978444014092300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 98960341893127) (lf 7305649324896429572116) (lf 11074183301)) (node (lf 127554691580040) (lf 11543248940) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295916739) (lf 1117004865827684428) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 1103500666968145956) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 1008918473160097803) (lf 855777391849848864) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 8633913994989921583156) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832853197) (lf 9150593986731289870426) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 1130517868430622782) (lf 3375389) (lf 3375389))) (node (node (lf 14496743560) (lf 774704904525938716) (lf 7674701312056231444522) (lf 14496743560)) (node (lf 5033730115) (lf 14630469696) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 134705744773128) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 8191093033839028895752) (lf 3490125) (lf 3490125))) (node (node (lf 10625756967207516225552) (lf 8486276985408123666472) (lf 1044949476047454278) (lf 10625756967207516225552)) (node (lf 1053962173263995018) (lf 8486457139288823463994) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7449960495) (lf 1130507970141470742) (lf 7449960495) (lf 7449960495)) (node (lf 3391869) (lf 7674539165976971395084) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11342520453) (lf 524295) (lf 999881586956828694) (lf 11342520453)) (node (lf 8633859947400709554314) (lf 94564711399468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834406036) (lf 1008922871206690900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3113076) (lf 1130517866820010022) (lf 3113076) (lf 3113076))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 127556502716448) (lf 14026940553)) (node (lf 134152566751380) (lf 8855355988668131672116) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025195679) (lf 8855491120846208843872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 1130525565414785092) (lf 3326247) (lf 3326247))) (node (node (lf 120409073901723) (lf 116558702215196) (lf 972885277557686320) (lf 120409073901723)) (node (lf 6778626117) (lf 119860995244116) (lf 6778626117) (lf 6778626117)) (node (lf 9076870067985174806694) (lf 1130496974353940492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 7674701293364533772296) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 11275108392) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 9150620990736868098106) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792661942320) (lf 1130496975293464602) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 810733698323546123) (lf 8191102043237306908684) (lf 810733698323546123) (lf 810733698323546123)))))) (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 7453250294686092181516) (lf 155653)) (node (lf 55528894341157) (lf 837761893963087912) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 112156897542208) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856721) (lf 1130512368456482842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221195) (lf 14227767307) (lf 7305766419586253045782) (lf 221195)) (node (lf 26941055131685) (lf 918828888695078956) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1117009263874195540) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 1103512761730449446) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 131948912230411) (lf 130857453862944) (lf 1812127763)) (node (lf 8120606761) (lf 954862083760619572) (lf 8120606761) (lf 8120606761)) (node (lf 14967062686) (lf 1117019159478976612) (lf 14967062686) (lf 14967062686)) (node (lf 3375405) (lf 1103492972668338246) (lf 3375405) (lf 3375405))) (node (node (lf 8043618171440365453450) (lf 128653330300956) (lf 999913472794427440) (lf 8043618171440365453450)) (node (lf 116561924366530) (lf 131955623329876) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880550) (lf 1103489670241091596) (lf 136355549880550) (lf 136355549880550)) (node (lf 3318163) (lf 7305793433487435923464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 11274616843) (lf 1044939576550342668) (lf 1335431)) (node (lf 10847144907794660253702) (lf 954855486690852904) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449731147) (lf 1008926169741606976) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 138001863180320) (lf 2056437) (lf 2056437))) (node (node (lf 95118293082253) (lf 16643981323) (lf 7231889373497756303386) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 8265123224305089069100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930389) (lf 9150621005030519259220) (lf 136904298930389) (lf 136904298930389)) (node (lf 3416479) (lf 134703328297008) (lf 3416479) (lf 3416479))) (node (node (lf 12147925139) (lf 126450683117579) (lf 1044939578160955428) (lf 12147925139)) (node (lf 102816351084699) (lf 1008905279289163828) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095056) (lf 1103463281693196296) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309881) (lf 138004280197194) (lf 3309881) (lf 3309881))) (node (node (lf 120956816408716) (lf 8633995046589074866204) (lf 8191246185913173721150) (lf 120956816408716)) (node (lf 4765294601) (lf 126458870415456) (lf 4765294601) (lf 4765294601)) (node (lf 130307900137643) (lf 137998641659924) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359083) (lf 666609712812425228) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 1044953870201716748) (lf 4630618117)) (node (lf 3288670245) (lf 9150638995239772962856) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353681) (lf 1117024657037197376) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 134701180649508) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 119856096297024) (lf 8191246166121964421146) (lf 253963)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 131948912345174) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 138004682096688) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 92369446043676) (lf 7969885243834116915238) (lf 10256777031044682629126)) (node (lf 12819316894) (lf 12482953274) (lf 12819316894) (lf 12819316894)) (node (lf 13134604253569890156580) (lf 1103486371437723656) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293511) (lf 1103512765488545886) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 1116978477548732444) (lf 1044943978355015748) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 981886979388473402) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 138004279754772) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 7453160222693544607756) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 98961818288139) (lf 7305793440084505690132) (lf 188423)) (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 8486511192379956658252) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 1117004867103031372) (lf 882809985133166624) (lf 2214731789)) (node (lf 12550840499) (lf 1035926877187342388) (lf 12550840499) (lf 12550840499)) (node (lf 14832804045) (lf 8634112174264247173210) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 1130525565012131902) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 7527082315773431414812) (lf 7453367404769078444074) (lf 50031738707987)) (node (lf 13624713411) (lf 16107044928) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 1103463281961631756) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 8191102041038283653128) (lf 3375445) (lf 3375445))) (node (node (lf 3422904355) (lf 810740297675210792) (lf 1044957172628963398) (lf 3422904355)) (node (lf 1495239061920104516) (lf 981886980059775034) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192058031) (lf 1130514567211335702) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539325) (lf 855760899175350284) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 1008892084880637963) (lf 1044928581433901068) (lf 548875)) (node (lf 99517413499043) (lf 954855485616947240) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898132676) (lf 116554004594752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124957392) (lf 1130522264061280282) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1269899) (lf 14630469643) (lf 8781541974282720559126) (lf 1269899)) (node (lf 11068262641749675245580) (lf 9150503889449974857772) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511432038939215151126) (lf 8855419056655101018196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986733119) (lf 1130507971483648042) (lf 7986733119) (lf 7986733119))) (node (node (lf 10134659219) (lf 1035947767908483083) (lf 7453250307880231714852) (lf 10134659219)) (node (lf 171531867521064) (lf 9150539922645040398388) (lf 171531867521064) (lf 171531867521064)) (node (lf 53332689952801) (lf 9150639029324633423974) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 1103500669249847366) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236557) (lf 7527109337371195686940) (lf 127558247759920) (lf 18143888236557)) (node (lf 954875284410613892) (lf 819286) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880488) (lf 1130514566540247052) (lf 136355549880488) (lf 136355549880488)) (node (lf 3490145) (lf 7674737322161552801800) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 92368037134376) (lf 8191237151226128269324) (lf 1597579)) (node (lf 783718705347707014) (lf 1035920280117755944) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712209) (lf 123152013983808) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 114357061681184) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 918836583665713163) (lf 8191120065332397817882) (lf 112710479093893)) (node (lf 3288719399) (lf 8634085127377715462188) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007636) (lf 119853479051350) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 134703730999344) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 136347495727115) (lf 8191246171619522560036) (lf 10537312389)) (node (lf 1126002723126591642) (lf 1035926877187637300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 999913474338046032) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 9150539909450900865052) (lf 1044946176975650878) (lf 2214846491)) (node (lf 5973352517) (lf 15435874404) (lf 5973352517) (lf 5973352517)) (node (lf 9224444023324234498250) (lf 1130494775867523092) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3506539) (lf 666609713886167052) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 94564711235595) (lf 81367081943060) (lf 9463472261)) (node (lf 92919941079177) (lf 7822230229749414133804) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080987069898653840) (lf 8634031101774372962380) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2040053) (lf 1103489671851704356) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 128649974513675) (lf 1044949473094664218) (lf 1187979)) (node (lf 35737416605737) (lf 12080414772) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224371956933029675210) (lf 1080992560946430038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 1103490773108179006) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 756690506016423964) (lf 8191291208715307974694) (lf 10134659209)) (node (lf 4362592305) (lf 126456320278586) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219142) (lf 1103492968507588616) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490121) (lf 5460866824533992112136) (lf 3490121) (lf 3490121))) (node (node (lf 999903581552459926) (lf 9150638988642703196188) (lf 1044949475913236548) (lf 999903581552459926)) (node (lf 99740291233317385788735498) (lf 1053944574500143162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 137998775877654) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 6125012663782550487052) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 1035926877187244043) (lf 8781587009179482718228) (lf 1237127)) (node (lf 102815948431523) (lf 131952938975276) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486623812) (lf 1053954470105088076) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905708437736) (lf 1130507971215212582) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3288473609) (lf 116557293060180) (lf 999903577189629984) (lf 3288473609)) (node (lf 12550824083) (lf 7822338320538517733428) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 9150666044325327929434) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 1130534361105285182) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 8264952078723155656732) (lf 891817184522125360) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 119860458373196) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1130488178260787212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 891787497708060680) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 102265856147496) (lf 8191327260602071187536) (lf 12013838499)) (node (lf 1495239061920055308) (lf 1008908577824047162) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957436268718) (lf 1130525562327777302) (lf 131957436268718) (lf 131957436268718)) (node (lf 3441023) (lf 7305649320498383061004) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928083772227612) (lf 972854491231944716) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1053934678895493160) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854107422429315212) (lf 1053958868151468096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 134701180551200) (lf 974947) (lf 974947))) (node (node (lf 24740957921293) (lf 819211) (lf 855768595756744730) (lf 24740957921293)) (node (lf 1351106279510409228) (lf 8486457131592242069548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882133) (lf 8855446078252865290324) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640521278) (lf 1130514568553513002) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 891802890870849572) (lf 12013723795)) (node (lf 34638576050203) (lf 1053941275965440052) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 137998776573974) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 138004280164422) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305635340) (lf 8633913981795782049820) (lf 7453367415764194721854) (lf 1279039888305635340)) (node (lf 98531217821735768159698950) (lf 16643981398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1130525561656688652) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 7969930263337716285448) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 92365687947275) (lf 8781541968785162420236) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8634058103580927934504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7583965261) (lf 126450683117632) (lf 7583965261) (lf 7583965261)) (node (lf 2056419) (lf 134705073340448) (lf 2056419) (lf 2056419))) (node (node (lf 7526974222789667537028) (lf 981886982677020730) (lf 999883785980215322) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1116987273641754668) (lf 4228243499) (lf 4228243499)) (node (lf 50033349713947) (lf 1117012562409111638) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 138002668585008) (lf 3178765) (lf 3178765))) (node (node (lf 14295408773) (lf 1080990361923141643) (lf 909818389160394790) (lf 14295408773)) (node (lf 4362592315) (lf 8634112153373526245428) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 1071971068376105040) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 8634058096983858167836) (lf 8781587032269226901566) (lf 2080595991)) (node (lf 1477229061658427460) (lf 128658296356966) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 9224444022773874507946) (lf 1103486372243030036) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3408241) (lf 7453151215494289850380) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 12080701492) (lf 936830091722489876) (lf 10000375941)) (node (lf 92919873962120) (lf 8633886968994110799916) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107603027) (lf 1008918473160179788) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 1130514568150859812) (lf 991351) (lf 991351))) (node (node (lf 1302667) (lf 136347495432203) (lf 909818389160312864) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 136351522422836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9224371956382669815962) (lf 8486511200076538052698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 1130514569895690302) (lf 3244315) (lf 3244315))) (node (node (lf 10067542152) (lf 94568469331996) (lf 891806189405732906) (lf 10067542152)) (node (lf 1441187619047604256) (lf 13690830912) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643271) (lf 1103500665089097736) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375437) (lf 8191029983444245594120) (lf 3375437) (lf 3375437))) (node (node (lf 10625612834976808796176) (lf 7527046293573482151976) (lf 1071984267817238596) (lf 10625612834976808796176)) (node (lf 129207314768067) (lf 8043699252721969889338) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960551) (lf 1130496975025029142) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751537157) (lf 1116991671687872523) (lf 7010456384819777716246) (lf 2751537157)) (node (lf 129205167055019) (lf 8633913990591875072044) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308436063486509076) (lf 9150639015030982262860) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056427) (lf 1130512369261789222) (lf 2056427) (lf 2056427))) (node (node (lf 5436219409) (lf 1053958870097805396) (lf 936856480001851424) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 918833286741590068) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338127) (lf 1117015860944076896) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 1130517868833275972) (lf 3227943) (lf 3227943))) (node (node (lf 102814874558611) (lf 9150395794262824747036) (lf 127556100014128) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 131955086458956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 1130493675819008012) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473751) (lf 1071931485487235080) (lf 3473751) (lf 3473751))) (node (node (lf 12013887651) (lf 11274993704) (lf 1071984269159415896) (lf 12013887651)) (node (lf 121509793849541) (lf 1080966172667314234) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 137999044313114) (lf 62129856716849) (lf 62129856716849)) (node (lf 9060515851) (lf 6272640659568023879692) (lf 9060515851) (lf 9060515851))))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 7453340366678639755276) (lf 1335429)) (node (lf 810742502000967812) (lf 918826688732299304) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6376005711) (lf 6711590976) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 16442064928) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 16107233392) (lf 7010510430214329516058) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1008900880974135340) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288981) (lf 1080980466318475348) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 138004279935018) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 1080987063388209163) (lf 7453340379872779288612) (lf 1220629)) (node (lf 1414164371814563866) (lf 981883681524891700) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179345) (lf 138001460928574) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 1130517869235929162) (lf 3391797) (lf 3391797))) (node (node (lf 121506572230805) (lf 981870486714056732) (lf 1044942878440718398) (lf 121506572230805)) (node (lf 15436669062) (lf 128657491050586) (lf 15436669062) (lf 15436669062)) (node (lf 1630361895557480490) (lf 1103512759985618956) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359079) (lf 1044953869933281288) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 8781559983183671934988) (lf 2483101701)) (node (lf 22542605918217) (lf 1116985074618499112) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901350691461298487312) (lf 1053968763756265536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 138004682096672) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 112155286831115) (lf 8191210137324945391642) (lf 139275)) (node (lf 7449600047) (lf 9150666019036560490540) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 1080987063388209238) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 138003608223792) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283269) (lf 1117021358502264843) (lf 7231979452087373643814) (lf 117110136283269)) (node (lf 4228341791) (lf 9150666023434607001652) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 1130496974085505032) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 134705745428568) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 8634085118581622439964) (lf 1044957172092092478) (lf 6375596055)) (node (lf 1663051) (lf 136355146301546) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1103496267847827476) (lf 16175177933) (lf 16175177933)) (node (lf 3539313) (lf 1044916486805815308) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221666949) (lf 98960341893131) (lf 7453223277486374420500) (lf 13221666949)) (node (lf 127554691563656) (lf 112161729380396) (lf 127554691563656) (lf 127554691563656)) (node (lf 14295916691) (lf 8265123241897275113548) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 1103503965503078436) (lf 974935) (lf 974935))) (node (node (lf 1433759) (lf 112156897542155) (lf 909820588183601184) (lf 1433759)) (node (lf 1466419) (lf 954862082686713908) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 1035947767908565082) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 972881980969123902) (lf 3391773) (lf 3391773))) (node (node (lf 14496727176) (lf 8486276978811053899804) (lf 7969849217236121141290) (lf 14496727176)) (node (lf 5033746499) (lf 15033172032) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 138004279656456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 1044925282630533128) (lf 3539277) (lf 3539277))) (node (node (lf 1335331) (lf 9150359772062875484200) (lf 8781587036667273412678) (lf 1335331)) (node (lf 8634058123378647646346) (lf 8634031091878768312378) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927759) (lf 1103489670912180246) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 7969687071156861091852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342585993) (lf 524299) (lf 7969741119849947774998) (lf 11342585993)) (node (lf 8633913991695816810634) (lf 1053936877918748716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 9002984002601856041108) (lf 116554944135252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056429) (lf 1103500667102363686) (lf 2056429) (lf 2056429))) (node (node (lf 114358941221000) (lf 119852807929867) (lf 972886377069330464) (lf 114358941221000)) (node (lf 1098977826827436180) (lf 9150503893848021368884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034212570) (lf 9150639026026098540640) (lf 15034212570) (lf 15034212570)) (node (lf 3162411) (lf 134705745264708) (lf 3162411) (lf 3162411))) (node (node (lf 120409073868947) (lf 10469687324) (lf 127556502716464) (lf 120409073868947)) (node (lf 6778691653) (lf 123159530176596) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803303) (lf 134699570036748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440987) (lf 7969849198544423469064) (lf 3440987) (lf 3440987))) (node (node (lf 55528894275619) (lf 126455112319016) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871693) (lf 9150639005135377612858) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723467824) (lf 137999044444186) (lf 202317723467824) (lf 202317723467824)) (node (lf 10470088732) (lf 8781397853597086302220) (lf 10470088732) (lf 10470088732)))))) (node (node (node (node (node (lf 286725) (lf 954848888546885643) (lf 7674611223571009454092) (lf 286725)) (node (lf 55528894275589) (lf 8633913988392851816488) (lf 55528894275589) (lf 55528894275589)) (node (lf 130306155323533) (lf 1053954470104891456) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367919587536) (lf 1130514567479771162) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 352267) (lf 1106006) (lf 7969849206241004863510) (lf 352267)) (node (lf 26941055131661) (lf 8486421102795223040044) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 137455329968348) (lf 1130534359494672422) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3422740499) (lf 136347495612427) (lf 7453232293481722200100) (lf 3422740499)) (node (lf 8120705065) (lf 8486457135990288580660) (lf 8120705065) (lf 8120705065)) (node (lf 1843297) (lf 1080992560946430052) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 1130514570432561222) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539877081226) (lf 131951865233436) (lf 999917870841004080) (lf 8043618172539877081226)) (node (lf 954875284410613892) (lf 136353669906516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1117024664621465768) (lf 1130511268005314572) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375457) (lf 7674728314962298044424) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 92363272028171) (lf 8781505939988143390732) (lf 1597575)) (node (lf 10847144907794593103878) (lf 8486457129393218813992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 119853479051328) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 134703462531104) (lf 2007267) (lf 2007267))) (node (node (lf 112710479126669) (lf 16644137080) (lf 7305676349792728727578) (lf 112710479126669)) (node (lf 129753983254668) (lf 8634058105779951190060) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101272277) (lf 8855491114249139077204) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 138001863180336) (lf 3482023) (lf 3482023))) (node (node (lf 14295408787) (lf 128649974808587) (lf 7305793448880598712356) (lf 14295408787)) (node (lf 1126004372998078634) (lf 8634085131775761973300) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709958062288) (lf 1130484879457419272) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359035) (lf 1130534361910591562) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 9150503880653881835548) (lf 1044943977952362558) (lf 990878240020267148)) (node (lf 5973352519) (lf 128657893703776) (lf 5973352519) (lf 5973352519)) (node (lf 131407411962059) (lf 1103472078591655956) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391851) (lf 6051198665889813790732) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 94563771711499) (lf 8781650055176219508748) (lf 2483200005)) (node (lf 26940786647049) (lf 98967589650476) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429430988) (lf 8265096220299510841420) (lf 131956429430988) (lf 131956429430988)) (node (lf 958565) (lf 137999715532836) (lf 958565) (lf 958565))) (node (node (lf 385035) (lf 123151745286155) (lf 7674755346455666966554) (lf 385035)) (node (lf 16040452263) (lf 12080300084) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 136347495727190) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 882809988421550142) (lf 3293455) (lf 3293455))) (node (node (lf 1252047977422446598) (lf 7822176177757792567324) (lf 8191246172719034187814) (lf 1252047977422446598)) (node (lf 105015844126878) (lf 119859250413626) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603345245796859940) (lf 1130507969201946632) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3342663) (lf 1130534363252768862) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 8634112140179386712092) (lf 8781541999571487998020) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 1008908577555349562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1103512760522489876) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 8191029985643268849676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 1008905281637974068) (lf 7969876226739257507860) (lf 319495)) (node (lf 90068884532267569981440010) (lf 11543543852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369477) (lf 8634085144969901506636) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988264583256) (lf 1130496976098770982) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473613) (lf 981901273039798283) (lf 891817184522125344) (lf 3288473613)) (node (lf 12148170915) (lf 1053941275965259828) (lf 12148170915) (lf 12148170915)) (node (lf 14832803997) (lf 8855473103149164445786) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 134705745215550) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 7822230220953321111580) (lf 7674755355251759988778) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 16643981376) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 1130484879725854732) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 1044926382142177288) (lf 3391829) (lf 3391829))) (node (node (lf 6644129827) (lf 810740298614734888) (lf 1071984267951456326) (lf 6644129827)) (node (lf 12248998395249496195084) (lf 8486484160886587736122) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411994799) (lf 936831193717538838) (lf 131407411994799) (lf 131407411994799)) (node (lf 3359103) (lf 909804095509102604) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 85770967482396) (lf 8781415867995595816972) (lf 286739)) (node (lf 99517413531813) (lf 92364748619816) (lf 99517413531813) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 981901273039798336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506990739664) (lf 1130525562596212762) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1400971) (lf 15033491552) (lf 1044949472826228758) (lf 1400971)) (node (lf 1351106279510458404) (lf 954857684774584364) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1777753) (lf 9150566961834990714964) (lf 1777753) (lf 1777753)) (node (lf 7449862207) (lf 1130511270018580522) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403094675) (lf 1053962166686400523) (lf 7674611236765148987428) (lf 10403094675)) (node (lf 1531963) (lf 981883680853770292) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 9150666050922397696102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 1103503967784779846) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 8043618171436002656284) (lf 1071978764487606320) (lf 15944730714125)) (node (lf 116561924366468) (lf 15435874390) (lf 116561924366468) (lf 116561924366468)) (node (lf 1925227) (lf 1103496267310956556) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7969885227341442498568) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1008898684568207400) (lf 7453376395475658784780) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1080956277062549544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223439) (lf 1053965465221333056) (lf 6510223439) (lf 6510223439)) (node (lf 2023651) (lf 134704133701664) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 954865381221548043) (lf 8781415875692177211418) (lf 112711552835717)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 1035947767908483158) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 138002265882672) (lf 3227913) (lf 3227913))) (node (node (lf 12147990677) (lf 136348770959460) (lf 8191291207615796346916) (lf 12147990677)) (node (lf 9224227823600260169882) (lf 1053941275965554740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181475939) (lf 134699301470216) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 1103503968455868496) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 1053928081825906716) (lf 7969930293024530235454) (lf 2214846487)) (node (lf 5436383241) (lf 15704342628) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234498218) (lf 1130496974890811412) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539307) (lf 7010429357724455305228) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 855765297221861396) (lf 10000343173)) (node (lf 128104447402149) (lf 810742496698466348) (lf 128104447402149) (lf 128104447402149)) (node (lf 131956429430928) (lf 8855392030659290234956) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007253) (lf 1103490771363348516) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 131948912050183) (lf 8781650062872800903194) (lf 1187975)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (node (lf 9224371956933029675162) (lf 1117021358502264918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 1130512370872401982) (lf 3277079) (lf 3277079))) (node (node (lf 14563860629) (lf 8633832917002489233436) (lf 8781587019075087368230) (lf 14563860629)) (node (lf 4362592289) (lf 128655343566906) (lf 4362592289) (lf 4362592289)) (node (lf 13208400242012121219110) (lf 1130514566271811592) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 5682227753418909384712) (lf 3162443) (lf 3162443))) (node (node (lf 53328528793629) (lf 9150666010240467468316) (lf 8191327254005001420868) (lf 53328528793629)) (node (lf 120410282221763) (lf 1080966172667019322) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211047) (lf 1103472078725873686) (lf 7584211047) (lf 7584211047)) (node (lf 3449251) (lf 6272586616372495335436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 1053941277911760948) (lf 8781650059574266019860) (lf 1368199)) (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 12544308436063486623764) (lf 1117004865827799116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905708437720) (lf 1103489671985922086) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957257) (lf 116554944118795) (lf 127556100014112) (lf 5435957257)) (node (lf 1482805) (lf 918833285802065972) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 1035951066443448416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293473) (lf 1103490773510832196) (lf 3293473) (lf 3293473))) (node (node (lf 87421711769747) (lf 810733701544968220) (lf 936853181466918960) (lf 87421711769747)) (node (lf 15235342531) (lf 123158993305676) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 134699569905676) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 909801896485978120) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 11274813480) (lf 1044953874765119568) (lf 15235063971)) (node (lf 114912724082885) (lf 8634085135074296856634) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436235950) (lf 134705744887830) (lf 131957436235950) (lf 131957436235950)) (node (lf 3473791) (lf 7453223273088327909388) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1106053) (lf 1053928081825431563) (lf 1071933684510490636) (lf 1106053)) (node (lf 810742502202319010) (lf 1080956277062369320) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8707854109071898083468) (lf 1117009263874179136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 137999715434528) (lf 974931) (lf 974931))) (node (node (lf 42334217805837) (lf 15436144742) (lf 936833390257373210) (lf 42334217805837)) (node (lf 95119232770189) (lf 8634031084182186917932) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510288983) (lf 9150593983432754987092) (lf 6510288983) (lf 6510288983)) (node (lf 210014103650366) (lf 1103496269324222506) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161207443) (lf 123152013983755) (lf 909817289648767012) (lf 14161207443)) (node (lf 32439015923739) (lf 1080962874132316212) (lf 32439015923739) (lf 32439015923739)) (node (lf 12986944728738332016672) (lf 16845283360) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260721) (lf 1103512763877933126) (lf 3260721) (lf 3260721))) (node (node (lf 1279038238836817932) (lf 8855274910680699322396) (lf 7674728344649111994430) (lf 1279038238836817932)) (node (lf 13356253318) (lf 123159932829786) (lf 13356253318) (lf 13356253318)) (node (lf 1630363545429098570) (lf 134705744805900) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 8191291192222633558024) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 1035920282332479528) (lf 7674755338759085572108) (lf 1089541)) (node (lf 1384489) (lf 8486511172588747358248) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 128649974808640) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 138003608223776) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 102261292744715) (lf 7231979445490303877146) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8634112148975479734316) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 123152013983830) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 134704670638128) (lf 3195149) (lf 3195149))) (node (node (lf 14295670933) (lf 1117019159478976523) (lf 972868784883105830) (lf 14295670933)) (node (lf 4362592303) (lf 8855473082258443518004) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 1103473177297993736) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 1103512764549021776) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 9150566931048665137180) (lf 8191327250706466537534) (lf 4228112411)) (node (lf 1477229060987322376) (lf 131956831289446) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175177963) (lf 1130507970007253012) (lf 16175177963) (lf 16175177963)) (node (lf 3441009) (lf 7674512144379207122956) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074117765) (lf 12080021515) (lf 999880487445200916) (lf 11074117765)) (node (lf 127554691580068) (lf 9150395803058917769260) (lf 127554691580068) (lf 127554691580068)) (node (lf 6107619411) (lf 1035940071327055948) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 1103496268921569316) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 954875276826345483) (lf 972868784883023904) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 837768491032854580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305051) (lf 8634085152666482901082) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 936853183950094398) (lf 3277083) (lf 3277083))) (node (node (lf 118757323341960) (lf 7822194192156302082076) (lf 972870983906361386) (lf 118757323341960)) (node (lf 1597507) (lf 14227767360) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 1103503963624030216) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 7453223270889304653832) (lf 3440973) (lf 3440973))) (node (node (lf 10625756950164884652048) (lf 7822194198753371848744) (lf 7969930297422576746566) (lf 10625756950164884652048)) (node (lf 981896882577490058) (lf 8265096210403906191418) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 134700241125398) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 7305604284502109274124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 1116991672963498036) (lf 82466593570838) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 94563771875372) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056411) (lf 1130514568285077542) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 1053958868151468043) (lf 972885277557686304) (lf 9731940489)) (node (lf 99517816152213) (lf 8486421107193269551156) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087639) (lf 8634112177562782056544) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 1103500669115629636) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 102265050841116) (lf 1071961172301299760) (lf 120407060603027)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1103473177566429196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490135) (lf 7231979435594699227144) (lf 3490135) (lf 3490135))) (node (node (lf 15235113123) (lf 119858042454056) (lf 15235113123) (lf 15235113123)) (node (lf 130305886871749) (lf 1116994970223149114) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713616) (lf 1130493676758532122) (lf 202317723713616) (lf 202317723713616)) (node (lf 126452897726475) (lf 7010510422517748121612) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1597573) (lf 774711497837576203) (lf 7674701295563557027852) (lf 1597573)) (node (lf 810742502202318980) (lf 918826689671823400) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7449747535) (lf 128649974693952) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 16844718112) (lf 679987) (lf 679987))) (node (node (lf 86321394720901) (lf 16107044875) (lf 7453232287984164061210) (lf 86321394720901)) (node (lf 95119165653132) (lf 1053936877918928940) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769429) (lf 1117009263874310228) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 1130534359763107882) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 1117015860944044043) (lf 7674701308757696561188) (lf 29139004465171)) (node (lf 1414162721943142426) (lf 8634058110177997701172) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709890961617) (lf 138003608412254) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 999910175803162698) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230797) (lf 85768618377244) (lf 8781532989073698357310) (lf 121506572230797)) (node (lf 126457193447558) (lf 131956025983066) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407546245323) (lf 1130534357749841932) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408231) (lf 1044957168468213768) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 837764092583575563) (lf 8191291194421656813580) (lf 4630585349)) (node (lf 3288670247) (lf 8634112146776456478760) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353741) (lf 1080990361923141696) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 1103473179177041956) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 116553870213131) (lf 1044939577489866778) (lf 253969)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (node (lf 12765570287405265141786) (lf 1117015860944044118) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 16443572272) (lf 3162383) (lf 3162383))) (node (node (lf 7822230220957683957892) (lf 1117021359777448042) (lf 7453340380972290916390) (lf 7822230220957683957892)) (node (lf 11732417495893935505438) (lf 12482773050) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1603345245797105732) (lf 134699301601288) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3547567) (lf 1103512765085892696) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1035913683048103964) (lf 1071984267414585406) (lf 6375858207)) (node (lf 58829979623499) (lf 136355548954736) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1103500665894404116) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 8781316788803793485836) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 918833285130780683) (lf 7453232284685629177876) (lf 13221798021)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 8634058123372137234508) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 1130525563267301412) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206245867654) (lf 1035940071326973963) (lf 108856349163552) (lf 783713206245867654)) (node (lf 3959857203) (lf 98961818386484) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 1053962166686482522) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1103500668712976446) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 8633850931400998748188) (lf 8191210146121038413866) (lf 1269787)) (node (lf 5570650179) (lf 819264) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 1103512759717183496) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7305658325498614562824) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 98967321215016) (lf 8191327255104513048646) (lf 2617548835)) (node (lf 1053962173196812426) (lf 8855392020763685584954) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 1130511268676403222) (lf 7449927727) (lf 7449927727)) (node (lf 3441021) (lf 8191048000041778364428) (lf 3441021) (lf 3441021)))) (node (node (node (lf 756683911430455428) (lf 1138752) (lf 1044926383081701398) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 1116987273641459756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002017000365523092) (lf 1035944469373567060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 1130525563401519142) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 123151745466379) (lf 972891874627551264) (lf 1204243)) (node (lf 134152566636692) (lf 954862082821095476) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269373598) (lf 9150666047623862812768) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 138004280148036) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 119857237147676) (lf 972886377069330480) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 14227898452) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 137998104920076) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473755) (lf 8191210127429340741640) (lf 3473755) (lf 3473755))) (node (node (lf 29140078370853) (lf 128654135607336) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301381) (lf 954875276826345536) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192107241) (lf 1130507970409906202) (lf 132507192107241) (lf 132507192107241)) (node (lf 10469212171) (lf 7010528436916257636364) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 155659) (lf 85767678558219) (lf 7969759128750899150860) (lf 155659)) (node (lf 95119098552483) (lf 9150422822457658785832) (lf 95119098552483) (lf 95119098552483)) (node (lf 121509793800333) (lf 1080976068271767616) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990184) (lf 936833392740794394) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 614411) (lf 704523) (lf 8191210135125922136086) (lf 614411)) (node (lf 24741897609229) (lf 8633995055385167888428) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 981901273710936148) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986864223) (lf 138000118186026) (lf 7986864223) (lf 7986864223))) (node (node (lf 3422773267) (lf 1008926169741606923) (lf 1044926384021225508) (lf 3422773267)) (node (lf 171528109326376) (lf 8634031088580233429044) (lf 171528109326376) (lf 171528109326376)) (node (lf 53332690018385) (lf 1117021358502264932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 1103496271203270726) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 136349911810076) (lf 127557845057584) (lf 1286173)) (node (lf 112163408068740) (lf 14630469718) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957033582760) (lf 1103490769752735756) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408225) (lf 7969876220142187741192) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 954855489039663144) (lf 7305793435686459179020) (lf 1204363)) (node (lf 127004935774371) (lf 1008898681950879784) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731143) (lf 1053962166686400576) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 138001997414432) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 102258876825607) (lf 7453250302382673575962) (lf 112711552868493)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 16711885013) (lf 9150639019429028773972) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 134703462531120) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626131) (lf 131950455947364) (lf 7969876235535350530084) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 8855446060660679245876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709823844560) (lf 1103464381204840456) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391803) (lf 972891876573773904) (lf 3391803) (lf 3391803))) (node (node (lf 120956816359564) (lf 954848889621086236) (lf 8781541996272953114686) (lf 120956816359564)) (node (lf 5436399625) (lf 131956428636256) (lf 5436399625) (lf 5436399625)) (node (lf 131407411765419) (lf 1130493676355878932) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441003) (lf 6124985642184786214924) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 981879282806915083) (lf 1071984264059142156) (lf 4630683653)) (node (lf 2751766537) (lf 810742495222071340) (lf 2751766537) (lf 2751766537)) (node (lf 123159329734800) (lf 954875277900152908) (lf 123159329734800) (lf 123159329734800)) (node (lf 958549) (lf 1103486373316771876) (lf 958549) (lf 958549))) (node (node (lf 385055) (lf 6711410699) (lf 8781559990880253329434) (lf 385055)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 1053968763756265558) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 1103489673596534846) (lf 3326223) (lf 3326223))) (node (node (lf 10256777031044682629126) (lf 756690505076899868) (lf 7969903258232626429990) (lf 10256777031044682629126)) (node (lf 12819218590) (lf 123157785346106) (lf 12819218590) (lf 12819218590)) (node (lf 1892455) (lf 1103489669972656136) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 134706148212846) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 7969930296323065118788) (lf 14966579351)) (node (lf 99740291233317385855918090) (lf 102261292793914) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211051) (lf 1130534358286712852) (lf 7584211051) (lf 7584211051)) (node (lf 3375481) (lf 8781325796003048243212) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 98965107015732) (lf 8191237155624174780436) (lf 581639)) (node (lf 102816082665643) (lf 126455380754476) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 9150593979034708475980) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 134701314867238) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 936853181466918944) (lf 5435957261)) (node (lf 12148170899) (lf 1080962874132135988) (lf 12148170899) (lf 12148170899)) (node (lf 14832738461) (lf 8855491117547673960538) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 138004280098878) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 810733700605444124) (lf 8191264189316566958122) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 116561923440716) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 693631316280950796) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 7453250292487068925960) (lf 3424597) (lf 3424597))) (node (node (lf 11208532131) (lf 8486313014205142695976) (lf 8191291228506517274698) (lf 11208532131)) (node (lf 1495239061920104460) (lf 8634058113476532584506) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436268774) (lf 1103496267982045206) (lf 131957436268774) (lf 131957436268774)) (node (lf 3383707) (lf 999876089398689804) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 85768618082315) (lf 891789696731316236) (lf 548883)) (node (lf 95119098552453) (lf 1008898681950699560) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707800064226900869260) (lf 1008922871206674496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 138004279803930) (lf 958563) (lf 958563))) (node (node (lf 1663115) (lf 15033171979) (lf 1044953870872805398) (lf 1663115)) (node (lf 1351106279510458380) (lf 8265096202707324796972) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53332287348821) (lf 1008922871475208276) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652382) (lf 1103490771766001706) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 1053962168901124186) (lf 7969759141945038684196) (lf 12013707411)) (node (lf 34638576115755) (lf 1008905279020646452) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 9150666053121420951658) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 1130525565549002822) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 8264979100320919928860) (lf 130857453862960) (lf 18143888187405)) (node (lf 1630279) (lf 15704342614) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 1103500665357533196) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 8191246156226359771144) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1008898681950502923) (lf 7969885229540465754124) (lf 1597587)) (node (lf 1035920284480454790) (lf 1116985074618384424) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 1080987063388209216) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 138002668584992) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 102260353220619) (lf 936833390257504282) (lf 112711552966797)) (node (lf 7449485359) (lf 1035922479141126188) (lf 7449485359) (lf 7449485359)) (node (lf 52232909905995) (lf 1053962166686400598) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 114357061681200) (lf 3260681) (lf 3260681))) (node (node (lf 14295474325) (lf 1053968765702455398) (lf 8191327236412815376420) (lf 14295474325)) (node (lf 1564735) (lf 1080962874132430900) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 137997836353544) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 1130525566220091472) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 1116978477548617756) (lf 8191291221909447508030) (lf 4228128799)) (node (lf 5973254153) (lf 16107044964) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234301610) (lf 134700106907668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 882786895388737556) (lf 11074084997)) (node (lf 128104447402121) (lf 810742497637990444) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 1130512369127571492) (lf 2007221) (lf 2007221))) (node (node (lf 1302673) (lf 131948912050187) (lf 765702099425329184) (lf 1302673)) (node (lf 62126769446957) (lf 128654940913716) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029609626) (lf 1117024657037197398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 909831586185822270) (lf 3293463) (lf 3293463))) (node (node (lf 14563860617) (lf 9150341751067296202780) (lf 1044953871946547238) (lf 14563860617)) (node (lf 35738356162593) (lf 131953878499386) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 1103496267042521096) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 6051162634893771505672) (lf 3195211) (lf 3195211))) (node (node (lf 53328528777233) (lf 94569274638376) (lf 1044953873959813188) (lf 53328528777233)) (node (lf 129206375243971) (lf 1116994970222854202) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584211023) (lf 1130493676490096662) (lf 7584211023) (lf 7584211023)) (node (lf 3473785) (lf 693631311650439180) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 1053941275965161483) (lf 1071984264596013076) (lf 1630343)) (node (lf 129205167038635) (lf 837764092986343468) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762974708232082422267924) (lf 8634112166567665778764) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121531563521933528) (lf 1130511269750145062) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288604689) (lf 1035944471588290644) (lf 1071961172301299744) (lf 3288604689)) (node (lf 3557187605) (lf 8043699249423435006004) (lf 3557187605) (lf 3557187605)) (node (lf 6510338139) (lf 1053965465221365856) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 1130512371275055172) (lf 3162407) (lf 3162407))) (node (node (lf 102815008792731) (lf 8486313007608072929308) (lf 972881979022753840) (lf 102815008792731)) (node (lf 14161633475) (lf 13691027532) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 137998104789004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 972852292208689160) (lf 3408215) (lf 3408215))) (node (node (lf 11476983971) (lf 112161460944936) (lf 8781650092559614853200) (lf 11476983971)) (node (lf 121510062301387) (lf 1035930175722520634) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407344877742) (lf 138004279771158) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506559) (lf 7674584201973245181964) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 1080949679992307723) (lf 7231979437793722482700) (lf 1138821)) (node (lf 774711505958748292) (lf 1116985074618204200) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436465227) (lf 119852807929920) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 137999849668640) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 15704342539) (lf 999883785980084250) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 9150539918246993887276) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769431) (lf 1035944469373681748) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 1130517867088445482) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1035951066443415563) (lf 972867685371478052) (lf 12013756563)) (node (lf 1414164371814629418) (lf 1116991671688151092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401054597152) (lf 138000118751274) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309873) (lf 1130534361642156102) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305586188) (lf 918820090991345692) (lf 7969876249829001691198) (lf 1279039888305586188)) (node (lf 126457193447558) (lf 14630551642) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545429098538) (lf 138004279689228) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 1044949471886704648) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 1080956278606266408) (lf 8191264172823892541452) (lf 872488965)) (node (lf 26940786663461) (lf 9150593959243499175976) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 131948912345152) (lf 7584096337) (lf 7584096337)) (node (lf 2056371) (lf 16443572256) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980976582794) (lf 1053944574500093963) (lf 7305766421785276301338) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 1035951066443415638) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 138003205521456) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 1080992562489983082) (lf 999890383049981990) (lf 99516339626117)) (node (lf 4362592287) (lf 8855491096656953032756) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 1130494775062216712) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 1130534362313244752) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1008892085149630492) (lf 1044953873557159998) (lf 6375596059)) (node (lf 1477229061658427400) (lf 136354877866086) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 15906726093) (lf 1103489670777962516) (lf 15906726093) (lf 15906726093)) (node (lf 3457393) (lf 7969660049559096819724) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 837768490630152203) (lf 7231862348601457147924) (lf 13221601413)) (node (lf 1044928033423917192) (lf 102266124582956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698586323) (lf 1053954470104973388) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 1130517866685792292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 981896874993221643) (lf 1071947978161569824) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 837768493448773684) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853205) (lf 8855446081551400173658) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 1103496270666399806) (lf 3293467) (lf 3293467))) (node (node (lf 14496743572) (lf 8043555121041219354652) (lf 7231979454286396899370) (lf 14496743572)) (node (lf 4765294659) (lf 704576) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 1130525561388253192) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 7969732104954111623176) (lf 3457357) (lf 3457357))) (node (node (lf 87046201075363972919820304) (lf 774711500656181288) (lf 8191291226307494019142) (lf 87046201075363972919820304)) (node (lf 1053954476615417994) (lf 954865382295502906) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 137998776008726) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 7453178237092054122508) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9731907717) (lf 12482723851) (lf 855766396733489174) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 981879282807078956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002018649834406084) (lf 981901273039814740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 1103496269055787046) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 1117009263874179083) (lf 999906875724562464) (lf 14026940557)) (node (lf 134152566751396) (lf 8633995059783214399540) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376087631) (lf 9150621011627589025888) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 1103503967650562116) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 112160655638556) (lf 891820483057057840) (lf 120409073885339)) (node (lf 5704884293) (lf 14227783764) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266164902) (lf 1130494775330652172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 7305766411889671651336) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 123156577386536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 8634112156672061128762) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713584) (lf 1130494776270176282) (lf 202317723713584) (lf 202317723713584)) (node (lf 128651921014795) (lf 7453232280287582666764) (lf 128651921014795) (lf 128651921014795))))) (node (node (node (node (lf 1138823) (lf 774711504212951080) (lf 7969849200743446724620) (lf 1138823)) (node (lf 10846892702916925472774) (lf 9150503887250951602216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302214727) (lf 131948912230464) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 138001460477984) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95117487743109) (lf 16643981319) (lf 8191102050933888303130) (lf 95117487743109)) (node (lf 129753983303844) (lf 1080958476085805100) (lf 129753983303844) (lf 129753983303844)) (node (lf 8120901717) (lf 8634112170965712289876) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 134702925594672) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465157) (lf 1117015862219309152) (lf 7969849213937586257956) (lf 29139004465157)) (node (lf 105015911276715) (lf 8855419039062914973748) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764496) (lf 1103458883646619656) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178809) (lf 1130525565817438282) (lf 3178809) (lf 3178809))) (node (node (lf 86321998758028) (lf 1053928081825726492) (lf 7674737351848366751806) (lf 86321998758028)) (node (lf 5436399685) (lf 136354072559706) (lf 5436399685) (lf 5436399685)) (node (lf 131407546245291) (lf 1130488178797658132) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424615) (lf 5534689831825006821388) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 94562295316491) (lf 1044949472155140108) (lf 1409392645)) (node (lf 26940786663433) (lf 8855473075661373751336) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085556881) (lf 1080992560946430016) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 1130494776941264932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385041) (lf 5771886603) (lf 8781505947684724785178) (lf 385041)) (node (lf 12819226795) (lf 12080119860) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 126450683117654) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 16846225456) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 6346436651858344083484) (lf 7969849215037097885734) (lf 1237015)) (node (lf 105015844126878) (lf 112162668904506) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603345245797105700) (lf 137997836484616) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3227975) (lf 134705745477726) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 1053928081826021404) (lf 7674737355146901635140) (lf 10671579287)) (node (lf 58829979639883) (lf 954865381221597242) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 1103503964429336596) (lf 15906480301) (lf 15906480301)) (node (lf 3391859) (lf 6272568601973985820684) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 954862086109429812) (lf 7453250299084138692628) (lf 1105927)) (node (lf 58827831877675) (lf 11543429164) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 134705745002532) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1053954470104891403) (lf 118753161773088) (lf 1187857)) (node (lf 3557187619) (lf 981883680853590068) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 1080983764853358682) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 1130522266477199422) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 1044939578563608618) (lf 50031738724379)) (node (lf 6644392003) (lf 15435874368) (lf 6644392003) (lf 6644392003)) (node (lf 128108608413863) (lf 1130534357481406472) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 7453232278088559411208) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 810740296198815784) (lf 1044953874094030918) (lf 2885984291)) (node (lf 1679437) (lf 9150539925943575281722) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 1103490770423824406) (lf 132507192090855) (lf 132507192090855)) (node (lf 3473789) (lf 8781343810401557757964) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1138699) (lf 13690830859) (lf 855766396733620246) (lf 1138699)) (node (lf 8633913991695749628042) (lf 7822338316140471222316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834291348) (lf 1053958868151484500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 134705745018918) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 126450683002891) (lf 127557308121120) (lf 1543675923)) (node (lf 4362510377) (lf 8043735278220454035508) (lf 4362510377) (lf 4362510377)) (node (lf 123160269373598) (lf 1053968763756265572) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244331) (lf 1103512763743715396) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 10469802012) (lf 972888576092618800) (lf 8043492070650799079562)) (node (lf 117111747289283) (lf 126458065109076) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835915945) (lf 1103486371706159116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490139) (lf 1044939576281907208) (lf 3490139) (lf 3490139))) (node (node (lf 55528357437477) (lf 131952670539816) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323589) (lf 981896874993221696) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107217) (lf 1103489671180615706) (lf 132507192107217) (lf 132507192107217)) (node (lf 837755296490422283) (lf 7231889365801174908940) (lf 837755296490422283) (lf 837755296490422283)))))))
set_option maxRecDepth 524288 in
private def p40009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6346b753a581de35ba9d1c6730bdd4e86131939381924c0437e537fa7264dfc6bc539f884e108c20e80692702362c02592b2a73b19d43398e9324c63a429cdc6750ce60f649c083df273300dc04c539780ca4b2c11185491d214e563e286f29a6708dc11f8d32a7270a241428e40a7231ba49c7c7c50d594c3e032823f261d4e362c88e74a71739d49318e72a65f018c0a3c0c9265e051a9c4c675090e140c73e53878e1e0b629c2c5c705b14e0e3f38724a70319d4339808f24c60f646c483f11e1130f607780eb1a5d30ee3398c3b0b9a30f29bfc2831ae54df673a85491e094dee3ea86b4a58b4b1416a5379874e39e29bbc0ef1c2d489630f8679244a1ef29bac7e50d254dce3219366a6e348443c752e78c3e4b9c3c7536fa4ae14fa3eec7dd0cf14db607b805501614bde97b935ea6d71f5437e532da65a1bca9b4c06526a54d9e3ec87e58d4e1f929b2c1ab0316032404c93638d7a1f4c359536181ca0a2416a535f8112012c05852f78cfa4bda9aec67d009601340d2535b8846109c78246a181921a84363469b8d364d6636080c8a6af1f1439f535583b609fa9a9c1e104414b9604486750ce64b929a8d34f043d4ca699486f4a69f1bd40819328a69b0d6c2438392a6974b8c75d53498cea19cc2118427268f3ab49318ea8a593022c9645345806e03849605343a4c63c3a9a0c06326554cfe70192631c094cf603a8003028149260279248a64b4c94064533b812e0b4c99cc6b50e231f54388533782064caa99ad32f01914cae99580c8a6671f143654c3d8ce630fc2e98c3ca66303bc1a892c6942b0d447134a138ce6284c2e38a14a65f1b2c996c7c50d814cae3619329a4ba0502993c2491ab54c9636282d70d3f1a7c38b5323810602146fc53218ba6294298fc06305e20c1c0a0871f263b1f4c3644da78112061c0c480b100a6369a98dc063007603a4960c07501924b0435446d58f5e1b5298cd26105a54c5e06486c1262b1a6c37992caa62708d411552eba5d61bba988c1b302814c3e01c8074a61b092c03e530b86a20b4a984c7d30ddd4c1e3ea86d0a60b0a94981c1e904fd4c063ea86bea5ff0214154835101de4bf60e992fb81924be696086e4a5ef052c0d052f58cee19d40c0c08b03014afe95f818b01123672979c1c125614bc610f92ef8d9a1ebc37a52ed828201d436492eb8fa61aa2974c3df07854b9e3f387bc843b023410e52e587e20f62971c6750a0549be32c926ea5c319dc1a452df811e0f7296ec06302814b6e33b8340a5b31a7c37b52d78a5a165496ac6a70f454b4e3f487a58fb61e92968c6f7259f032434f86c4a59319dc33a92c8843b0afc13d4215842a006c10e52cd81164b22965c1e1043d4b260888184a58f0b4c962c0c925871c3c960c7d30d791a5e33a867301e60b4c38786970d7a032420b841925714afe0c381890316371c6ce92bd80a602c295dc6750ce6109421092b99e2e498c79252b780da0b0c0f3822a8f6f17dc352c6a50f6d484e9098664a56b014491d52b381ea01f2958c6770cea0d0e045818486830d0c06d8340a55f129c33652318c9a1a1232ac6550cc91f6632986928d471a8c3ec9230a55b199432192aba5421f2238dc7db0e351a9e35387d78fae19e2951d2a30a1d4aa632e839109114a9e0e48500a54b1444951c78725431a8c3ec8678a52b4a5428846698c9619a294fc6530cc907b60f68032a53b144432384510f121d9c236529b825a4a6632582e305f14a5e28792958eca1f6c3c35293825e0682948c42b0c094a3e32682e3026a0be28edc5cd0722476a946c49507224782336c64b0cd91f063e0861e8ecf1f343b347778eee1f9c36c528b85f2016410b52898c9615ec32f866aa50f1dfc3c6872ca50b1d8c941c7e70eed4a063bb87e70f8d19a62bd8668a4ff122493ec7630edb1f9c3b6527b8cee0c9c19482e904f11c763e6871ca4f3139c93bc0a5034549d615f8276a4e70af413c52718b6e13641e8840aa4df1a3c2fa87e50fce1ec2936c64709221144235526ba0520a248bc526980b60e32933c327065602340f482bf04f149961b483d4a4c7023c1b483dc85ef193c17b52618dde497e3e9870e865719dc19547318fa61cc292ec7af0d99154e1cb85530aba18fa92dc2e305ed4966322854524af19e43c987cd0fb907b60f581ed0c7d49560378394a4a7137c20852518cbe19ba927c4170875144e2778512a49b137c20a524b8b7e1a12338c64b0ce14926034825100f9491e091820b00650f5604783d4a48b14643425243889a490606784fea47f35342588d56a46b023c1b19234a47b01bc1b08396a47701a491cc0f900f948de0348396a46b0fb41ea52338b7e48ba918c6430cf148be31a8627245b139c342522b877a48a625a92278cf21ddc912c7e70fad167e2cf9223858209ea910c1ef04ed487e3e487918fb61e4290ec28d243719e438487b90fbd486626f8684a42f0ef425d52158ad64822909c7c724231f9c3f2520f823205fa906d20d1926124c65d520d892e127464045cb88b2116c01945c98b92172c064520b859e17ea904c1ef057a08ca903c4ed240b115425a5203892a10c48fa5201893212845c451ffa3fe0c144fb849713e547fe5ab849716b547f618289fea3f7308424a8c30a3f30b3c14646658c8619928fbc433086e319a8fac3910765) (ReplayFast.packedGroup 6 0x8fc6fd46b5830e03a42ea81a900c219d433986b50f5e1b3437593f9028a0754702850524c613ec70184871c191ad62ea818701d206a403086af1bde01d411f8dfb0d6a040ca064def8d8619f42ea81a301d206a406d80d300c219d43398677007a37bc93183d925ca0fdc0578eef1de609ec20c8e8d056203226f7cdef047e3ab26f7c0e903524bb415b873fa5b63b4a35ac67d0baa068c0308075047e3ab406d80d30cea19cc33b83d9015e09ec96d93fe866319f42ea81a3030e03a40d480610cea19cc6fb808302064fe436686cb0f5e1f1436186d302ca059c1988e7524c64b949bc8e728663020c0d484b11cfa0724735925f06620efc06445d58352036c06986750ce619dc0e081c30baa37bc35a8e6b1cfa385c39f8e65277e09fc140802d0062060c1ee81871cea021ca009403869e39a2a00d42b2806074c9f786eb28021ebc6d586b9276e025c6bb46b59bde070c06d867327fa50cc9a693dd0d694d3633e80850102021c70c8d791d264e7497284870a463a5c28588fc8d6b4ff40e081a900c21ad47458e1901d250dc9a680c8a86f4ff4a09c2ad1d0d4d366f793fd1c3203a40e08e8b0d7a1b043e987c50dca1b2ca09834f1d0d1ad6a0b8def038206a403086b500064ee40a082b326691ad6a0b94331bde07040d480db01ae034c03086750ce619dc35a8183005a00bc07e83dd02821b2436687d30f5e1aa4361874100ea032411a82b3056a08b47698eeb0a8e15ac9a68ecca82f01c4a0b46b580e2505c0e0943b030e50cc6f781a900c2032435e86c128721f4c3e286b50dca1b2c1428145286e3872a1dc2b305523a82a1ccdef0352018435e86c10fa61f1437286cb0282051407f9435286f13c40ea54359ade4edc6d146b581c250cc6f781c10352035c03080970d6e1ad43e287d50d961afc0a280c9090e0acc15a8ecd1dd615ac1cd5433a7fa37bc0e181c1035201847718e351d3203a404282b32866032435e86c10fa61f1437286cb069a504aa19c1c301a619d4339942f28633c7c77cd26307ba3c3c1b183a31df150be06d8673083e108c7878f45285315ac2f7473f8baa4ea46f781c11cd6500c9e181a901b6018433980850566032436087c50e7e50a473a85911d0a17bc2a3934d1ce650b62ac8e80a85700dc01c8d77276e36aaa14c5d501a619d4339926307ba39cc1b183a31cdd4ea633a867327514f76214842525764f742f75427a8323b9aa12c2bb1d39508e1a782d8a7bb15aca0c8f129bdf4b240e18deb038237642ea8dd127ba37bca0cc0db0ce6156c2f7535581b6034c33986772596087c9aa8dd28bab4b240e085d51bb20adc6e580e900c2375c11f834f10f64f7a2eac0710baa505e0748c3d1c3917560e093c3038606a406d8061282e08fc11d8ea11d763874a0585d50f5e1b343759419283a504aa0bc1a9282e0adc976542181b6034c33986772596087c9aa8e18a5db018499e87830dee087c006800525d94cf603086b10d9e4cf2a0fc42925754cb69968222a82f07040e181a901a6018433a86772772387c77180e900ea1aa435687d30f8a1b243748141028a03f42789416a83b19d433b83331689506e71492631c4d506637586cd0352034c03086750cee05040a280fd09da505e0c1818703a9504e0d480d300c219d433b814103a603f4a0952f981924be40ec53dfa592372c0e08dd9069e070c6f594150352036c06486bd0fa61c3c16c85f127bd505633a8673084210946f192631bc1504e0c38182a823108406445d58562078404286730d861bd406482250a8e17542f792bb1e89503e08181b3010a0c4ca06c16527f24ccc36953018026032498086988e031e0c380540b8ce619dc7228e87011a4c0aa04ce1106263a72a03c1e905411d1639c8744a6c74d8c06454058d7e0322a01c0e91c2d500608080ff1bee4b246e853ff9d0e0c4c75053fd811a4f8a9c8d39103a54fee9c786b6a7f3040c0a053f7862609829fac45509da12da9f9c08504c14fc6958810d034d4f8e339867727c51c9e3f487db0e4d4fbe03080e9035a074c0a093eda6661ba29f5c1c105860d129f4c48d0a414f9e28d93e5874e382235dc7010f061aea3b0c55f07351a863508760a7c707bc15e827ea7c31e0c34e53dfa59219cc0e185eb1bd64f763468df0a7b7006402581a703054bee97d81d6a7b312dc3f487798fb61de23e5c7cd0f954f5e36280c8a7ab37f49648dd8a7a71dd43c687ee8ecb1f6c3b253d185ba0c629e7c3dd1da54f3633d867301ba17ac2f780f70afa18329ddc27f1d15497e339867727762d3237dc6fb24be0b4a9e5c6730cee4f2a539c6730cee29cc1998a7aa7974eec5e553c3a78619cc33b8b4ca79310f4304531584ca4c5437f53c3a5b64f0a9e3c5cd1a094f1632d84f10d254f0e9dd86731d422d841a88e1ea7833b4c2118eeaa77f022c339867704fa09ec01680db25614ef60ed827ca7770ccc3398b60a59306fc96453b7811619d433b93b6a773022c33a8677006e00e46c08db5276f04340cc8182a76b07041a24725858e0d22353c6a70e494ece6fc85911c094ec611e8e74a75f08f46fb523fa47e34aa9d6c6330c5619cc2f785eb0afa15d29d5c2a9055639929d4c42508424e2a9d3c2451c7d4af607a935e9b3f033c06992bc9ad74e9c6cf8d65031235aa6cfc18f0316367a9d3cda31be6)) (q (ReplayFast.packedGroup 6 0x9fc01881db07ba4b440438e04a57f4c8c6fc81e125a1362633a86730842109499f4d139bba30ec06d867300e617bc2a381a900c219d40418d892576344c9688421084a506a95dc0db01a619cc33b81db03c24d426c4c0e9010637741648c3b0ce6036c03985eb0be206a403092bb1b1203241a792c305b14aee06d86730bde034c33b8421084a388c1a7940303b6078413f939c9c473afc2ac8ea89bbb08fc6c4c67301b601cc2f585ef1d7e15643008ea9074e3aca164cc3b01b619cc03985ef0a8e0d7c0e286ef059206a403093d51c3e3b7c771808301d23614968823f1d41361633a86730842109476992631d9930ee1af81c518760adca1b4c3b86be071473582ad1cd101ce1af81c500e61ae635c82b9057639aa35cce85056e3baa039d41706be071437785d50352036c06980610ce619dc0398e851c2238ec7758f452576020c06486bd0fa61aa461d8e9d04fe07a435c8e629877175470880830352018495d80c90d7e1f5437e86d1019e034c33a8673062607841308281257e05a42588f2524c60f7478b8363062b0e8c7804073a82e0d7c0e286ef0baa19d433980731cfa3b8c70683151d320c4c61d8423084e346e9a18f1e98770c5474c81e10baa383404181a901a6018433a867301921afc3ea86fd04ca1644a1843158baa383404181a901b6035c06980610cea19cc33b827f0062076c0f483dd1cba3c7c11d842325a2151c2a483971e1d01cea0b835f038a01cc18a93ab01b6346c61d823f0476502a68dc1c50d1a3b7a61dc4290352018404180c90d7a1f4c38781c525a21a3406d80d30ce619dc7458ea104f60a042e682d486bb12c4756431586be07142ea868d1bf901ce1af81c5085217540d4808500e637dc6fe8df31bf6078411f834f187501ce21494170352018404180c90d821f1437986bf0faa1d3c35e87d30d660d7c0e280d30cea19cc18a926307b20f741ef835d06c610ac9728d1b1b0a01cc6c4818b273536160418e6f1aee00f40c5809880e7020c030854926a601cc1d193651b09346e71386878746388a1aec35f0ce619d40e284290352018404180c90d7e1f543a7831524c61a3476c83a71d990c5604184290cea19cc33b868d1a363b4c258859117ce0f2c18a868706b937262c88be69a2703ac70e435f8dde0b242ea81a901b6034c03086730cee37246e88deb01064d54a0a835f1ba609fc01881e91b9e08ec6898df10572377406b85470a920e5c6f04d13859217546e486ef1bd6034c339867701b60d7c6e9827f1ba207a46e7823b282a4d5404181a900c217bc2a38d1325a20aac6eb52d1a5a208821afc2c90dde37aca0a8dd126aa17546e480830352036c030867305620d7c6f885ef0a8e50fc6eec2210dee1e0c36280c91a2703ac6eb435f8592374415886ef1bd650542ea8dc90106344c0d480610cea19cc33b8ddd1bc612c42c88be70d0e0c546e580e901921afc3ea874f07960d761ae835f2449377606986750ce6498c1ee8de106c60e8c6ee46ef8592071c6e886ef287f08fc6eb46ef8592071c0e48dd91b960d34377535581b6034c339867703b6078413f8dd28ddf018416481c7039237642ea8dc91ba2372c07482b70352036c06986730cee4d5437786f30fa61f143878733067a0c4c6e9827b05020b4c6eb543d850209eaa06c5911d1530ee15c806101d6032435e86c10fa61f1438786f305b208842f885c50a8e30eaa01c2ab01b619cc2f785eb0a8e17c4110926105b14d4613f8e1885930b242ea8df328060904a06940325b64d42a1cc7db0f7f1efc30f53519dbe06a40309351286f0aac750540da8060b242ea940d1be550ce07592ec93d70ccc4f5540d856e06a403093f90d9a1ebc37a9421047e3872a01c2c91c2d500633a8b58978313d45e053ab8d1a39aa164d2db059136ae12092ec8d73018411d86b5807601d2164c6b5027e17540e582c901d206a40308df71cd6040c9fc86b927de1b2c6bb818703121f146d587331b3e4eac73282b327770c4c19e53ab8502018414a8e691c7e0ab4122803b05a601d49ccd38f0e251ae62ea8df701060b2407481a901b6034c33986770316074c19886eb06261ebc73286b904f60a0401b80968663040c041833102c93b7e06d80d30ce619dc0ed81e127751b2609f85d5039619d49d58ed90d923b241d78edf0a3613ea364c5d51bfa040c041813f039603a40d480cf00c250040a186c90fa61acc372940303aa141422383df08024e646c05403819e034c0c4818b1b6a360402984010165500606b867509f6146c76f848526f23b329d5c0d7074e0eb47668ec926f30d841ca43318cea1b443ea86e703aa141427d42c981d217540d4806106621ad46fb808327f21b2436687d30f5e1aa4361937901920b2471f803b048e01d2164c0e9019e034c03082c900ea00d401b8d77016239a414a93aa85930b247345379a75239f40e494031cd537be074823f05564bb235ac0e9035201846f7808327f21b2436687d30f5e1aa436186f526f208fc11d81a901b619cca0581e10562032411293490a8e17bc7614331866237bc0418061035237bc9fc86c90fa61aa49bc823b047e1b2c3e286d30206061c06d86b502ce0594258940b1d7609740e493fea6f303a40d480db00c24bb403a82ab056200eca054def81d217540d48def25da0aac6fd4def8baa) (q (ReplayFast.packedGroup 6 0x19cc78d80ed0836032436087c50de617bc2a383a71e0a175473a81e104494d56047802507b939766c582a11caf0a146ee4e538cea19cc047936507b12f1633d86730cee023413d827f01ba07a49d54349836e020c0308425074e395c73c8e2f1d6608ec5e24161896206dc04181612752058e9aa939c82c319cc33b8e93011a4f8c13f81db03d2394a00fc16102c6007c06c82c71cba3b8a00fc0730cee007c1a48ee2803f19cc33b83131cba3a64011801f04fd058e0af8161010601840b1939b08564ecc15382c705824a2c7458d851d42038401b828526c6025a9d9d39b00e619d433985eb2766023c1ec83dd0882009406e53b3a73619cc2f5860109623c8a9cdc1631d020e9c96d8ed89d034b6c95f4163896219d4339867706263a04011801f004a036413f81629cbb020c039867b0ce619dc1898e99011a4f8c160827b275209fc73e8f1f03b607a415b8e5d04764e6c9d98f2ea737018433980ed082e4e6a9b2c44101b93a062588161010601cc33d86730cee0c4c9b28e81011a4f8c160827b04fe076c0f493a91ca64ece06e93ab81ee0a929d4c677011a19cc160827f006219d41ee4e5380c219cc78d8e751ca603b420d82b704764e6e2f7854725a14d961899355884a0e3c258808300c219d4339935508564d6c7498e19264e023c1ec80e9006e0f7ca099364a6b718cc3158673011a4f8c16085eb0bde18042ba5355896219f433a867b0ce619dc9a8808f07b20f740188363082a02441d39327058209fa9a8c3a71e354d0e7a284871be14cfe6ce92e51e6d4a2e7718ed91b0212c494553279d3235e474b84b125ca3a4a1aecd7d1d764b941ae4073a82e01ca363c6c7019107961898591096212cc1328d1d0d120792961cdeb0962378a720c6871c814ae633a867325714afe33a86731d9a3b8c93184b11da53a069ce84b11d31390674582b51dd538e61d183631d91376624381428d2f1a5c74e4da787be0f620f2c1e503c648926b9d3c327663842689c5910795284e3468f248d6b0c4491246978d1a3a62343c2b328490cc61d18e8c82c70f74749407382c601cc96d8ea080e701cc0b1833126923b0ca0c8ebe8bab19cca1445c985660c4c007801102d60f0413243318baa01cc9fe932302c63a1c15981a900c2032475f86c10f8a1b2c2ea81631bf601cc0d4806128323b0c3468ebb038e4fe46eb42c98d1a3aea0b1c2c900e650640b18e388593058c96d8e1f066201cc9fe81630baa19cc33b8e3b1be638641898bcb0b220b221afc28305a50cc60b192db0696387a164c0d30cea19cc714926307ba389c1b1868682c70d4416480730ce6036c2f592db02c60cc49fe8c3b0baa4c8c0d480610cea19ec33b85c906be384474e94091bba2f0c5e582a104924b1c34b83bf1e6e4b94792435f8baa01cc9fe9323035201841af45c98baa01cc9fe932303520184775835f8b9e092496343318ce6036c2f5807327fa0b3c16683311dd63a2c50982831dce09347244331859e4f2c16682cf0ce6036c2f5807327fa19dc1988a030b8e3a741418e63049a3d22198c2cd059e19cc06d85eb0baa01cc9fe932303520184a04825f0b92284c35e8e9b049a1f4c72086a90d69058e039867301b60b242f592db27fa175433a867706620d446148bcd187e097c74e8df91d161a340b1815f1d32071c9f78dd2866301cc9fe867301b60b242f592db187617540d4806106a24c8c3398677264a2f3461f85d728123baa164c07327fa036c06b867b06be0b2496d860718760cc4740829e8d934d6c78b841f1e490cc62f885d500e64ff499181a900c219f43568d130662071c04881a31ae60a146d386c91bb1369e33b834f1bba29cc99285d71c2135ce2ea81c700e64ff46fc8e8b1ba6062c1a7810327dd1ab6030803b048a01d435687c50e260b54a1182831d150cc603993fd0baa06a40678d13038e4afc6e78e491bea35cc6d38e4106260cc295fc07301b6035c740c1e7049a08aa689ce5d049a344a377c6bd01910b26039941900e24c9c1648e81050a19ec03994190c1a036c33985ef0ad617c42ea93fd264606a40308f130dde365c20f92e51e454a2e9728ed29d0301cca0c93fd1d350b26039941927fa3a6c33d8073283218349fe928b05424b9406d86730bde15ac1af85f10baa4c8c0d4806105520b240e48e81257e0d3c7018e05083e4c92164c07301b619cc2f7856b283217549fe9323035201841648f0f1e3e107c96252bf855219ec03994190c1a4ff494582a125ca19cc2f885d5264606a403086750cee3a041a78313264a2f0c5e583bf1e454a2e039941927fa175433b92db1d02383c6ee8e9a9d03509c0394ddd869e0c4c537435f80e6036c33993dd0be2175403993fd264606a403092db187609241af4d138c4618dc0f3928b042930eea1d82ad1d152f1606492c50d7a1f4c38794231d160a0c72446efa7fa3a6c154835f81921af43e9870f06a20b62164c071264d01ce2ea81a901b6034c030867d0ce619dc377835f038a01cc2f585f118760b246fb8e171cd639f49d4808301d239a41a7932505023a0413d86011cca148c73c83130a162f12164c0db0ce601cc37780d300c219dc1648d131c6a03a46ee8ebb069e500c0ed81e104fe3a62689cc3b01b619cc03985ef0a8e17540d480d300c219d433b8ddd1a2637cc0748d89257e) (ReplayFast.packedGroup 6 0x4e2e33a86731ca63b3474585f324c6505295cc68d1cf939be0418061003e08fca0e92c68b934ae474e94090b922fa421983c28f3b18cc3158f170af250622a0c10705933a847618da70591041e03986770e4a10ac77e80730cea4e6c1d38107003e020c03980610cea19cc2a08ecd1cd6498c740823f05563b4c74580c903c21afc78987d50bde179c368874f01aa03442f892c505020a141418d811c92015405a80b107be061c1e3825f02d1150621583a7020e170c00f808300c219d433d86730cee0ab406486bf0faa1b4437e879d0c1a39bc1898be702d60eb4006826105064e2c5f285330cb2152c3cd87e70f1e15045f1538b8ab23c4c7394e6f885619ec3ce860d010601841d38107055a032436087c50de61efc748806f0ab20eb41cb83611d191efe039867305823a042f785471cdd1e760418061074e041c15680c90d7e1f543a786d1003e19d433986770bce1e74189816b17d2003c00684331e260f0c9c5479d874e19cc2f385470bd60b04041806101921b043e286f31cde156474d41098be2507416c41078b86007c041807300c219d433986771d423aa468c81b524c63a0475685d51d0e4ffc7348ea503c22f9c78980c90b262f9435f86590faa152c368879d02d61f6c08481070f7d506e2e38ce2a83317cc9f74efd8cf619cc77e54159da6164467354138b8e2fa2a06cebb090e375a9f7c6750ce6339c2e98ce49d6f375c75b814d1b6137263468dc8a737140c9cd53dd8cea4f362818dc98cea19cc33b8f0f1d323d1493183131b923c7a0b1c01f01063d1474c816327563c7a9d9d3ed03b14eae1ad8d12a73706d40db8ee2a65b4cb4064536585624b2a9a8c50b03b14cfe2818ee2921f19d4339808d281a243a98bcbe702d6164c3458109020e489298ac7d50e9d0f6604783d89a3719d4339841b082e346a970c3970a8e089295fc1b5003e020c007835b02d60c4c0f2528b8dca0762198c6330c5619cc15385eb0bde15d43008e7905563aca00fc6750662007a520c6750ce64b7a51fca3f0ba629027a0c59116993bf61628efd0bd5175616285d49c4f19cc33b8ea91c4e3c6e1a78bca9e2701842a392d1047e388a784c1b50106058277ec5ef0ab6183277cc5ef0ab63a6a777c23f25d93bae7758f051d22105c9ad8f089dd70e3c20f84191d264d6c78d4ea5855a0adc7344e818cf619cc16085eb0bde15641a4860c9cdf018433986771ce63a44754808d058209fc11f81db0441369e33a833180e6140a0f2c38f1d264d6c9a8416182064cba00fc161003e058e339867502c5007e0b0801f01d238d200fc1611e3e007c96d8ee2803f007c0b08f450846020c03081b50576032435f87d50dfa0cc49fe81e51d310cc600f81611e8a108c04181b500c20aec06486bf0faa1bf473e83311d32164418981e104c90cc60b08e7d003e3d142118083036a018415d8ebb047e0ad42f885f31e5e0cc4068844907be369a71cc58f2449369e21180c90d7e1f543a785c70b9a0f1400892d087bb0aec2e68222866301cc1a442b5811a0aec06486c10f8a1bcc3398677258a0a0413e81db043d058600f816106620f7415a80e101da4b6c94542b58662007c0b083dd1ca60ad4047941f036e020c03086750ce6032435e87d30d664b6c75092bf074e1cfc94543dd836e020c1ee868d283e0acc03080c90d7a1f4c35986730cea498c78b8ec3074e023c33a8673267e1cfe1428da70d350f7607080ed0d1a4cfa198c73f02c2023c33a8673066239bc15f83dd1c724afa737c33102c2023c33a86730cee09fc01883dc9ca74b6c775433182c2023c33a867307ba0d8c198473f803e19cc33a816124c6023c1ee83630d1a0c5618a8f168d5b008c06e469b806e026a0b0c4b10e7e12c4509801f8cea19cc0b0801f02c7023c77c401f82c2007c04180611e3e058c35682a7058a0b1c1608ebb1cfa3b8c74c80eb03c208fc0da869b077e4c5234dc0610ce64b442a3869b0bcd1ab60b181610ce617ac34dc6011e81058e0b08f1f0106018479780ed082e058c15382c5058e0b0475d8e7d1dc63a6411f81b5262d058e0b08f2f0ce617bc0b083a71e1e15647a0416182c6058416082c5054e035425881b7010619d433986ad24c60f6497283ed06623a0434d86011e260e8c77e469b80c219cc2f385470d3639cc754823f1ca51a6e03084250d3639ba740c0eb01c235f2737c0610de60e8c7378ea503c208fc110433189620cc49ce46ad85820b1415380611d263ab473a80eb047e1ab4729c1e10ce6179c2a384f725a1058e0b082c702c64afc1d38ed882c7058416282a701aa12c40db80830cea19cc0b18e8124c60f741b18e53074e0eb47774e539ca63c22779c1e1047e4b42740c0611e363ab473a80ed0836393e0f0823f178b032436087c50de6087a0b1c161058212c40b14161896201cc33981610bd6180479186750ce6393a0b0c1610cea19cc5e2808f07ba0d8c74083a71ca70e8c7794bc582c212c4769807325c1058625880730cea19cc0b085eb178a393e04783dd004a394a5e2c6730bd61ab63008f22869319cc33b808d04fe008c5e24161865e01cc33e86750cf619cc0b0825d05664d94047926307b20f742f585ef0062009400e83630be2037420a80df014e4f34306855b042e0d247278e270d5a3aa29b2c161056612c40db808300c2)))) (q (q (ReplayFast.packedGroup 6 0x16446e981410d9a1ebc36180c901d238622e4c6750cee022c039818501fa4b2400681e51be24d0c99780e91c750f1e0068d72866301840a08df0862b06e46f88de3059316446e941e5837206f46f592c91c190036a0b92db0019059e75684211d75007e1a78bc2801b00340398675003e361499f401f803e058ea0e94008213394c71d8107869e5002080d3491d85003e9d48e811dd5003696d82c9020e007c041807300c219d4339833102124ff461d80c90d7e1f5436886fd0e9e079418a8163001a3b647298ecd24c63b4c48785911a260f1c007801107be059c131818705020a146c080f7016d003661d8331010619d433b8313116605ac0b485c9001a04040c3826105020a1414187610d1a4f720b1c31503ca041c198808300c20b2408493fd1876032435f87d50e9e1af43e986b3003e19d433981631db2394c9d58ed3011e4b9439f8d8082c70c540f281070662020c03082c902124ff461d80c90d7e1f543a786fd0da2007c03986750cee0c4c459816b02d20034080818704c20a0414282830b921d84346850302c51d866e38d9d1cc6016467145c98cee19d43398be70cf61824a098f36862b0794198808300c20b2408493fd1876032435e87d30e1e007c18a8e9c86b301b43b043159d1630ec33a8673069609249c28c2683cb0cc40418061059204249fe8c3b01921afc3ea86fd0da219cc16281e5062a0d262f7855b1dcd0c56162806d003e020c03986750ce619dc18988b302d6003413082851dfa17bc06e855b01ee365a0f2c2c527fa19cc77c410986620b2400f808300c219d433981e50d72032435e86bf0d821f4c3ea87c50d521b4437e874f0de6042418a83491d9a39ac7299263047e3b4c9a98d130a8e0d6491e8ec88693007c08386b90662020c33a86730cee0c4c5f3816b001a0984142938106924e3474243498662020c00f831302d6000c030823f00e90c5608481070662020c03081e50d720b2400f80730cea19cc18a8ed91d9a39ac745806f24c60d2411f8ed301a20e6c04680c90d7e1f543a786730cee151c96881db002209f41e1828107be4b142f88448862b07945f481090662020c03081e50d72032435e87d30e1e0b2400f823f0f3a0c542e480d90a8e2f9433a86730cee174c2e68be706660b625f2c39b1e2d1e7608481e5003e3a746d38dc88b93023406486bd0fa61c3c339867725a2076ca0e827d05020b4a18ac08d059219cc33b85c88213041c198808300c2079435c80c90d821f1437986bf0faa1bf436882c9003e0e3c3ce8109062a0c4c7358e53047e15249a943158c5618cc2bc801f010619d4339867717ce22cc0b5816917ca003408081870ba609846e3831505020a1402d8d9d19c703dc05841098c560794319838f0af21ae419882c9003e020c03086750ce619dc0848e6b1d16394c11f808d0a92338c96881db0b8e339613e8281258904260f2810917d33a146d392b88213007c08381e50f3a0cc404180610d72032436087c50de61af43e9870f059201cc11f8ce506920344084862b0c660e3c2bc801f0cea19cc5f4854928364fba5f4c01f020e1e741c7808300c2032435f87d50e9e19d418a92351e4a0d6c5f44ce5871e4e5c74e45c98b9209ea3cec62b0c660e3c2bc86750cf619cc73c86091e6e1524a0d8ce483cb0cc4041867303ca1e74a1d8d1b1c7e39ac0f08f130bce18047734e3f8106018406486bf0faa1bf436882c9003e19d433b8313116605ac0b4800d030e09841408285050638fc727c0611c9d390611f92ca9a37041c198808300c21e74a1d80c90d7a1f4c38781e50592007c3398e791db208fc0f08f130212179a3cec33103ca01cc3ce8ecd0f7f3a04745479d8f3a0cc40f282c9003e020c03082ad01921af436087d30f8a1c3c37987bf273a399411f81090106018406486bf0faa1d3c00f86730bd6179c0688f13089200449744331836a06ac70f41e583ca0cc4a1d82c9003e020c03086750cee032435f87d50da21bf468d8e6b062622cc0b58169001a061c1308281050a0a0c71fcd7726da38fa68dc6c10f8a1bcc35e87d30e1e0184339823f26a6151c2f385f10c020b64a0e8ee68663041c00f86750cee3b64189941d178507961c78107003e020c03086750ce61e749ad83311d1606d406486bf07461f5474d8e8d0da21d3c3009235257e17ac0f280d117d30f0c1ef84488f3b0b2408386730cee39e474b8ed9056e0234160827b036a17261408e6e85934b6c16481071d6619cc2e482c50bd6180475f45c99d4206d468c801f010601cc03086750ce619dc75280c90d7e1f5436885c91d5215047408da71d0e4ffc98b8eba8b933a840da81071d66007c041838f26b64ffc0b583a90202040c75b4107820e10646d38d1a8a8319d43399346820f4b6c215867b020e18241d3801f00e619d42a0879d27fa4e2c2e4868d27991726083879d27fa39040418061003e0e9c215867b0c1215049c581b501921afc3ea874f0dfa1b440ae86750cee17223cec0730cea4e6c08386b90a8210ac33d8609074e007c04180610ce619dc3ce8e531cd64e2c2f99419047e02342a392c525a20a049de479d820e1ae4041806101921af43e9870f0a8210ac33d8609003e19d433b879d0be61a345f4833305b208fc6d38e7c8f3b041c00f83a7085619ec30485410f3a01bc1d693791e01) (q (ReplayFast.packedGroup 6 0x1d843ea84b11c6a395c6c947d58cea19dc5e18a71069e0a146b747618cea19dc70e8d7d1d76062c258898c8da319d47438d791c323a640c5834f0962266a00fc00d0cea19dc69d8d3f1a5e48fc189801e82d319dc0b48e651cd21afe189834b16791a6673e86898962058a0b4c6891d4a19d434c850302cb03d403281b501061cfc18981e111661afc3ea86d10dfa0984140935f0ec2061c0b4816502064b0a459c8b31d6638bc79780ef282122ce20b80c901e603c470e476181ea4bda39fc67d0a4619d47438e191d323a5c1a784b10a16308a34cc67d0cea19ec20881a30a0619ec150867d0cea19dc291873f06261a64258898d17a62f845e18a71012a07446b7473f8cfa148c7438d791c323a6474b83e1069e142c6004689801a34ec18986750a061a22366c59124bd1b260c5897480e712c434680728d73020c0d480cf01ae003469d8e971c323994025841701e201940a3932c873319f433d841103461ae474b8e19073235e235cc3130d0d1a6633b8d931c6a3cbc0c583e113151a2633e8523001a19d433b923f1aae3544697850b17c11a1e33a86730cee2d345a283bd167d150633a867716962e640af8980878f0c4c7a0439987c2062c4bb433188aa48aa188c3110d12489218ac00d1abe1a346ab4167a6c6026a0a3c23500f9042618884b30d1238e2080c68b061e1d82039cf450cfa148c79b86750cee0c4c3468be10a1638ea006d2db001a01cc33a86730cee04046fe808b030a00bc9e7800d02024f546fe86750cee022c0398185004200b4a0b93b92786021c0848e6b27fa3a2c3a785911ca60b140f2814700c2059c06441e5883e1754766416780c21af43e986a9262601d2084c00d02024f540848147835a387a084c1011d4200346fe86750cee022c0398185021a36d4a0b930f0d521f4c35e82ab010e01840648421267d040608086730cea498c0068073148200bc1b192b11c020e8c701410182ce04049fe83c70cea19dc0458073030a00bc0a381091e0a01b41ca410982ce04049fe83c70cea19dc0458073030a00bc0a393c327fa01b40848591072a3a42084c06d1e2e3d242af83988203059c35c81e5259204040dc81af1b9504060b381470d720794a0b92c902022fa42a0410182ce1ae40a381e527860c54198810108460efc0844331a77e0a0404386750cee022c039818501fa4bd40c394172592018406486bd0d821f4c3e286b30d521b2c19886870d3250ac04b8d7700ea0a549d34699810e018406486c10f8a1bcc35e87d30e1e0a049e1823f05aa1714111468780c205046eb43158cea19dc0458073030a03f4017802125921cfc36641e5801a01cc70883c71bf638146fb80870846243c11f80eb011a4f0c03086730cee032436087c50de64cb410f85c503b633920a3c167278607949fe83c72592505c18a86871b4e051a2e4c34f03a5051e1e386750cee022c039818501fa4b241c786c9278601840a3808701921b043e286cb059217242c89343028517260308dd91d310b261648df0828f01847498de31e3e02142438146872f3ab474385911d8507965e2867500e6140c0b386b903ca022c96494170cea19dc039818501fa0e3c36480610d32032436087c50d962f940b386b903ca4b2434c86750cee022c039818501fa505c1c786c90b920e5a34cc62b071e18cc2bc80871e4a378c78f937d090e23fa2e4c23f00c217242a4932c872f3ab46eb940d010e4cba0f2c38f0d9200347088e051bee07940d78df283cb1524043800d1bf608fc07580612659059e00680730cea19dc34c816700da3bf416285d51c06022c97a818501ba04344594167978a01cc33a85030d32079404580730cea19dc0c28021005e059c739942d072d059e34c81e501164b2403992f5282e19d433b81850042043467182c1005e3a940b3823f1876346c1cb8d1325da378a68dd2ed1bc1344e0f0808500c2151c789935308421bdc6f587832679059e7568ea9010e059c1ce4ce39d4a01cc33d86730bde17ac06e88b30c1a15647118e73178a3bbc6f048b38cfa22ca61dd2ed1ba5059e743816703c23c4a0f2cea5001a01cc33a8e051bee140c00680731c063a046fc80871bf603ac0f28e0d1b12393a3b0c4af24491a66039867d0cea19dc3b0808b25ea0614010810d0d323bf416280dd116703dc0d346998ec24b245e294171d4a22cc16086991d5a2fa673a8eef1bc52f160068073121f19d428181e48d330d6c20f80871d4a19d433b808b00e6061407e92c900c2032435e86bf0d821f4c3ea87c50d521a6436586f3121e2f145f2cdd12712050a5e2c6750cee022c0398185021a03f403081e1002600e47208db0921f19d433b808b00e606140868e871b5a4c3c73248b38cea19dc0458073030a008401692c9071e18cc31586730bde17ac9d680dd04fe151c2ba80df0c02140c752800d03ca22cc7568e751bc63c7c11f848713e522ce0308087083e0e9c74b8e791de63aca3b0c00d0ce638143b082c50bde1e762ad8e0e8ec300346fd80730cea1d8427f83a927ce382a3b0c00d1bee08fc3b082c11bf2078420f8087055a03ac03081e517891d861c7800d0c6618ac33985ef0bd615d430093e48e9f50ec61d8e868d9b01846f88e9d1d0a3c5c0dc81e106621b343d786f525c11cfe33a8677011601cc0c280fd25924f0c03080870846) (ReplayFast.packedGroup 6 0x2d421e84fa86bb032435e87d30d660d7470e8e451afa062c0208287012d0d769bf92c4862b19f433a867b0ce619dc026804b26ba01446b58413131a264c1de898a862319cc16285eb0be203e42ea81b527fa1d3c991806d0da2024404480dd0396058c258835d1c6a3c3ca17834f01de019c992828125ed0ad677e801e82cb4ff400686731a7e05941628efd0bd618046ad41dba726099200fc01f1bee019470280871bfa3a946fd93c30ce619dc6f981af069e03bc18883151ae63844046842301921af43e9870f072a0ad496394230502171413e81db25a10e567088dfb0cf6182470485f316c50c566fe8df727860c54083c3bf020d0c56043839501de06bc03280c90d861ebc39a834f0ce619dc9928281062a37e41eec08d24450c569e1825f06790c4600f8dfb1be603bc6fe81af1bee019470280871d4a19cc7068d8901921af436087d30f8a1c3c37993af28464cb42f883dd0a8e179c70842b5801a34ac07c82371bea4924707401f803e39ac75082ab00ca3b4c04186751c3e06ac07783111ca64f0406486bd0fa61b94387831506a208f416c85f10be63b6415a9242862b387c0d580831d4203bc735806505564f0406486bd0fa61c3c7298ed3001a351433a86731dc612c425980f91dce492418a8e4903ba0d4496882d90b8a309a259cee31ca6387c750867d0cea19ec3048ed90a46142c2f98cd686233a8470f80ef035639ac155806501060d4411e84b31dc60c44064841f1d9a15040f08edf0f7d1506077806528064b8a188c0ef055619cc35e87d30e1e0b642f883110bd60b0474544b3810619d43398677084212c496388c31786309c140825f24463a2a1cbc2c10bdd0c560068d4500d208d411b807d009e3922188c6c10f8a1bcc35e87d30dca03bc0d586750ce617c418885eb01b60c521cac6750ce617c42f580db0a050c4615580650ce617c416885e70a8e4d4a130c3330d0d05a62599224803f098475281b5010619cc33b816901a6036c00f8e751d5a3c947148065069e03bc9e58b3d0626175c2e38e93287a4c9200fc169019e036c06982610ce619dc00f84eb038e0e5c13d827f0d720a541ca8d151c3a38ec1a58310872b0a040b18ea5036a020c1ca834f01de4f2c1df85410d323744031858e8d334f2c032858f8b8e4c922a0ce851cc601941e3c237258d0e560b184b30cee3464761831124be48ac1998b3f015e171c2e98b4f072a1502188c163096619dc18893ca872f3a943398677028e0e5c70c83c71c750e5e0b184b3036a020c33b834f01de4f2c1df82c900c6032436187af0e6a0e5c2c8858f1a2e3c2459e865b0d690e5e0da93bb1d39051e1cb925e803f007c0a387d48d1319d4339867717862f2c25885911e8905a61308ea5036a020c006867502d2353473a8ead1e4a38a4032834f01de284c78f8689012213fc15a86eb0f5e1b0c38a80c9273e173c11a94228d133ab471480ef010619f433a86731b16068c0c5899f09fe175c28292fa82d305a435f92e3028d0c462c7831116790c5627f82b58a0a07620a3c2610d920c5437f869901ea012c38b81b5010603bc0328ea50846032435e87d30e1e1b94344834f00d2051c03e823503b2508c28285f10899051e211806500d206d40418f2f0be6051c15a47178d123d12364c67d03461b2437fc6891c691b2633a86730cee0d3c36486891a3a0e646c946c98cea3d146ce84b10316266a35fc68926951ae6046867b0ce619dc982827a8733062c4cd89890212267a0b2c00d0ce619dc6af8d3b1a5e16441898f1a803f09844c087610da2007c752816500e639f2130c67304c20234160867704fe07a40ed802300360e6406785ef0bd60e5435c8a7104aa01f235cc00d1a6e34bc61e8d3300ca0d3ca0143958062008c00d800d0c6618ac69f8a71072a15d21ccc67b0ce60234160867704f609fc0f482a500460a0412e800f1d4a06d404186b90732003469b8d2f187a34cc032834f258d1ae60068d3f073303d406e42618d7e09840068d4d0ce6036c2f585ef019e035c714890f0d923c8a130c6730d7e036c2f585f10bde151c06780d71d4a06d40418677169a071c0b183990d720c4c5e0804b00fa08d45e282611c2e4ddc6e8834f2846018c5e58717077e4b3a130c313036a020c03281e126a61bdc37987830f8a1b1437f826504c20efc14080c926be03bc0c3940f1b952f1675281b51cd2375c032934f26a52f0600686771a7e34bc1a78b3c8d93012c53846b98ce6036c2f785470bd63a9435c86011d350e6635f867301b617bc2f581630a8e3a940da80830cfa19ec33b82a103460e643008e9b06261b245e08e171cae35da5e0c06503c208940f080650dee1bcc3c187c50d8a1bfc1328261077e0a149d280c88d9319dc70e86c91af92d3633d801f0da2012c538860d0ec31d8434c4a718afa01f24c0ce650ec21cfa35fc67702d23ab435f8e9292eb19d433b8bc317823c7a487ce931d5a19ec33b8e5c82d33a940da80830cea19cc33b81691cca39a470b8313069e03bc4538bcb17860efc25880c91cfa1af427f87d30a0a4a2a0b4c1690cea140c3b048b38d8603223b0c0651d4a06d404186730cee1b443b083130faa058c2588e35069e03bc5e583bf01921b0c3d7873527751f563448eba8ec30244215932702c51b4633e867b0cee0a840d186d10626))) (q (ReplayFast.packedGroup 6 0x234910427d811a09f2193c677064d11e63268478899b19d426645b18ce616c2267c675099d134633a84d0899719d4265459f811a167a0a4c06b029102ce04480b28163022405840b7811202da23fc64d08fd11ee326847a88ef193423b447d8c9a11f22d7c6730b5d16ce33985b28b5719cc2d542f98c9e0be217ec64f05f919ae325866a8cdf192c337432d8cee0cb2194c67706510c9633b83248cfb022c907417f811605fa0bec08b02f9060e045818289a719d4269439b80de0e6a334c65f0cd11756327925a8b270da492a458f81f249222a0c06d241100360068d4489670b1c06e42638df6098a1e0d39100e90efe29c8032873b16dc34243498f721c22187c0eb261d0b262df829e84c30ab4077834f05a5079638886fc830b4fb40e941658b7e102a0b1c1b500ca4fe20a3c03104350426037839c820f08fca194101a6661cca064c7830e6d01162788a98803f1ce43a8400f801a19ec33b93c3008a35347698ead00d20d2c59e800f27fa3a4c12f80c905420a7c02580f52619003e0228e29008a3ab49d88e75003e4b246f18ed3069619dc59e887b0372018c1568163278603bc0808e93277e0a0499884f70bae3c7c79281c3001d0406965825f2631032633b807d94b20ccc52b4073a40247ea022c087003e05749e1810100fa08d402293d51c3e3a8403181ad00e639ac9fe824b0e9e3a2c72485910506394c0f2933080e70d440ae93d5035a018c04393c30cea19dc1558b59167a0efc998828104be4efc745404580fa08d400f8101010e4f0c33d8163077e0ef402293fd04961d3c14f8073020e4ac406d81090192385470c834b05062962064c1b900c61d3c9e1858f276e0322084c6771c3a051c743410783721d3c9e180fd021a041c0648e151b460d2c98f40c98372018c06441078372387472281651b6101ce04392c91b96375c259834f0591011600f92c92786058c1df807d046a0404043808b0ce619dc0398ea5021201140fc8251020e036c0d481c3030a09841878349260603221a4c1a91c2e368ca1080ff2651032633b80ef069e4b1c0648b3d0d82097c3e28dad0d960502187c069003e19f433d93b70d72104c1a49379275909860b186771a323874a058ebb069a164c2578b3d061e1a2c9124185a592372c6eb80ef27bd041e9e1810904c2022c33e86230cea18dc33b92f5030a00b408681a705f202bc10d407d803e040400f826100d2041c067807c820f007c1308069011619f433a867725ea061408692b3034d0406045800d1a8a34fc08382ad069604044f693e3047a34da1ccc08101ca0a240208096808b4b240398107010e08d49e18ea502c60efc1e083bd096606e402280db019e150470e8e171c2a4aeca1086f70f061b1434e80c901ca50d407f83988a8306e475292c900e6163c9db854101de0d3c06492c70d7a0a043e9935f0dca061c0e9458f8b1e1ae42ea834f26fe4b1a2eacd7d1c8a3a1c143804102cd011696480731d4a12cc04586750cee061407e810d0baa385c70a8da303ba011410f801327c21bda2eac6750cee022c0c2810d25ea061c0dc8ea5259201cc2a080ef069e4bf22a0c0731cd236c472281dd25e20502259d2c91b96375c6e781af01de0d3c963828105064efc6e94107810e08d49e192c9001a351469f8d29055a018c0dc8c3d1a5e04041a793bf0502041c96342c9a7fa19cc03388c91bc217541644101810e4b240068d3f187a34a4697806303720d3c0808d2501fe12cc0e18d570842032435e86c10fa61f1437286cb03b2050c2768162896700349648d2900c6021c33a92f5030e074c37587af0d86032421085031aad04060068d3b1a7e344433a867b0cee4edc0868d2105424ac41428a7314ee070c53785930202355a0a0c0ff02810e660228012872b00bc00c838886934f0c08692b103861a5c7a485911e450c56034807c856b04340194261809a022c33e86750cee4f6a084c10902c505961a6931e828f0d3459e825f14b104261de826116a501ce03180651ba1007e00f93fd00e635cc162879d274501ce00f93fd00da003433d867300e635147698ea11d1604247298591028e03e40b2807d009a013c025935d053e4dfc6b5895c82cb00346a2824f1dcd051e0398ed3003e4ff474581091ca6164470f8ea10cf619cc3048ed90be60d4461f41098ce60b141a44073803e4ff4036800d0cf619cc33b80731a9a3ab47148e93121e0d3c189804b01ea2f2c4ba81091e4a171c2e98bcd179229c4303410980964ff4036867b0ce60b1477e85eb072a48e4125829e80e7007c9fe806d0cf619dc0b282b500e603e40848313062a01f4125829f028e1b3471d8e63050637721aec1e7042d042607c93fd00da3a1c74e8e19069e0424025807d049e3a6a084ce191a2e19f433a86730cee068c1cc8d7880e7007c9fe816500e6093c15a81090d9a3d22039c01f02ca4ff415a810906260c54039806d00fa19d4188c0cf0a05042633d86090cea19cc33b8e871d3a345c70c8e97069e17cc61f8c2902122f32039c73f00e60c4c75d8e35069e1a2215ac01f02ca06d49fe874f264601b433d8673058a175415a85eb0be218041888e9b06260c5491c82350496058c14f84b30a820e541ae858f1c3a03946b7458f81de038c6be4541883e0efc71344b38cee019c4538a151d510e5607c86750112) (q (ReplayFast.packedGroup 6 0x654148881104063aca75bc05b070d3ace09c886a9d5b49a43aa438d9c1a0fa21c1c383003a0e32754c3f108893a9636186a50bf50f961f28e0d1a993a8607b80b49d37015c745c3f706c60e123aace8b11e2367474389350c96020c0438e9b1a4a242c33a87550d09355e38886c48eab3a2c47880870c8e02046ab88dd06ee1d541f44d57a5aa355a74dce8b11e23a5e74b8ea10ef5367674d89171b3a137c3bd88dd0ece0ddc74e4e9b8106021c0408e9b1a4a242c26c88dd08620ddc1f287558eaa3a863b38e9da4da23fa74dc08701021df437b8e9b1216136446e843106ee0f9274dc77b0ece126c229846b1d2f0dec4914e8b8106021c0408e8112163a2c27184dd11ba245c748c4311bf61df4746c6f707cd3a2e23c862f1d0e19b449a4e878d46126447f4e858dee0fa2740c4d708ae11e2351c6a31cfb1f2494f4e7983f20bf273ac2e3065539ce3b287910a7a18642354e6f86fa0fa2735c4f5097939a62288e658eca11aa731c45708f93976199831a9caf19d43424e538ce61a12727c2e305f5392605781a69c8b0b8c17c4e418fae1b442cc4e3fa4360a4271dc6c31c6b1bf42cd4e2f8da21c0a714cd570d09389e6a689309c47193c3424e1f84de0caa70ec48d0a3d38662e385989c2f18a43424e1589b20f442654e0f89b63802706c6d10ea5382e3b284f11c131e1c2874e0182ee13326fdc4ef0971373e0418087089e115c6e74df59a4a37ce2298df18ef637be3b3846c9bd7127494f4345857e0d126f1c6e30cf13786215850e9bbb1274236811b034d376622b84ca9baf18843424dd18c4e1a126e7c4bb1215372e09c82fa9b9304bc23c4dc7859e0a3a6dac3490e5536c609081949b5b1c341484da7810e02046d1c43307cd3676041808709aa13744858d2511e1365e18e8d93a7061b626c4c26f0b59361639184ba9b031f5c16e9383063935f695586649aef09bc1924d738dee1df26b7c26f1ad70b8c1924d5f85ba0c726adc1e904f1355e2db89311a9a248a6a8c087010234ea6a6c087010a34ba6a2c13905f934fe3e587a69a7710d41f34d3781060204699c1d1032534be296859a9a57080c4354d29909a16e43424d2588a612ea690c2bf06424ed23a1c0650e864d5c96c93590012088268ec08708461bba68dc4d909a1346602b80b29a2f0f6496f836324991ace98e86b29a2b0ab41a7833c9a27193c10c4d118a6a16aa672c4e1034d338e81d8549205930f602580b2987706fc088817c97d316fc209467d898a19f2373c0970dce07525f2c11705c605f25f0c34f035e0f025e9c215042e0b9417c4bcd82fa060408c84ca877f14ec1df45618ac2159c31f4bc989c648c25e2c4e50d092f0e1b6836b0c7d076e04282b30626076a5e0c4df08152d3e0b192ef043d2d3611c81dd043d2cfe07f86bf14ef4bbc96e4a73a18e15248604a718b6e16c2537c1c5068d295e11a8314942b0d84509c559021126362958542867f072419f498b89c61a124c4c5ed0bd614d42d849818b761a124bac10b0291243e01c80749193151c1cd46e7a6f61b9a461c04f0629229e1b283888fcf1a9c18b47e3805e05223f0c5b50b611f7e16e83168c07180c34247db8e4612d23eac36124a91f4e01883868f9b192c34247c5890e050a3e1c2c70bd912ce0e484b28d771aec04b47c1838a05223dfc5b9053d1cde39b86788f7b0b1c1a347b9a4ae150a3d7c7170c3d1ea607a83148f470d841c347a186c20e223cfc5b90541098e042828303be098a1b2c36706ca18fa14dc29b0d091e763f2868e8f3700dc1e047958e6a143a3c9c0e500820a243bf478da5b21ac403a478b8e121b123c1d3950d7d098e1548262828f00740a3477f81024cea0b3c08102cd1dd603292d08ee30194996455380de154a3b5c1ad26351d8609892468eb302149fb475789d64d323a8c2ad28451d3e33b9266828306b40a0474d80d229c23a5c1ad1bdd1a6e040869a80eb018403a45438c8a150a10fc065043d026e040809a82d7020c0b540978102025a1e2c08707890e4e0338392844b0194112422180ca0882111c0650445050e0318142828b018c0a243c3810e0f0a1e4c08707910266040809885e71924179446f8c8e11ba239c64708e511c6323847088db191c2364265810a09921e5c087079511ae323846a8a8b19142a2453d8c8a14f229fc6450a7d1d263e687c08e7f1f343cf473d8f9a1dc239dc7cd0f251c163ed87048db71f6c36d47218f8a1c82377c7d30ddd1ce63e9874c8e6f1cf439d472f8e7a1cba386c73d0e191b8e39e86e28e6b1e343c547238f1a1dfa38bc78d0ee91c463c6876a8e131e343ac46ff8f1a1d2a370c78d0dc11bf63dc87a88df71ee43d046f78f721d5a379c7b90e911bae3dc87948d3b1f9c34e46d18fce1e8a366c7e70f351b2e3c187228d931ebc37546798fc619e2362c7e10cf11b0e3ef86788c3f1f0c30f469d8f7a187a009c69d00250f06074806107811b0618981b505660cf235fc06526c91af6081806326211ae627292928d6b02349394699811a49d234bc64b24a11a2e07c844c8173022405c40b5811202d217dc64f05f51a260369214845701b411543d7811e0f5a1edc08f07b516b633985ac846701b4119422f80da08ba116c06d045908c6036823084ff023413f4277811a09da13cc08d04f109ee046827a8d0f) (ReplayFast.packedGroup 6 0x140406685810a8e12348a59327094e23ba8a5c06f00d23e548eb8241124103362a380d9019a01bc036844d0bda452c8eb854923dd4f367b480d7019a01bc0348025002a129c28093cd089a3e548eb8389074647229e6c57b11293da6253848d26523da444a53cb8d264f0e3ca87ee9ee308dc7b8527d89b61a127b9d27d08d53da64468885277a2202490c391105523be0128015071201a47b988ef124220d41bd823d04823da27b9c069278615241c8882b047a09047b953c3a78620ac413883108a20dec95483b30de61dca9e1c06f00d208f41208f6aa7834de470447af8cba1ebc95453bd88a24aa4287876d0f094c9e0669326a777006c11553b98b4e16a42b74d15835e34529dbc2ab0ee94ec615c8220a75f139423b53ad81a217ba9d5c36307a94bf60d7834d25f913162628342a74f02c491680b4a74b12c40b553a3819a032c1b1805b00654e7e08a8148a497193c925539d887e148a2d2c5a527370dc41eb53978dfa1df29c9c06b00d205529c8c06d045a00a406e538d8cee1a129c5c459070d4e261bd93858a5a14f29c0c4e10a454dfe1bc853ca6fb13bc9be86190c2a1654969868ea6fb13bc77c935aa6f3126c1bd8e7288cf18642338542a6ef1a0c0d181a100a602d29b6c3d108254d96295853d07c64d8e3848796a6bf1b0c37b83eaa6bb171c2968ead9d5a16529adc4ef09694d4e2df80af05414d3e2528e80a69b015c05c534b8e761ed29a4d2571d854d1e01b8166a68714b49b7533f81aa023c046862d0cbe4bea99ec1ff0a894cee1be9258a66b10cc2fa53318a561914912532d811e022c26d84cea653197c33553278c021132991c43525454c7e3628735263710c4287531981a6023c045862f0a02134a009c6cb00254c5e6ab8ebea62712a433652e189be4b82976c08f011200ac00b85b725d94c4630c82fd023611c2987c37d0a794c360fc9258a60b139c20853038112022c27281a2a5f716c42d985b50bd94bde2e18690a5eb177c30352f186f611aa970c5bb25c14bb61c48412a5d3046c0d252e38cf21b8c0ca52e1811e022421e8410a5a30ef425a52cf88a611b2965c52d04be4b0e1de859aa57f00dc03a52bb89d612da2a8c5510c7d4ae636186a50be94ace2de82a0a5571bf4395529d8d864a56375853ca5271bf42cb528b931216ba93ac7e50d2149ce36186a50bf149a6296853ea4cf083415150498112022c0c4c1892091497e2298fe389de48aa0c4c189209a06347f15049a092424a92dc44d0821494601380170c9e193409e524d89de12da923c089011613840d152438d4a1b0a91fc453247337bc3ee52319aae11aa911c37524b14126824818f1fa106260c4818b1f59488615e81ef0459485602b80b49433288c1bc8a18a41f184c30c84888fcf097c3f341f383e607d431f5209a40e125c276877923f71e1c28851cd83ce093411650f78a02112e067844aa16b438c0c590b4a18f04c417e50c1a182141c28690f6a183473428590f49e930704190817c9e8b19643484f4186f6496279bc52d0a853cbe3b387a6812f4fec04b4f25811a0afc06e4f238b6e16b278fc0ff02063e8278dc11706853c5e02e80329e27077c14393f29e1f029c15041e585520b4c0f293f29e1317cc16c4f05837e04440a44f01835a4cd40a2469986421a6277ec32f04ba0c9277cc7230fde1df437e85c70b2a3bce309868e9ddf097c2e391609dd7139c7244ee79d7e13c43b18ee3a4221a3a76fc4a90ce13b6627892a89da7123c94e4ec38a5614fa75fc451091e11b275dc52b0b9a14fc2a686cd0f1d389e2288e269d67114424784f1252a11b274bc7e90a561e4429f4e9189e24f14743c5111c531cd43f74e27891e4f1423687670fd5373e25484e10a41367609682f89a5713946e449358c6204d417c49318c620be2491c4dd0d09245e26e847691ff04340be48f18b8e1a421f2c92307ca1cd438b87111d0e24d42468931122e129c47f88f092633a1c254893491ff23fc278845124da24c42874d298db61e1a491c923126719143624931891a196c1cf848892171bf470c48dd857e0d1a426c4a31d0120462da86848e0f0da408443e58106021c04083e5122e1c1c6ce88f109c6135c46e8e9112151c1e3838e87126a20441f289171a5621343838e87126a192c74b849b121619d434285bf0b7a2374222892312660de421991c687cb0f946e7884c87cb248c6948e87126a192c04380811d661a142df85bd0b722374499893106f20f926e7cd291a571c1c49186451a5623c41bd8e269a57020404284770c7a373c3be83491c5234ac1484eb38e0e18d4759847706f623c2694c4dd1b3a23c2408c8f10eab11dc317866c8e0f204469488f112461d5423a8707109a16fc1ba8e87126a192c3428eb38ce624c42968d4d1d5b14f474ec73b0f4d3a5e04180871d2e3492383c75510221c1c69488f09c4f355c74e4d2986ea34a424888fe9a531d5408d886b8c8e1fd66ab84728e0f016c1ba811b0fea01fc23a837f12461c1c435812900660b9471487031a521b443398e269c530204042829103f20bda694ce87126a192c38186d11c511c1e040808504060a44383871d0e760bcc30d854287cb10cc1f248118eaa2374756847506ea3a1c49a864b010e02041f487530eb61b44371870d1246353449886731a52046c0418081010a))))) (q (q (q (ReplayFast.packedGroup 6 0x214425905d0afa0f942998843071a166aa10c177099d1d6ea118e8d106636b4a1483df0d06508407b83d907ae00c400e836306de1334a2790990172066423e942328520f7c05c821b0eb55086a1483df214a44ce05a910d803a0f5a867c683214705dc474c4cd0c7a0caa3add4290d0602143ad88432222443429190cf0a1624541be88e89087210c1bb88ec9087080c421484b840207f4425475b8106021c040808507d2428c3a9875b02ee4e0c386909d28854296a278dada852021c04080851b59427604180851abd4266068905f84f23db601883d690673a34a119429010e020404288331b5b512ca1889249067508c74686490102021485288331eda07e433c8dad28413db604280872216020480186492852509c1ef905f0172014c7b6505f810e021404190a70102400c0cc8f6d85e2417a419d0a528463a34a288649284e1ad441980d104f209ec00d8a73806207a40418087010229cc7eb8fed1ebf0c848994a73a8520f7c041808701ea02e440e909d21323db482e82570afa17f41f2810914e520760cc8321103920cea1186491d1a509c35a90a528a2021c0408833285a08547af9038a85b02040438fed01063f5c0e19369202208dc82e8f5f04ae01a47929132a27b0b0406e5133810e020480d90111fca0d3ca23883e9ebf0204043857d0bfa0f942e9903a90671ad4a1483df016e02d400d804b00aa014c13c82bf103b061c0438081010a3d7c7b691331066207482e942ca2671924043808504ae434e2be945707c94176419820310393db67b68f55047e44527b6c23704763db27afd105227a417489990d31ebe0914a0950a5a8463a343249429284e0f7c0418081010a0f5c1ec8031003a0d8c1b88369098e51547e690a3214a3a841cf90a8a8af14cc71d54558106020435a827d04f2034415f82c1016a0c9c7ef8fd51f9618c4a29c5490af20f92a28c6492852509c1ef85c0a84f16f4a138928a84350a40438081289e5084425544fa852021c04085bd289b5084494544b927216f44275449886a143a421c37d10853a36a1194290c92021c04086c31d1a10cca1454478406231aa22c0871202481c48654438102021445a943f1079510632486c2a87f080c148543d86fa50ee3c583e8a863080c148941f0e15368e043808128621eac3848da2a86f05dc9fc54358c924b52a19ce8d0d8550a6a14864911b616ec2db8929124a4b54a18c087010a3862a17cd4d040636b43d6542d852238bc6a6542b840214faa14d429285616e42db8840a85750a4324942b0b7e509c42747558d061d52a15c649284e237aa14c649010202141018e3ea847508c42e85b710d221bc3229427a5aa3532a11d42310e221a4043808108660f9c3848932a84b196c3475423810e02042da85bb10de217443494219a9a1eaca0fc70906f20fa2a0ec3e5283714ac9bf54198afe4ca2a0bc1ff0e760de42a254158a5a4dfa063c1e7045d02fe31d8574817b090407f8039017e4b7406380bd0f1b1e3411140bf80720904367925d25b21abc11180bf00e9504e01c8be0a8230b8c193540f92ea056aa06c2c10b4e17a2a05c059027950263b2846ca8070df479b487590ea24b440d88e302420df46db51e389ba11e2262c3a723c506160908e26812f00dc04b411982321312081c1030316038c0c2540183ba0adc10f4c3d81ea30f29ffc1e9042d4fe622b84cca7ef070c47f52138ca6484c34746b583de1ad29f9c2b70ee1025e070809700e94fbe08c84c906854fb60748074830b06b41a6818525b9256626384fe92a316dc29c83cf0b5524fe49f93ed12a208044ac53ed83fa07fc4b6493f927e252c10189409ea713847a953e783ce08ca9f2c26f053d4f8e02b80b0a7c3007492a53b18a924ec29efc4e7034d4f76271847ca7b7114c235492183ba24829eac4c702fd4f3e32684aaa79b147434253698102021c7fb535783761f12993c37b092247028f1d1c3075a47628a5c4d9082102660c780e301311a8604082ab01ca1b1a04dc289013510ee350843aa28b17342a5400381d608fc15586ef265e1aa40018074a283470c1d791dea26f0e8c1d491ce9f333c1c1d68eec9ee707843ba4f7185624da27b2c28925893d8e7c883a11f113d4e2de8684924308dc9db489b804a005444ac64d07112246907854a8e831d049ab925d26b2001c0a148379ee23d922bbc64f245915ce2bb862d0ae520d630e8617091120c6329868e905b0f442d5482b8b7e02bc20a416183660582413c2030a8920862dd85b507ad033649080cd104216047b1888c9043208425388271042129c49080cd00de01b40348025002a22344408885086e226c2bd889511220e241c8837b1f323e0a413c92110421234066882d104e20dc418882b106a0dec2288f732551248606689211ea53e76295853c9f3309048a04f8f89b2388a7b4c65b26e920de2bf857b106d3d8e21b889a9ea701bc03491e3074e3e72410c821019a01bc03489211f320e9c8ee4837886e20da477c45108d520860668921110a0ec4037806b00d23e647a984851f1d0336477806f00d601a449080cd1f323d4c7c7848511090336477866d11de248432f86711ec620842c080cd11293d8e0368241049244da490c0d70a0123be9e68f6901ae01bc03680690a0203342c088ef1ec6451489b8249124123be7b493cd01ae) (ReplayFast.packedGroup 6 0x36442858d6c87ef192c1dd83df002a04f41fb842b07da1e54440806f00da01a402f885f0ff606f66df8db31b6e36a46dc8d23037a010c15b842501c2059a42fcd630ff704843fd479590be219c7aa886d10c214b42cd84f10f2a1eaa1fbc89b08290f1e6df8dbb1b6636a4691841b01ce06f415b9346817b13641e68091052a0fdc1f880ad014e02f41e3498f9dce19245ea86491e12263a773cb2311e62c921e3c08f02ba19d412e83bb05021a1432088e711d626541e38bd59b022f521e3c15d11ce190412e83c70242263e6c0898e878f3d2477380db054e0b0415e88ff1b8a36a46d28dbf1b7636cc6d78da1085201940de80f3078d3b9e7a4827f01ba00b40f781a9027a36a46d08da51b7e36ec6d98daf00ca0adc078841b078f0d3c1e3499596463fbc59248eb84ce05e406e48e790ca202478488e6817b024433a80bd11d626526cbc5d325192f763938690932b09741dd89951ffd2efe32487d71b021b4470c8bdc932b192461d815d04ba0eec3428d971dce19e44ca8d810dc634cc5df4ee78c96182430682c10bde156c3a684ab1bce38ce77385070a1a38ca6cbcbdb1352304c16e8d971a653d2615f8f490382008406e500b8c9240166c08bda9fff2c0c58388f38c8a3fba475c25d011e0eec0bd826b006613ce479885f0c923fbc47540bd8c8e02440ae825d077602f4279817b1ffd26566c087d7132a1b4470c44f3827a13ca7ffcf091b02264c4c88fef8a5a38ea7b6c30113853d9e18089ca9e9f267c5e5812105ba365c0ca44f38cea13cc3424f098c8e04849714de79bce39dc7168eb10e96353a42cc2c10bd513ce325846909563b9c79440bd8cea09741dd80bd005a05ec13f82c109e511a624688590a0e1434860846920a9216678491c90a1243ca18ec59b0c3614b418e8ad689e7191c34286090c96216205ec4f3017a3d3a7afce5d15b13d5624e848f162d3d3e34286090c96191c12e83bb10b321647a78e7da54239f2773ce310a163ce242cc647093a3d3a05ec2c1027a023c342864b0bd617bc30685470e9a156c773849b10b203740df84ab1aa639ec6de80bd1bd13b9e710850b1ded13ce2798f491dcd3d3e59d8b391e5b4b5470c4d3fa53e14b469f859a9e1311a4834850920a53b9e3428ed71e5a1a3479a44f385823d2414084f290b30dec43344f38d0a38b476b8eb11e5a0d3c0d780ef055a17ac42c85f109e64c92746c677274d1b9e07186e69cd7071c0a441db836a076a3bfc0e50efd384632c91449c0b0de49b24e0381e63c22700c65b1dcd37e6077930a967f06e459f4b4f856e2d3a083c2ab020d131621584c49bef16e49f2409b8082026a350c0650d4136b689b914099c7171c9be41b7836e4e92539c4d926d925660dc92dc90971154735475985661d623a8c0ef0ea1210e26d94209067135ca1b482b8386256204cc1c327a900fe01f8098903b139c41547bd89be4bb23d4c1c90f79050603181408d37038434d475b810619cc33a80871c0a498c70180851bf24ff46fb93a91c2218cc3159452830319d433b8183005e19cc0c092df0382003a08cc1c302311a6602587a88cfb070c33e4687857a1a1a2cfc5a307f60a640ead0992265027604e85b51d1a24a4a1194290102021c04285b92862214204ece8d284636b404e8081010e5134a14409d906602740ea86990102021c341867f0cf6167c30190388d3316f40418081010e3f5c0429003206e00c413c86990582406c346903a8b3f02040439035103a40b42de80852006508c2cf8fed042a07a442182790582182a2cfc5bd0eb6167c30588438afa042240ec081010a021c80185bd0d6a508c40e8fed03d2086c02783a71ea120761c793690b7a021c040875b0b3e338c1f2857d0ae5167e2de80830102021c7eb808520063d7c2cf41d5a8463a34a1483df214a07542e045ff87b20f5c22b836308f90756a118e8d214a0274a1483df0d0619fc33d8081010a075484c83d706c60da47ff90010bfe180c80545ff810202141cf9004871b0f641eb803106de380413e41d5a84650a43248087010207541c6842b28650e3604e942328520f7c0408085200a0f5c1b183691ffe0e7c80041d5a8463a348528dad28520f7c341867f0cf6021c04080850d6a44341c6842b0bfe180c1f383d70ea60da40ea438da8463a348528dad071a210c160881c908750a41ef905e903b021c042860b0e9a0f94a1a80b6871b508ca1483df1eda508c74690a5013a36b4a1483df010209e410d82c107ae182c1b4838d0eb63fbc7f583a71e9d1d6e425905c871b1924043808521a507562b986d107ca02de299859a813b508c74688331b5a50a41ef875b289e170405b80f70d06148c07a80d11b5a513ca1483df010e020404281d5013a0e348b3916521b6142c424942f12290e360688dad0d6a09e4539827a84af186425d41d5810e02149a680b9003609e48b18f67075a459205bcdad289e50a41ef85c128521a0c33f867b07be02d402a804b016e061c32480bb0002030c0438081010a095c8b3910b1ece212c86d80750d5e1b240ea850b2865095e1ef80b500a60154025801b016e1ad413c827d057e0b04421884b20ba0e343018256871b0f7c05b80b5009601540298843242a182c1c6847d0c7a20741934843830e021c88a8f5520b6441488d823f282643421c6c0870102)) (q (ReplayFast.packedGroup 6 0x11a65838b1d12e22b94592846909de459e0e892a4a2cb19247f78b5ca2c73fbc565511b9fde2b8236ec121032e1b743b38ebf21a30c045c950539366272c90489aca0a33db4827c12103a24144827839f20a53b768258f6c9a531f3469483f91beb08641524de78602304a4cdd2810cc91dfe4cd8c128a2b14b42cd87a70a271cec9c440bd806a4b7c017817f037e0c84191815d04d619dc14080bd008f0a9428985150c921d3496f802f003a04f412e83bb043234a40238fef1bce10ac879877f19a233cc4db8d2508a6127c0908df08eff126c86840479a5208d4324874d25be00bc00e813d06c60dc41b7825d0776379c1f780470c42180c0de877f13373fbc608477f89361dfc4cd899d09de0dec8e8477f8c9204847f78df51849011e31f84ab00e638c46c78ef51b7a3b7475a8047031e0ab43bf4d298b021f341f7860c8a2b144c15292df005e05fc0df815d04d619dc3a692df005e007409e8363077608646f3842b07de1f348338d29191226a46488ca703a213bc6fd84a10a2a4a0c3c24d29a0ce0fdc24d8d291ecd419e4cf8c2d186a304c61381211c6713bc1bd90669bcf38cc30645138e9a4b7c191815d06c619dc12e83bb0a26446c1f787cd17d6379c8b18603228225a44b5896d09de47441bd8964a2c72fac255914112d625b44b2849b06f63bd28a0cfef16362c8c59891331621446e152826b22361832899c1d12411446e017817f037e007409e82191c6709440a94de7a2662b6a289c74d25be0d8c1b8836f07762c1c58e897115ca2c9469287790f0e144a3a6c43d1a2d144e0e885130d020fbc304911b0c19144e20a842b0a2502f601a92df005e05fc0df80cf003a04f41b1867707760fc41fc89950a461d3405e47778c923fbc6f38e33191e269c3bb8c869c6738cc6d88f6c9c671b649418d25060233826f3cc2b133a30448a08c248e9b148c12e86090c1a1a141cb864b0e9a156c6f384ab1c6606f205ec01d01791dde69987771bf545164cf8c2d1826309c8a0cdfb226f1ddc6d840bd8c12183434283970c961d342ad8de7095638cc05e8c90a2672b7c5708d251c6b14b471a877c932b0974304860d0a461a14320864b072e12ac3a6855b1bce38cc4ca511b8c7e155c1cb403581b200d25e5c30117954456a0781588e6f113440e43538e6e0d4a06cc0d909b2445206cc08f079a446c05781752266036415280591dd544ce0f482a4a23713640bb9115a4661332406c80d016d2fb65f68c9ca21b0e442a5510b8b8e484a432cfef10ca3902882c1211d7d41ae1bd926c806b00d46e25005a00a1332665c7110fa24a7a663c9ad199632e466381210b9a10dc835505da4aa15e206cc27f01b200ca802c62709b2395a6e2c4d91b7f13343138e56986f192461b83011b673fbc7968d089b033fbc7968c9a99873fbc7968cc297db0c046084bbf8c9224de09092388ff70c044cf41858ff606144bf81211c4e0c0460d418593860614662492f97020fdc49789830242389c1808c1c925f272c0c28ccc924f2c4c329886d89261992432c5c7165d214e37e87ed0d21204e0348152806b01bc01a44f3a1b6304a037c85300de40e479f867509b20eec12e815d11ce023c81a8f4910b21a1432488131fde41742798121177d204e324881309e6048480244f39b7e36cc3468dc480df214c26c867504ba023c1dd868510da216403784d910c901be00a84f31e7e01ba436c4d911cd20363a487a680df01b4312862100de15e43248927101a24dc49781210b9a3712429c15d04ba0eec429886c97d7190c3238b0a921717347a2486d9ffe191c43648e7887a148a429c4d9011e214c432d39d11d5217e220885e90c33fbc361890b19e120261808cf287ef33ec02fc301185900d61fb803502ba09741dd805f1dcd06f60de87fb99e60f1e1808c2a837b19247f7405f80be19246c08bec817b26ec6778cb902420dec248906480bf19247f78d8117d500d61fb84d90cea09741dd86850c8200d46478fef192100d6325826b064205ec1fb80bd079a023c1ef8281078e0fb402f88eb0066037c07c8441006a218202fc15d002a017c034806d00de219440488e71e7e04840de43c784d60c840bd83f7017a13641e6808f07be0a0420a83c70ff600ca780c0631e010f1e0ae801500be01a403688651012239c79f8121078d43ce1808c9ca1b70c04653431d8cf21b0c39786fd0639434e5118303193943466948f6c986f3fbc7968c36a1830b4475249279fde1b0c4858926a14b1d943d2846b0c32166a82ecd811321204e6c08992901b20347f78812910307440c843f7817a13641fb903920ba2202834d05f1fde31ee24a8c7aa0bf125463f505da06a40e479f8c3b0cea1f3422684ab054a07a413f82c10c0e163c0aa4d298242074428b8d290321416e0f782bd04fd412e09081d120960d2c82650398036006413f80db02f940d606880cf04fe00b40be4f5f993e226c63f4f3f821a04f26d4c1d118852f5659b8b331626226e21b91da910302f426c8415079a0e22436c6c30fae1bf49c1831d1ebe2b921fbc0bd09b20f3433a825d011e0f7c140817b064209ac342864b07ee23ac01980df006a217c07c844110c30a9442c820f0b162182433c37b0a85218671b8ee51e7e365475e8d591e8e06c415680610852059a42fc4150ff7017415247959b1a) (q (ReplayFast.packedGroup 6 0x1dec3e58926937b139c047894ba73a26f228ac25d12962b0c27386770f9a0eec518843d103a147c1ba848d214a1f2494f8515166128c627386770f9a02bc1dd8a3108a628cc4c88b230a5a166c3d58723096a13d45874a33966238d45944a3189ce19dc3e683bb16362c8458c8a058a5a127496a49c1815e139c04792df004a0d8c40e8441137b03740b781a292972c744a58b069323114c273904f0ef61d9c6ee494b8cee139c1dd87cd11ce2ce42738b251be2046c724480d89be1f3205ec035017a09741dd8ad70ff620344a586491fde3cb464d89c11be62fca4a5c64904ba0eec7f78f2d19bd203605e8ad7077620344a589a908a619243eb9283096a13d44d6494b84ba0eec4a5864917b6446c5f8494d86f611c24a5c15f1abe1cb43918d252015203601a80bd15ae09745f3864919861f5a3fdc64915b2416c931825d07761fec7f7894d101a2f5c4d3815f1abe1cac37e80b7192e15cc2be857b21a520363fd83bb04ba19247f7894d15b2416c9318453140a264416e880d137a15cc2be857b12960c0c4e1480d8a6619644064a05877609743248fef024237cc2298a0517ea0c045e34a0584ba0eec5fb857b17de14cc32c85d320ce02da4a6cc87136204844a68ce113270c04612494d97c60b7412e83bb17ee16042bd8a3119b614cc32c85d3016e1e9c38e873f05e6153611c854c8ff709741dd8a330ff62f6c4d4815f1abe1cb4391884b18fd1fee519825d129a264c3fd89ca93270eec6f98bcb17f52536229864904ba0eec5fb85810af628144a689bf13262714100837b05ba14ac32c92e70a8528162298121140a37ce0af8d25250e357a502ca0517e12fde56c8606940b16042bd8a0517ee0804295837b0a8611c46f7c7110f2d28ce82d825d17ce26cc6448cdd024228cc4e48ce894670b74519871919874e0c3ef8333184d28ce17981f9040228cc2c0825495b30b0461b4ad7817a00d418e425784ae183c308859b272e12ea12bc7d71c764a0c12b431d84ba0eec7ff86470fae4a0c56c8fef063a2b5c58d815f12d92b6656c8b1d12e2057c6924c3784fe00c496f49c98602309a05ec9c9017a00d41dd8cc290cb30dc43286491e5921965f58864986f30dc5f592089987097443084df0cee1a143208df3251a330c3208f2c9b6738ec6f787dc998709746d98d8104ba48540908fef1986337c2298ccb999611b2661c49319854a3626f928d194e4fa473e528da51a4bb44df930b10124a7a985c49313594bb626f812125da114c3ee876727d211b2976ce7d092632ba946cce908a61f5c94184b509ea33326f9c86516722c1c69fc6531afa2bfe2498b1290c32bfc324928d1b0219244308df325da4c2c24e8ce31a7e26c2985cce313694bb632481211b6638ec3ee849d1bdf18646f74df3a42a19240908db31fde12746f98cdea51b19249468c91194e39f424b8c7ea51b19249468cfb1cfa124c65c528d8c924a04942c49d1cf94a068378ce89be3413c229849d1be12bfe9408aff250a2c8c5948d3f09262c3a942d285251a127469f8ce316354b562cd87a70f964a7a946cce316414a1658f8b2f1c6b38d4827528196722c74592874d160d48ce3248fef1eda267290ac6491fde2702797cf2f08d948267f78b2ea3b7057419351d183a2065a8b2c71108e1458e295929ca283126c6f9cdf3209d446e1bd812108a6355e6ab8470a12f191c837d227209d41b616d8326a0cf1e9c3b3873f08e211b41d0854aa0ab4e5c8274f5f8f4a34163d985f499f310dc2fa4cc78cb217343474aff95fe2c246718b009667425c65249c9806a4b7c017801d027a0d8c1b880bd10b2192c33b926304ba0eec34284df07f20fbc8a08ce7113738cc6828b33113633d464889bb19f21734090906e9137419c4e48f5f198e13c482a889b1389415609081d120a938ce32f856e99cf0eec12e885925be00bc00e813d0afe341415281f919cd341688d864910c219247f78d811e5a337c68089c109de174c090906c99cf4b7c017801d027a21645998d0525be0d8c67390669a0b33bc7a08c9099cf192442c825d0776339c4d4906920a6459a673ccc7093613c4673864922cd339e7a089be939334146528ce7139238ca8a0d2df003a09ac6fa511b9ffe191c43250978b9a327a4e4c9c902423292650c5c70ba63282829c4ef09e231da828c5c70ba62cd2599cb3716662c7459285cd09de10dc8f7504f88a64d6a3a6c45326b612743a64fe788d6122476ec39f0a1d34a62298d291a4939969ad8d29a50a11aa65bc4f5196d266e1c891dc90130dec73987c88e9b194c4cd439780ba0e2205ec035017a413c14a874d25be007413582190cee34a4017813d06c609741dd83970c9239948288fef10120eec12e86491fde4b7c017801d027a3b744d38c8703a213bc7f39097031a415276ec3bb04ba19247f78edd065e0612828c25d22c9399683383f717023d9c0e88121060241542778ce8872f4b7c3a6867704d60074694839717d60eec12e9162872f2c1c58e897115ca2c945968b3908a6074424e8e650c1218342be83969ccb10ac28b878706f6399236ec6dd20a5413e1dd803524c64b7c1b1802f003a04f433b826b1a520a941f883f90a4609742348649209e45947f7880920a243ca827cb6107ee436c827898288d309745f5846922362fac4b0825d2281) (ReplayFast.packedGroup 6 0x33bc4df83f383a213c41f991fa90db09744bf8649024236ca3fdc7f30c92097406c81eb07761fec479886d093e272c6398ccd02420df4437c4511aad21b6479864910da3074437899e90db23cc3248f6702420c0463987f586fa1fd23fdc7f303d60eec3fd84d527d219244368c1b133a21be228893690db21b40908f6c90db19241808cc510c3114491c47fb8ff62182432ccf3091e3312430cc350602341a3fdc64904ba48cc09087fb18364c5c61547fb86022ec23f9c25d03d619dc1dd8fff0ff61f3426a87f290bf0df447747f38c8e1fcc592897115ca2c4c0e8848f0db91fce3238fef15c22c8c588848f0fe51fee1dd80d904ba3ffc19186470ff62cb45898af715fe204e228837d24611fee3238fef1c764a8458886130f9221b23fbcae11fde2b923f9cfef12da2c8c588877783a21b7627892a487f30da41eb43f7a35a46841cf919687e719249504323966223cc59c41eb89b606160bb84cd0c4e4e3206cc4d9006a428c00ac035002a0fe4150401591ce0052037ce7d1829005633b87cd006a00541dd806f15862dec32480d916f225e45c2913316ed036660681eb09de0cbc36283290e46057425c406f806a0fcc00a92df06c601bc20a80910cee1f341dd864706460fdc3bb86dd065e070419582db01b21fcc22981850a5a48943298ba88fe70c0466c4777882a024436e832f0eed1e562288caa8eef191c36287d70e46484482793c5170d1b76194815d0c8e3c2436287231a4a25f2234c5c325ad0fde01a80150cee1f341fb832f125d0fde33b87cd25be0d8c1dd832902ba01bc20a83f70122451436e81d113050c8e00a86770f9a00d41dd8469065e1ddc5948b1906462c3a3bbc6470d8a1c8c8278ac688d34b7c1b183bb06520574037841501222b2432386790d8a1b8c3918d2512d234cc56f43f3806a0fcc195862927190fce00a8bf0864713d49b941eb981a3054277936681b3308c5f98c1880bf13bc9ba4047864a07040bf4015806a13644748047002a3cfc02f406f87e20a8202fc06b1025011e047803509b223a40bc817b079a011c02f829f054207ac1f88325058e182202fc033015a0a82023cf0f01b900d6037804717b600d4037805f008d00d60378047015e00d4041808101b22b645198ad7068a0d0c18ecfd11fbe1a347ee40d980de2704023406f81b2011e023806f006a0c8c12e83bb08d20fcc18e446980de00d4023832304ba0eec3fd84688647020c040886f102a23d445b8db11b264272037c06f06450fce3248fef1e5a24a2191c035008e136480283bb04ba020c040898f011e40d481c8f3f1e920fcc23483230c923fbc47643238c8e3fbc40788c7064622d2234c8f310d10fce041808110de205447a8f4f116e0c8e0e8812106664132023c03504ba0eec33b804709be1f340378323087a21940418081121a21bc40a88f5226e3492191c04709be148a037c06f1b89011e33b80350106020419183ef07e2011c6b48684808f1e5419183ef0fee4b7c017817f07e2011a191c3230f2a498c01a8469010602041fc83f31faa3f641cf8fd288d31e5433b80350106020412e83bb0f9a4b7c017801d06c604f43bb846886471e541358be31e7e1fcc191885f0fee0fe41f98df504ce17ac931825d07764b7c67383711135217e3ca825d077621823fbc25d07764e34325886086471e5456b87f707f21e540bf8047837e0c84191826b0cee00d40418281008d1fde3ca8be326aa099c33b80350106020412e808f07761f3406e81bf132a1dde3bb8919121a205447a893b024237c23f9c0cf17e11e566e2832102f613641e6826b006a020412e808f07761e541f8938d1b2235fc3f9803311d6217c42c868d1b351e566e2817b09b20f341358677006a097404783bb0fe600cc05686850102192c3ca8919037a3b9a3f9c7f311e61fda643c4990cc930de326938c984b13d425a4bf78e763cda5f9c65b09ea4dd215ac08f08ee11e41b182b497e32b5c0bf4be789e232aa5f1c01d25bd2f1e3d3873b27091f2e2538476817b190c3228b30806b00d405e84e7015e1f2c5e34bdb815e139c5e3ca3315ae2c261a181a295af00bc96f4a3381b630da518c647250a3352502c2bf276927263bc8e08937b174c66d4991803a08624a5c02d06851f2e05e80351612017a3d8c30116a914561808b5c80bf145402f8267015e4d5412e83bb137a1f2c12e894b1322338c70c87b1191d264612e8c9b192634bc3d58723240e32024a5cc8b178e321a3e5c0af26aa26f405783bb0f962b5c6978e19132233c23e5c94b1c321e9c3d287cb0f6628c46f58cd09297337c5028cd68a2b017c28a864904ba0eec6c0805f04ba19dc27387cd0776252c56b859b0a5a3864684494b8cee139c3e683bb19c22f1c675405f8a2a28cc6f385151466099c05784e726aa023c1dd89c91322252c02f49c99466272428a4a338a2a19dc2738bdb14661f346534a338c9202bc27383bb0fae4a0c5194bdb89ce1f346744bcb88e611ac1788466961300d405e89c184ce2702493c48f1999145612e83bb0a2a249c5e58bdb0f4a2b5c3d98b0314622c225edc59b0a5a38645974bcb96362c7c5e3ce190f6328c436887b095af02bc27383bb0f561c8c519cd2502ba068a518c5c726ba17d41ba842b1039249e33b80af09ce0eec58e8b070f9a2ce40d1815d1a4a)))) (q (q (ReplayFast.packedGroup 6 0x21be3759384837b10ac2e18604832f06f427980d9032e21bc4b28955134e26a4545c649138525de29682030a7d21be06c819710de2a546258095160e0eec64c864912cf507c362486f832e0364437496380aa02e2437c3bb10de258c32486c30dfa26fc4b389c3193a4a2464b496787f20eec5488a9715264b5c32f857b0b864e6c2b7496394962bac5818b0b012a191496b86c50b86174c3848b0507ce15ec948486f8c8621bc4a9ca5d13862df2437c64312cd0c8e43787dc832f06f427980d9032e258c19180d9037a065c1dd84f312a625dc4cf897e92a713cc4a9496392e2258c3fb896c950f18c4335499f86fa191c36287dd1fde1c2439d83e9050e500a279c4db2145065e06c819709e6048432383bb1346267c5b84a838c8e50f24d1c647150e2ac41be86c50e2211c42288a9c89e7191c1dd84f2933f02544ae49378d861bf44df4197934606f406c864707761b143848197133e2a0c04a8936950b16043354a838c8e1b0c37e83bb137e270c636928918d1267e32386c30dfa0eec4cf87f7156626fc9448aae933f1b0c37e83f907762a0c54592d7137e170c542939b0ff5065e32386c50e1219e4371812107762c4c26a84c106520cbc4cf8aff16de2e849b9809507ce142c0cb4b13933e2bfc5b788e9012a2f8a57fc6471387080c9a1499f8c8e29944cf8a5a937f14cc2e985949347144c565499f86fa2666296929c92bb1b14384893786ee0fa23fbc37d0a5a191c94e45138c8e07ae28987dc83ab192c9c641bd81b207540de87f703d626a426d8177034507ae12e83bb03d623cc4d347f7837a036412e895d0c9224dc32486b504ba0fe41dd87f692bb0eec12e81bd1ffd24de54a8c4b162632623fbc8f3188e2a4404a94571c8219e43628c970b861c34384857305220fa42be81fd14311dfe4b8832392ba268c4df8203267506f606c81d50d6a09741fc83bb15fe06f43bf86470646272c6398d0709b605dc0d2837d099a046c362844f22c90c8e7f78e3b1c82270c29485330b86136c0bb83231a051dfe0de80d90d6a09741fc83bb0efe24dc3fb899e926f191c7f78e3b1c82267429485330b86136c0bb832318651dfe0de80d90d6a097418083f907761dfc4b887f789b605dc4cc477f8c8e390471d8fef0b8614a44b6877f09b605dc191c5790c5e13320dec0d915fe09741dd87f7037a30246208ae9187229f4296837d1a5e080c74e8542837b03643fb8aff0c8e09741fc83bb064606f449b4affa13219dc1eb803104f20b04304844714f713543e64937957231cc5898d06837b191c12e83f907763fbc49b8a7b09aa06f471d8e4128ae14a42e187fb19d929ee090825d0cee0eec3e686471fde33cc9f48db2926f0eec12e86471fde04840e8893714f6515c6d98679091a1b8c3348197012a2aba53dcfef16dd24de5598c6d0cf2025437181968647191c19189971fde390471d877f0b8614a43fd47f781b2097449b83bb135a191c3fb8aff14f6301461a8b138406025471f4aff8cc6191c1dd8fef037a29e460184d515bf02545f18998926f03641808936933313341b783d6926f0eec1fc825d135a191c35a8677132e3fbc59184d5126d265e32384f2926f3fbc7208e3b0efe170c2948dd70af113ce5298b2d15ee0df404a943a87e7015405940d98cee03640f583f309e61f342608329126e2f6c1a34937819e24da3f9cb850f631ec456144f38fe613cc06c87f3132e2e14324830117fa1b0c37594151821265e5f5896795d61b0c37594151605249e18089868fe70364493896701b2191c1dd8c050fe630d24b3c647077624ec1808d0718e61fce1be87f29277191c69f8b38924f03640f583f30776249c49d89a1132e2674296837d132a124c4cc493b8c8e259c36286c30e121bac18089c3134a0df449d496792e62b7c2498966924f03641f9892709aa23a40ae8aff16263c2257fc64707762bfc5f8c49f1cf92f6e068893787ae0a8400e80b2924f0fcc06c83bb124e24dc67d8c2d06022c9249bc64717b633cc49b8c6697b7191c5ed8c2b126e30025edc30117b52f8e0ae8f0897b7191c591893715e1249e32380d903d62f6c4d68d07167231cc4e5812106fa1b14388892708e52f6e32383f301b207ac1dd89ad17b6270c49b89a497b7191c5ed8c39126e30225edc64703a22bfc33c81210dc6065c589c09105412bfe3238b3115f624de36286c306fa1c2437583e9126e3cda56fc96d15be258a572c0f701652b7e29689c186fa26524d6c49d0c8e39f24cac53d243e4a7a4c7c71108e524eea0183e9126f07e404882a2925f2bcc57a88eb8ba64b5a279c4f3160d226e12d8c3d054921be39d937e90db10c47024813a5122bd23f9c6c50e120fa4048930d05491dfe596945716550fce3f9864904ba03641fc81eb0cee0eec1f9877f102623cc4d48c7f10da126465387cd09aa41a4648486d8c920c0465387cd09aa1ddc64848138c923264a2b8c971c76390429485c321e61fee2bd8e3287e71fcc324825d01b207ac33b83bb0ff61f3426a83f3091a19a440988f310da0df443789bb091e26b2437c649024221bc24d8cb890db315c2478c6490271fd4a2b8cc1091e33ba3facced091e32fa1f9c64904ba21b447987f502420fcc60e931718591fd64d6881313450fce479864902421fd462b83f318c921b64368c351982) (q (ReplayFast.packedGroup 6 0x135c326938d0b76268a475c4d708ae23aa4d3c6431855268e22b84d7056a23ae23b8e8108d30d8c75b42b58c86269a0f5c6c5012a1b8438481ea804b0f5c0188025003a129415a41eb87d2065406cc375023611f2037c4d708ae00d602e805908f900560f58b8101b201bc4d185bb006a192c00a938c81b307ac01a80d91606191493183bb25be0dc447584690ff523ae0f58b03160a19141dd88ea92ef174c4df92d31e89254e5478a931b2e2a32037c1eb00dd23a6133935280df19244a94035936e036447481eb136226cc01a897709be147c246864900dd25de5fe852d0c920c8a01ac9b301b226dc47489b113720f6432481eb0d8600d43758977152d26e618089b0806b16ec01a49b783d626c406c89b703d62d524dbc64907760c046468c950d8a1c8c9038c82936707ac5f689b183d62b0a4d4c9bf25a621ba4cbc45106f61aea4b5c45308a232ca4b4c203040227420f5c0d903d616ec1ec49578406496249fc64718ca41bc62e43c78c8e33748378cee83d703640f5893f0cee265a0f5c0d9078e24fc32581eb0776255c4d683d892af191c4dd906f136524fe0f583c7127e03644748b132702272a49fc3c701b20eec49f8b13212e33ea0dec68f037a143a49fca3119d124ee1be8c188c0b126c97843c7878e07ac06c86771352265c325867707b226b430283ef0f9918161dd89b10a5a1814306852d0c8e160449f89b90a7e1e3c49d89568c0b25ac4b490550c0926c632389b720de26c24d6c677245926a61e3864b01b24e341ec801589ce00524c9c4530c8e3f8a4abc957138626c21e3c3c71346239e26f88e6806b00d400a881d015e0d8c1cb82a292ab1b14912871105de11b2437c5d30cb21a3a289c45318310f1e32380d907760f1c2898b13135221bc913904f175121be32389c3154d1d361be8e728a272b4c28983bb16361d3459146bb90de1da423543c783d603644aa89ad05020c341dd83c7132633cc35d8c6693270a04323899320de1aec62f49938c8e338492f8c6c878f0a0418689931382114c1e38301149230024e0cc5b0d7633424c9c647093a41bc4c9852d060227045ff495581b225544d6c015006a4d4a4aac3bb135a2cc457d8b211652114c7aa8954935b26b45918af11632114c524c49f12ab0df423587690dd61bdc37e940307d234bc0fc809104ba0a8a49dd283209d23a621e83d883d7061c0f580d911d219dc49d895525be00c4017801d043604f496f83630242498c1dd8997175a292432382030fba416482b871d0ece0bcc30e83a108d929260908aa522822aaa4cbc80d07b12556090864707762c4c55c8d0719d2255422987dd250231cc3b38cfb08da137c5f8493b8c8e0eec58e89970fae4a0c8278b25101a24ea474c0d9030e00541ec47f582ba0ca20f5cb13134623a4090864701b219dc3fa84df087a147c246880d03d6191c91f8ce08feb048432381eb0c8e498c1dd89a925be0dc43ee87d70ece1b444df8a490b86165430c846d091a19a43fa4a498ff6336c8a08cec9353191c679906f19c1268e06c83d892db137c5f1496585b60caa474c64703d6191c06c83bb0fae4a0c58d8453096a13d4588477f868e0ca206cc77f01b216ec2de8683077630b44b2896d189626a454a80951932080c32486c30d8a0d2437b86e105220f9c12e842b11d205742918c911a66304a4b6c9650efe03643248b7d138616f42dd8b7d0a5a19241918a7e92cb03642de85bb185a1dfc5258aeb12ca025458186450b762bac1dd8966926f0c0452c492f84ba34ba3bfc0d90b7616f41dd8c2d125e1dfc2dd85bd0d06191c49b8997024225b410189958d861f74375871d131f0bcc30d853e92db04844d149378c8e31ac5968ab1012a048436186c50dee1c441f38cc108563afc2918cee925f0eec49b896d133e03642de85bb185a25fc4b6892f126e03642dd868315bd25b6497893701b216ec57f8b6e92bb263c3cb46bb86fa191c96b86c31fde176437586f728060fa41f182051e26039c35d4937926e1fdc06c85bd0b76296a49bc0d90b7a2992497c0d90b7a16ec61683bb132a24dc4cf83bb125e16ec589928915f524de579896d012a191c4ae492f926e267c32385bb125d24de32389371655265606c85bd0b760eec5278a490a5a0df456d8bdb191603642de8a4f0a5a16f452785bb14920df452684931329322e9948a54987313c43474c2d8d060e348674bdb86fa15ec52a849f13292b6e2de8a4f0a5a4c8475641978a66174c88640d9832e1364473819709b219dc3e680d917b62b6c3248c2d1916330c61c8ca69987330c673c49918fd330e32489c30942323a645c649191639f46534c8b8c9230e461ac6491cf930b654b8c8b1cf92b6e06c8bdb15b630d46164c8b952e12845474c35a1b630d432483011873270c64e4c3586022a5a616cb0116162fac615c4a11cf925be39a87170e22196c4b74c2389e24dd24b7c45109e23f9a302c9bf0b2a25bc2e1857b0c0930663239230937314b42bd853f13721e3c36889be97b7065c5ed84d9162607545dd4c0d86f611ca5edc64717b607ac32383bb0d861bf45d889bf25122eaa5edc19717b6191c0f5851497e310f470e4bdb89b219dc5ed8b130f9a2ce25edc51317b52f8e21e851e97b7136433b87cd16622c4e3238bf0955f18f419649a7891a39f24aac0951505) (ReplayFast.packedGroup 6 0xf1c1c6401582ee3fbc31e8015078f34cc46e401582ee3fbc31e845709b64a6c93b8327065e0cac12e844f099e0eec00a89bb281a11340d081a3023602441e38953153a126c583495389b605dc267811b0b260eec69787a70ece294c4a9849b08d9254e69787ad0e1a2c14a1f895294a7046c26d8177099e12345294a9d960e11b43b487630dfa484454e4b0792ee325a529c3bb1a5e3cbc52943c78b260f1c5ea4a5387762c145298d2f0dfa1fb49e2897718f90e3626d8177071a133a095c70d0f3102ae09580ab03492c16583897716093f9e26d817719de23745558fe69fdf05dc7078d330a013f9e2678fe387f6068a7ecc49b06f64f6a7ead34b0bf53f4e21b93c09edb10ac2064f67886e4de46824f4f89361aee1bd84530d753d26361852d25253cb61bd85129a534a0c9fa492f877a0df49ed8d290ed2057437e892f06552bbe58d8b0d15de3c4e1be8ce89e1f0df428944618cee2ac4195802d006211840f94ef98c8a4d0a773c64724ae500a742c43307c530fe742877c980b30fc21a8c049d5b09746b54e9d85c63672739c2cf24e506f63c387e90379399616685f69c93194c9528e41869a4dd26d9d2271b6538d694184b69c3b126c705ce0b24d938461bb843109364a5c9ed41bd8cb613c40de4e0989e2331a702c377183137d646e80cf26ed237619588dd064d37ce16785f69be3171c3ce4deba542379e3f486949bbb0ddc9364dc5885613ac287496584ba25924e4c4ef13924d6a6d9c453096d366e22992169b2f114c9264d9393ba0c1455f4d9185d20c926c0c49b1751303e2508c0e9ad335a4594849b161535a6250849f1601355e24f8b7a9a7f2ffc181c301060627b2699c0d3155533ce1678ea499d7022404780cb24b533a62288c18992b325424d84a119d109c68f691010a1647c20fbc02303ee09c406e4c95992a127c6754cf183423c140ab4c9598f2126464a4cef811600a45584ceb892232f2674c4951905336e2508495162d332632b8ac4998715d42b782290bd532d609c82f896570ef45954b3789e213bc5864a95877a2a5258fcaf9163e2cdc645c3bd13a13196782815298b70c9c194808d185530de045808d065130d655393f51541143661a91af0a1a43aa61ac5090a0e439a616d0e9235a142c8da4c2b85d20bac0194c25811602240d24c01834e03d40aa4bff94020bfc5b24bfd8cae2e225f8c7d72506485a5f6c3bd19c507ae27281ea97cf018c99b4be38cbe4aba5edc615065e165c25b87f584ba1fd2595c43123cd2c762788c1695ef13d4a124adb97520c045ad4aab81b6072493d49d18fae4a0c36186fd09de37ec9ad815d0c3218542cd937504ba274254ec977278a1a446644a9588aa13d477c84b494b713d434749839c321a4412e832f0fea260a4e0c4551849260e5ca884b171107ae25381ea8d23171c2ca86130d2124fe2bf866a87eb19243ee86c30e3a0d24179829101224ba21edc57f0d2d0f1e1fa89c114a6296c1ed836f1c1e0eec4c183c706fa24fa52dc4e713820fd45298a5b02ee133431e8327065e068408d8e27171d296e1dd83f51382294c4c1837b078d260e4c18a5b1549260e1dd898294b70eec4ab83c694a7192454a8c990406296c26d8a5294b70eec64487dd0fae13bc39d9283096a186429f4a53952a0094652817709e6133463f825d0c7a0c9c19793c50fd21c148fc8c1293830fd46488cef06f6255c55549bb8cbe139c0bb84f3079a133435a88590c7241724d3c4531cc90f6e1ed84db071a13ca4c0c5c30bed1f2e278850e87eb0fd426b864d004a1f2c4c085c12719260626b864d13011f2e1fa84d708ae269c3e58bba8fb70e4470843f587b21f6c1fa837509c6269c33b87cd1375260e32489830fba186422a873b19822a74101854293772ae44ab8d068fb7138c4d387db137611f423b89c1094e33a24e0c11b0776129c3248ab91a0e080c3ee87d70e3a4a0c52d82f293770eec31789bb255e33a24ddc44f0c92260a3edc6490776335465c84550d8a13d43ed49a7934e2e924c1c6c50e464d6a4c0c3f5271900960128ada83d704bc23f4025802a193426b81eb08ae133433b8981004907ae00a81eb163a07ac00a84d70cee25c62dd87cc9067129c74041eb802a135c22b84cd02ba20cc4d1864d077627049c685bd130625c457b8a53017a07aa4c1c64909ae115c266864d271a16f40ae8833077626ec4c18c73139607ac55c49839066260c32484d708ae13340ae83bb186a123424b8e8108ee046c1ba8c570d8a1b8438481910a1a0f8a591c5bd271926ee63289bb03d62aaa4d1c015134626fc1ec49b7840626da524c4ef17cd268e00a89a314922c7625388ea9493005426b8a4895d70d1c93d4adf89ea13bc65e49a393462b6e4e083d895630cac19382bf04f12a4e272812f08f9296e30e935a949f128429f8a4da43e19924d9c61d1365292e12e8e3a949316ec61b4a3182ba27461978328938300544dfc64d0b76138c9c649b989ea32d24d8c63b0649268e00a864d0776115c26b8833099a05749c685bd0b76268c4d880bd12e62bec0f58a549363268c00a8833130e268c00a89b10c9a135c9c685bd14d926c600a89a3151626c24dbc7dd13671c7439d82f301b2150a4d8c64909ae19349c685bb0b7a2acc636809518da0eec47584a519e610c4a1949a3802a))) (q (ReplayFast.packedGroup 6 0x13d44aa49b3936605a43e389bf14c6080c5fe84e513861234551c12f19e126ce00a81691751214e2e382cf10a61a3a4aac4550d8a2fcc391832f23b612da3e3c169174a1f1c00a8c948f8f1f1c4e889bf02d2194c296864515e226cc2298954936726cc5514af18ca626cc54747c793a205dc195825d064e0cbc26d87c6937f05a458089bf196a2c924dfcb2902d2322c6148b0116da05a46458b2916321914587845509ea442c59389bf24562bc2645ccb5160130d60bb8326960336740b48b0116262ca2614c499161d2f1e1bf847c965305a400a8bc71651307602e8387182f00c410b4c05a7a6122a5e3ccb513a105a60b484a1178d293e3298a4e978f2bf40b44b7184ba1e945294b1b99924ab2527c52d0406293a57ec6451cf926ce10189c28fb3125c7aa8afc8f8f4a7c3e487c70f4a484469787d9077613ac26743f5892e1274546416996e212b44e884e5002a367432281690fba1f5c94184ef163609741fa815d186a12dc101844f0c3226ca1fac64525421fa4193832f17e61a4c550861707e905a63228b39162e14b4362872302d2481a5b8c9d1002a2e7c5b6c4571fdd12e679b83bd0f1e4a0c25c4aff8412084401944b5877612d2555c347058e0b0c2b949d1802a2aac5d847f593a238e43fa4aab955600545364aab95563a7400a8bbb15fe00545694b2d8c7a3fba58fc5bb08292bbe2e38aa49557005454b8e9d16162a2c6534aa996b20c045634aa58c8a4a843eb93430f661b442fb828314a52a065e38a52946303cc2f982af2589270e332921f24d126ee2dd89ac930737bc79b40ab9ae60f8a00ac015174200540558ba4878f196c22a84f527b21a4a055c0150c8a0f1c0558b950fae4a0c5b68b89077a2702055c01525360f1c273867712e202aa429c52d0fd21fb43c887050f4a1a9479b82930b2a30a42fc40ab96b6298c3228ba70d8a1f5c39192110da2260c055820315910f1e0bb8fef0c7a33bc193832b057e2bac0bb8fef0c7a0cac35a825d064e0cbc677867709b60f1c4b8885308ba18e43178015155626ec0d184cf01220eec69787ad0e1a50fc4bb8aa890a7136c0bb80150cee3fbc1e3863d12e20c9c195832f04ba4a6c5878b270cb6171c42949a389363f4a4ccc6ff0f2d204e74386928fcb123c42f469589ce25c2022ca5325a61a5200ac015008a1f9427d8b97253629245b788130c922cb41de8bed1e3a268c597481399162eb23f2c045002a1f9494d89990c8a204c6458b8f0c8a1f5c94192a10fd213bc32d93c51462481c9fa868f065e1ad40b4815d0b8614a4295832717722ecc318857b0ae1204e32284ef16e214b44e881691502191495087e916e221bc4e1881282d31f5c94192a10fd2196c9e293f5154a05a2409c813163d2a96197815d20d9266694d8045002a29845b58b9b0c8a1b0c3758aa516f207ac1ba8998954b500c1018b0d091e2bba534c37b1831267e1de899e8fcb011400a87e514d22a9258dc4ef064a0cac197815d26ea2c1630a84b694d32c1458d8a68960b19141678b1b182e2dc2518d3f514624f12552c015008a1f943228c05160a2a92602c645059e301462e8c17886a3a92602c645160b4a843d985c719f11f963228b050fca17c43228b1b183a3014950878717b7125428747f589de191c95087f50fd23bca58dc64525421f5c3f492830da213bc29685c70d2a2f6c34747f589de4a843eb87e925061b4434a8d970b2e0cbc3fa40ab87760b3c32286790e1a0a4c04891f90d861bac79b859106ea3db473940458cee139c4b88045175e011400a867709ce25c4055815d25362c6c5248c1719823da45884c178cb64fd439187ef0d8a1a3c32485c716592c6e5248cdd19562c6c2e3865b0c921e72022c0ab02ba19dc2738971002a191460b8045184e2e7491393f51b2e12dc640844f160d011680280451c7e32c452f4e3f808a191454c8e3f1549401632284e7200a13bc95087d70fd24a0c9fa8d97096e113c30a8b070d1e171c63f5005a536191427392a10fd240145c3865b0d1e171c5cd50058c8a1b0c1a486eb059e13c459b8caf0406171c1498f3725ae39cc614c09106ea0eec7b64c178c8a305c60f8de71851305e3228b050fca1f5c94193f5096e365c2278b0718151f963f28c169963196c9fa87230fde1a3c2e38a68984f13bc2788cb0982f305c613865b0b8e1a3a6f3d22727e902ae00a867709ce25c4055929b1492379c5d68f698c9229247b492a10fd21a3c2e38bae9ed3196c5c54e3f8cb637c26f3cb11165e2cb432d85c70d1e1fa495086470d722c0a54ec645133102ae00a84fb153a1914273867712e202ac197832706520b6c12e86c30dfa0fd45348a6b063f171c52940ab802a13ec322831f015640147b48b8e863f005402293750cb6297a022c4ef008902ae54e84e70c8a02ac94d82031c7e0ba410d900522420c7c888900b13a24a842c88de6a01719147b48b86a00b13bc7ffc4f1170d38fe101864509ce0cac12e81a3012238fa797c7e917ab19149504a9da5362cdc33b84e712e22f54197832706520ba413c82c1157e2b3c54e8a4497ab4a6c58e8b370c8a4dd258ec65b15890fd610183f4960f04bc2538478960b13bc58e4a9d95a2171c167918c90a7214c529c52d0b2d26ee42c905c92a7080c148812b24d1005600a83c782ee3fbc31e838d8656) (q (ReplayFast.packedGroup 6 0x33626f3c4311b9313c49514d93892230826c0c5e10c110a3612f828c8d77127c35d4d738cee187a6abc42b077134ce2ef85ac9a5f185c3494cd58d0e33524a5c94b04ed32be0478cae9a0b04b40d34cf983920c9a677ccef22aa404c143911699df33bc1418289200d33be7f88285221d339e199831899b74b6c0074cd58b2615ca551c1751545332634293f10345330628084ce996b033c2234cb383d209f2658c1c1068532be1b1803299570afc13f4c93806200b49798c8b9482003a644c63d05f132162508d56990306743424beb8c922faa63fc43d1d4131f616385ee98f32d642778b5a98ef0f5c2684b0d961a2d9262fcc0f1b3927ae4f589ec98bb39ac0a94c5785ba1f9a628d16f223e0a0c8ad4c298b62178413b4127824e00ca607c2e505ce00ca605d3ad0c112ab6556849b152d2ffe0e38158800701940014bfd89e232ca593d053164d1c9e19986930e4e0c6a5fdc4470c112fe65fd85d317f12fa622a84f525512f76057930496e304b417e4b6d86662f7418d4b4386662d0a59ccd6916720c046c08b8496732ce460a849b18612ce624f8c0e966f19645db4b2d86960d3486f4b2986660c5a593cc7909ea3212592cb2506960d448754b25a2e20d348704b219926124465d4b1b8cc218fa58cc6730b7249f2586c33316a12c0627087cc90a7194c4294afd89ce2fa2578c4db09952bae34a87cd09b60f520edc1e103b52b76199890a957710cc7524a9988622a62553c4ef1c212a967578ea49547117c2664a4f8606293a54cc3770936471a545c5b91ca5293e5ff8ad286070c0c6c949578b7219cc30f495588ba0f5a3d8c37b12ad0616011848d002a13840c2843d0a4d06160118185002a12344aa41859d3a0614011849f0f6126fe24f8ce68d7712646054185830a29b45dd8aef17790616011848d0fb2005427086770f9a192c0c28fe702de1aea4cfcf0502a9265e78281a0930705dc268461f89c21a12011c0230c3e00544aac4e11545254e06880cf068d061600a84e10cee23746998184926f080c10089da8feb162c2b747d98c6219b230fc015094a008a236c52d0b29008e57e802288c32bfc17b418588da068a011c023126e061433b801509c218a434289bb05c625545c2861f17761f642308a6c8fb32a9c4a98c5e88c3080c230837d16e9061601189370c5200542708677030a1ab230fcafb167229544cf8b2088db1384342840527010616171862905b618f400a84e10cee1a145698b851306061455c8ccd040611441bd87f4830b005432284e10a5a214c0c287d90d3a187c3b1872308da046c9ef81a1080a057495d9380930705dc7f184d092ab18f400a84e102ee383c26884f9011e2bac0689376926f00543189312925f171488646ad8b821a1228acabb04062cea237c7911a0911864c193da871b49ac8934023804611845c2838d126e1f64322846f125e2552237c9bf18b10e360bb838c88c3191423081770d5a265c28a846f1e1e315a4cbcc5d195e3c4c64446ad88c205dc94d86ad132e3cb45bb499788c2057427a84550c8a0a3a356c6ad18ee2a646288b0d12a7080c77346ad93862de2230c01509c219dc6fa87cc80471184011428f9c6a1f5a0c2c9971965008e5dd8015051e008c56e86770b7615dc21e8185162e2a2c5504185830a11be32289be830b02442708aa7164206140b785030a4504ae0958292830b0cac12e8952804716ec00a8177030a008c558428f8c8a0a3c5cf846f137e333a237c5c708de196c527446f954a2a82147c28f002a13840bb83270656097415f86ad09f2383c42181a1089e0eec08d8d2f0f4e1d9c1bd846e90a7196c5c9428f802a13846418a97182a32a432d82cf051e323427a885303f2080c17b8b0a95bb16ec21e89b79a2e494a0c2c4e102ee0614193832b24f213e4792428f802a13840bb83270656097415f86ad09f2210c0d183bb012234bc717828e8d77140c6e74461936e11843228f2d0a2b26fc63f4461936e1aec33b801509c225c43228461137e3202230c4610ca2197c2e38a4f151a145463e4a4f89ea2744347815d0fd22dc41954461895a192c230815d0b8e27445528a8c93a3196c27a845527b21a3a4e1c45114d126de00a84e10cee1f347f38b9b002a19dc27087cd1fce005433b84e112e229845778b9c8d5b33bc0bb8ab124f21ab24d9c37b26792556653893b18e524de6598f1318bd1fd632286c30dd6306479b8ca68fb3114c22a8c828a2b17145524169887e037200ac169174205a45d685150c7a00540b48fef0fb213943218b97171604bc0d0815d1bcd1f660b485150c7a3fbc00a8653172e0b6c3218b7d171611443fa451582d2145400a8a490c862e5c4aa8b8a8a2b05a400a8177064e0cbc9b984f11715127628a8aca802b05a400a8bb082d312745d28169151612745314169893a05a41718ac8893b05a431e849d09ca1f642468dc88fb32bf43ec8015177512763ec89d1126e12745c049378d4627423ecc7d909ca26cc296816905b618f44db87c7126d26de4d9816905c6005466d8b1a8fb31f644d98a4f126d1f664db89b30a5a05a417182db002a1f6459b8ac3199219145548e4908a62b744b7861e936f2cb40b449b3802a29b400a864502d20b6c171852d13a218f456984e5136d1f1e32289b682d305a44d987c70c8a32e45b68cd5137f) (ReplayFast.packedGroup 6 0xa9c15482ab055e3ea47d38fbd03de093c11653d386a207629e7c48709023e7c0a78fb6a7830e947da53bb849e3eea9d9d3bb06294ea61cf8fae8aaf155c7d64f73810a3dca9d3c51b0a01088e0428f251f5101d611187712612000403a53a5846e08fc7dd8fa51e9649842c78fb4a4c308f415c85491f460d44701926104454e760e4806901f23c9416384b3011e3eec3008989089216dc2f5539b820e3e7a7c9c24b06b9155e3468fb884c315241ab84270725075e130834f035e075a2a8c5570aa13e1e7c98f87074e471a7c9c39f07463e4a94bc5bd252d4e665ae833316912d2e5af833316954df69be8230a72f34f41a78d42a6fb4f9c12d4c15982a26840908ae8a6ef139c2055373806204229b6c01d021103fe07f9340a51b4a34794536988521bba9b3c05302793a2e02b864d1d1549be326926ea6cb016c09e53638a0a12aa9aec05106294d6e02b9230a6ab0cac0e0832494c72b24531820317414d361998b46a19713fc99280dca11b277c4b48a108dcf062c373503f88aa12227c4c3a7073e3e22081d0cb2362423487f8103207d4d2e0188388a68f04e42728c24a68704b4612533b811e02343f05267811202349335337811e0234045932509a61a0c31c85b0a64b034c047808b19814b5e32292d6a45b16fc9165321a50e12ea98cc6310c7615ba959c089011a4aca3bfc0d501a60234045877e817f18c405f4931926219aa98bc08f011618bc98c930b89aa134297dc0d5011e023497d5305811a022c73a52f3841a2dc2978c5bd0f994386017845d1a36438426552ed882a10441ba83bb26b9316e019817b18b54a5e106829ea4bf175472280592449419e92f929705e24bb48338b8aa5db192c5c9521ba4360a4a974c3a71c494b9e255815aa577356495d8f30a5ab053c79d469ba7f61a6a948d29116154b462bc8582a58f10dc58a527b874e0eb493d8f10a5770e9c78852a98c964f3a94bc64f15894a4e1d18ef4a5230df457d528d874e3c2a076c0ed01d63ac2942d39905b14a061f593630a8949fe1f8927d81ee112293dcefb00ba48c293cce4d074e395293bc2b905563b02110c1dd05560882939c3a91dd901d63548074a4df10041c14d1988023462935c23304a5497e3258b93093e19345bb525b8d02495e0e48520a49b192c3268c94a47f193c325864d1ad22ab4101886590ca3272919c0510f4148c632687a0a45716e4913c5350b5948961378275042d2f163268bc483e308ac0f882f689870dbc26192dea273191492b51199a364fdc26547d380361f4a883c2e505ed3f5612382491faa1512421c3d1108533e60e18cf89eb70ecc80293da906f441c41b8f5aa20f441c11f823b2231441e883824522711e4e1a782ad0f25442e879824522153f8e32686751fc53016228865b278a13c42478c04a43f129423f521589aa13840bf40f58d060a82025c04b01e9482602a8ea09917322c1b1800e949b4e2424f8a4ca40f016c23b51fb91de114493f51f988aa4b428f3c5c70b2d34ce29a8d32a3b70fc40298ea0a31b139423e51718b9a49ba5e0c43d178145962ef8d10a28b0b0c1155141858209fa582c4ef24224a0c582868ea26f138c23f51338b0219c2893c647254119be251866ea2433ebc1d08fb093b728ec4f4820313b52cc60fe81ff166129968908acb03fa2992890c20103fe2912879c03b21e5446e16385ea83af075c364871492471934491511180560e1a887c1f304ed08b62ad822ca21b12b40bf510ba7320b4a839c1af20e543ce1228074a1d71b240ec50e9819e1122873c4dd094a149a86dc01921b543860e1817c9f9b02140418fcc83bf077c14181e484c73eac7d282631f51436e0178386a1a706b49d992dca19f02141548283258d42962a381dd044130b62dc8b008a1b1434616477583de0af41154011801600443ba50a38b7a0a7a84ec3d11a3542661628230a12f2d4c1808ac0a0df0b149f3506d80ba086a834cc0f0066048c17c4ccb88a2124c66550678c8a4ab4309936ea0b319d426d87cca0af17d49a5853ca0ab04d417e5053949a1512827c5351a22164c2bc504d8df61fb281cc3d3099540d616282549d2f3a5c4854f8f8a8209527b6c52d0dd61bf47b6853e86334e0c18c4f5f8cea3e3a2cacf5f0b29404e02e8cae9e9319147a4481f811a022414e881e8d67079c1154141811a0af406e403f807e1acc0a0500b81f2146c22348598b4e2162803c4d727f140163b28746931716ec4c5488d8a6a3622066c0cd11193fc61dd85aa9fdf057c9fa4fe788a21222066c4f10199035e06b806922293f8e26b86849fa70b7434e4f6d94a607e412e829e9d77362413789b09b1316e46c44e2f8cb23aea701c2af1c0534ce2da8d32960f15f47174afd815e2bf24c1c4db13052b662728b069547169c56c409b81ca026a539c5b714e51d0626d8aa2817b192405e440f80c61d02206c40f0d061032357c6f50d5e001603a80050441058604181609ed3013c0f64f55841a0bda796c1351de53c7602d83849e1f07e42a24ef3894a478a757c20d0ba93a1e25285209cfb07442884e5381b617aa724c089011e104a71fc08b011e134271ccdad1f3538be2f1860a81eb03d405a4d939b263052596cb2d22de0d448744e1195b62b22632cc65033d15a62b4863e9beb114c2384cd982a209625fecadf17fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c9ea93a71f3d23261d28fb08d7b109c15c854900ca3e8c1c9800b0d7a3ee41af8fb502c60e949eb93d51f6d1af67d181b126b203bc7d5441b9f56151c20d86bd0f8b090c7d246bda49203448e6823d1f4d106e0f785f11f464f542a3841902c6019c20d8fa5249203448e683511f4e0b64389870f272a4f9a20dc1ef0be2151c7d182d71f6610640b1806700d2106c35e8fa90f8a3ef42a48fa7049e48823e2c5a72759106e047841902c6019c00180dd08363e9c2a48fbd09660b047d68fa9069e433a20dc00302820b147d48fbd010a0a0c518435f81d23ec47d180f906be3edc9ea851b089a3eec2c78fa51f56090c7d18fab01de18047de82af084e163c7d285f101f2019c034800308363e9c0a08fa90d7b021414192c488373eac3008fbd055e163c7d280f908350d7e7dd8fab0b1e3e9407c80e91f623e8c07781ef06be4ad411a824f1f4e0d4420d8fbd273a18047d6844d035e500428290eb0de9106e7d1835103ba03bc034800327621bd49ca86c90e2637e416c8fa927f23c942828fad035e07621afd12101d3000c92a802f06c20da47dd81d301d205240ab41d39f560da47d9808706c23ebc7da841727d207bc7d180ef07364f542ac855f1f7a3e9c2f980650dde0d4411e938681d3146c80584fd0d1616ec26c8412800706a41af8fa700063ed40b18fa301d23ee40e381c903863e7c7d68fa11e3e0adc0419341085a1f12074c0031f6a3e8c285841b02c60d7c7d38065035203a47cf81c5037e3eb47d082b7010622cc36486bc81d3000c7da841b169e3d2c0748fb11ac207047d688c903a535861af8fa71ac23e840418f1f00063ed420d816303524d025a7c0031f6a03a49ec8fb08f8b0d3486946bd869a07620e9c35f1f4e000c7da816303a606a415b80e91f621dc411a93b283a703a47d880871f25058e0788fa281d3000c7da80e927e905862a385ec81d303a47cf814f00064fdc7da40e980063ed420c835f1f4e06a47d180f101d2121c7dc81c903863eb47d08f1f056e2d3a074c0031f6a3e8c078841901d23eb40e08fa122160582074c0031f6a0e9c7a580e91f6e033c7dd924903a63e92074d3c100073eec7d1835f1f4e3eac15580ef02c63ee421086bd0106001c7d081bf1f3e000c074416382c6071c7cf416383863e840e48fad06be3e9c0b18003a5de000a210c42508423ec2001c35f1f4e000c7a5858f281d1af60018f4b0b1e3e941af8fa700ca06a49eb92d906be2d347d340e983524b72001c7c51f5a07140e08f9f1f42000c92e86bc80073eec3e28fad03923ee40e08fa301d2000c7d884211f42020c1af8fa700ca06a488588b2884310a42108fbd1abe3eca885c35f1b573e9c6b0c2ab1f55000e3e28fad03823e8404181c91f7207147cf835f1f4e06a4212848700063eaa3e2c7c51f55357e1b48a128f8b357c7cf8fa301d206fc7d08083038e3ee47dd835f1f4e06a4067823f069e1f140ec8505089a0d7c7d382b700ca06a42f886010ea23ef49b4870e8f8b357c7cf8fa301d206fc7d08083038e3ee41af8fa7056e01940d486e50d921bbc35784250a8e1f147d84d5f86be3e9c15b81a91f4603a46d5495983e609fa3e2c42128190d7e1af8faa8e63033c226435f86be1b2e0778fa286bf0d7c2abc3511f450d7ea0f931d1ac206a41af87130e2a4e3c36493511e96092c7d18fa503b21b2c2ab8fb08d971f147d687310d963ee2398c1c703863e7c78f89588d973e8c2848fb703a64f3a2abcd610d9615ac7de8d5f0aad1b2e06d937286bf358436594150e623ec49718fa504b6157c2a08fa905520d7a398d415283e4c746b087c51f5a4b8c7a5941f0e6206a48858fa48f8b06a40e281c103923e7c78f87c51f71507e3549351282a3d2a6fcc2a9050637e2a0ad3bb1ac14d466b08fbb049a3eac7d290f381d643ca971c24d1f75442e075834b055a442c19e828105063ea418686869ac335849a892e2a767033c9f05351819e036c9d94d61838a071c7d68fb91ac2504a365c23501b608ac00d80cf062a1b2a2abcf9f038a071c2ab46cb9e96036c11581e70d954b8e4188f9e9ac3036c9f882309abf4eec4184b4f81064d02418c13f02a51b3e18a8f4a8d97091c7d2430786a24d420e9cb4f1f6a074c1218faa83a7019c7d181ad083203c41a68d61282a1b3c99980c90d961ba49ed830b060e07640e9850b1062020c9714831832a1b6490893831abe0cf415d8830a82b3e8c0d6806725ba001c971c8b3055a3eaa6b0cfa301e206b46b0925d0d921af497181d28473077411c82b7043e1bd49ca925d274f4d6400392dc969f3e8c0d694151f4e077411c82b7043e2d3c37a8fa124ba05142438fb903864e9aa0acfa3069a3eac12193bb13d9504e3468fbca46f48dc00e8314a7c34f8418a540f969a3e92a06c7071f654ff603480dca7f70c4c0b55261a4c23e9a9dbc08503c224849db8fa5046a08fc4618f4aa7f317c42f9844d1f694fde1d28fb6a6e74dcc11953f5874e3d2a9f8c55b1f754fa61d58fb6a7cf1bbc004821ea7cb06bc15686eea7b70214159935884c7163413153d98faa0eb47d74f938b263eca78bc3651e2d0b5e0338417010e03c41cf83a51f5e3edc0288fab03de4f5437786e50e1e4f4c21b835105b20b5c11e824305023e9c7c98fa4a7ab06b49e7c14f1f3d08b69e78fb883df) (ReplayFast.packedGroup 6 0x7bc0808113049e3e9c5a68239272a3eb41119358822703e49f0410183de1b2c0108fbd00ea3e7c7d1835f1f7210a40d68fb10202121c00d8051081e3ebc13083571f4e0e4c1278547045d044636593d2820300847de858f1f4a03e418a8235049e077207ecfa305ae3ecc1c78fab275201a40088051195e079c3e280df9f6249847d182af0832019c0b193bb01be1a7c0a78f9f035a0d4441293d681bf3e8c1a88e0280d715642c140219f563eec0108fa301f23d2c300806b1f4e1d2c7cf80758022000c0a4406b81a2037a010cfab0c02000c0108fb700ea4e4c06e808d1f5201ac7d380df8ab617b2035c23d1f6e01d430080df0aae01aa06fc1611ee101ae11e82ab0d9601aa03ac6cb054e0b1c16082c51f5a3ea47d3834b047a1afc035d3950e260b4c1418fa50b1e3d2c1d783a91f5e28547d840218c0211342248fab0d96000c28d8fb91f4610840d8835101be3e9c032823d00ea151c0358021058e0b047d68fa90f064f6a010c5e900420372035c06900d64e6c7a540df9f561b2c001806d058a156c9c88141049a17a411a826280eb1b2c00182ab047a4edc03a8fa91e96023416093fc8193112426f844c80431ef425185828023000c0138021005e037c7cf85691f6203247d08011084e109420f84191f7a3ee47d98fb5098e0f544158fa302d20b147d38fab06be1d2c7a5401183b6037c7cf8011035a3e8a008c0111f7203247d0800301fa021c7d984c70a0503f606f81111f3d00460ed80c91f4200446908fa9010a037c7cf81bb0ad23ec424386bd01fa4cba008c1db1f5a15a47d880fd01be3e7c9ab933300223e9c0dd848700c61af499793db1f520af40809412802300447d5410181923e84017802d010a021c7d481131f65004606f8f9f037615a47d884870d7a03f43658fa300223ef4997802d010a021c7d48fb3020204562d3914080231b2c06f8f9f037615a47d884870d7a15249d28010820303247d085691f62037c7cf80fd061a0c847d6935702023452089c5a704fe05ec96f40118e8600441c940c99f56032436581b71f4e044c2b48fb101be3e7c01080270006106406e8fb501f23d2c3a58fa281931b2c08a8fbd036e3e9c06f8f9f036615a47d886bd01fa000c16382c11f5a3ea418980c9022605ac21284ad057104567d586cb022906de0ed81b7022615a47d8802d084e3ef41628232836f06dc0edc6cb1f5506de7dd855b1f7a04562b48fb1084e044e06f8f9f0366020c088c0630d7a03f499540c98dae032438086d3272a07843ac821f05961b0206fc02f02262d3c06f81db1f7a3eac1628fa7047a0b047d486bf01be076c7de82c51f4e01940888fa1058e3eb41608fa9062607847d586cb0796020c35e80fd005e1bc49ca936b260e4d64132816b083e16340ef411383b63ef408a81131aca358c0db41db83b63eaa0efc4ad25be3eca0edc1db1f4e08b47a5824902223e8406f82c31f5a0af47d48313065a0d2c36581df0e890cb60888fa101be076c7d382c31f5a0af47d48313045a3d2c0898249065a0d2c501422d82223e8406f81db1f4e0b0c7d682bd1f520c4c089832d01a2006452b8fad1f460d3c36581df1f4a092c50141db81be034400c81db046a08fc36741db805e08b403286cb0796037c0888fa10106045408986bd005e4f5c96c81db1f5a0f2c0888fa1010600bc92a8fb10a924fca0edc2bf1f5207849d881db1f610f2e08886f91f41076e6b28d630aa63eea06fc00301be0d1c7d640df919204540898d651ac6037c0dbc5511f75037e01380210006037438a86d51192037c0888fa1036a0cbc2b18fa7022603f4017802d146206dc7d981db0ada4b7c7d484ad27f506de01788c9036e04247d880df02223e8404186bd036a158c7d38065004e008400180dd14621b1c00f835b0bde000c2c683cb07af12b428141b79192037c0888fa101061af40da85631f4e01940178113022a009c010800301ba28c4363801f0e2a1b5419780fd005a3ee41eb8fb3096206dc1898fa90ada16341e5835b169d0f5e7d081db25be0f5c26c84cc83b701942c685a703b63ea2518ca311f7210945a7c1091f6128c600181091f6210647da85ed0886140238ac8c901be04447d081b50ac63e9c0328083022a044c35e8d651ac622cc38a8419082e3ec47d985610e0d1c560178113022a23240888fa1036a020c35e85631f4e019406f88b3004e008400180dd0e2a1bd4197802d1f6a03e47d18fab1e960d3c11f82d90be228c47d8841f1f6617b42a38f711f52169c2b64a319aca358c2b0810881bf0084013800301bd232601080270006232406fc0df01b923267de85631f4e0194088802f045a3ef47d081b501061af445986d50d921a347dc81b501fa000c2818501095a14140b58fa306660762116c427045915b6193827e8ac70454089802d1aca358c11985631f6215962b2856d0c7d158e016822b0ac64eec7a54563804e008400180dd01be358c6b28115022600b411985631f7a109c033822b046a04447d080830d7a1be4960803b0e8b3eec1268fa48df306ac7d146bd854e1af47de802d1b564fc411946bd855e3eaa2b4c02f24a9158e2b185688573140c7dc422da4aa3ec20eecfa703ba3ec49d886f9272a4b643a286bd045a3e9c7d881dd27621bd492e9395084e0ae40328fa306be3ed40b188c91f6e)) (q (ReplayFast.packedGroup 6 0x6e484941aba09206ac0da9076a09341cc838479f84de1e7a805c20d05f93f36046913c98d303ac03082af084e4b02624cc4906f631a27decba307222e227ddc5390a7637e26e2d2711b8a38526d9c0251b653ede7db8fbb21fd0196031806520f93eee28382709f730c54068822a9f6f14241384fb58a720f4c2d94fb38d0616c22d0c6390b4213427d8c03927d93ebe3768a8e9f5b021404090009103378c440412b859607fc095495d86fa25749874fab8902120c8414fa983864ac40178a408ae318c431d85709f4f10449f1840a9f4b1244936900507653e8e1e880749f4317a42bc4f9f8cb213bc3494f93a50e37ea7c6c57d25e93e2e04d933926c13dce00b911081cf039c7b94d2f8f021c8c39787ef1a5d206e824881a9f0f171c95c413d805e007409e4d118bca34427c2c05d0f41258649389609f07038495f4f7387c2105c0b34f6986661f5c9ba93830c2e339a7b2c1d1032134be6978ce69ebf1a349514517a24e1e1c32383770862126c4358517031e4d7a67bccf710de33ea7a5c43d0c193c7e2d4863e9b53425c5ba49cd99fa36a44e64f0f86664f42766c6310c5218dc31e89589d0f18ec31886370c7a07cc82d91410ae11af635e84d0822f045c0c14e0388aa13d4244498b8c9a262a055c4ed086202aa6fcc125026600ca626c6f9189925be248896e9873196c61c4dd9879a438220dc625083512c633984b0985b16fc7af4bc789c62f1a5e0c5bb178105063398c2c80db01b40a04db389ae37626d5c5b522c9365e0408fcc9b0306fc96646338ce618ac31985e70aea19d4931911b001d346607b8d189acb3b3433a800f0ce6498a034c0691ed107de17481f690eb193c43a4c298b6a30a2575c5bd054920864108aea9ac7197c82e4d618b6a360207ac215043207a407a4aa995522e7a0f6c05903d934ae26f85269a2b018c0dc93d6833703947b240df838604340cd80de9a1b131c96f422384463e1c1d483a507423e12111c2231a1a0ebc1d58f8a9a1b46fc1d88f828447088c8e04cdd89ba128c28f441b8c5a18ec319841a99af190c3ee92ad0e76184c9bf49999332480a669c4451e5532b627893ca990f16f45e24c4d802a2f762df89ac9797057c6cb4b4f86f647ea5a1c39109e247ea4dec9bd11dd2c3e2268ae5819e1402546c5bb1fc5295e323923894634e7c4ba8478943b12946954a1982be0a3a3dbc34b0f6d284e32d8c86940716fc9c643238c8a14ac19149bd9bde14f24c7c65f0cd9232626e8e868447088c8ea48918e861504192483180ba4d2c10d419182420642416c3830712015c929481195a22d8c1808bbc8fb31f6468685d31a1d1f662e385cd1a151f16040806126891e0e04a921a88df171c23793848eb316c42d582c10bd907be2e681ee8e97138c23b4745810a4e823a1c2c304651c6e0e083468e2b1f6417b47018096054a37cc5b713591bd612192688de307e45b846ed8936125454646e984061e4438d898e8dcb126c1bd8bca8daf14a430992f70b591b560b0863921391b4e1bd886a8d9f0ccc9e246cd877e1f82365c37b06f23132363c45707a2446423e46c18ab6426235fc65d0eda1b3444846bd82fa060c0e184ca8ad315a42e28a1c8bd32f0c92a45c586ee28622b6c05b114d15a61bd8a188ac7015c4534557a6e24e122a9c0eb27da0d449424551848a2f8229fc1a300a6068227ed1ed239e0eb47cd44bf89ba04d423c863d08b2116c57f82fa896316e43e6442f821a05fa212c05315c9108602980b288372f0c084440f96862d5a1e5d2c7161d0e4e2db882c86bf00c413b827d05822542196c53b02c10c1e201860285b300b400c8216825704ac29f42a38b7209bc15142d7886a17d216ac5bb24310af64de8cdc84c304dc130420f8b7a083c15242b98ce62042158c5df111909fe2f080dc84cb0e049ee42638b7e0a92130c2131c9d08e665684f119a508b66138cd684473e1c1d68f8c843f16f42df844883df14ac82b40ab877a02ac8fc41e185623dca0efc5c50be90776782832683b70dd41dd8afc83a70dd478741b7932e054a0b5c6311b39058e2dc826f0b6105861e88a70828700cc2e5837f2319044e07b80b08223191c6d941018b7e2f7207ec18f0f2501d62db8d10800701d47cf8003106103a62b5839a81bf12fc0bf40118552004204cc3ed0891008626e838280230a0c16a400b81f248da001cfbb1f4601d47cf8063035a00847da8163000608d412782511f563e9c7d281ef06a22d3437a939525b24974364871325ba044416c8007085e4f5a001c02101be3ef40018fb103a6284a001c0211f6a3e8c16b8fb300ea3e7c00880030016121c7dc80e901063e8404c84c719ca13f2074cfab03de01d47cf80631f4606b40108fb502c6106437786e50016121c7dc800327a61414280400b9f4601d47cf80211f6a058c7d581ef08323c047d581ef00ea3e7c0108fb508323e8c0d68163081e0e947db80df1f7a0b5c7d98085000e002c7d4814307260b042d393330a8e17a4374841b060e3ee206fcfab00423ed40748fb127ee3ec40108fb501fa3e9c9d280de81d300847da841d1f5607bc0b18fa300ea3e7c0d6806306a203a47dc850b02221bb4372869f0dde380c042823d1f521dd47d340219f5600847de80751f3e3e8c07c835f1f7210a42c78fa5035a018c03480030d96) (q (ReplayFast.packedGroup 6 0x18496041f7805207da43ad25110e9154e12485528aa300ec2a845c587be1712363c4d90d8d2ab607793e483af03bc0eb4a41986e316a410c8ff176d0fd61fa8aac8cbb290441045338cba14ca9e9c43324153e863178fa0924716f449153cf8452094a9e0d2ad2777127c24c8b76a76f16fc05382a4a7670dcc3178574a7630de462553a9a34a3dfc1d1919aa28345042b953a78c6e3d529d2c37b16cd066e040819aa743032429041d383a62182444c653255a126424f88892401393e09a8c891de5222644484bf16ed2bfe2048ce4825304a457f82fc914f0b8c32788a70ada0844727426585ca04a41328c0e88c3303c230539f885604029cec5c718711186834802d08c14e6e0bb88dca72724e46a68928a45f48bc72251fda22a07140ac50c7a3fa2d8a524c211218d26e652489b8841f02a4107531d82f24c729c8c179270e133c31e8cf8a70f05e4268537d99f223726adc2130262393a3b0c2e30ec2391265bd37d04b108e611c84ef196d23fe5af8301159904de47f82f8824f04dc1088209024d04de17b82fd026e303a093cc0f024e0be238dc2e30baa356c38d874e9ab70b8c2ea8d5b06493e3e94b820d1f1d4ce601790689d034ce414f410d821a3a029c2c5bf17913ee6272812f1f714dfe607812905f12aae6b5874f03822aaa9b9cb5706022b129b5c4d50d794da62de867726aa0a7c15086291ea60fca9aec4d51c4548263278d9d025a2dc431b9208a6b30ffc1c15357893e2df29a8c07b04b54d1605384108e4b0704392533987e60a82997c44101b948e633b9238a6570df4435531da0fa134a676c34d0a21334626a8684842f00c400e8216992f32fc6768ebf192d26e64dc8cd09cd3055c0ac804d2475043622b84d70d7a04342684df983a2251a2e5ce690fd111fe26586810c7d04ee33f860c825304ec094438189c60e0423c847706fe37e21c0c4e308b2172c6fc838108fd4c3e28081c309a105569ae8154a60f481c1c3891684330a7c10c82a08ac7102c2b18410a40f481c23c52858d06181a50cc10d030504a60948032910b115427a8a18902713c440947618ec20bda130c3d302c505ce17182611c3e05cc94244f382ee0b8c44284f303922372904c2e724114bd60ff8782897f129425f4f4b8b763d2a904c4e119ca3d4c16a92090096317429152ef825a055a971c0af09ce068a96fc5bb0aed3db62e38f6ca5bb19cc96652d989c206846c08156a59b137c92552c78bca037210cc055043107ce0f9827ca53b191494e52878c9a4a1c24691e2a407321c90152bf80ba172a901c64d09ca480a529c78f0da2294a84cc5cb08f1116e34182a4841711f484c845b08b2084c1058032a52b415417c8213041618f45e39068a3c7139409c8dcb151e478c02e938a9f9b01e41c341b784a206da7d0c6390c7a3e8208cc4e5143a04bc252852102320682066c0cd1f99424e0669092a0fb033483e4fbb819a3eea0f6c0cd03d937e60668df88d9b033436644bf819a12fa13fc0cd04fd3c5e0668f16a02703348094143819a050a62dc0cd18b5432e06690ca98bf033462f5069819a41a2657c0cd195d303e0668c0e82d303340b44aff819a2bfa615c0cd18553c960668f24896703342594761819a1d8206ec0cd01b900ce06680328b9703342e5528789c23d4c15c8022a50b0efc6c44bcd979a133a936c5bf0f9949862548526a4bb10f469552398c9e0b5254dc0cd213a05e470a83d109b216d45e0927108822a6c13f82730b5d48de066909d02f638541e885b506421b342d784b3088202848a549b184de26c40b1513da27a0c8484e513d8b6e0f440b085af0a6a1f0a707c4db019a05dc91b8e0f026e44f281cc0cd20fa40e4019523782ee06821dfc0cd077d48be091846089e709842794461819a11826f7d30f1bde217a0bec4d907a216dc70a84cf245e117c0be521b89b20e72279c0cd09e6383c135907c925f0dfc3a54127819a04dc09345338a6624ba606c1211819486626f8e22a133426417d4dcb8272372c31e8478a41b08dc69a5203857200528c6c4e90d09398e26b8e62a23312b41ea50998c7a11f2843d099210d30d6057826291431da42959294910b0b8c61a4861827232248c640d78c8e2182066c0cd2232221424c92ac819b228406b84a9019a22128e7c58b239b263c2c351bf8b7a388a8b2c3930c723852842d099210944f631e907d224309d41954e178cee16e470b8e1ea23719148b151198cae2212888c6831f112f4e02e8bd29f2f1f648de4f91849a4b427c4c5ab0b620b0488744c59f2e13147c48f909f2f3e5c8e583a323b13ee60d08701834e3c143804a9b8882432a1dac52b07692a3e272847e892746f48d5859122bd0fd61fa8a9b09262a3a125c04f03ce092c7dc4d93a39e477c1cf91ec8d771aec6c9510b8b7618227ebc081010e3f5a5f3c08317cd43fe0af83c6a1d747542f9917ca1c319143238c9ca1a7021404080872005433e26e847ea13342642438483234142668d184852369425e4f98b93060a2d5a83fc34d06a241fa849c6750c7e41f622f907ca10713840d0507d88ba00ca839cbb113f20c145ae454f9a221d622a1c52b0ed20ed637586f30df6150c1da823b0a9d41c61bc8e848887110c304505da41a33f4667848f1951415e2a08252a09316e429d826d0b5906ae0d581b3035a) (ReplayFast.packedGroup 6 0x206c08b85fb21c21f7439d89630706063466a8b0d042208240fc834118524cec230802f07a6060c5d88bf51d86405c85a89c687eb258c1c18cd50ce60844104864f18524cec383846107a613a449692bf04a2182c2d38d93288e0fd2496c4470c06034403d8cb6831b17ec0fc881b031a21965dd8ef91761063640d8b0d0bf6045c1a0856d070611140c693e3235a46545fa88648a5314a429c936f125a41a240dc117178d15b633982110412193c9f285b70da618ec316853905f215b467590688da716dc53893c10b5517ee0c682f705ca18ec31882db0c6e18f417e811b022e17ec8708bc7161a313c15a8bbb103632543694c6d86ee0dec6364c4f961a04c40918341185204a46578bb117ea32548cb4bf586f20dec62745fb831a0bdc31d863105b618dc31e82fd0262045c5e38b0d21c217ec15a87dd0e762eec9c48bb08bf74384586834102520e0c22280b917624f8c950911d235a40748ca87b307ea0a242fd86ca978f32543514a978c9e26d404783d308c126d688886bc90372fd43f38ab2856b50dc54b418d822e12aa094c64f27ca16dc7c44117868204d482a82f9041218f431882e7056a4abc586881b02522f1c2ff8963022e2ff427d8ee121764184810818d135e2fcc4da45ff978e135ca1285ff0d790ad609a90550412128415a82f90c7618c431b863d0c9e11e4644868326fe3e2211cc64526ea4dbc2958238a89b191430c92a114ae1fa47cf544b849602faa23d15f22e60a148114b1b877e177c58d5443873e466aa1dc39d0e3546a68d4915b0b2246e2a1bcca70fce2f7aa1ac4a116190e76339839c99a319d466853a5a7322d2c89c852b0a7a506c9d254338b62344413b5431965a2d9253fc28714fd50be5a5942d8a564dbaa14c37927b14dbe322936e99ab15f46998dab0bbe3352829cb2d16ba414c5b254278ce62f22614c5b5185216aaa12c02f09ae0f4c35e542182fe2372a0fcf7b282b0e8c8d054138ab616b28c6c5c123194cae35a8258a0bb41746548d09265631d2687cd0f1df23422a07cdd909b24c94019540d85c650061938f0502b14dae1e9936a991b21ac64189ab191a22145ef53fd8bda4e3a9fdc3cf14e14fe629c85b299bf14042664c9b99364b3c66f53f7809a0bf24acc29d054a16e44ac53f5a29e08f48c34c8f86f62dea630cc8f06ee318253fc37906f629fa635cc9906ee31aa622c37906f63112675c08919d6023c06580c908194fa612d855f04a538e61c184c48ec34c143b04dad9b5a38e295fd2bf27d20e8c1d6919ea57f46547ba83a723210dfe9a3813906fd372e9f983831ee61f4c09c8dcb257e11e2584c731088a00bc1e6927f16114fce27284e707054fc64c583868b3b4ecc2ce8572a7d33ddc1cf8f78a6ff417c047836326fd4f9e2ad8252a3db164c66d91ec9913322423d53e5811e0f3c23053e3a3ee31d46548a9919f94f866998588a7b70f4c27453d9a74a2dba9e0c2c104ed4e3e2d685af011e0efa9c5c05b07110fbe1f78446a5f30ff41c14f6181c64be2648cc91047a09047b74c919ec2092489a49bf937e3244653520190d6329a849c7210611305e02e838307124b3460b4311862214922f4c64f260a0b8c849431189aa0c42002c0eb05560b4c389938f272a00122bac5e90ae947b62ae85e8a0bf016c02e82fc9ec70e6c11140039f06243c0014dad9b5a3d8a1bfc37f27b1309e8f991870be647b2116cc2704592f5e31d837295232f5c12f8a909f4b196c0cb4e9784be2a5a65fc43118e932ee08d9298845b32ec27a822c99733a5c64f4c918922333263bcc770936124465c4c77a0be32425f7c44507360fbc1b94b8187360dca4fec6470d861bac1bd853d0c32306244cc3771f492226097938a8caf115c63b836309a112fe65f86cf17dd125e32b84968943222450984a116c2226418289fd097e2e0224bc4972559055644484a1142605545c0cb1317013b361a585f69afb171c2e98bb495d73b340598aea949b2d544bc8b4116f2057c6734889949a22246be93c0949b35f433187f3093a194c5264d7d8942393c509c64325421f245099372894312843218889240235f2250c6631c221284956865726e5222632b86631112425a146c34b05194a5609a9294a74f14f430c8470826f2f9409b499f89c204b4672899f0341265e9d393da82ab137409a899702a9267e025899e84cb4d1c09a8bc704ca36729eec69905494f6e32785bd20163abc1068f5505aa04c41528ecd0165300626e8135191211e2547cbd50f9110be1959355085d055692384e1094a2a3c25f8c0102a94e2e27081a701523bac50e84a527162a3a6eec4e1025e12946784c119822306c6ee8c02a7b3099417c4c7788ae31da8dfc67509aa46fa0e9c1d31a894f5e60782f6953f0b2c54f4a75859a29d29eac43115f1311e6238435191d207640e8caf02012f4e6a2813917a62182766c5bd01a23b3414f496992d242340ff8a469f3f2dec5bf8f9f16f1312e64f941b18954cb621b81de8a672ebc5d58bad0a662e2a960c10906d611da43ac64b10e9099631e8264a45f0b8c9174173a60a05ca901c67724053f4e3248fd29c1f4cb4707521b8cea486a701c65b1c053a1e3148e86a4c313849304dcb89ca372a2d0c6830b41376626c8dd89faf020c7eb50e18c8643825e3c459178d494632287dc98b7)))) (q (q (ReplayFast.packedGroup 6 0x824369410381a6393c1a081032732145c09184a90e2a19c412883830a523b6c6a083af1d8914a63eb921127322eac4858bae8a2f034c09184bf89520f6a20dc4a11761048e08180d3022f393c5be81170d462ec208bc491093e3312081c0d31c9e045c091810308361c540fc86450fba3be492c873b06f6312a20dc4a10c8a0af63ec8b0d0fae48447a286bc8473118483e802f26d5040e09181171492034c727838302061c5433681f90c5e18b499f839b08c20dcc1dd86450d8a49649b787090d9614ac8388c488207034c727810303f20f820c6cb0d093e04da081c1230b06034c7278383022e292405c834105fa0bdc31d82bd04b628640c6807b02964e94224919b0756040a091c11701a6393c09183db0c8a12843ee87670e762c345fa930d0c8a0bf417b811b05b64e9c15a411781a6393c24684a90472048c08b8583149218ec29c841b05f211840a880cb089238e211cc4a117ea2a742fd413796aa0ccc5a0412381a604dc60083db1492193c09182090472135429484610196112429343e1a852496215ec6730c7a18c41738a96847307e49b7861b1e8208e2091c13707b6034c60086450a6a19cc52482fd05ee046c091863d05b618c454b87dd0ece063411c849f06f625ac23842398c8a19e43978a4c831b0e0c1a086a3161a2fd48cb41378a6a045e06984a9094a123408b81f902631a8c5fa9258822f034c25484a5091a19143398a4905fa0bdc08d81230c7a18c454b86a317ea3232069c341022e06340698137026244cc54285bb091a18ac318865f0f9a0be417b84d9023607e4659823927320fbc3ee876716fa295c967879484731914a1787dd0fae1cec90884be8263045c0c680d304722ebc9cc8a49026e04c41ed85e706820f841048cb307ea0fbc5d0843716fa126c8dc92a309de0af21f0d3990682193c17e82f70236048c31e86370c620b94a0781f307de2e843ee86c3086e1d9c35285f516fa0af424d92ce8473292408b818d026e19143eb92110fba1cec09883db047207e41048ec307ea2d2c7a08f9e8473191433c872f0fba1d9c39d82fd05ee046c09182db05ca503c526821186f64e9a098c11701a608e45d79399026e12341a081310412084465983f507c104c608b80d304722ebc9cc8137091a0d0432782fd05ee048c098863d0c6e18c4172940f03e60f865d0843707c20fbe3238e89152232621f0c9b9254508e60c6813728320f840fc820904220fd432287dd0e763b0c5a5823887c3191433c872f022e04dc24682fd05ee048c09882db05ca503c4fe8a4c830714dc9318cc2826f0634069811707060f840fc813722660f6c222818317422df454c8b6e830719143ee873b26de3b0c29689c519ea312c28b8c6e826f063409b939903062a1431882f902a2197c2c0811707060d041cd93a8826f06340c18a850c620be40a8848d07c2034c08b8a850cbe4e9432287d724221f7439d863105f2046c316862f0b02084410481f907060d0425f931720d215b465a839b026e0dcc66f83ef275a4a122b6c39b257d12fea2688671f3d060e24680d307c207e408b8341088a16840c1856d175e2e8437687dd0fae1d9c9088c11121612fa376c647188e3b522d0d3990adb4dbc296925913fa4ec21f0c18d022e0e0c06983410c9e0bf417b81310c7a18dc16d8631017207cc54284450ada0f6c9d283e1175e2e8421b911d235a40748ac82870dd90f8622286450b420f8440d87dd0d863ebc39d86a518962e0c3f3932d17b1206e2d0849b07c3191436287090fba1cec5d38c45125a405c7ce9195153a0f8463745a1a23e407c8ad8a7f232d15b60c682f70c622a1422282fd022e0e0c1a0815103064e9495f863b0c7a164c5c08108830750640c640d3831a045c0698129041208442b693e5150a18b461441298ce60bf417b81310c7a18c431d812881a7063440d80d322660f6c4ae81090306082410890690116023401380d525f6258c2d093fc92bb063406983db1036045c1c18539073625744bf896383f20634899844507b6045c1c1834109f608e411182512376466c7db8c6092bb06340698714925b41c46228f9d18c5060e17e82f7024604c431d82e525f600ca069c81b031a045c1c1892d12ba0824108896320d2009c069933f0a02495499b9419150a060a4aec383136924b60c6881b022e0e0c327802f003a14e449680b912ba50641cd818312ff0f4c22e8372830707e42228341030608e495f8151031225fa11cd36f0c2608e24aec341103600740c6864f022e24b429c802f091a19cc17e82f7023618f43188a9709f62574a0c8bc70c8e2c9c7704bc78fba1f5c3b39211192e242c64d495da832513432287d724221f7439d853d0d96242c7cf895d189126d617e82f7024604c40a886310c760b940198a8525f64954222857f098924b629c803118524f6c15c486583f24e64a0c942e9037063408b941927491af62508bb68bf7329c6398f13199914a629c802f005619cc1e9907d0a5219844da4529805e14d41e9907d0d7a1a0ca19418d8bf607e440d818d10c90fd6a078dd9004e41a20c6c81b031a17ec108820907ea4f946148539114a41a21fac81b161a045c0c685fb042208240fc8341125a14a41fa492d8bf6045c1c1818d19aa206c586821104120d04496863b0a720be4834810902a2032c22392be925b) (q (ReplayFast.packedGroup 6 0x45ea1f0c3e126ad09a6722811b05c64c1433b864f098a1354942942101b609a438d844f1635131687085d503f2193c15c8521094213ac108885326ea0cbc8294473a3d20194880908f23be453c8c39043010e107c0d682ab06a23d82134ca570bf508a613485730452181c2da871a87eb071411c8255009239142ea9305245e00c49478eaf05c6193c0a88e390a3a0ae49958cd9155622420e2c23904aa045c024928f070617540fc9305245e00bc72282e30c9e09441fa81c50445077667c8524838b19dc30184d5284205640e281dc87eb046c246847284ab01249478383047239145248255260a48bc01780311d5e0b8c32783f51b5a01ec22484619b2613a48e583a523850fd633b8151098a14749e690e90a36170481c942084ab0124947838304721754128825509521184111425580921754128928f07063914171864f0b060fd412a8461a1d244521fac11b091a15d4230886a84730124982922f00623914171823907ea2a1489985810cbe0544448825889fb440c1a8918e87eb012411c9305245e0b8c33b864f09fa16741fa45fba1c21b0c3758b6716fa506c5bf43f587ea012494783831c8a17ec0a8860b192a364a305c07b088d17ee1fa8049251e0e0c2558dac87eb0124982922f05c608e427e928f0baa19dc327825107ea16763308bc287eb0e0c25583f5044511ce2ba846108e61da438886eb0fa24a7c2a28bb08aeb2d9c5be8cd7170913f62ea9305245e4a3c757857d095609a427e83691b561c6c0688447160d13f62b9860b04960fd665a911484d3177c2f1871a8473012475785d503f23914947823907ea0e6c22283831c72054413484451b26126c24884e918a62c8421991ca84d311141c18d9304d213a61d583a123b10fd675785d504a20e6c222928f0706088c9478e45023617540fc848d07ea21ac134ca5d04d22e0a1fac3f508c30dec1bb8b6e87eb2d9c1bc8b7c84d32d9c5be8b7b12f2025421a9280847301249478e45260a48bc17186770c9e08e42bf865f07b60e0c2228bc302a2131211cc049260a48bc29b8eaf1c8a046c2ea928f05c619dc3278383088a12ac64a823908ba095427e824b00f609a42c98561184e09cc250905c84e711747da85ab04e61a0c9c380dc84d314dc17193b30ae60f4c42c8aaa84ab09448f68222847301249479305192a12ac2228383245e14dc2ea8eaf05c619dc327918d09d213ec34280b904a2092c2ba859d0ace309c11691f0817347f4a06404981720834024871501723d543188049150a09a452482390b7e499c230900b041a08cc82a811b0c6e0544925848d07ea18ec31e8341073609522d0c5c7175909562df82550adb2fbc95f43f5a73204dc1bd83f484d309a405c82391eaa0834024857f1d0e0b22299cf7f23620e9c8d24269949202e411c85bf24ce11847aa80490c622a1431d93fb12a209a4a0c85ec8a534e6488d8b4a8a2f3df48d183a7235d0fd69cc81371696228423942398172083402487150172083482a900b1eaa18c40248a85046650640e5844507060d040a8856c846712a438a41cba73206ae09b8b4b0c8a0dec8b141038b8e32a2035d0ef06a245d2024c0b900d63d5431b92cd0091034e9f3825a809301ac05c8f5505ca083402489970b7a4a5c44d82a504d215f461e926a809301ac05c900b0236083482a83410706040c02484a10422034c2c187d90bce474a069cf550c6218dc31e900b041a193c0e581ab01a625620d5c68301a24f3c10f81510a4d012605c820d20aa402c08d8103070601ac2828f5505ca0d0452485b924ce08e450c81cb0502160c9a8825b224642f48cd84210296012481190ed03561b9a0e5c2a501a730f421293e9257d01ae05c900b0236083482a8f5505ca0d0452480d307ea286403581030a2e4a5c2df820d1492499c23093b71eaa0b94805834127ca25441348dab04fe08cc129814b09f6072a035c0b91eaa034c52482e507ea083482a900b02360d04081806b0a2f128415e44078b063e5a15ec4ab192a13ec5fe91b480d702e41068a4901a63d5431b924b0b7e499c230863b0c7a4f949fd895100d6095620382a480d70dcc035868904a9040e9cc8b0d026e06341bd84730ed21c4437587d10cca184c29e40d38172083482a8f550682292406984a115d62c341c18445020608465fa8c6d1939040e8ca91f7139a438a069c0b9041a16e4069929711360a942be8c3d20ad034e52480b90b72499c230820d20aa3d5431d85b90c6e388c27483d30b6216ac805863d07060dcc035868904b2054464a8341236e1a8c58640b981a6040c05c8117895244ca05cc10301a60d0432780b905aa10f409485bb0cea003c2508d17161a4af400640b981a6045c0698211149202e472790e10fba1cec9d2838306820af45fa8f9d202e31c455b8095138d0af69dd86a28423034c727810319aa106c2be838309422c340698e4f06822fd48cd42098fba2fdc2fd410381a6040c0948e4f04220824254871503f232cc15e44bf9972329215ec341057a4e641f787dd0e7e14ca15ecef924b24dbc1bd852b193d082625090e1057904a67278a4927ca1ef40948461041214e4369421181a612fc08181230942034c5d88e4f21c21f743b3873b09422c3410881f91df2329c8358ccc8423438417e82f702360b6c10882b4824729249f285350252) (ReplayFast.packedGroup 6 0x60c1cd80b0830702c41b68361009221840988115068211140c18155283232542558b0d27c646b20c1c01d0062072a058c04903060d04058800f04e6193c12c42a781a232da139c0b1009209c612a8d9c84d318bc316837284b34fcc1c1813920161ab212ac63d17ad02c608a837101620834024836310c209540588445022a0dc4106804906c621841a093a5047308e495f40b180920d8c1b88183022a05545868341088a02c43ec91a723660e7c8ce4183803a00c408a80490a72060c0e5c5ab27f21a0c2dc827701a202d468241838396045429c8183041a01241b1886104ab11141a093a5234a510c8d841cb839608e6024825116e1072e1b18183088a045429c820d009221841a081cb257d08362bf8e3283070d8c08a8049030621842228583095611820c1c3630a7202c64308183016215ba0c1c86101623e445b840b18c620bdc25580b0822b012408a81310306049c106815504725064452420da686023406a8683131236ac0844183822a060ca0c839a8307012408a836110c20dac09883410306055458682550579060e024812d25e6193c08a813106da0dac1a0800f1b3a18c47c4868303420d8443084ab1e0a4bba098c08f06d2049a08ac341009204c408a800f25be060a0e2c6c310d63064375846683070454098804903060714a0c85e6838b071482f837f071200c41b386d303bb083461a41c58b6e139c7248afd024e14e41af93fa83070d0408a800f009204c427381870c9e08d4925839d0aee05541ee85e7161a060c20483ff177a36745b886310c76330c1288ba9086e45648b6901d1ef20a1404b418380923674096863d0c7630941b98126822b04c40248183022a1a543158a84822b01240478127006204540988183252e0f3c0aa836310c20d043278b0d1b3a2dc431b82db21c20ad420d81c506f6466a0c1c049011e049c1e78155079a17ac2f382c504b207742bf865f030507761a08b0d03ba15da12cc4e707f634120eec6370c66003412882f68263012409881dd02d705ac542425589b64c3c5784239824e03542f741dd826207740248a491b3a04b431e863b15b20e0c1b98c5f011a03546128fb30bd508a606885ec826301246ce863b25e6077417281311852055458683411b3a18ec97982e5185205545b8812d001e193c0e2822910c208448cd41c58bfa07149f98684826301245b88131016311146e580b0826312340248b71025a4bcc6ce81dd026208a61c193f30e021ae2098c63b0c7a0dcc098812725f6179a098c8610261077602481dd025a24c40ee804925e636743188a8516e204b4047812706c60dbc00e85a5068215fc12885ed01a202d40d388650ad907760248b71025a023c093836303ba02c4223807b02b50776024808f024e0d8c43084aa838b180412892be82631114098944b1c7104c60fc834104a24afc0989398817319141f740b18446094423040498c9e08d452480490cee4c141718eaf251e48bc2ea802f038a077405c836106d62f0c328822909be48e41ce84a10e9e1c6c06880db054e02c4a10840d099610ac78284eb0a360f841cd82550a8e50642b28239137e096408185c70922333a12cc68f0fda1a9427e85f5188508e68f991e9211e453c8219101230e021c21181ad01ca1dc2114c0491d5e07740e29305245e02e417186770c9e2f0c12c80db0e3625442b3839a817307740e28049260a48bc01782e3149202e426f9239045250840a4845d099609c413983e112a2175411c867104a2056211cc4a1260a48bc17186770c9e08e433085830fb20d948f291f30742474a11cc4eb260a48bc22e8e45023617540fc8031251e14dc2f483730ca20dd411c87e90d1e0fd413489be87eb09a490043e18f520334192427380f60562138c1c50172137c0ee8049260a48bc01782e30452508422e84cb09d648e4722811b0baa07e49478eaf0cee2924327848d0952146c1ce84a10e360344058840d06ea229c900865104721fa434782698b8e343a11cc7910a8a449c64e4229809202e40e284df1d5e193c06d943a817307740e28049260a48bc0188e450baa4a3c75782e31492096406d80cf19f2367c98e82290e36254405c82510496052c11c913307b617b211cc5c30a7200bc17193050cee193c64a82390c5e2c6c226827108e508e664a8e4502360b8c33b864f0c7e113c8f88bfd0ca6325411c8bfc84b300bc171942109b2117428084ca845301247228151251e036c11484ab0cbe199c65b422980924c149178eaf038a077494782e31c8a367c33b864f06ca08a420642398cca484c3e49409164d08a62558a850e6107760e28049260a48bc0178eaf05c629249f283cd0e36036ca1041c58472012475785d5260a48bc017928f05c619dc32781c506d22f0c12a82290ce207743308dab0e9e1c6c06d9215094208442ea90e103f213144df86c30dd63cdc662849119390776024928f0472071412a82290ce20b8c33b864f260a48bc5e1836b06d20db42ea81f9005e19842b0856504b201ec22481dd284209cc25083e1184e04c468442298472071412a804905c619dc3279305245e2f0c1b58e4502a208a42b2825884ab012417186770c9e4c149178bc30aba0e6a114c4a90cc10716024928f04724c14917802f1d5e292412a8117038a0fd411485d503f209a41f0c6bb07060f8410890f906a2))) (q (ReplayFast.packedGroup 6 0x48a2b8d2e10acd15b626c932508b9159e2df84d907a2486c31386250996346c1c981c30bc209fc997934488bb0f440b189b10c72117229bc5c304ba3c8a217c26f111a179409143719c8a0dc4171842e87df198c29b804907de41ca29bc3ef0ace0c0429b8b108acf0fbc29b8c1a8acb170c3ce453789321a8a204c37d08e10fbe20483ef0605106e12e8b288813012433185651b521024180866300922044250864306464a843ee86c511fe1ecc39d87090a6a0de420d88270b722962204c663009220446d4864325421b143d98709064623fc250853500922afc20483790a6d1596250855d0cc6012441086630ac30c8c6d4455d8b6a3e322a6c52b0e761cfc2a68ec28a6f16e420d4529859a4bd228ec52b0fb513f607c844889e7135c32b44e98a724fea262c459125d12fe91c928689273e442c5447f819e4da2239d30509e5119e33a847e88c3022c81c445da46e44f20d9c1b317cd108e32d8cac8117022c04784ce88374cd474285c31fe1103662a8add17a1102656093d31489101e0e4850287f71a6c7c143f7881e0e445a543f587a21d621c2c49f07090fbe024905516260e121f0c1a90d410e164f8830516a90dfe1bb91fa86e7015453943718092497a1b7ca5324d10db60248bd286d716f406882bf1d020a84201860886cf07fc9b74365809208bc0639106863347fc95640959542025462c42e581a2113215ec16924a50ad6137842e854f19143dc4273877a095a138cab9153a2aca12cc5ad0b5e14e41ea4239802e08e212ac603044508e601583891c9107769da833f0999072e0e5933a83a700cc1e986cc839718e471f41b78b6e509a0d5d34d16b50636475810c8307137448b92070f4505ae06d827926a9055626d8f1a826305dc9be8e0e82530df48b140df99f2037c46e4127a0b64502091c32526aa0d1a01bc0370aa504562539132817f2b945e640b5817e02d4a0f40bfa3223dd41d4919681732ffc88a40b5875e0e847bb40b1a1ca0d448b5406587ee01948ca83a5232101961d083ab233d012602480b1241201941718d9d0091019602480b100ca491c0934065816a019405880490c9e02e4668839b017e402c17c85c1079a2bfc12a40bf825a012205cc0b90162012409684a925b102e603280b50bce01240aa8341161a101a05ac0491b3a019405880490c764bec093801d25e604b405c812919ca02d402582a680cb012474e80491b3a0d040589419009213840c3863d05ce0454979812d16e2491c0938ce503423c140a981570496012c2b880bf02460d7c09881551ca62c341a18af10a3601948d590ed2362457c8449173035a105c97f4115809202c405cc4e1025a06dc5b840b180923a7402480b1024e023400b8027022a4d0c341938f02aa499c27384db2606023c0148385017206340b59419274a060a0c6c0490162049c981934309b6139c341808d002e009c08a938f02aa02e40658447070a15fc9d28109047102e649e891311c6247c4c988f8816302e40588115031a06ac7aa92971d0e3e3a0d5c049016205ac08a80b9031a0554586834103960dd41b0825903564fcc09c82f903420b6c0ae81d32379072e018827d02aa0d04430816b161a2ec464a84ab232e07748ad418d8b6a14e40c685ab1eaa3e3c1b49318817302c408a80490b0215f4979818d02aa072c05c837506fe06ae8708bb122c62eda05cc0b1039616ec02484e700624bcc08a818d04fa055405c85810afa0d043278861176209c4139837b1d92180c9bb836923224afc0d58549049e44ea139cca70ba6328a138d19d22c207761bd82bc8397012405892f3022a06340aa80b90b0215f41a0864f03960d8c1b0838327e6003c09c8d450c060be40d0825105b605740ee81d383a6340c2e98d0683a72fe40e983190f1d07768d391b3074e3e020e5c15510c243845d88bf522c606ae54e8d0a831b0074017803112a216d49c7827701a22fea05cc5810afa2c345a59399094216d429c85ab06c621840c6813710121952058c115009202c44a881cb017206ac1ba852903ba0d9413841dd868246f20d5c1150162012405c81cb03560772138c5a1175d07761a0895102aa101c5438d9c817302c4024811512a207741af834104e609c41bf80b9056a0454058895100920774138837f06ea09cc1af8b7103f21514375834105c90d96378925885cb02e436142bd994e3a5c5ef42718092218413980b1022a25440ee835f068202e413882b5975e2e8436186a5086e16842fa427184e201240988115016225440ee81cb10c209cc1af8341057a46748ab9193056a164463b89fc857b09cc08a80b10092072c4a8886106f62dc40fc82bd24d212fa15acca1166509c602482b504e10af63c887b306f6323c5c184bf265a2dfa15ac049016209cc2738b0904730d0411c4273839606ac1ba8528835701249cc81cb10c206aa0e5c115039602c4024895102aa0d04a0c8b0d04b20d844308c95095646da12cd3191b39072e0588049022a25440aa83410afe2c340e5813106c22bf44308c9509560d7c5d891a9232e0dec65341cb80920454058895102aa15fc58683410c9e072c1bf8363001e15dc91683ff06be2ef464a84ab235246b421b8cfa839715fc29b801d005600c443081cb06e641f415e41cb8afe0f3415e4183868209f48cd91bd092631ac1bd8b328163) (q (ReplayFast.packedGroup 6 0x48ac3ba904e851b285c1998a0684f7163c30441fd92d2423457081fd14f107a600a827a82fb0224047841082e3047c02a8059009e319208fc1e9043601249ff411d9df22eea009c8a507a2004c5de8dab176e047c536811d176214ac4738171054e2e141ba84571535047608e8b85176205c608f8a6d00262ef41e88dab176e14ac47382b4823b047408f8a6d00262ef41e88dab176e1b1c1ba8bb10a56239c153411f80262ef44528566823b004c5de85b7114a19cc2bb8ad30ace29b40be811d175217945a882dd07a2004c5de8dab176e2ec4295865911ce2f5499882a70f0e113c1ba84651b8904761e88013177a36ac5db85b70ce615c45e0811d17262cdc2bb8a6d06ea37742d28ad3170a2d442288bb108de14ac7e9878e802717c40098987023e16941e885b7114a19cc30f81710c4a13e430980a482fb2f145c2411f851a2ea45d8811f1ece2e1208fc5f1002617ac4c34013977a2ec40098ba9051a047c89c817d06ea3e745db85350c7d0a463508cc682fb427470a81c309d60f442db88a524e229cc21580f701ba34448b88bb6823f115c5c28b9309e2123c61c830b0fde0dd439a8de124e1004e1e884d9114a19cc08f85351b5605845de801303d205f426586270c5e18f422f907d1e2e0dca0bec11f07a236ac5de801303f214d40b0825d00ea170c2db8d11114a13e40be92c7057a1fa404880a70e0a0a44536411f830e2edc08e83d10b6e1d643128cd0823b2e4c1e884d90b6e10f42b88fa714da148c92e844309d612342e183910d7e1e3c5d888e71d85004e0098bb10c8a2d946fb8b0d0cf22d44397811d15a63c3c3ef815d02be097436a8b9e823b4b74009ca6d1146227c42182cd059e28040248ad31762239c9b7860b0a5e14c408f811d0025210e2db85350ce6486456986490d861a945d8857504ba26042d6450399f2140a29bc8a70a6e487236bce1f0c76058a20dc64517aa0a9c33c87e90c361cbc20d86d68b4b136c33a85b707a2169442193910c4e18e492280a48fef11442488e048f4f18a4195436d8fee2e14452836d14da139409c820b06ea39e425fc52d054d0db61ef852d0b1a239c25f8b8528061e3c94186d106da2e7c1de8d9b2596166c0ae8b5104ba39d225fc049140212fca0b87a6897f0a041ef858d06da2e7c9658aef16a22ef433b84bf00290db6140896306da2d424b1c015004612344cf436d96ca136c140836d025a36745c282db0c8e06840ae86790e5e339a4aec181173e057c6fe48e7840607fc569879980922802237c20313190c5e1dd930a82fb13ac429868e82e337745c2938102e2239c2158bbb177a2ec41bd846e82e305c40be428d8b86171c2e68bbb1f462eda12fc20305ba097c79b878f0f324e0c386828d062d25662ac839a927b4e6c28149319f56421a48fc91f13ae28341678a2c923f247c53a8c1e925f037c29247b78f6e28420bfc6450c8e288a0b5c16b02fe2ac2496c0d1088d247e1688a9e9227094415246338c8a18ca47fc64918ad1a261bb868891f313c40cb45dd892a1772475c4f111c710dc43541978cb621bc826819691bb12546f346bb87364772332c96f0fde1b3a2eecbe90e2e1aea288c3bb24090a1e1439152885b126c216443992de1aec332442d89e225bc33293bd0fde1dbc39e8439085a30e49e287650f12177475f851102424bf2453d2431cc92286278886a91371924373486b8a1e38a466346bb8fde1cf43c486ba90cf126c63d48658a6a1a1ca0948598c92279240dd32f163d14e63238649160508263228211054e082429689be856b0dec15342618a72098415a480988aa48a23f3c33309de2f2c0af8d2e8fb719143eb45958c9648b20edc46f03b616523e8ce27069a3aca3e4c48f0d35167624d87c88a9b19642e6854d0f6a17dc121859c8f930dec9bc84370e8e3f541dc47bd814e03ea3dcc6590cb628aa0e2c6450389150e2a1906a8f6f0dec50547958c8a1e523d1c5c31f451e561bd81c48cc31ecc3f486608ee30dec36541298c8a04a23a0c3791332506a2abc55711e11bc629586f08e371244674470186f61c0232bc451177d14f61bd853c8b9711141c186568617172c61c401380260c2a380c52b13791bc6101936e8a3b147437d873f0fda1ed433046ed8f0e1fa435d46e980aa044a373c6590b9a1b0c3db92748da71914366c5cd25711b2e24d865916851af63b1876524221e1c35dc4f119da4f1229ec6450fba1d9c36186eb0a7a186430246b99f3a1e3c3c892110f6619862e686608d5b3824350d3711f391a6e32d84f11c821b72344c4311c39199624d84511db11986766890a8caf084432184ab192a471a32ac4370ca713c48b84643a3ee32fc67e463f9c2a0e4c0b0909d15ca070c0664637894e0f6a319ca9d24b2458c567820315690fd62db83f48c27153c0b4460b8c8a265206cc7910dd203644134603a58e3c8a230d051159d09b613684608bfb19cc9c245fba44611da052c5b724a616ac53880a501990efe31c83bf02ea42722fac3cf006517ae2db8673178917a60a88eea8bcb16dc27386731ba21692230c4db0e8211821a1cad7068517063158dd68b4b0f444c1417189ce0f440b884ce8b434a4c785438580622642086c3d102190c6650980490ca60c6450980491c9e2a3c1c2929e8b3b08f471745758c8a080c90e457384de) (ReplayFast.packedGroup 6 0x5c633a84c70d0a193c01241658b76136433a86850b7613643139387099605940b8914a82cb189c26c84cb270e05940b8c43d0a01059631389830c9a193c68d817b26ce022c95e832109b2192c04685bb0be212b41ef8fa70816034405086090c1a28540b2858d1b5609d401983550b1208d40b881db04c23ec46dd83a71b7109866a78d3d1a86352c6a48087082e019c38741db8d521ac439c869f07923aac3a88ed082e334b49748e2c82cb19349a58278811716ec26c816527224acc04582a5053e029c13380cd265e1822045c1650b76136433a8685185a4acc22e898b2722022c4b8817104ce0a543fd41718c524acc27585bb05420c94053832f09661824303842b087a05c42be8a4e82e32ce42508bb70cb24f2c5d44165811616ec26c8675098e05c4342862919f20c9c1958f25014e11040b2417181160f34263808f09b216ec016801905d6290467c832b1e4a099c05382a51036006433a896e81171364045817109b2132c31385bb1cad05c622e8c2d004905962dd82a1054a2c7c1359012823b171c27385bf03b5004e5d88ad3140205c453682b700262d4417185d51c8a1d840fc82610239004e15b8987061a19144528b65161a0b145de82d105922dd42df9295170a004c893822b0d863a945d487b306ea3db421584df0bee059420a8bbb0b8602b41e7904920d10b265b282d10c8a2aea162cb65056e261c1868645114a0b145ba87d727060b245c2813520aa0be4109863d05b60b9c6078ce70bfe057c5cf42c986fa08aa162c30d06822c345b282b7130e193c4529295170a004c5d491bf12ba0b52009c64503a21f9c5cf801317761b0c1a986eb0de90ade09682b71dd604b47228b5116e207e45ba836d17762d94586889f08362e141ba8860856f16fc2dc8b7506da2eea0b8ca01050205c45de854d15de2edc5dd8535058a261c5e982b717090b165778bbb059a239c32285290a6e2dd20b8c8e70c8a28040b88987058a2e1409a928f16ca2c34165835324b207441ba820b17510b164738f4082e3239c1408b711df24dbc5dd852b02e22eda15bc2cd11ce19144539259243a170c1be825d1e462dd214ec9ff00922b42125c013173d091e562804913e5090e5af86cb16ad03c632d84f108a2123c32386dd01ae3724362879d26ea06bc0788717083a0aec07f848a8457191492c86c5253a07e43889310843f2b1427a8ac6837303dc10f41458cc62042063c645245101f6115823100fa32440dc822b00fa052c43d8879028a2cf4026811b05da4fd491d824306720cec12591352292435483d80f3026a2d541238417083210748a380c72285092e9fa887b10f2046c176823d21be42048c080f1026a2d541238417083210748bf917d018f357c06342479e021bbc665871f0611090e89f823d22dd06e61158b2c828b08ac118822b037245bc03e9135056e391408d830d05da32440a58b2d21be42040d7833d0e664a3c999872116aa05146658308837308ac0dc823d04632cb44f641b99c8a175402c822b282235ac18682ed00fa44fc1a582ad037208c45b241b98cc6090c115807d227e41ec0dc833d21261cca121c1bf12e908c691284a08457254c8fe8315003201343e08156818f454411e918880fb01f44a9914500360c548fe407d8456031c03e8775046231444e7866d0ce2197c360822f237241244b590a3147d08c603e89eb04621dd46c84231818e263c117422b92fe031e03e8775149e25e46b589eb04561acc0f380c7049603541628f7b0462084c91590690942290c01791a920260da4a0a9196846301f43ba8a4f12f235ac4f5822b22de456c4e78285203e01541ae422b949e2dc403e877512f235ac4f58c51046208ac06889cf053a0b2421082fc8463207c00d803127ad01f63ba8231149e25e46b5807d018e1554121831280fb1dd41188a4f12f235ac123831304861554125807d1ef63e6c9f094348aab1554839407d8eea08c452789791ad61acc12582c51ef62c3425090c724560b3403e4555a23e0c6458643138eea293c4bc8d6b22de2c3418c9072848f1dd41188a4f12f235ac1248247230e45548b791170d82155458686b323120c1425080d501a2036c3468b3d0c0616cc91591850626085c2b390b0846308c4124824712fe445a118c981131e08bc118801b01a20c524c0cf6f04863d5c4bfc98f018d25e61a092b70ba9150e248854292df4fc41cb47df89b61f7a4b5c5cd0b8e28f24b4c3211955087e202821f1d411c3e3a88aad0e1d258e98784fa87bb169c1ee45c981de172217ac2f5281524de14483fa9263370c6e0868483b714b405792ed0856076a44fc37d0835210e3258c4c8ff74cbc8a547df82ee385a3dfc5e5002909b62dc82a50f7e02a413647d3892217aa3e4c67714664ac2105c4dd243d04e627281390415074e0bd81d28a531914294457386f637d20b9c5731aee0b1c0b9417182e234ca363c4f1092a39f235fc65b0b8e296a350c3ed246a026422287d30706436c9d1884c8c3f261c0908b848c2724c4842460b89e24f0c61c45eba6e62e4a2b3c4c707a914e632285388a6312b427d452f98e2331c63a446f8b6e3e9a232c9db08ca2cc449b8a5488cb28ec5988ab2857b452c15e924086e712a498983730ce1117e0e48f248887191c3e443738cbe161a185c5351b56164c3fd42b58b72))))) (q (q (q (ReplayFast.packedGroup 6 0x220a054c083122a242447684ef0221028e05782810176030406180c50106021c04281dd113a028c05488c511b2241c5a38e5d03c61cb43088d848153020c0438081010a06743a98d3b03ae22ea051c00f03ba227405180a9015e223c03f8083010a066470f85b90dae09bc1758ea9271e42a419484b32122142c8554199810e066446b8ce311bd077600780af09b6223c12a889d09b602bc0418087010a08dc43d8297086e431485490b9052a0afc19f81dd04da255214bc0af052e10d419988aa852f020c1a590ae84ab3aa42258cc0846f1f7c43f849d112d075e45588d71f2639720cec083010a4e0c0ce88c11cba22c20ced2830106021c6fd4199810e020469d849d0ea64a0ca22414182ee05042188083010e02040428199119e22e472e83e70e121cb20ccc083010e02040428d3b0ea64e0c24e88b71cba232a0a0c083010e021445d88e111be386467187ad11ae1cbc0bb8e5d1155003e0cc819d0c962a2c007868505360bf404e406d8c96020c043808509c209540a0800f160201b414d829903ae429c0cc8141001e14a20ebc141001e1384978927f24c101b63258141001e48b40368d9721a610141ec90d280db12a427085210102021c2638fd70282003c58082971fda40441408d2120363f5c0e18081010e13842828187046e3fdc7f2852703ae01b412280f91ea108de2828187010e020411b81d71fc9131e27081a30282003c325922d098e05dc1ec452985fa14a2263c14105ea10162638dce86873fe4822854920610bd65198342801f021c04080850cea1d6c0078d7905ea362a007c75b192619d4057840512d20f6400744058eb64b2404380851ba63a4c3ab8fa91d3109560438081010a09543ad93bf1af23a4c9728fa927010956580855504aa12a467284051a550956254852923c60e0c2b3804b09c2192c2b1866904aa149c9b68c7e8acf1554672456389c249f42934555825a14a217acad705e906060c0875a8a53027458044f79bf60af639182bc89cf136c26b88048963353448a449d810e02040428d3b1c1a38620b9c2e302e5125e0db8ace88df27c42bf8b7e884316ec9e4441b9a6e1fe2047c08d011e03549454415934a30240e88c66882712745d843f5a80e0a921f7c9531d010fae04785f4879f285c4a781d1146d0d9e295836687933f14242903084c70e0c1c4805704c5095612a8dac809f0a9402780f4877f0fb42d543b588ea056a1b6c64510b104ce05c92b5219e04cc91d4369887e439a167c049212d0ad64f8837b13f1009e4e982cf141100660a4802d004e006499c41b38b7a160430640bf89e202fc0d98495264506ce05f83df086a08342e885cf0a0a17c415a90f706d2073c28081c3038e381c0d98de486d3141415a80bf07be17c487b84351c550ad605f83df086a141427885f119a5083624a860a817f083405f849709e2196c15a86450f3a171c1b48be317750da605f82b50c8a13c432d937506661e742e388cb01e2304a15ac0bf086e12540ed8bac841b195405f84f10cb60834322879d0b8e2eca106ccff086e12540ed40bf86d202fc1da865f06da14d42db830d086e125430585c312a23c8c2d58d6324aa4ee4432820d05690ed632a8bab0c8a22145cc40bf86d20db42f88187061a141426c83d1017e0fd431c8e1515ca1134258846e817f0f4426c864b0b6e19cc29a865f0c7e18f422b8563089a1cc405f436986da16dc3398655092e14145db853506d213641e88fa30c7e170c313862f0c7a115c2b18c950856182a1b4c4f1076a1e1c1b443b5892e1de45ea8fef19c10db62788437092a143c3c38bd516dd0dae24a8dc886d310dc5ed4139a68e04e21aed181161e46121a9c4ef1bd50cf620780b4867710ac2758cdc812f025c1f543098c4e0c2219cc2ff00250cb60d785c885eb19d43e4410f821e0bd2189c14516750c2e163836a861318d47d04005847e0012173c4a90a4e148405c923b1cd20064735415f82be4c8472e42c993ee0b165ad82ff1591078e33c872f1ed2339c72e84f70c3a078c5f88744857b192436242b786f60ed204ac095135d098678883a31df5076e2e3860a82cb0f7c1f7410d8bbe0c2a084c4e3098a04248ee84fb08ae01bc31f9207077e043208fc4df140502863ba92b7053d022e30f8ad280df022c0b285bb00de136433a87bf02ee169415e406f82ca19d426c85bb1c46022c13083d10142047c0a3806f03b509860b2867509b216ec711808b028e098415b8d0d057b1a14314874e856f022c0b2867509b216ec71181471792076e2dd81db072e102a130c67509b216ec711802504c1076e2dd83970dd2104a0b8ca6513ba273c10189f882cb059405081710cea13642dd8e2312e2293a0e9c66b149d072e3428629064902862dd84d907a2072c36a832d14e216bc0e981790c72178413f932f0996028415e41718b76059426c81db02e23d2c99286070c1a0adc1629035265d0b160bc8aaf270d0ade22084d909660b1c2678179265d05c6250857d03b6022c2dd84d902e21044205805718163e9c7468627130505c60ed808b087a1efc2c0867509b216ec71180bd0afa2a340b884eb04c3374426541718fae48445db8cf710de05c20edc1650cea13642dd8e23004a131c3d3868482e3272c6538c410936459a0b2c67509b216ec0b283d102e21a146df862926f9) (ReplayFast.packedGroup 6 0x21c0428d370dbe1b8c37e802e80b7003c00380010302232c45d8da3119e4bc42de8fe309aa22f44628689117d003e26c8007000206049364007800e191449540079bc6003c46980011032020c04081951a6e046c48e934f11ee36c4003400f800220644698083010224440078d37123a065408d806d00b623da036c083010e349494187db1255003e04180870db24a0c007405b89ba439c252820b1de6346491a85210cfa3f5a007c4bb08aa2412000c0011145001e4398049067220e2000c06d000e222c0008087111e215444384ef0c922022000d29b0001001e0038001002a003c04e9058801f0b8c098400190ee000443d8341010e0ccc7678083010a0312000c87b0682003c000882b09d6020c0438081010a21dc72e872706661cb430a8fd10e4612f42cf90591115003e43d8001105621dc04180850666028a004d28907c9000643b8001010a020c004865b0e4e21ea004c8bf00020214004833306824572000c0070106021400083e5001e212441f883d09de3974423872b0dee1bf402d928910a1016e04380851aa2386442083d1109d003e00083e5001e021c040808500b62d1c45484ef11624a2445c8dc70e061c2c90886d10e121a446a888b707a222aa02dc00f00020f9400480070106021418d872b0dfa016c0608d330962246202dc00900020f940078081010a4a241a08ffd1d5243642859158805f166c3078678801f21ec19988768003001c000800f010602142788659115e2db445f40018a8e1c1c004800100b60d04346808521b23a2401791590a16050202dc081010a3eb42a48ff30d1a4fac7fe40098002001c3258081277e1a1c1ee8a05001207a417a80db02ea13240f9865f02921c1c1f2805b068602a43468ff50a924062054d02520663f1c243840e80b7001c17a84db277e167c3e640098002001c054800707ba168c004805b0c1203040008a050102408481e84370175016e00485a9000e0f743438001010200bc02d928907ca1c1c1a1405b800e030a004c0070002002402d80d102da1cc49df864b27de066432f82e5221d06662d48a0507ba11141c98d810d1a1c1c0f1416d8b46001c9df816d0d2a24b482c894a82db4efc34a8cb481a3001c0688d6104ee00c432e40d180b6002400080070182281404080d10a1605b42f98fe082db066406040d181021a3480e405b8b46001c02d80008013002400040c3889a111439880d10726252a004c081000e003c00483dd018636640b6842b1fd2075c0cc90470b0240541a8823d1049075e27888451ce622fa0b6c3dd010241042858fe88187001c054c5a300b74efc3258c8080130f743438ffb005e435c285914c8003001c02d83dd000e016c3438083000209f401881f51ac60f9438380c302da087404190bf001213c4054416d843a1a1c041816d0a921a3484d416d843a020c34690b68187433484f85492185000602d8083010202142d180011fba433401790c90c1242cc2f988cf11721c9c32d89028003016c003868702da061c0418081005e3f2c7e78fc9033e00046b38fdb0a120502000c0010186020c04081511e9a0d4411e83c082db020c0b690af212a0d4443d416d80b616a42d180070d0e05b448a8645028105b60b68609033313c4481416d8a0e10d40cc816d117613bc1c988c0833321041c984ef108d05b604080851b8e1c0c3829211033a45941e98d630dda1032060c083010202140b6405b81060214855805b018105b64628b471092246c72e8db51b8d05060418085118a2d1c062c6a71cb903060428083215a1a34051c3412141016e04180852156170c6cb800701060214848800f0a1642a4017c3f101ee111a007c083010202144628b4710922db472e86590e560f941a492891b8e246a004c083010e02144628b47123239749558598800f003c0178fd70102021c04290030282001c502901a800f021c0178081001e001c02d903a800f003c0408087005e05047eb87252036028c6c08fc303ae40dc0548487205a0e6c04080870012001c06180c50a8e15ac7fb8a770449016e0eb80c0805f075c0a080a3001e00bc02d8d97010202143928ffd26a602140408d971b023efc80492651f5a121c054405b82820d0400781d7033100be0eb81410146003c0408aa3005e197c1a083e50e0e150402d83431b020772017c14101462a8c325802f068a016c78d93ef05ea19cc78f405b83ae003c0418081063900be0a080a3154628cc01792e30ce61a544a89049019e003c03f816d27be00cc02d873683bb08dc0f1402f83ae0504051800f010249949d583d5005e07746c08cb103c602a411b903120560f2412a934d118909560ce87851db908de05480810d1a40cc2438fc683c7020481090191f82121c47e84ef11f507760eb8141001e020c0408fdd1fbe1a341a08fd083af028c27d414190860504051800f0f3e0f620ccc081010a4034804868d1ff905060078081010e3f5c04290030642406c0b780a309fe40dc8088fe5069e230427788c481831a3481b40a38cea165405140bb919e0ccc45c40a9917e0ccc45740a38cea136c978800f0152028c3258b188153136c0d140a38282223a007c00f0eb602bc05185bd190e416443f80a90106021c04080bb120e2dec692837d187d02ee3228087010202eca1e88e48177020c04380811bf61df437b83e906fa)) (q (ReplayFast.packedGroup 6 0xe6c1a08abd066619948d084a71585020611a80810025016e11a805b1a7e004e83983190025016e02d80c1010a030402d85f1094e030c5648ac5157e10dc27882d106b9030e49a92ae818303040618ba1255e153432f8ba2818712545c58645255e197c5ab86e717190306060843709362df45aa86452181030602d8ac917422dec1bd822a810b021406080c316ba2e2c5be86650fa232ec5a440c3886e19142ce836b16ed0306561859d159502ee040805b81520bfc5ae805b16c615342ce8b5f17c62d5202dc2ff0152141405d8b5d18f221e443e928916be2d5c24a839100b623e43a08b5516c22d4c2538108817702a417f8b5d040202ec5b1859d16aa135c25384570bf502ee17f80a916ba21f4282864925122d7c5ab88f90a561d04278849516c22d4c0378b3d05ba1ebc22784510c7e2d547dd883281530bb411a82c9015202de26a82e681530bfc176823505922d5c989865f16be0e4402784f50ca22d740438b5501471374173408789222d3a042cb7b010727f45d04081846a34fa03fc8c90266439a036c4ef09ea2e2202dc0010859013e11a8b59060a0ce45cb805b172a12a4027931280b708d45ac83050672016c9448b9905fe2b1c0368631170e0be408d81350fa22de2036cb97255e2de41bd86cb170d016e5cb8b59046a0c1419c8b9d0a9a2e6432f9313255e2e542ce8b78809f197c5cc854d0c56192c5ce832316d6013c16a8b94809f197c5cc8b870722141424a8fff09f61aea017c699009d003e142828922110026209837b0fe5001e1668536800321ec0008301060a21540248822800321ec004883b00da001c0418081010a003c024802f0002371c385870d0dc21eec69b8ac91b622dec31b805a800300bc0078049000e000403f9423159221c420d858122661b6c24681bd10c501fe017888f00da34dc36f8349010a0204a1f8892805f003c003802f010202146e3870d0f7612a41ed805b87ca17346f9402f822e2272007c823001e07fc449400f85960204042828b001e01b438586e1010602040c9400f800e00bc040889d2512003c449402f80da0b2c040808505161c2c3708d370e064844003834d111e242c989865f07c9003e1f2852b02550026017800f0106021c004890700b61b64941807e80b700bc004800f120e2314041805b168e0ccc1e388fc80b700bc004800f0106241c043805b00ff212c47e405b800e00bc004806d010602040ca811b25320af456440098012003c03f8909001e16e4003864b00020604545880d09ba235c02d88e480ff0024003806d0c96020c0438081010a01fc05188bf01522a2c26e88ed1a4a114c3c0815f0dc622d46d88195197621a2054c087010219144b340a3800e192c04180870102212c3be86f71516137405188c71cde22f2051c083010e1154042815f078e274419785c31d7621da03fc5b9000e00040c0807f101a22ea03fc0830102021405187810dc61cbc0ca8e5d023616e400380010302020c040880d00fe22ac6d8929910b9028e04180871a4a01fe2dc80070c9600040c08a8b101a137446a4009801e020c043808500121eac39180a304ae003c043808511e62422004c007001e002403f80a38106021c486884b120101fe0418087010a38646a680b7272624241f28d250cbe15ec33788ec8013001c04380850e4601fc70c80b700124e4a03fc933124901b600087fc805f00043fe800f005e020c043806d1a6e1b649418dfb111501b60078083010e216c27b88c0805f21ec00780010106021c0428d370db24a0c0ce8dfb12120dc4479890c801f00bc00785b9000e192c7f1921b117a22ec463805b810e0204541402f80b6003c0038083010a00bc69b86d90dc648449c18e5d00fe01b449488b50b72192c59182b11fc60f9432c80a305c614e433c40a384de16e470f8d7709820cbc97b85ae80ff020c042805b005e34dc36c93831cba1b7c37b86e30a0a003c04380811a7601b446d856d116901b63228678805f016c007800100fe021c040802f08ba200c407864500da205c3c58d3a80db0004007807f08ba200c407805b010e0ac443683e4805f000402d87ff005e1cbc3f886cf100d016e00785b9000e00040c0805b14f6231202dc00f0b72001c000818100fe016c22e8a7b11b2245440586450106021c04086c30cf21bdc37183e9032a0dd41be811b1cc62dea02dc00f0b72001c000818100b61ffc5a384d51c46215c324808301021b1478486e1115a065408d884c80b7003c04180851cba4e0c02d806d013b19243eb406d8106021472e872f0fe22b741f2872b0dee4e0c00785b90002060403684d51c46218c32d8da716da1e8c42e406d8fb6245202dc72d0dc21ca439d85b90002060402d806d111e1ca439d8007237e15c4434810d283a2172036c87126ba246a02dc89d000e000402d880b0ae2203c086941d1005016e04180811b62001c17f805b16f60454417405b800e00042b884a922660634414402f8002020c04287ff1cba2002007c00f005e225c04380851c321eac3848da710fd00be02d800f000e00040c0802f102a24e497884d509ae246447a8d370c8e378a017c02f000e00040c08087010a01b497884d511e62452036c087010a23cc494402f8002001c0c08087005e201c40b880309e24bc42de89a909ce0f94247857b037a1d943f2880e805f) (q (ReplayFast.packedGroup 6 0x192c6ac85832552146c6aa80410abe0b0c6a4864b0c9e17ac53784871a4d01063258d590b160014129400980820024246864d1a5a4e5c5aa864b0c9e27f420940098c42193c00481d30012001412d400982ce057c002864b0b1602dc0a993e9046a192c326864f01a600240688ea701fa3bb2068c16b1d3e386c7608dd5084e0aec068416b80c243cc35480fd1d8e388477f842702d903f6326864f07060e542009365030e43cc355937b00760e646bf8be11ad902de32580b70b1503867538ecb1c4a1e4c6c340b7846a059c01d804102be0014312867f029a094c9f480d3044e02dc070927f0b56128407e83a31d8e3a8c77f8e21035e063207ec64b0c9e02c46dc82f115d1038607080030d621a7c07e83a31d4e3b2c0588d87055a078a07ecec71d4636dc71080fd1b0502de3258621000a10ac31286290c9a190433f864f0c4e0dd41c1839507da10049ef8e6b0b560a9423384a10d6a05ac408827119e602da0b3c15f000a192c3268e431cbe391c2c582ad046a4fa472683a31c960e0c1f684011ca235c420f87c5035e384a020c233000a193412a80411aa63ad4785824501cb0e8c77a838308020f7c49b8d8e8083193412b8d3d1a86352415680670742351c1c183ed08020f7c6a58d1f083e0104072828902ce06bc69642578c9a0ebc1d48eed1d4e0e0c200824507be24dc6c342559a6239341d48e588467057c00282330c964fa42c541038206329a11bc64d190a48fa119cd591e7608663ea823281c303ac0708d7a82bf07646ac815f073609820ecc64b0b05057e325923d0b06001472f8ee51e22356401d8ebd048a0ab4340864d0cfe38dc0d7815f083e3c84745836307da365478e80fd1261057e6ac8ebd01d6057a00fc219042900160fc842b048209240028d47003e0e3c325864d0c9e104c3f985450f2e1bfc3e983b2803f3a8c075864f00261894310864b0c9a0984776824d0b06124c1d48e6d0a8e170c77a82ab0d5e3884364881108261fcc1a88f671c22076428d81b11ded0016326864f00ba48c40028d4904ae051c140838300260f7c11b4005800a017412a8d4b06b6107c69e9231049207e434086250c42192c326867f0c9e0e0c1cb83df047210040a382a11a3e09746ac824d092634d42e182c11022104c3f98f6706de38441e28169003e0f82002c64d0706193c1248257028e0a04009864b07be10041fd8d7b1b2a09342c18d750a8e35b41a8800484af017444a42558c9a0d8c1f6838a84970174326867f0c9e08541c28d13071610041fa42498c9e192c52742438c4a192c33f85410b5a1f62120c64b0c9a193c004423d8c96193432784130fe60df46d4423788020fec6c34233875e3bea0f9d35b03e508ae3e987f2838b0df40e24229961a3ba2112c64b0c9e3844325864f09e217aa10fc64b14d908762e68bae8403174c9e341ff99fe171c68041f5860611920f9c3ad1df507c68fe941083ab13840ea4085810a2b220f4c4f31525078e072828905a5077e174912083bb137c11c41d784962eea0cecb55091e30820ccc39704c502c6058834b069a43720cbc4950845065695081bc825706bc156832d0d9204aa0c9c62525a10006000870e81ff000407f40f1800203c20c6c00118d106060008d1482db0004556415f8002316a0aac0012601050600089208267000421d413180024d02095c0011165043600094048213000496240d180021daa04cc2290bce17b404c854e818b2ea424a8b9281771acc0f840b798862c345e78a7d1dde3102054d227176d021621b93d4810324bc173405b819e367474e81551a09013e79793c48027013c2828013010202a498984a90c5e197c5668abf00b62b1456785d31f4a065c37d873f09d6087c3f687b509aa3d1428f84cb066610ac55e81df004a2b4202dc04f0a0a02040548013158a4c4c32f8acd07222c7402d821f010a137c26e8ac1158612441bf4085809e020411a864b05720dca02dc04f010208d405b4013846a0bb4009804f046a4c4c25480c30cbe021402d8b8d16fe124403e815a80b708d40278085262618c431580c30952016c1c7839101760d0419e8c1705ed02ee11a8085095247f498986310952500202dc235009e0214989865f06ca016a042cedf0466163c254871511860c44173405b809e4c4c32f839b00b60924120913080b73d7411e8f6a809f020402d80850186013c5d38b7b25122e8c32c8ba106f62e247de8542809f020404280c300b6013c5b18b5516ba4a241bd8242809f020404280c3009e016c05d8b83175e03045c840bb81864a2405d8bab171a2dfc060c4950d7a41aa05dc0c30176219c5be8439171502ee06180bb185a0c8c5b38b6927b21b2a05dc36714be1dc452e408783f24dba027c04f010a020402d80c301762e9c5bd9289174619645d08b891f7a01b404340bb81020214061804f00b613bc05d8b631706126c2298aa716e62ebc1bd8605134e1da43b283bb0dd61e1c4d98e7d0a1e29ac9cf89848177013c0408085251213bc06180bb16ae2e2c5bb8f4f09360dec2298aa7171e11ac5b486730b6a1d942bb87871cfa25ea05dc49508aa02ec5d58b5f16fe1af430240bb8cb612541c88be90bba1dcc5aa82b716b9021604080bb00b62afc1628ad125122b340428ac50bba013a042d289159a2afc5658ac5092a0e443a08ac100de) (ReplayFast.packedGroup 6 0x361c6dc92790966063c12280e080c3001471285051e0e000c33f8ea701d619341ef80610be20eec20b924f105a1d7c3ae8355262a05b41e18ecb01bb12b4203409b8c9a19fc340823900c2000c1d3809b087a108406e882d1e3200c41aa841f01da03a472a40ed806238b47588005000617c4327838520da08d43de800109663b5a074ce2d1d6203b41ef8061000a000c2f8824521e6000435486b11dae1ce434f84b3058e0f1400887bd0b1a09e474a40dd9c5a3ac4002864d06c63a2c9c583971b1a03ec6dd8e550966063c2a88ed6813719341d3809b0c9612aa04dc00500061a043138f29087a0fb44b140418b420ebc9394039848a01042af8e5e800b193406e80e9048200141c18ea31dee1a04325864d0c9e38840d88351007236dc0a6852116723bd201cc64f0c96104c009864d00720f040c3809a800b000c002864b0c9a193c21e8b3901fa12ac75a40fd8c9a192c3278005000610f459c80dd01d2090400980fd0216053477a8f391c6210049b281b106a2363c0c3879a81fb0014001843d0c9a192c97340e981ba001400180e901fa3ce40838f0d0c96193425583a3087a0e0c77b41078c9619343ea839b0956164c77b8dab087a128410840fd81d203741d48f0d0faa0ebc77b40e981ba03a407e81070752377a083c7d5075e376a07ec0e901ba0014001864b0c9a03f46f4813d09560e8c21e83831bb503a606e8005000619fc0dd80fd0906121c09e8eb51e16041c73d80e906b2181a09ec64b0c9a12ac215864b0c9a193c21e8da911321fca07ec64b0c9e17aa06ec6810c96193406e8d530a42325206ec0050006192c32684ab087a0e0c11e8d4681a71484112409b86323052002c005000619fc304813b0d02192c3268959013601746a9409b8d02192c326928d00bb148c255401f9dda3bc41d38d46801303b40798d3c800b1a04246851f2499000e004801f04a6193404d80d31a8e0e541c18003000a353c079801f1a6a002411a86810c9619fc327839700ba00c41b08363028e3524208881d052a10649b38d391ab2348c2c1854720ce07840d4814918ba349c2438d5481a7001404d8d4f0006192c327839f1a9235642c1855901a5026e0018009046a007c002864b01ba39dc155809b1e62160c2a38ef1007a03b43c6409b800a007c06e8e7701da002411a86810c96193433f864f07060e5479885830a8e026c1cb805d00620d8c0a38411103a0a549b28e951b763dc4975890e81bb000c0048235003e19341d683a701ba39fc7368e7107064d6c7c28a1507be35d471e8e83055e17cc7c540dd874e0eb40018009046a0014325864f013649ec2c1854701ba3e642ac80e581fa3bfa06ec6810c9a19fc3278383072a0e5c02e8f8500620d8c0a38411103a0a5409e8e8f1b723dc4975830e8137002400f82528007002411a801f000a192c3268eb11a7a399c07680030d524c241d683a71d463a9c75e8f85142a160c72192772149000e1d68ea30c9a0e9c753836126b64e2c00140098c960014004809b01ba162c79840dd8c96162c93d409b8c96026a004c64b0012026e2c58d588013192c00280dd0b163cc40f980088083010404d8d31047e38f204dc2452419010669e8e430476399a00fc64b0cfe193c020809b0b0a488400f8e5f053e07d200fc67f0c9e079c00f409b813601040ec825a8137079c02086250c52192c33f854120de1d0c44885ad0942090c1144041800a192c3278041013635646a7855b01a703f46ae409b8136034c02080050c96193433f864f01ca157c2ad824d054a49e40a28f351e0e109c1d183a91de243cc1c181991d161aa43f983df06aa3c6439c851307850516325864f074e3c5407ec5f31021039600280d300823cc40728f470ad64aea072c2350c4a18842e180e50add026e06982350082001407e809b0abe15ac7988f4701cb039493d8e5e81cb17cc157864d075a3bec1c1935b07be3e2c6ca409b800a03f406980412576156c126927901363c541d38f3481371894326867f01ca3c1c21383a31de243cc1c186a90d560f7c39c937b0136363474585ab1e321ad41ad83c50b223a52072c64b0c9e039207ec0d300820014325864f1ab2353c2ad824d1aba34c4072c5f3175e051428a40dd800a192c2c592ba81a7037402080050abe15ac79880d31e8d037600280dd0ab64aea06ec6250c42192c3fa40d38be602de00989fe8083001475e8eb11a7a157c1d38ea68077169c35a40099cbe192c33f864f054a07d2002c009000a192c01d80410b06162c2a38235016e354c0698d4707424fa46a440d39a62354c69e86810c9a19fc1c1840107be08e41528d1f046e026c21f86b724b64e5406e8221058634d205bc64b000a00ec020858b0b064fa411a864d04aa095c75a80e51e1501066ac8e5f1e76086412b403b80120014340864b0c9a19fc0208061016e162c75e8e5f1c6e0914075803b01a6098477d85690b8a0e6c11c93ed0a8e3af435486ab26124dec110809b1cfe3654161856b01ee49fc7a380dd1e420abc0d48d1c81a73af4122864d070610041ef89371b2902de00480b7008103460e48346816f08d4002864b0c9a193c12d82530b06204420987f30ab6157c16180b71346384428d8e5b1d723c347a1803b068e06a40c640b78d02192c327862709d60d1c0e085eb099a13d455440418012)))) (q (q (ReplayFast.packedGroup 6 0x25f45a280bf170d00f601c897d172a00f45cd8b9d006e2b1c32492a10fd24e745c3403d806e2b1c5ac8b97002627d432494410d8a1bac3708711007a4d245cc86370dca2de201ec1f905e2080c8e88a6101220a8a01dc003023d00e65cf8319172d00de024801f802627d2004c53b005a09d417481df02c2011a002c37d0971000e001864b0c9a193c1154003800600dc0a780090cfe001430380030c1200dc326814b0b1e1894325864f1d6a39646de82f11c620d441208ae91dea12841df8382800b00dc001803b003e00140a78038807700dc96a8002806f00dc79d803b006e007c00280388077002401b8f3d1d6a0abc001867f0be2181c304827b1cb2092411a824f1cf62d349ca871326c2363c937803984823bd201bc0370012000c33f80390076181c01e80090c9619347a38ded1d7a3cc478882af083a018c2f980f3073e3bec1c183df1c6e06b49b18132807b03e428d844c807700e401b80090c96193433f801f0136182200fc009003d00e601b80090d021894325864d0cfe193c95487d50b26146c2d5840b0c120104250821101ca3bc201bc039006e002433f86070856000c31286210c9619343278811149e0904209807903de3bec41087a10add00e600180370b1e002401d80391c8639846e68e5b1b4a0abc0dd8429007a384a01dc0030d0205440698f38807300dc124803924de00ec004864b0c9e010441082411dfe376c77b8db71c42176c15781bb007b03bc07f4039806e000c325858f049200ec2c185f1049e08d400486810c9a00f40d3803901c20e0a01cc041007209046c1404184823a8a01cc00900720abc93b8e8280733e2c1ef8165007100f632582490076160c2f8823500123cf475a8de91e72363c157842900c606ec0cd403b800600dc07c80090c4a1884127857d0af20e3c224800300e200dc21583b70de61f3c3a387910c961934327824108261fcc9c48f5b253e075a01bc03b006e002433f86090c421a0431286290c4e3cf475a851f1e723ca478585f3045a164c2334037806e3cec01dc6810c96193402e4037871e002433f8609003f000c310864b0b16093c0c9401185563e2a004c5c3000601c4340864b0c9a193c00482410fe6004424f929f24261f3c27586f31aae148a008c0030c9e192c0048a4f00f619343f98681006e00440a88521096617ac24894308023002400882410d02339401d852324de007a01dc00300760024008868103423394325864f0c9a1fcc01b8a4f00f6104c12086250c4619fc28d84b30386007c06683831d16072c2f480a516a2087c5dd8ad304be2d9201dc0110d0233c2008c64d0c9e192c045864d0c9e192c01d839526ca36bc0088da08077090400f4039800619341208383187a360c7108ea30006193c3258a4f00f219341a88c15134236dc0c58f3f1bfd00de326867f03ba491c7b98874803f192c7518e2100230d445b240098c9a192c3278e11082614f43f94005800619349194003800a000c01c81c70fc64952001c037001200441d483af0762000c00f843d1e0d00e6004848d02b100de9268008802300240018011006e10f492640378012000c325864d0706351c1d082111a920e6c2c98dab0941004600480030cfe04ec3048d4f074a0eac6a48a151a8d0026002864b0c9a00dc6a9803d1a9200246a3839f0136353a004c037000a19341ca80091cd6349a004c64d070600dc6a9803d1a92019c69e80030cfe00e402080610076100402b8e8b0c12353c1c48009014e004415582a91a6a150469c40119a62352c20b82351a7a000c2f886250cfe03a40758d390b62004463e869f0302350a075c00507be000c2f8862906be01bc67c84ff1a5a14140d6813281d308d400185f10cfe0a049db829f021206a406640a78c9a015c1c480030cfe0e0c2008609008208d43408239072a00143278147049a029c05782951a6a12cc9b28d391a862cfc691403b80c200dc01c8041046a19341c18d530006192c01d80e1884212aa01dcd1f0c9a0e0c1ef8d3d000617c4340867f0c0210441b18397033234c47c582ab055234d401d8d3880c300dc6ac40418c9616246ac4039806e010400980388083151c32683831a7a000c33f864f0802015c745813b0c12353c1c48d4b0afa156c0048417070a34d46988141035a34b201cc64d0cfe1a041c183df006e354c01e8005000618a43278039072e051c1c2803106c60a842be855d0822181c7a581270882178c67c90ca8073347c69e80030be219fc69882a51f160aac15482af1a6a34e46ae85df0d6900de3268041006e00f475a8ef507064d6c1b0923d07be363c1cb8039126e396201ec005000619fc954851b007900de02080050c961934030803701363ad201bc041006e0186001867f007b04ec4ac8608806f00f40028041000617c40308f3b1c62180401b8f3c80c31a0431385930a36258a020c0030be21934030838304c2007c1d6803d07463c1c75386011c4a3c5401bc2af0aa5007e32683830082098400280030be2007c751851b088e180471080f71dfe360c157803680c3018412080410c9a0014325801f0137146c255406187be1934327809b1e163a9c03084011b0e03841fd8281051220c472640e19d4e08d4122824b1c990186326864b0956000c33f86091d4e19343408239000a38940308f0306c63a2c9c5839701f6) (q (ReplayFast.packedGroup 6 0x2c43db9190810f05fc1648f5f010d04de07c842b002619ac338863102a2129c25488c302fe0bec164836b13e504be4f880f113ed042e5c6860b146900fe15a90f120c600fc81340cd8b7a03e446193dc8153103c1fb8137264e4e62043c0130592065c4f9406fa2123fac1429112808b042c8bb4041924e057a002c00501ca010400282250c8a02a49538045028636cc0974045800a0104112818d008a02a42de82e30baa0fbc09c8473065607e41ba801f03ce057479b84b90f1e06a469481b8808302a400281b712a61e7c90183f31bed001602285bd053e011400282251a6608442958086800b01bc00281f9031a08946d48ee70fe5001603780a9008a0cbc17190a3065607e40ae8225019a11cc00f8041031a0f1c00f81e7037200140ee40cd808a01bc2de83ee80df01bc05ec013044101be05480bc808b09bc0c6804500de0894050c52d1b520de494e406f808a02a41378321057e09742de8049068e072465a80a1003e01bc0d240a1a00e05d2037c18d095a13bc1ec8b2b00260512022c0a9065e16f405e80490142254c0d28d5b062a04ac112825d04de0634037801f09de01142e186770b7a214c34987e90f2249a40fc82a5106e033488541a58026061205ec06f003e039405e87dd0ece38441128fd90fe502a605482250cee248c01d847f04de07ac54e818c82eb063411286090b8607ac54040a98b7a02a4052830b068d02be70880bd015603940a180ff092a02ba0a1c4eb1b66079a097c0ff003e0634362872323f20702057c6c50e6a4a9498d82188157480c05580af2566139405e885303c6293c708812f186a083c103805f034a050c0ba801e81570894055816b831617ac0b3816b1e5e1b3a055cda9015602f40f481b121a2074a0d8c18d003e079c19840ab844a06c40e58b57031a0de4055801f03d3115c0bb81e881231fa4349405780ae0242081c0570205008e02b8022844b015c5d8422180ae1e6201bc057006d067602b819c8117015c04540c580ae031210fc057079d086602b8414812b015c04a421180ae2eda104c0570519080602b852e83ff015c2e541f580ae08220f9c057252107b602b864283d7015c10841e780ae2ff20f1c0571619078602b8ade83bf015c46841dd80ae320a0ecc057199d075e02b8cbc83a7015c58b41cb80ae30c20e0c05716e906ee02b8afa8373015c62c41b180ae30220d6c05718e906a602b8c66834f015c4a741a180ae257a0cdc05715d1066602b8ad28327015c585418d80ae2eea0c5c05716c9061e02b8b84830b015c51b418180ae29f20b6c05719f905ae02b8ba882cf015c5a8416580ae29b20b0c0571779057e02b89a0828f015c503414580ae287a0a0c057154104f602b8a2e8277015c4b9413380ae27a2095c0571401049e02b89ae8247015c4c3411f80ae26aa08cc0571951041e10081fe81f7115c00f40f789be03da077c0ef025503ae731801e81cb138c07240a78996007a04bd007003d02465de8bbb17da2dd2011c02305da024444487f281230bb42708023012202944088bb10502004c0c380a7091a17ac1bd803b1b52217c219874d0ed21d1c37b80970771029e0118091248e029c97181070b7e02bc0b78177136e23a40b440a785da008c04884e1014a20445d88da906fa029c6d484630bd60e0c2198491238d029e011809109c2029487480910046138405284fd2229024617681190fe62c340118bb116a2138417686450fae1f7436193830ece1bdc9e8815d2106068c971811b012236a41be84091bea0fa42278317003d012e1bd81088047029c1768bb10096123425280230fe617ac1bd87f70a2636a42d2801e80970bb407d8ce502b6012c075818481f704bc3f980fb003e17ac24887f7004617946d440fb825e1fcc08d86450fba1d9c2b940a7814e138407d85270a4213e40e192d9034614fc8ed81b919b6018a07dc2ed06822c3408c87f309c22ec41bd80fb00c6322c76440fb97620bb408c87f306f617ac2288853091a2c34270867b024e047a053c2ed02321fcc2708bb1161a0d0407d885306f6029c33d8123024f0bb406980f71022155c5dd41238bd61144246811f927636a2053c063014e336c74d8ec881f70d0408c84e10a4e047c07d8063014e4b648ed8cda823f1fcc2f5849106f64d648cb410d89de017c3eb86151c69042e8928289204d04268b4835121c5008669580210a4d041e057879e81ff0b3c2f5400380062a2a07ec00312ad03ee0018cd081ef000c1ce40f380063d4a076c00303d903ae00186f881d3000c62640e58006280a070c00317b9034e00182d4819b000c18340c1800648b2034c00300d102a60018d72814f000c66440a580062c8a04dc003135901ee001938c80e3000c14d406380061a12030c4d9003d017616582d11511015e18c86a309322e2a023c01313d5007e00f8b58808309bc2dc832502460b1c12c4039a62a043200fc039003e004c4fa8041095249846e7811707b610ac2758b9d22e22e62020c04116f22e5c5ca80c1170d010600989f500722e5c00f81eb008218dc08a8b8706ea2e545cc86ad1739010656c863d0232140c6e7403d800626ea01bc5c30b9a02a200fcb59006e2b1c01b8aa9007a007c25491332626197c5ce889b173100f65cb803916b200f40098b9513ea2e1c08a80c116f100f65ce8b95007a) (ReplayFast.packedGroup 6 0x123c3f9406fa2ce195c5aa4069806e0104025801b015e04d402082e3027203ec112801b08fa0bec1ba81f9036d012e09b80a4808301040ae801b031a00dc0258069000a35ac12e8273038101a601b867701a60894322804102ba02740f0828e809b047c5aa888116f5012e020815d044a006c0c680370cee0664025804d01a62b6c27781110fe50136322804d08a61fca026cbf10381012e00d80370cee248c05740418036063401b8005044a0ca412e804101ca012a020c0370006089400294110c8a1f743b3808b0ae61fca00dc037000a30dc001867704de35dc194863d0c620bac00d8df70082033c0df804d09d201a40a9404d8b7a3a02020cebb186e09fc026879e803700dc1588211000a19646bb82eb1d76170c001801b033226c461b86771bee046c31882db0c7a07e408780ed05e6248c0ba871903c23b8a01bc09f00de254c001804104de16e404782251bee3a040fc805509d230ac2178036813f1e7c020406f800601043cf826f064a0ba417589b1065216e4047804d00de05dc04f80ad07d5027e059801d223101be137832505d626c419485b9221a05e4740404d84de0c9417583291362033c04f910d02ea30aa020c18d02c2171c02082250a5a1914429806f00920664a2087d70fba4b5c3ce86fd24220eec275804d01c218f408680a680df089429686450d861bac05e8199285604aa020c161044a0634296864500060a0418686c30fae1f7433c86eb0dfa1a94908871d0ece1b8c2e391e725ae097405e8199008250ac03780e102420bcc10281fb01e60cbc194815d0566064478481af069a038c0ef81e501ce17e2079c64524ea18544a640e98c360a9a070c61b05b6185c02640579d6e11da01ec0470a1a0b2201bd42d0421005601b80e9007a00dc1128057002a080c9018187038232540e2403d806e000c7dc81fe802b038400a80031f7100560708003006e005411280571d3a35a40e981f3032606ec47787690eca1bac3c380f30b6a00f499e813281e72b2418984350f95038607480379d3a00da066c3d70a4101ee67c83d680af000c0b2403d80ae026c024819308a62b24277803d062606ec21a8003002a01ec4359449139208443c283bb0a6a48442d585c3019901ee0248d68807b0894024819300ae114c01e81bb00922b240c9849b1275015e33b814300c5012e07088f28007000c07e804b00ae34841978145044a4d4c03d885303820ef42e388f125a611b203dc04b0006015c33b80f3065e05140ae83c703b1015e001805700f6113c50e407b8006012c0a2815d044a01ec19282db10a600ec08080fd81fa0632080c6450a5a1d243bd9217038101ee001804b028a057433b80f3044a0974137818d0a5a00ec03d87ab0dfa1c8c3f6921703721afc0d6405780ae35dc192825d04ce089433b800301e6012c0a28103031a05bc0ae877f0c8a2fc429686451c763d241dd81e702d20402081c18d0a5a191430a84530232040c18f86fd0fda1a3c2578e3a80af015c001410d90a61d2404ec45501fd01ee2cb92c303cd012e00184e10346000c025805785c600da025c00306560a5417b803780460662001c0e9006e050c0a2807b0006015c1944003800600dc0a181450096015e14c81a280970cbc0c68143028a0cac31e86310c7605fc00f83bb07f208043d48977058615e41084003806e050c0014037844a191402b8037009609bc70f83290c760cbc0028d8902da170c1a9404b81d2015c112818d0096001404e80e1877a070204ec52d0c8a081a025c161006f03a402b8037031a012c0d48a9503ad012e0c682250a5a19145f681b917da17c422a865b00961fa43d2943912ca479a01bc22500ae19142dc826f1c3e0ca401b82e3065e06641a98ada80af083c02b816d039602740cc8049030a0b4429881e10b16462a04ecadb00af083c04e80e900ad0276070819902ba043475d85c3013904360ae82250c8a0cbc08640e1841e05cc0708056841f057407081c1000a083c0c6801b1d7606642e18adb013b2c1404e420f844a0014296820f0efa4a0c37e809d25863ab40cc420f877a37ec4e081d6840f292c194420181a20ca20f5c45108e107a61bd822483cf171c0d640a78272029a0dbc4bf031906c64a9844c834303ec09c8478832f01840bc8196803f133400f4197899e007a0bfc4d1003d05ee269801e82f30f4400f417782f2007a0bac3d3003d057e1e6801e829f05ec00f414582ee007a0a1c4db003d04e626b801e826f135400f412988de061a03ec04900f9042e5ea8224819b30e40e9406f85da1fca026d1e71dfa23c2025c1ad09e230e49ce82010b8622340c64045894a0e02007c06f001e4004141900e801f003c143403f92c2057a00dc0051add00460d081d10301002e07c842b256a4a2400581370c0248ec026803f0022082c89b8446802310ac95a80cd2512002c09b86010b1e48ec00d804d007e08bc34c804b002617c408583910022125424889d516f610f42b48044802344a48e0914322fa40bc2e28010821728e44ec8a2506f612441c6404ba512012c21e8013171a288451481291435012e0098a21145214f4513403f8d3212340a784a70952004c025810b007e0e444f9403fa38a422c2e2803e810f2e344eb8a290de2278a025c08725320d044f5813902862d5c510804b1451050e1c889fa8273))) (q (ReplayFast.packedGroup 6 0x47ac8c18495123d002e00180350272137429880c30cd20e6c10a84ef02e2000c895912f07520e947ac800b225900d600184dd01860b22013cb73006a01740134035886e2a92017c431086e301a014c003000a00a433480130006030c32281390fae4a0c04387b908aa13d45f984b7065e27ac0ae832705b64cc44fd402980064734002c0030186137427185810afe19b43168651005e00141cd8028800b000c32284dd018604e4271832f0f8600141bc805f17e6314a017cbab005e2b245978b11010a194a017c64925421ecc5d78ba116de087416b4029800619b431684e30afe030c09c86450fae4844014911b000a2e342e18af680530de45a9802381620e845964005827219143eb92830d0618cc94e911b0b56186400284b4802b245c23b93af0e96005401180030ce20f6c7b18c3d04a2116a011c0032266111200ac4770e9611ec9d7800f002a000c2128683054a030c07a401588ee245c23d93af002a000c06180030cda197c31881390a6219c47b19249019e254c092910d064e00f200bc0470a1900560018715000611dc34180110cbe00bc7b140118cda000a007d2070022003c23d4011a40e01441da400f80b2014c22d40098d2e000e004800303c200e4112864510a61f7407f873d08aa027a001c009000600dc0078069002a00446d48e11044a0de4001864508620252008c03700d2000c02485d5183a04d4075400f817a293c0248003044a004400780170ac2084200bc0391b5615f40f183410b264692008c00900060894322803703da1b14052870906f20f8c1dd80a6801f000c11280a10319002601b800900d2003c0cc8225000607041bc92510e76209c0b2400f806e002403480030092175460e81350415002605e8199000608943228037004617ac01f802902ce129444280fb0305000e01c82250c8a000c004800f16ae01cc049400f808617ac0218003044a191470880c50d350026020803709c6089407d800f00d2004402493050baa07e410b82d9006a00cc0048ef90319004600182250c8a4a843b78e11002217ac24a86dc8023010400180171c2200fc01b800f00d203ec001804109c600e4112801103a22d5c03984f1241e20d43e34017800601041128645159204ec0cd81d3092a1dda007c017001d010e02080ac802f0bb4001816b0449003e02080ad0331000e020800f0006005c92a80298122059a00bc037006200ac022400f808202b401b8039094a13140b280430052023400b8089043649540074043844a059401b84a5098a010402285eb10a60664021853b24aa02440b3827514e20eec0bc845509ea031a021c203006e191404b818d006e17ac25284e301f613d46f888110b7610f44b6836909863e9a020c041006e09940cc4041802a008c02082ed0bd605940218e10808301042fe80368083008c02082ed006e08940c6804f015604740b0404f844a0054027816681271f7439e8e02809f1914199804f11fe2fcc0a0404f806e03ec549837504be0592020c023002a2d5c0e580410302010e0f182250cb600dc2718645278a017c3f480fb01b1010600a803709c600e42df81e3068235940314039808200e400a81e3044a0bb401185eb009e384201cc037015a08941c7809102ce01a40b28199007203ec09c82030bd619143ee871d012e384427880430f8e0bcc296811b031a068404e848d263e36a2021c2250c8a02b401b838f0122059c034816525421fa42f58199040600e407d80971c224f1461c82bb084e19e4371803f00ce186c17082df05de0a9c0c591d106ae010c19b809302a9025e32287dd0e3a1294779891702360dd407482f2807300dc05685eb09ea11541c7809102ce01a40b28853044a00fc0c5820300ce191414793750d86031c3ce81b506960cd41a4835b083e15d43c182930b220f140498038812302b42f5830d03c6024487f803e81230c341a081e3006e02b42f58853044a02bc252809109d6025c61d86128123078c429810b012102be2f5864518463842056c03710a6004c024928f026a425c0a38209015a03ec0d08f2d091a087c4098184815b04f487f81a6814f03ec09c8963011502561b5809526bd02960dc836b0351027e0628488813b138c07d817912c605e40454057827203ec02b81a0811f0e4481f408b81f6029a037c0db0a01013692b80cc808302f40cc4037817a066401b818b017a1fcc56d84430bd500de05e87f3008202f401b871b03a500de011818b008202f45f586c50e22258401b80fe808307a40c34037824207aa012c3bb134e05e200dc8ef200a47d2006c67700264b6c4f5800c800b13d45c64003806e006c020804b00d2009402481a5000a50440bb814f02ba35ac133826b05c6012c112818d186e16f4001808b009a046c17d81f9052a084c019806f03e90136112852d0c8a01344408b57033a196c27884511d7e1d8c7698e010eda1a740e681cf0bae176424581050261022e001812280df0184997815f082100960348037000a000c0cc80250c7a0c9c0ae808f0116089432286790dc601bc0ee8f6516ad023e01b804100963842012c01b006e010402580691c22000c012808b823e03c40934025844a191436287350cf21b8c0cc808b011e39f40e884eb004a1fca047c6450fba1d9c6068b54804b00940c8815d02f5022e24d87f280df089432284f100de) (q (ReplayFast.packedGroup 6 0x18dc08a85e7094e00b48f591d723de3ef424a803c809f000c00b84a7000a13ac29880fb08ee0dd401b86490f3a35f401e836b1749012600184a7000a170498940479d4a2ee2022c1790eb10106001800b0036007c25380050082149c1644041800600fc00d801f001e129c24a8423069a43f2003c007128100365c8800d174d006e001801b0026091c00589dd007e010456484a907b60122020c0130886091a00dc0470922006c22880130081006e00194190006011c00d804f095212440228bab11d62e82027c047009312441cd91d5072227f45d540478036003c00186470d9a2e341ed848d13fa2e2a022c37b03de14f45d1401b8026006c4f98003003601140d98b8b0f62297a022cb910037000c248803f0c8e118c009801b1dbe0114023869b174d011e0018edf0922002c0d980471742298c3ca4047888600fa022c0031dbe004c097401b8006124402289ff251227e400d89fa808b000c24885810afe2ed45d7801b86f6006a020ca6913f100fe0228041007e2d5a022c0130006197c49f89ec8083000c4c7804116ae0e6c8ea839116bd0106001800b0082197c1ed9313059212545ab404180062d5c2488b550082011466e84eb16c645c45af4045892a2d6a021c00300160dcc16440418006004c9448b57007e44cc4f6403f800612342538b5516ba0dec47787690de647d45af403d9afa2e3a017c66b000500b6002923d258100361c8849523a9001e001802d000e128c92e800d007a00bc05b400d801a00f65628235053a00be003802d005e171c01e402f805e1914565402f8cb600bc01ec0f7159d00e61c8858723bd00be0018f8706761e72003c02d1592001c01784f1092a00fc01c849509e22b9c21b88e3041a143c0ed8ae30b861e1c56780750ef200f201fc115000500be0018115162a0f2c001863716221b4c5c64007801a00bc564802d09e2125400380398d8e1e1c3c487850ef21cf49088c390072118404e865b011e2b3201ec3bb240a05e201cc5c3159213c401c8acf0b8e459c3228b2e807301d4288809c800f2b2424a84f10cb62b9c4ef8437017e076c450820d27962b545678ae30b860cbc75d8535007a291c0fe8006805f000c944802f0026277a017cac9005a00343638785242230e424b85d30026279a016c02f005a00e401f8aed171a0c8c588403f959200fc218801313c100fe564836b007b004c1b640398006028c016c003005a1374251802f022e4c4c317847706ea00e42158cdd09d600f401f8af305222be201fc43306462cba01ecaf508662cd201cc02f006f2b2c56881ef159900b600184a7226602142228ac9005a2b12017c0030c6e000c94480030cbe129c9898ac9088a0214006802d892a3c9c6e4402996aa2e0c5bf851d16f9007e00989f080331b345c640178cb2196c5c6400f802627ca006c01313c5002e0178003003e030c01c8f05027e004c007800b0092005c006803700320e6c05a814d05fa00b43988cb50b7615dc0148055080601c4089402d8006005c007801f00320e6c2998039006e071c06d80c31e0a004c005803f073601242c3802d0ad100a6007800b009206240148947180a251201bc003018600e401b8395029100de001801f247a012400b800d018600e47828013001e002c06d81c7006e0e0c2dd802d0006030c1c183fd1c4500b62dd80170c1217bc0168196806f007c91e8017001e002c02487310b0e14ca00fc003006e030c01c8f050026003c0059289002e00640e38731007a00fc3ea8383003e00b60168516807f004c007800b0092438c08491952332142c507403d800600e400c81c7251200dc0618f050016012400987b70ad22c94016801f80c2065c00f8e530611006600c8038806f00e401e82fd12ea036c01b403d809200e435980db003100e601c803d091a005c0ac403d8006002c02480130186003c00b8153023604b401e8a2701ae2dea01ec049007a389c6fc8b56807b2d540e889448073002c0248013001e00e400180490026030c00589f313ee123c4f8403993ee3a444f94037809202ea01acb8d09e22e8a005c00f0006005c989865f0952002c1a080130c56030c024837301a60e0c2b491971eea0ea41cd9190805f002c1a0402d809213d42778a26802f012400b80f90059005e0248699002e2dc409688c300b6067a00bc049002e00b646193f7062900a60058341009206ac0c480131291005e00180cf0092005c57283d7026e0b9a00bc0030052030c0248525005a005c5bd801300fa1244513401780160d040248016805b00a403b80cf0196055c0a4802d267100a6067815105f20544024869900160d045f2800f031201240098942801f002c02480468017002c001800f1dbd009e00181d50136111200ac0030af60e6a007c015001e39140a58f0503e10056007800b02b2000c00782e305ee391402c804924760202005c0031c8a030c08d800a801f000c722811b0cce000c98984a70017004c02482ed13da091c4fb87d113e1001600186710006138c34180c3000a002c2c0866d0c5e003c00a838708ea0e149ee815a8017473c00180050cda18bc00a847509ca138c341815b187a244a002c13909ba0014014853100162d6c0018b570272137427184ed092a009c334839b133630ca013c445005e47aa005c13909ba14c4271803500161114013843109de) (ReplayFast.packedGroup 6 0x3800d000a00045c5837b00b500060018005001a001c0008017091a020c000848d09e20024475839123f60dec5d7400997560004246837b00da382a002c00d000e000400b800300120014246800f16ae002c5ad802b09e233a41bd8051186616ec1c881bd1fce1d9438b91050fde26749e2809b2731002e000848d00162b245718ae109e20e445a7400f800a003411a800f06f6004438d824680230004006800f06f6000c246801119d22e22008c001001a003c1bd8007091a33a45c6832316d2003c000800d06f612346748a9d171e003c0008007091a0034002802b06f633a45c686f1008e18b431580250fc2150452f80c102c633644bd83412095003e0068003171603c45d0400d800600240028b7b001a00ac0058539000212345bb819511ba16ec5b3400d8012000c5bd8007000212345bb8b7f11d62e0a004c01b0001001e0188005003a00ba002c00100360004246801f000a270c0074003806e0006004839b0002002c007802307220034001800f000e1244464801e800f00648ee4003800e000428c8002801b003c011839100260b2424a84f100e608c2003c009002200040058013001e273c0118391000e0b2424a8215000a0e6c894820313b9001e0058001001e004c0088035009218ac003849121ce007a003c04500460e444e78587042a001429580d3001a37bc00f802d000e080c89440118002002c0048013001e008c0108035002a004400283910c62009c019801f09220dec01491c109d625b41c14033804200440058001001200d400a863100fe009a014d1dd00520d044f591a0805301ec02540278046003c1c880130592125427891dd00e614048d081c3064e27aa010c0010012008c0078021073600e2011c01313f50086000800f092a010a006c01313dd001600989f8800300040068041007a0084002803f16bd0086000800516ae00848b8801989d613d409b8520800b009c000800d000a254c01a858f008203240d88521006649fc008862f068211240118477007600fc22f86310392006427580210016017c030802919de11448b8895b177e2942019c041000a254c000800d019206c4008862f0682112402680230a42034416180d5039200fc316839b006a09a40bf814f004e163c0fb80790065009e8fe8004804719dc02e40058002003402980f9007e0e6c0588b2d00420104002805509d6113402484490c5e18b4011847708f2013c1ff814b0eb2009c02b848522e22e3202bd07f069641d2013c3ff01320e6c058806b020e0164242907f20ed008e020803f00c22cb2002c05300f20004006803f0736008c020800b0d060014008863125f204240548327004e3c1479f815680ab010401f839b01622cb4011805500b61214240907f20f101560208001001a1484398803f1462015402d40538002003402080b9222a033c9d08730804300fc02080211722018c02b8b2d008200fc02980351722018c02b80490c620004006834112a647f422480c900f2163c01d852108be072400c811319de29aa031c04100a60124315862f0002003400288c908ee02e427e805d87fe018a029c0410002003401ec7310d164452010c04116c50006215803f0082000401085250a4e34ac008839b000a138409b8631044630f402f805701ba01940298b2d01be014401e4021802e01bc0108ba70b9a01a402e806712161fac39f854b0a562e8202ec3ab00b9019e5ad834d21f600b4033402180de10ac21b8b9107221254278807100e600841a68b6280e74a9c35d4071873643ea010c39b00c90006215803f00820084000806900df2e8c036c43717690006020842b004200fc1ba805d247a08d487d917d06a200048f0806d23ba142c5ad406d80de17b2000d17d085610748758c2f119a142c00091dd254e468202ec05d00b501a61cf839100b5019e21b8b7b17121c045d0406180ae017e02d8b8b06f62dda02ec4951742446c5d1405b96ae2e345c886b9171501665c6842b06ea07ba02bc49100510156248849516f5014e0548064807b471c83291c122f243d481480670832063c07740098012007401e91ce80a32d541bd83771805000e1738002809f1a840014049a626000a023ca85000501169308002808344cc001403f87b6000a01ec669000500de2548002806b19c400140318cbe000a015c581000500762bf80028037129c0014019927a0d02006c0030036004c006801916fe04a499440198006006c005800d158614e402086cd170606cc5be86f114b900360018041007e129c08a8637000a007401580190c7218b423c93131f760032015c003007e010408a8637003a129c002802b02fa00d200ec003094e002c3aa8375006e192436192a10d4a00743308f8724162ecc2dc8a66803b2ed488d8bae8033000c0208637002e129c0028115007e002c00c80350062007422c909908ee0dd423480370c9200f466e808b001a01b42b285aa807b13ac3ac93750f3a0d2c6be8046806b000c2538005006a4c4c3179306806b000c253804100ae18dc016853100da01048f591d707520e847ca8fcd239100660018041094e18dc016811500920034022853100da3cac8f591d71f7a125400c8b90801b000c02084a70c6e00b408a803f0016179c027803d006a00342e686611e664a8201ec0030082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40009 : (runProg 6 (evenMask 217) (s40009,get4 s40009 0) p40009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h88 h91 h94 h100 h103 h107 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4071 u96 96),Z6975,(R u1 Z4 1)⟩,⟨Z879,(R (R Z5100 u27 27) u91 91),Z879,Z879⟩,⟨Z1963,(R Z5601 u96 96),Z1963,Z1963⟩,⟨Z2910,Z6264,Z2910,Z2910⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4330 u27 27) u91 91),(R Z7244 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5259 u107 107),Z1076,Z1076⟩,⟨Z2194,(R Z5758 u107 107),Z2194,Z2194⟩,⟨(R u126 Z3205 126),(R Z6444 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4607 u107 107),(R (R Z7484 u52 52) u80 80),(R u1 Z392 1)⟩,⟨(R u28 Z1407 28),Z5375,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z5854 u114 114),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3524,Z6628,Z3524,Z3524⟩⟩,⟨⟨Z649,(R (R Z4961 u27 27) u91 91),(R Z7723 u88 88),Z649⟩,⟨Z1756,(R (R Z5469 u27 27) u91 91),Z1756,Z1756⟩,⟨Z2710,Z6068,Z2710,Z2710⟩,⟨Z3741,Z6855,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u27 27) u91 91),Z7006,(R u65 Z25 65)⟩,⟨Z940,(R Z5148 u107 107),Z940,Z940⟩,⟨(R u7 Z1992 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z6318 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z286,(R (R Z4362 u27 27) u91 91),Z7334,Z286⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5283 u107 107),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u36 Z2259 36),Z5780,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3328,(R Z6500 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4674 u114 114),Z7536,Z459⟩,⟨Z1487,Z5395,Z1487,Z1487⟩,⟨(R (R Z2503 u80 80) u128 128),Z5956,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3583,(R Z6666 u52 52),Z3583,Z3583⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4989 u96 96),Z7778,(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1820 36),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2751,(R Z6110 u80 80),Z2751,Z2751⟩,⟨Z3789,Z6885,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,Z7030,(R u1 Z41 1)⟩,⟨(R u28 Z978 28),Z5187,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2072,(R Z5648 u96 96),Z2072,Z2072⟩,⟨Z2965,Z6356,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z307 7),(R Z4439 u96 96),Z7377,(R u7 Z307 7)⟩,⟨(R u71 Z1171 71),(R (R Z5316 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2330,(R (R Z5803 u107 107) u114 114),Z2330,Z2330⟩,⟨Z3385,(R Z6530 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4905,Z7605,(R (R Z514 u12 12) u27 27)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5421 u27 27) u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R (R Z2583 u52 52) u54 54),Z5993,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3647,(R Z6704 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R Z5044 u114 114),Z7799,(R u71 Z745 71)⟩,⟨Z1888,(R (R Z5512 u96 96) u107 107),Z1888,Z1888⟩,⟨(R Z2821 u114 114),(R Z6162 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3837,Z6908,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4278 u107 107),Z7142,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5214 u27 27) u91 91),Z1044,Z1044⟩,⟨(R Z2131 u107 107),(R Z5732 u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6398,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4543,(R (R Z7441 u80 80) u88 88),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R Z5346 u96 96) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2390 126),(R Z5826 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,Z6589,Z3456,Z3456⟩⟩,⟨⟨Z615,(R (R Z4937 u27 27) u91 91),Z7659,Z615⟩,⟨(R u65 Z1689 65),(R (R (R Z5439 u27 27) u91 91) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6029,Z2651,Z2651⟩,⟨Z3696,Z6814,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),Z5077,Z7829,(R u1 Z823 1)⟩,⟨Z1928,Z5559,Z1928,Z1928⟩,⟨Z2855,Z6208,Z2855,Z2855⟩,⟨Z3878,(R (R Z6935 u80 80) u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4094,Z6979,(R u1 Z13 1)⟩,⟨Z892,(R Z5116 u96 96),Z892,Z892⟩,⟨Z1969,(R Z5606 u96 96),Z1969,Z1969⟩,⟨(R (R Z2928 u88 88) u128 128),Z6276,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7263 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5265,Z1088,Z1088⟩,⟨Z2210,Z5764,Z2210,Z2210⟩,⟨(R u63 Z3229 63),Z6457,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4627 u114 114),Z7505,(R u1 Z405 1)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z5379,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨Z2461,(R Z5860 u114 114),Z2461,Z2461⟩,⟨Z3531,Z6636,Z3531,Z3531⟩⟩,⟨⟨Z653,(R Z4966 u96 96),(R Z7729 u88 88),Z653⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5474 u27 27) u91 91) u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6076,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3760,(R Z6861 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4151,Z7012,(R u65 Z29 65)⟩,⟨Z950,(R (R Z5159 u107 107) u114 114),Z950,Z950⟩,⟨(R u7 Z1997 7),(R Z5629 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z6328 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R Z4371 u96 96),Z7338,Z290⟩,⟨(R u7 Z1132 7),Z5293,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2287 76),Z5786,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,(R Z6508 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z476,(R Z4683 u114 114),Z7548,Z476⟩,⟨(R Z1497 u94 94),Z5401,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3593,Z6674,Z3593,Z3593⟩⟩,⟨⟨Z705,Z5017,Z7783,Z705⟩,⟨(R u36 Z1827 36),(R (R Z5492 u27 27) u91 91),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2764,Z6118,Z2764,Z2764⟩,⟨Z3806,Z6889,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,Z7059,(R u1 Z45 1)⟩,⟨(R u28 Z987 28),Z5197,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5712,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6368,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4453 u96 96),Z7389,(R u7 Z317 7)⟩,⟨Z1187,(R (R Z5320 u27 27) u91 91),Z1187,Z1187⟩,⟨Z2339,(R Z5808 u107 107),Z2339,Z2339⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4914,Z7623,(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5425 u27 27) u91 91) u114 114),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2632,Z6002,Z2632,Z2632⟩,⟨Z3656,(R Z6712 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z751 71),Z5051,Z7809,(R u71 Z751 71)⟩,⟨Z1896,(R Z5516 u96 96),Z1896,Z1896⟩,⟨Z2828,Z6172,Z2828,Z2828⟩,⟨Z3859,(R Z6917 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u114 114),Z7164,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R (R Z5218 u27 27) u91 91),Z1053,Z1053⟩,⟨Z2151,(R Z5738 u114 114),Z2151,Z2151⟩,⟨(R Z3118 u128 128),(R Z6408 u88 88),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4563,(R Z7457 u80 80),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5350 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2396,Z5833,Z2396,Z2396⟩,⟨Z3471,Z6598,Z3471,Z3471⟩⟩,⟨⟨Z623,Z4944,(R Z7697 u88 88),Z623⟩,⟨(R u65 Z1698 65),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6038,Z2657,Z2657⟩,⟨Z3712,(R Z6831 u88 88),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z843 65),Z5086,(R Z7838 u52 52),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5563,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u103 103),Z6218,(R Z2874 u103 103),(R Z2874 u103 103)⟩,⟨Z3882,(R Z6945 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4103,(R Z6986 u88 88),(R u1 Z17 1)⟩,⟨Z904,(R (R Z5121 u96 96) u114 114),Z904,Z904⟩,⟨Z1974,(R (R Z5611 u96 96) u114 114),Z1974,Z1974⟩,⟨(R u57 Z2936 57),Z6292,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z247,(R (R (R Z4346 u27 27) u91 91) u114 114),(R Z7295 u80 80),Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5271 u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u36 Z2244 36),Z5770,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6468,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4643,Z7509,(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5384 u107 107) u114 114),Z1459,Z1459⟩,⟨(R (R Z2477 u46 46) u64 64),Z5874,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3546,(R Z6646 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4973 u114 114),Z7769,(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1773 36),(R (R (R Z5478 u27 27) u91 91) u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2735,Z6090,Z2735,Z2735⟩,⟨Z3776,(R Z6867 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4166 u114 114),Z7019,(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R Z5166 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u36 Z2041 36),(R Z5636 u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2957 121),(R Z6334 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,Z4391,(R Z7349 u88 88),Z294⟩,⟨(R u7 Z1141 7),(R Z5299 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,(R Z5793 u107 107),Z2310,Z2310⟩,⟨Z3357,(R Z6514 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z480 76),Z4695,(R Z7581 u88 88),(R u76 Z480 76)⟩,⟨Z1555,(R Z5406 u114 114),Z1555,Z1555⟩,⟨(R u57 Z2516 57),Z5974,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3606,(R Z6682 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R Z5030 u114 114),(R Z7789 u52 52),(R u7 Z714 7)⟩,⟨(R u36 Z1836 36),(R (R (R Z5497 u27 27) u91 91) u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2770,(R Z6128 u88 88),Z2770,Z2770⟩,⟨Z3826,Z6894,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4243,(R Z7075 u80 80),(R u65 Z65 65)⟩,⟨Z1012,Z5203,Z1012,Z1012⟩,⟨(R u57 Z2086 57),(R Z5717 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6378,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4461 u96 96),(R Z7405 u80 80),(R u71 Z321 71)⟩,⟨Z1200,(R (R Z5324 u27 27) u91 91),Z1200,Z1200⟩,⟨Z2346,(R Z5817 u114 114),Z2346,Z2346⟩,⟨Z3443,Z6578,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z587 76),Z4921,Z7629,(R u76 Z587 76)⟩,⟨(R u28 Z1623 28),(R (R Z5429 u27 27) u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2640,Z6012,Z2640,Z2640⟩,⟨Z3670,Z6725,Z3670,Z3670⟩⟩,⟨⟨Z774,(R Z5060 u96 96),(R Z7815 u52 52),Z774⟩,⟨Z1905,(R Z5533 u107 107),Z1905,Z1905⟩,⟨(R u63 Z2834 63),Z6184,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3863,Z6923,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,Z4303,(R Z7173 u80 80),Z141⟩,⟨Z1060,Z5227,Z1060,Z1060⟩,⟨(R Z2161 u46 46),Z5745,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6422,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4571,(R Z7461 u80 80),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),Z5366,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2407 63),(R Z5840 u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3500,Z6610,Z3500,Z3500⟩⟩,⟨⟨Z629,Z4948,(R Z7702 u88 88),Z629⟩,⟨(R u65 Z1704 65),(R (R Z5460 u27 27) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,Z6046,Z2661,Z2661⟩,⟨Z3719,(R (R Z6837 u52 52) u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5092 u27 27) u91 91),(R Z7849 u52 52),(R u65 Z851 65)⟩,⟨Z1954,(R Z5573 u114 114),Z1954,Z1954⟩,⟨Z2878,Z6232,Z2878,Z2878⟩,⟨Z3886,Z6955,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,Z7002,(R u65 Z21 65)⟩,⟨(R Z914 u114 114),Z5138,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u7 Z1984 7),(R (R Z5618 u96 96) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z6304 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R (R Z4356 u27 27) u91 91),Z7314,Z269⟩,⟨Z1112,(R Z5277 u107 107),Z1112,Z1112⟩,⟨(R u36 Z2250 36),(R Z5775 u114 114),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3319,Z6484,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z4659,(R (R Z7520 u52 52) u88 88),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5390,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2482,(R Z5910 u88 88),Z2482,Z2482⟩,⟨Z3563,Z6654,Z3563,Z3563⟩⟩,⟨⟨Z683,(R (R Z4982 u96 96) u107 107),Z7773,Z683⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5483 u27 27) u91 91),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6097,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,Z6878,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4183,(R Z7025 u52 52),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),(R Z5178 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z2048 36),(R (R Z5641 u96 96) u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2961 121),(R (R Z6344 u52 52) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,Z4411,Z7365,Z298⟩,⟨(R u7 Z1148 7),Z5308,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5798 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,(R Z6522 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z485,Z4711,(R (R Z7586 u52 52) u88 88),Z485⟩,⟨(R u63 Z1568 63),Z5413,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2550 121),Z5982,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z6690,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),Z5037,Z7793,(R u7 Z722 7)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5503 u27 27) u91 91),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2807 126),Z6142,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3830,Z6898,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4261 u96 96),Z7088,(R u65 Z69 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R Z5209 u27 27) u91 91) u96 96),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u121 Z2117 121),(R Z5723 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6386,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4527,(R Z7425 u80 80),(R u71 Z328 71)⟩,⟨Z1207,Z5336,Z1207,Z1207⟩,⟨(R u126 Z2382 126),Z5821,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4931 u114 114),Z7655,(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u1 Z1666 1),(R (R (R Z5435 u27 27) u91 91) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,(R Z6022 u52 52),Z2645,Z2645⟩,⟨Z3677,Z6803,Z3677,Z3677⟩⟩,⟨⟨(R Z783 u12 12),Z5068,(R Z7825 u52 52),(R Z783 u12 12)⟩,⟨(R Z1921 u103 103),Z5546,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u63 Z2840 63),Z6200,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3874,Z6927,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z4317 u27 27) u91 91) u96 96),(R Z7199 u80 80),(R u76 Z181 76)⟩,⟨Z1072,(R (R Z5241 u96 96) u114 114),Z1072,Z1072⟩,⟨Z2185,(R Z5754 u107 107),Z2185,Z2185⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6432,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R (R Z7466 u52 52) u80 80),(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5370,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2431,Z5847,Z2431,Z2431⟩,⟨Z3506,Z6620,Z3506,Z3506⟩⟩,⟨⟨Z641,(R (R Z4956 u27 27) u91 91),(R Z7708 u88 88),Z641⟩,⟨(R u36 Z1724 36),(R (R Z5465 u27 27) u91 91),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2665,Z6056,Z2665,Z2665⟩,⟨Z3735,Z6851,Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R (R Z5096 u27 27) u91 91) u114 114),Z864,Z864⟩,⟨Z1959,Z5579,Z1959,Z1959⟩,⟨(R (R Z2902 u54 54) u64 64),Z6248,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4059,Z6968,Z4059,Z4059⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,Z6976,(R u1 Z5 1)⟩,⟨Z882,(R Z5102 u96 96),Z882,Z882⟩,⟨Z1965,(R (R Z5602 u96 96) u114 114),Z1965,Z1965⟩,⟨Z2916,Z6268,Z2916,Z2916⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4331 u27 27) u91 91),Z7258,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5262 u114 114),Z1077,Z1077⟩,⟨Z2196,(R Z5759 u107 107),Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z6446,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4611 u107 107),(R (R Z7488 u52 52) u80 80),(R u1 Z398 1)⟩,⟨(R u28 Z1409 28),(R Z5376 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z5855 u114 114),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3527,Z6630,Z3527,Z3527⟩⟩,⟨⟨Z650,(R (R Z4962 u27 27) u91 91),(R Z7724 u88 88),Z650⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5470 u27 27) u91 91),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6070,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3756,Z6856,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4131 u27 27) u91 91),(R Z7007 u52 52),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),(R Z5151 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1993 7),(R Z5625 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),(R Z6320 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z287,(R (R Z4363 u27 27) u91 91),Z7335,Z287⟩,⟨(R Z1127 u94 94),Z5285,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2280,Z5781,Z2280,Z2280⟩,⟨Z3331,(R Z6502 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z469 76),(R Z4675 u114 114),(R Z7537 u52 52),(R u76 Z469 76)⟩,⟨Z1490,(R Z5397 u114 114),Z1490,Z1490⟩,⟨(R (R Z2504 u80 80) u128 128),Z5958,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3586,(R Z6668 u52 52),Z3586,Z3586⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5008,Z7779,(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1822 36),(R (R Z5489 u27 27) u91 91),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,(R Z6112 u80 80),Z2755,Z2755⟩,⟨Z3801,(R Z6886 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R Z7032 u52 52),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),Z5188,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2076,(R Z5650 u96 96),Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6358 u88 88),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4440 u96 96),Z7380,(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z5317 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R (R Z5804 u107 107) u114 114),Z2332,Z2332⟩,⟨Z3386,(R Z6532 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4906 u27 27) u91 91),Z7614,(R Z515 u12 12)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z5422 u27 27) u91 91) u107 107),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R Z2585 u54 54),Z5994,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3649,Z6706,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R Z5045 u114 114),(R Z7801 u52 52),(R u71 Z746 71)⟩,⟨Z1893,(R Z5513 u96 96),Z1893,Z1893⟩,⟨Z2825,(R Z6164 u52 52),Z2825,Z2825⟩,⟨Z3840,Z6911,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4279 u107 107),Z7145,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5215 u27 27) u91 91),Z1046,Z1046⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),Z4548,(R Z7453 u80 80),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R Z5347 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2391 126),Z5828,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,Z6592,Z3458,Z3458⟩⟩,⟨⟨Z618,Z4941,Z7661,Z618⟩,⟨(R u65 Z1692 65),(R (R (R Z5440 u27 27) u91 91) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6030,Z2652,Z2652⟩,⟨Z3707,Z6815,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z828 1),(R Z5079 u107 107),(R Z7830 u52 52),(R u1 Z828 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5560 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2858,Z6212,Z2858,Z2858⟩,⟨Z3879,(R Z6937 u80 80),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4095,(R Z6980 u52 52),(R u1 Z14 1)⟩,⟨Z895,(R Z5117 u96 96),Z895,Z895⟩,⟨Z1971,(R (R Z5608 u96 96) u107 107),Z1971,Z1971⟩,⟨(R (R Z2929 u88 88) u128 128),Z6280,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4339 u27 27) u91 91),Z7277,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),Z5266,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2212,Z5765,Z2212,Z2212⟩,⟨(R u63 Z3230 63),Z6460,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4631,Z7506,(R u65 Z415 65)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5380,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2463,Z5864,Z2463,Z2463⟩,⟨Z3533,Z6638,Z3533,Z3533⟩⟩,⟨⟨Z654,Z4968,(R (R Z7730 u52 52) u88 88),Z654⟩,⟨(R Z1763 u114 114),(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6080,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3762,Z6864,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4154 u107 107),Z7013,(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z5160 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2030,(R (R Z5632 u96 96) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2954 121),(R Z6329 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z291,Z4379,Z7340,Z291⟩,⟨(R u7 Z1135 7),Z5294,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5790 u107 107) u114 114),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3352,(R Z6510 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z477 76),(R Z4687 u114 114),Z7549,(R u76 Z477 76)⟩,⟨(R Z1498 u94 94),(R Z5403 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z6677,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),Z5019,(R Z7785 u52 52),(R u7 Z707 7)⟩,⟨(R u36 Z1829 36),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2766,Z6120,Z2766,Z2766⟩,⟨Z3808,(R Z6890 u88 88),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4231 u114 114),(R (R Z7071 u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z999,Z5198,Z999,Z999⟩,⟨(R Z2080 u103 103),Z5713,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6370,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4455 u96 96),(R Z7390 u52 52),(R u71 Z318 71)⟩,⟨Z1193,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1193,Z1193⟩,⟨Z2342,(R Z5811 u107 107),Z2342,Z2342⟩,⟨Z3425,Z6574,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),(R Z4915 u114 114),Z7624,(R u76 Z574 76)⟩,⟨(R u28 Z1611 28),(R (R Z5426 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2634 u52 52),Z6006,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3658,Z6713,Z3658,Z3658⟩⟩,⟨⟨(R Z754 u80 80),Z5052,(R Z7810 u52 52),(R Z754 u80 80)⟩,⟨Z1897,(R Z5517 u96 96),Z1897,Z1897⟩,⟨Z2829,(R Z6176 u80 80),Z2829,Z2829⟩,⟨Z3860,Z6919,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4295,Z7166,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z5219 u27 27) u91 91),Z1054,Z1054⟩,⟨(R Z2157 u46 46),(R Z5739 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6416,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4566 u114 114),(R Z7458 u80 80),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5363,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z5835,Z2401,Z2401⟩,⟨Z3472,Z6600,Z3472,Z3472⟩⟩,⟨⟨Z625,Z4945,(R Z7698 u88 88),Z625⟩,⟨(R u65 Z1700 65),(R (R Z5456 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6040,Z2658,Z2658⟩,⟨Z3713,(R Z6832 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5088 u27 27) u91 91),Z7843,(R u65 Z845 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5566 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6224,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,⟨Z3883,Z6952,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4106,(R Z6988 u88 88),(R u1 Z18 1)⟩,⟨Z907,(R Z5123 u96 96),Z907,Z907⟩,⟨Z1975,(R Z5613 u96 96),Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6294 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z261,(R (R (R Z4347 u27 27) u91 91) u114 114),(R Z7298 u80 80),Z261⟩,⟨(R (R Z1102 u30 30) u54 54),Z5272,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2245,Z5771,Z2245,Z2245⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6472,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R Z7515 u88 88),(R u65 Z427 65)⟩,⟨Z1461,(R Z5386 u107 107),Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z5886,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3547,(R Z6648 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4975,Z7770,(R (R Z676 u30 30) u46 46)⟩,⟨Z1791,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1791,Z1791⟩,⟨Z2738,Z6092,Z2738,Z2738⟩,⟨Z3778,Z6874,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4167 u114 114),Z7021,(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z5168,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u36 Z2042 36),(R (R Z5638 u96 96) u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2958 121),(R Z6338 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z295,Z4392,(R Z7350 u88 88),Z295⟩,⟨(R u7 Z1143 7),(R Z5301 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2313,(R Z5794 u107 107),Z2313,Z2313⟩,⟨Z3372,(R Z6516 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z481 76),Z4699,(R Z7582 u88 88),(R u76 Z481 76)⟩,⟨(R u63 Z1557 63),Z5408,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z6685,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),Z5032,Z7790,(R u7 Z716 7)⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5499 u27 27) u91 91),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2771,Z6134,Z2771,Z2771⟩,⟨Z3827,Z6895,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4254 u27 27) u91 91),(R Z7077 u80 80),(R u65 Z66 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5204,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u57 Z2089 57),(R Z5718 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6380,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4463 u96 96),(R Z7417 u80 80),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5325 u27 27) u91 91),Z1203,Z1203⟩,⟨Z2347,Z5818,Z2347,Z2347⟩,⟨Z3445,Z6580,Z3445,Z3445⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z4922 u27 27) u91 91),(R Z7636 u88 88),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5432 u27 27) u91 91) u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2642,Z6014,Z2642,Z2642⟩,⟨Z3671,Z6761,Z3671,Z3671⟩⟩,⟨⟨(R Z779 u12 12),Z5062,(R Z7817 u52 52),(R Z779 u12 12)⟩,⟨Z1914,Z5534,Z1914,Z1914⟩,⟨(R u63 Z2836 63),Z6188,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3866,Z6924,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4307,Z7179,(R u36 Z157 36)⟩,⟨Z1064,Z5231,Z1064,Z1064⟩,⟨(R Z2162 u46 46),Z5748,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6424,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4574,(R Z7463 u80 80),(R u7 Z344 7)⟩,⟨(R Z1313 u30 30),(R Z5367 u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u63 Z2409 63),(R Z5841 u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,Z6612,Z3501,Z3501⟩⟩,⟨⟨Z631,Z4950,(R (R Z7703 u52 52) u88 88),Z631⟩,⟨Z1706,(R (R Z5461 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2662,Z6048,Z2662,Z2662⟩,⟨Z3721,(R Z6838 u88 88),Z3721,Z3721⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5093 u27 27) u91 91) u107 107),(R Z7851 u52 52),(R u65 Z854 65)⟩,⟨Z1955,(R Z5574 u114 114),Z1955,Z1955⟩,⟨Z2888,(R Z6236 u80 80),Z2888,Z2888⟩,⟨(R Z3951 u114 114),Z6959,(R Z3951 u114 114),(R Z3951 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,Z7003,(R u65 Z22 65)⟩,⟨(R Z915 u114 114),(R Z5139 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1986 7),(R (R (R Z5619 u96 96) u107 107) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R Z6306 u80 80) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R Z4358 u27 27) u91 91),Z7323,Z270⟩,⟨Z1121,(R Z5278 u107 107),Z1121,Z1121⟩,⟨(R u36 Z2253 36),(R Z5776 u114 114),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3322,(R Z6488 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z440,Z4663,Z7533,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5391 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2485,Z5918,Z2485,Z2485⟩,⟨Z3564,Z6656,Z3564,Z3564⟩⟩,⟨⟨Z685,(R Z4983 u96 96),(R Z7774 u52 52),Z685⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5484 u27 27) u91 91),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6098,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3784,(R Z6879 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4195 u27 27) u91 91),Z7026,(R u1 Z38 1)⟩,⟨Z973,(R Z5181 u114 114),Z973,Z973⟩,⟨Z2054,(R Z5643 u96 96),Z2054,Z2054⟩,⟨(R u121 Z2962 121),(R Z6348 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4427 u96 96),Z7367,(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z5310,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5799 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,(R Z6524 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z486,Z4715,Z7597,Z486⟩,⟨(R u63 Z1569 63),Z5415,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2551 121),Z5984,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,(R Z6694 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),Z5038,(R Z7794 u52 52),(R u7 Z723 7)⟩,⟨Z1871,(R (R Z5504 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6150,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3832,(R Z6899 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4263 u96 96),Z7089,(R u65 Z70 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5211 u27 27) u91 91),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u121 Z2119 121),Z5725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6390,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4531 u114 114),(R Z7428 u80 80),(R u71 Z330 71)⟩,⟨Z1235,(R Z5342 u96 96),Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z5823 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,Z6585,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4932,Z7656,(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R (R (R Z5436 u27 27) u91 91) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z6024 u52 52),Z2646,Z2646⟩,⟨Z3679,(R Z6804 u52 52),Z3679,Z3679⟩⟩,⟨⟨Z811,Z5071,Z7826,Z811⟩,⟨Z1922,Z5547,Z1922,Z1922⟩,⟨(R u63 Z2842 63),Z6202,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3875,Z6928,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z4319 u27 27) u91 91) u96 96),Z7223,(R u76 Z184 76)⟩,⟨Z1073,(R Z5243 u96 96),Z1073,Z1073⟩,⟨Z2186,(R (R Z5755 u107 107) u114 114),Z2186,Z2186⟩,⟨(R u126 Z3197 126),Z6434,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4591 u107 107),(R Z7470 u80 80),(R (R Z386 u80 80) u88 88)⟩,⟨(R Z1339 u94 94),Z5371,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z5848,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3517,(R Z6622 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z644,(R (R (R Z4957 u27 27) u91 91) u107 107),(R (R Z7710 u52 52) u88 88),Z644⟩,⟨(R u36 Z1726 36),(R (R Z5466 u27 27) u91 91),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2697,(R Z6058 u88 88),Z2697,Z2697⟩,⟨Z3737,Z6852,Z3737,Z3737⟩⟩,⟨⟨Z873,(R (R Z5097 u27 27) u91 91),Z873,Z873⟩,⟨Z1960,Z5582,Z1960,Z1960⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6252 u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4062 u27 27) u91 91),Z6970,(R (R Z4062 u27 27) u91 91),(R (R Z4062 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,Z6977,(R u1 Z6 1)⟩,⟨Z884,Z5111,Z884,Z884⟩,⟨Z1966,(R Z5604 u96 96),Z1966,Z1966⟩,⟨(R Z2925 u128 128),Z6272,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4334 u27 27) u91 91) u107 107),Z7261,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5263,Z1079,Z1079⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6448,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4615 u107 107),Z7495,(R u1 Z401 1)⟩,⟨(R u28 Z1412 28),Z5377,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2454,(R Z5857 u114 114),Z2454,Z2454⟩,⟨Z3528,Z6632,Z3528,Z3528⟩⟩,⟨⟨Z651,(R (R Z4963 u27 27) u91 91),(R Z7727 u88 88),Z651⟩,⟨(R Z1760 u100 100),(R (R Z5471 u27 27) u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2714 u114 114),Z6072,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3758,Z6858,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4139 u96 96),Z7008,(R u65 Z27 65)⟩,⟨(R Z943 u27 27),Z5152,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1995 7),(R (R Z5626 u96 96) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z6322 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z288,(R (R Z4364 u27 27) u91 91),Z7336,Z288⟩,⟨(R (R Z1128 u88 88) u94 94),Z5288,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u76 Z2281 76),Z5783,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,(R Z6504 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z470 76),(R Z4679 u114 114),Z7539,(R u76 Z470 76)⟩,⟨(R Z1495 u94 94),Z5399,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5960,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3589,Z6672,Z3589,Z3589⟩⟩,⟨⟨(R Z703 u94 94),Z5010,(R Z7780 u52 52),(R Z703 u94 94)⟩,⟨(R u36 Z1823 36),(R (R Z5490 u27 27) u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2757,Z6114,Z2757,Z2757⟩,⟨Z3803,Z6887,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u107 107),Z7035,(R u1 Z43 1)⟩,⟨Z982,(R (R Z5193 u27 27) u91 91),Z982,Z982⟩,⟨(R (R Z2077 u100 100) u103 103),Z5710,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6360 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4443 u96 96),Z7383,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,(R (R Z5805 u107 107) u114 114),Z2334,Z2334⟩,⟨Z3388,Z6569,Z3388,Z3388⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4911,Z7615,(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5423 u27 27) u91 91),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5996,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3651,Z6708,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),Z5047,Z7802,(R u71 Z748 71)⟩,⟨Z1894,(R Z5514 u96 96),Z1894,Z1894⟩,⟨Z2826,Z6166,Z2826,Z2826⟩,⟨Z3854,Z6914,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4286,Z7148,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z5216 u27 27) u91 91) u114 114),Z1049,Z1049⟩,⟨Z2138,Z5734,Z2138,Z2138⟩,⟨(R (R Z3092 u52 52) u64 64),Z6404,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4559,(R Z7454 u80 80),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5348 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2393 126),Z5829,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R Z6594 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z620,Z4942,Z7673,Z620⟩,⟨(R u65 Z1694 65),(R (R (R Z5441 u27 27) u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6032,Z2655,Z2655⟩,⟨Z3708,(R Z6816 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z830 1),(R Z5082 u114 114),(R Z7832 u52 52),(R u1 Z830 1)⟩,⟨(R Z1946 u46 46),Z5561,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2864,Z6213,Z2864,Z2864⟩,⟨Z3880,(R Z6940 u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4098 u114 114),Z6981,(R u1 Z15 1)⟩,⟨Z901,(R (R Z5118 u96 96) u107 107),Z901,Z901⟩,⟨Z1972,(R Z5609 u96 96),Z1972,Z1972⟩,⟨(R (R Z2930 u88 88) u128 128),Z6284,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4342 u27 27) u91 91),(R Z7285 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5268 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2242,Z5766,Z2242,Z2242⟩,⟨(R u63 Z3231 63),Z6464,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4635,Z7507,(R u65 Z418 65)⟩,⟨Z1447,(R Z5382 u107 107),Z1447,Z1447⟩,⟨Z2472,Z5866,Z2472,Z2472⟩,⟨Z3534,Z6642,Z3534,Z3534⟩⟩,⟨⟨Z657,Z4971,(R Z7731 u88 88),Z657⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5476 u27 27) u91 91) u107 107),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2719,Z6082,Z2719,Z2719⟩,⟨Z3763,Z6865,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4162,Z7016,(R u65 Z31 65)⟩,⟨Z966,(R Z5162 u107 107),Z966,Z966⟩,⟨(R u36 Z2035 36),(R Z5634 u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2955 121),(R Z6330 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,Z4383,Z7342,Z292⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,(R Z5791 u107 107),Z2295,Z2295⟩,⟨Z3353,(R Z6512 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z478 76),(R Z4688 u114 114),Z7558,(R u76 Z478 76)⟩,⟨Z1499,(R Z5404 u114 114),Z1499,Z1499⟩,⟨(R u57 Z2512 57),(R Z5970 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z6678,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),(R Z5025 u107 107),Z7787,(R u7 Z710 7)⟩,⟨(R u36 Z1831 36),(R (R (R Z5495 u27 27) u91 91) u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2767,Z6124,Z2767,Z2767⟩,⟨Z3809,Z6892,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R Z7073 u80 80),(R u65 Z63 65)⟩,⟨Z1000,(R Z5199 u107 107),Z1000,Z1000⟩,⟨(R (R Z2081 u100 100) u103 103),Z5714,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6374,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4457 u96 96),Z7396,(R u71 Z319 71)⟩,⟨Z1195,(R (R Z5322 u27 27) u91 91),Z1195,Z1195⟩,⟨Z2344,(R Z5812 u107 107),Z2344,Z2344⟩,⟨Z3427,Z6576,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z576 76),Z4917,Z7626,(R u76 Z576 76)⟩,⟨(R u28 Z1612 28),(R (R Z5427 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2635 u52 52),Z6008,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z6715,Z3661,Z3661⟩⟩,⟨⟨Z762,Z5054,Z7812,Z762⟩,⟨Z1902,(R Z5518 u96 96),Z1902,Z1902⟩,⟨(R u63 Z2830 63),Z6178,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3861,Z6920,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4298,Z7171,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z5220 u27 27) u91 91),Z1056,Z1056⟩,⟨(R Z2159 u46 46),(R Z5741 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6418,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4567 u114 114),(R (R Z7459 u52 52) u80 80),(R u7 Z341 7)⟩,⟨Z1288,(R Z5364 u107 107),Z1288,Z1288⟩,⟨Z2402,(R Z5838 u114 114),Z2402,Z2402⟩,⟨Z3473,Z6602,Z3473,Z3473⟩⟩,⟨⟨Z626,(R Z4946 u114 114),(R Z7700 u88 88),Z626⟩,⟨(R u65 Z1701 65),(R (R Z5457 u27 27) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z6042 u80 80),Z2659,Z2659⟩,⟨Z3716,(R Z6833 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5089 u27 27) u91 91) u96 96),(R Z7844 u52 52),(R u65 Z847 65)⟩,⟨Z1951,Z5568,Z1951,Z1951⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6226 u52 52),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z3884,Z6953,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R Z6991 u88 88),(R u65 Z19 65)⟩,⟨(R Z912 u114 114),(R Z5124 u96 96),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1976,(R Z5615 u96 96),Z1976,Z1976⟩,⟨(R u57 Z2940 57),(R Z6296 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z267,(R (R Z4350 u27 27) u91 91),(R Z7302 u80 80),Z267⟩,⟨Z1108,Z5273,Z1108,Z1108⟩,⟨(R u36 Z2247 36),Z5772,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6474,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4651 u114 114),(R Z7516 u88 88),(R u65 Z428 65)⟩,⟨Z1464,(R Z5387 u107 107),Z1464,Z1464⟩,⟨(R Z2479 u64 64),(R Z5894 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3548,Z6650,Z3548,Z3548⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4976,Z7771,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5481 u27 27) u91 91),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6094 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,Z6875,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,Z4170,Z7022,Z35⟩,⟨Z970,Z5173,Z970,Z970⟩,⟨Z2044,(R (R Z5639 u96 96) u114 114),Z2044,Z2044⟩,⟨(R u121 Z2959 121),(R Z6340 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,(R Z4399 u114 114),Z7362,Z296⟩,⟨(R u7 Z1145 7),Z5303,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5796 u107 107) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R Z6518 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z482 76),Z4703,(R Z7584 u88 88),(R u76 Z482 76)⟩,⟨(R u63 Z1562 63),Z5409,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2544 121),Z5978,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,Z6686,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),Z5034,Z7791,(R u7 Z719 7)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5500 u27 27) u91 91),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 Z2800 126),Z6136,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3828,Z6896,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4255 u27 27) u91 91),(R Z7079 u80 80),(R u65 Z67 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5206,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u57 Z2095 57),(R Z5720 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6382,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4515,(R Z7419 u80 80),(R u71 Z325 71)⟩,⟨Z1205,(R Z5327 u96 96),Z1205,Z1205⟩,⟨(R u126 Z2377 126),Z5819,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z6581,Z3446,Z3446⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4927,(R Z7639 u88 88),(R (R u76 Z594 76) u80 80)⟩,⟨Z1659,(R (R (R Z5433 u27 27) u91 91) u96 96),Z1659,Z1659⟩,⟨Z2643,Z6018,Z2643,Z2643⟩,⟨Z3674,Z6800,Z3674,Z3674⟩⟩,⟨⟨(R Z780 u12 12),Z5063,Z7823,(R Z780 u12 12)⟩,⟨(R Z1919 u103 103),Z5544,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2837,(R Z6190 u88 88),Z2837,Z2837⟩,⟨Z3868,Z6925,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4308,(R (R Z7191 u80 80) u88 88),(R Z162 u12 12)⟩,⟨Z1067,(R (R Z5238 u96 96) u107 107),Z1067,Z1067⟩,⟨Z2180,Z5750,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6428,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4575,(R Z7464 u80 80),(R u71 Z361 71)⟩,⟨Z1322,Z5368,Z1322,Z1322⟩,⟨(R u63 Z2413 63),Z5843,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3503,Z6614,Z3503,Z3503⟩⟩,⟨⟨Z632,(R (R Z4952 u27 27) u91 91),(R Z7704 u88 88),Z632⟩,⟨Z1712,(R (R Z5462 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2663,Z6050,Z2663,Z2663⟩,⟨Z3722,Z6848,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5094 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1956,(R Z5575 u114 114),Z1956,Z1956⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6240,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3955,Z6962,Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,Z7004,(R u65 Z23 65)⟩,⟨(R Z916 u114 114),(R Z5142 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u7 Z1987 7),(R (R Z5621 u96 96) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R (R Z6308 u80 80) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z284,(R (R Z4359 u27 27) u91 91),Z7326,Z284⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5281 u107 107),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2254,(R Z5777 u114 114),Z2254,Z2254⟩,⟨Z3325,Z6492,Z3325,Z3325⟩⟩,⟨⟨Z446,Z4667,Z7534,Z446⟩,⟨(R (R Z1472 u30 30) u61 61),Z5393,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2491,Z5942,Z2491,Z2491⟩,⟨Z3566,Z6661,Z3566,Z3566⟩⟩,⟨⟨Z687,(R (R Z4985 u96 96) u114 114),Z7775,Z687⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5485 u27 27) u91 91),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2748,Z6100,Z2748,Z2748⟩,⟨Z3786,(R Z6881 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4199,Z7028,(R u1 Z39 1)⟩,⟨(R u28 Z975 28),Z5183,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2070,(R Z5644 u96 96),Z2070,Z2070⟩,⟨(R u121 Z2963 121),Z6350,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4431 u96 96),(R Z7368 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5313 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2321 u61 61),(R Z5800 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,(R (R Z6526 u52 52) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z491,Z4716,Z7599,Z491⟩,⟨(R Z1574 u27 27),(R (R (R Z5418 u27 27) u91 91) u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5986 u88 88),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3620,Z6698,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R Z5042 u114 114),(R Z7796 u52 52),(R u7 Z725 7)⟩,⟨Z1879,(R (R Z5506 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6154,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,Z6900,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4271,Z7101,(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5212 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z5728,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z6392,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4535,(R (R Z7437 u80 80) u88 88),(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5343 u96 96) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),(R Z5824 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z6586,Z3454,Z3454⟩⟩,⟨⟨Z599,Z4933,Z7657,Z599⟩,⟨(R u1 Z1677 1),(R (R (R (R Z5437 u27 27) u91 91) u96 96) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,Z6026,Z2647,Z2647⟩,⟨Z3689,Z6811,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5073 u27 27) u91 91),Z7827,(R u1 Z814 1)⟩,⟨(R Z1923 u103 103),Z5548,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2843 63),Z6204,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3876,Z6929,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4320 u27 27) u91 91) u96 96),(R Z7225 u52 52),(R Z190 u100 100)⟩,⟨Z1074,(R Z5245 u96 96),Z1074,Z1074⟩,⟨Z2187,(R Z5756 u107 107),Z2187,Z2187⟩,⟨(R u126 Z3198 126),Z6440,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R Z4595 u107 107),(R Z7479 u80 80),Z387⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5373 u107 107),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2449 u103 103) u107 107),Z5850,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3519,(R Z6624 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z646,(R (R Z4958 u27 27) u91 91),(R Z7714 u88 88),Z646⟩,⟨Z1729,(R (R (R Z5467 u27 27) u91 91) u114 114),Z1729,Z1729⟩,⟨Z2699,(R Z6060 u88 88),Z2699,Z2699⟩,⟨Z3738,Z6853,Z3738,Z3738⟩⟩,⟨⟨Z875,(R (R Z5098 u27 27) u91 91),Z875,Z875⟩,⟨Z1961,(R Z5598 u96 96),Z1961,Z1961⟩,⟨Z2905,Z6260,Z2905,Z2905⟩,⟨(R (R Z4063 u27 27) u91 91),Z6973,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4087 u107 107),Z6978,(R u1 Z12 1)⟩,⟨Z891,Z5113,Z891,Z891⟩,⟨Z1968,(R Z5605 u96 96),Z1968,Z1968⟩,⟨(R (R Z2926 u88 88) u128 128),Z6273,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4335 u27 27) u91 91) u107 107),Z7262,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5264,Z1082,Z1082⟩,⟨Z2207,(R Z5762 u114 114),Z2207,Z2207⟩,⟨(R u63 Z3228 63),(R Z6452 u88 88),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4623,(R Z7499 u52 52),(R u1 Z404 1)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5378,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2459,(R Z5858 u114 114),Z2459,Z2459⟩,⟨Z3530,Z6634,Z3530,Z3530⟩⟩,⟨⟨Z652,(R (R Z4964 u27 27) u91 91),(R (R Z7728 u52 52) u88 88),Z652⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5473 u27 27) u91 91) u107 107),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6074,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3759,Z6859,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4150,Z7009,(R u65 Z28 65)⟩,⟨Z947,(R Z5158 u107 107),Z947,Z947⟩,⟨(R u7 Z1996 7),(R Z5628 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R Z6324 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,(R Z4369 u96 96),Z7337,Z289⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R u76 Z2284 76),Z5784,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R Z6506 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z472,(R Z4682 u114 114),Z7542,Z472⟩,⟨(R Z1496 u94 94),Z5400,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5962,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3591,Z6673,Z3591,Z3591⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5015 u114 114),Z7781,(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1825 36),(R (R Z5491 u27 27) u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2761,Z6116,Z2761,Z2761⟩,⟨Z3805,Z6888,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4223,(R Z7036 u52 52),(R u1 Z44 1)⟩,⟨(R u28 Z984 28),(R Z5195 u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5711 u114 114),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6366,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4447 u96 96) u114 114),Z7387,(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z5319 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,(R Z5807 u107 107),Z2336,Z2336⟩,⟨Z3390,Z6570,Z3390,Z3390⟩⟩,⟨⟨(R Z519 u27 27),(R Z4912 u107 107),Z7619,(R Z519 u27 27)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5424 u27 27) u91 91),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2613,Z5998,Z2613,Z2613⟩,⟨Z3653,(R Z6710 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),Z5049,Z7808,(R u71 Z749 71)⟩,⟨Z1895,(R (R Z5515 u96 96) u114 114),Z1895,Z1895⟩,⟨(R u63 Z2827 63),Z6168,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3858,Z6916,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4290 u114 114),Z7149,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R Z5217 u27 27) u91 91),Z1051,Z1051⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨Z3105,(R Z6406 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z338 7),Z4562,(R Z7456 u80 80),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5349 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2394 126),Z5832,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,(R Z6596 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z621,(R Z4943 u107 107),Z7675,Z621⟩,⟨(R u65 Z1695 65),(R (R Z5454 u27 27) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6037,Z2656,Z2656⟩,⟨Z3710,Z6823,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z840 65),Z5083,Z7834,(R u65 Z840 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5562,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6214,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z3881,(R Z6943 u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4099 u114 114),(R Z6985 u88 88),(R u1 Z16 1)⟩,⟨Z902,(R Z5120 u96 96),Z902,Z902⟩,⟨Z1973,(R Z5610 u96 96),Z1973,Z1973⟩,⟨(R u57 Z2935 57),(R Z6288 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4343 u27 27) u91 91),(R Z7288 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5270,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2243,(R Z5768 u114 114),Z2243,Z2243⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6466,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4636,Z7508,(R u65 Z421 65)⟩,⟨Z1458,(R Z5383 u107 107),Z1458,Z1458⟩,⟨(R (R Z2475 u46 46) u64 64),Z5869,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3545,Z6644,Z3545,Z3545⟩⟩,⟨⟨Z663,Z4972,(R (R Z7732 u52 52) u88 88),Z663⟩,⟨Z1765,(R (R (R Z5477 u27 27) u91 91) u107 107),Z1765,Z1765⟩,⟨Z2731,Z6086,Z2731,Z2731⟩,⟨Z3775,Z6866,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4163,Z7018,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z5163 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2038,(R Z5635 u96 96),Z2038,Z2038⟩,⟨(R u121 Z2956 121),(R Z6332 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R Z4387 u107 107),(R Z7348 u88 88),Z293⟩,⟨(R u7 Z1139 7),(R Z5298 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2306,(R Z5792 u107 107),Z2306,Z2306⟩,⟨Z3355,(R Z6513 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z479 76),Z4694,Z7561,(R u76 Z479 76)⟩,⟨Z1553,(R Z5405 u114 114),Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R Z5972 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,Z6680,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R Z5027 u107 107),Z7788,(R u7 Z713 7)⟩,⟨(R u36 Z1833 36),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2769,(R Z6126 u88 88),Z2769,Z2769⟩,⟨Z3823,Z6893,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R Z7074 u80 80),(R u65 Z64 65)⟩,⟨Z1006,(R Z5202 u114 114),Z1006,Z1006⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6376,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4459 u96 96),(R Z7399 u80 80),(R u71 Z320 71)⟩,⟨Z1197,(R (R Z5323 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2345,(R Z5814 u107 107),Z2345,Z2345⟩,⟨Z3428,Z6577,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z581 76),Z4919,(R Z7628 u52 52),(R u76 Z581 76)⟩,⟨Z1614,(R (R Z5428 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2637 u52 52),Z6010,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,Z6717,Z3663,Z3663⟩⟩,⟨⟨Z773,(R (R Z5058 u27 27) u91 91),(R Z7813 u52 52),Z773⟩,⟨Z1903,(R Z5519 u96 96),Z1903,Z1903⟩,⟨(R u63 Z2833 63),Z6180,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3862,(R Z6921 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4299,(R Z7172 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R Z5222 u96 96),Z1058,Z1058⟩,⟨Z2160,Z5743,Z2160,Z2160⟩,⟨(R Z3121 u92 92),Z6420,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z342 7),Z4570,(R Z7460 u80 80),(R u7 Z342 7)⟩,⟨(R u28 Z1291 28),Z5365,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2404 63),(R Z5839 u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3498,Z6604,Z3498,Z3498⟩⟩,⟨⟨Z628,Z4947,(R Z7701 u88 88),Z628⟩,⟨(R u65 Z1703 65),(R (R (R Z5458 u27 27) u91 91) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z6044 u80 80),Z2660,Z2660⟩,⟨Z3718,(R Z6835 u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5091 u27 27) u91 91),Z7847,(R u65 Z849 65)⟩,⟨Z1952,(R Z5572 u114 114),Z1952,Z1952⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6228 u52 52),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3885,Z6954,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4111,Z7001,(R u65 Z20 65)⟩,⟨(R Z913 u114 114),(R Z5125 u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1981 7),(R (R Z5617 u96 96) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z6300 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R (R Z4355 u27 27) u91 91),(R Z7304 u80 80),Z268⟩,⟨Z1109,Z5275,Z1109,Z1109⟩,⟨Z2248,(R Z5774 u114 114),Z2248,Z2248⟩,⟨Z3318,Z6476,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),Z4655,(R Z7518 u88 88),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5388 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5906,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3550,Z6652,Z3550,Z3550⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4980 u96 96),Z7772,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5482 u27 27) u91 91) u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6096 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,(R Z6876 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4178,Z7024,(R u1 Z36 1)⟩,⟨Z971,Z5176,Z971,Z971⟩,⟨(R u36 Z2047 36),(R (R Z5640 u96 96) u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2960 121),(R (R Z6342 u52 52) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z297,Z4407,Z7363,Z297⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5797 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z6520 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z483,Z4710,(R Z7585 u88 88),Z483⟩,⟨(R u63 Z1563 63),Z5412,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),Z5980,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,Z6688,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z5036 u114 114),(R Z7792 u52 52),(R u7 Z720 7)⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5501 u27 27) u91 91),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u126 Z2806 126),Z6138,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3829,Z6897,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4259,Z7087,(R u65 Z68 65)⟩,⟨(R Z1019 u88 88),(R (R Z5208 u27 27) u91 91),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u121 Z2115 121),(R Z5721 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6384,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4523,(R Z7422 u80 80),(R u71 Z327 71)⟩,⟨Z1206,(R Z5334 u114 114),Z1206,Z1206⟩,⟨(R u126 Z2380 126),Z5820,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6582,Z3447,Z3447⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4929,Z7652,(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5434 u27 27) u91 91) u96 96) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z6020,Z2644,Z2644⟩,⟨Z3675,Z6802,Z3675,Z3675⟩⟩,⟨⟨Z782,(R Z5064 u107 107),Z7824,Z782⟩,⟨(R Z1920 u103 103),(R Z5545 u114 114),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2839 63),(R Z6192 u88 88),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3873,Z6926,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4315 u27 27) u91 91),(R Z7193 u80 80),(R u76 Z178 76)⟩,⟨Z1070,(R Z5239 u96 96),Z1070,Z1070⟩,⟨Z2183,(R Z5753 u107 107),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6430,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4583,(R Z7465 u80 80),(R u71 Z364 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5369,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2415 63),Z5845,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,Z6618,Z3505,Z3505⟩⟩,⟨⟨Z635,(R (R Z4955 u27 27) u91 91),(R Z7705 u88 88),Z635⟩,⟨(R u36 Z1723 36),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2664,Z6052,Z2664,Z2664⟩,⟨Z3733,Z6849,Z3733,Z3733⟩⟩,⟨⟨Z859,(R (R Z5095 u27 27) u91 91),Z859,Z859⟩,⟨Z1957,Z5577,Z1957,Z1957⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6244,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3959,Z6965,Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,Z7005,(R u65 Z24 65)⟩,⟨(R Z938 u27 27),Z5146,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1990 7),(R (R Z5622 u96 96) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6316 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z285,(R (R Z4361 u27 27) u91 91),Z7329,Z285⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5282 u107 107),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u36 Z2256 36),Z5779,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3326,(R Z6498 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z457,Z4668,Z7535,Z457⟩,⟨Z1484,Z5394,Z1484,Z1484⟩,⟨(R Z2501 u128 128),Z5954,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3581,Z6664,Z3581,Z3581⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4987 u96 96),Z7777,(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1819 36),(R (R Z5486 u27 27) u91 91),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2749,Z6108,Z2749,Z2749⟩,⟨Z3787,Z6884,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4203 u96 96),(R Z7029 u52 52),(R u1 Z40 1)⟩,⟨Z976,Z5184,Z976,Z976⟩,⟨Z2071,(R Z5647 u96 96),Z2071,Z2071⟩,⟨(R u121 Z2964 121),Z6352,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4435 u96 96) u107 107),Z7369,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5314 u27 27) u91 91) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,(R (R Z5802 u107 107) u114 114),Z2325,Z2325⟩,⟨Z3384,(R (R Z6528 u52 52) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z493,Z4904,Z7601,Z493⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5420 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5988 u88 88),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3645,(R Z6702 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R Z5043 u114 114),Z7798,(R u71 Z742 71)⟩,⟨Z1885,(R Z5511 u96 96),Z1885,Z1885⟩,⟨(R u126 Z2818 126),Z6158,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3835,Z6905,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,Z4274,Z7112,Z88⟩,⟨Z1032,(R (R (R Z5213 u27 27) u91 91) u107 107),Z1032,Z1032⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R Z6394 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4539,(R (R Z7440 u80 80) u88 88),Z334⟩,⟨(R u57 Z1244 57),(R Z5344 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z5825 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z6588,Z3455,Z3455⟩⟩,⟨⟨Z609,Z4935,(R Z7658 u52 52),Z609⟩,⟨(R u1 Z1678 1),(R (R (R Z5438 u27 27) u91 91) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2649,Z6028,Z2649,Z2649⟩,⟨Z3690,Z6812,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R Z5075 u96 96),(R Z7828 u52 52),(R u1 Z817 1)⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨Z2852,Z6206,Z2852,Z2852⟩,⟨Z3877,Z6931,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4327 u27 27) u91 91),(R Z7239 u88 88),Z194⟩,⟨Z1075,Z5258,Z1075,Z1075⟩,⟨Z2188,(R Z5757 u107 107),Z2188,Z2188⟩,⟨(R u126 Z3204 126),(R Z6442 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u107 107),(R (R Z7481 u52 52) u80 80),(R u1 Z389 1)⟩,⟨(R u28 Z1405 28),Z5374,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5853 u114 114),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3521,Z6626,Z3521,Z3521⟩⟩,⟨⟨Z647,(R (R (R Z4960 u27 27) u91 91) u114 114),(R Z7719 u88 88),Z647⟩,⟨Z1743,(R (R Z5468 u27 27) u91 91),Z1743,Z1743⟩,⟨Z2701,Z6066,Z2701,Z2701⟩,⟨Z3739,(R Z6854 u52 52),Z3739,Z3739⟩⟩,⟨⟨Z877,(R (R Z5099 u27 27) u91 91),Z877,Z877⟩,⟨Z1962,(R Z5600 u96 96),Z1962,Z1962⟩,⟨Z2907,Z6262,Z2907,Z2907⟩,⟨Z4067,Z6974,Z4067,Z4067⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40009 ok40009)
