import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30381 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150638997438796218412) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 134705744773128) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973401685) (lf 8191210127429340741640) (lf 5973401685) (lf 5973401685)) (node (lf 3162395) (lf 8781541985277836836906) (lf 3162395) (lf 3162395))) (node (node (lf 1140957193) (lf 128655343566906) (lf 1140957193) (lf 1140957193)) (node (lf 3557179428) (lf 1130514567882424352) (lf 3557179428) (lf 3557179428)) (node (lf 123710025179345) (lf 1044942875085275148) (lf 123710025179345) (lf 123710025179345)) (node (lf 1080949679992307723) (lf 8781623065464292442182) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 1286173) (lf 9150566947541339553850) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 1103489673596534846) (lf 14161633475) (lf 14161633475)) (node (lf 9224435015574619766954) (lf 7969759136447480545306) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 7822230220953321111580)) (node (node (lf 99517145063557) (lf 8634112170965712289876) (lf 99517145063557) (lf 99517145063557)) (node (lf 121509793849541) (lf 5903633718300100444168) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 7969759141945038684196) (lf 2040053) (lf 2040053)) (lf 8633995053186144632872))) (node (node (node (lf 872488965) (lf 8265006135112823734324) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 1103490769752735756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 7674755336560062316552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7969930285327948841008) (lf 3227943) (lf 3227943))) (node (node (lf 1466515) (lf 126457528238156) (lf 1466515) (lf 1466515)) (node (lf 32439015923739) (lf 1103496268921569316) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 7010456384819777716246) (lf 15504007331) (lf 15504007331)) (lf 704523)) (node (node (lf 4228128799) (lf 981890277923536960) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 134705745264708) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503521126143666995246) (lf 1044953871141240858) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 8043645193033766928412)) (node (node (lf 15436415143) (lf 1080992560946430038) (lf 15436415143) (lf 15436415143)) (node (lf 1712331) (lf 7674539163777948139528) (lf 1712331) (lf 1712331)) (node (lf 1121531563521933528) (lf 7674737337554715590692) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 98967589650476))) (node (node (node (lf 73735) (lf 8486457135990288580660) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 1103492969447112726) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224362949183415074970) (lf 6051225687487578062860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211577) (lf 1044946176975650878) (lf 3211577) (lf 3211577))) (node (node (lf 954862087519223940) (lf 16643981398) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4362592287) (lf 1103500667102363686) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 7453250300183650320406) (lf 128108608413863) (lf 128108608413863)) (lf 1080969471201902603)) (node (node (lf 12953329821) (lf 8265096220299510841420) (lf 12953329821) (lf 12953329821)) (node (lf 5973352457) (lf 1103503968053215306) (lf 5973352457) (lf 5973352457)) (node (lf 132507057856721) (lf 7305766425083811184672) (lf 132507057856721) (lf 132507057856721)) (lf 9150638988642703196188)) (node (node (lf 97318121824393) (lf 9150639029324633423974) (lf 97318121824393) (lf 97318121824393)) (node (lf 7584096337) (lf 7453223270889304653832) (lf 7584096337) (lf 7584096337)) (node (lf 7919747134) (lf 7969786164642314584102) (lf 7919747134) (lf 7919747134)) (lf 131952938975276))) (node (node (node (lf 80999653353768227677749252) (lf 8634085131775761973300) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944616) (lf 1103492969715548186) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510338135) (lf 7674593209172499939340) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 8191291225207982391364) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 864793388808405050) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 138004279935018) (lf 12953567408) (lf 12953567408)) (node (lf 1117024664621465768) (lf 7674755344256643710998) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1117012562409111563)) (node (node (lf 12013854883) (lf 9150621000632472748108) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 138004280361054) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 8191264183819008819232) (lf 2023669) (lf 2023669)) (lf 102265856147496)) (node (node (lf 90067113590792198824411146) (lf 1103478674856214536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 7453250292487068925960) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7969903258232626429990) (lf 3195149) (lf 3195149)) (lf 8634031084182186917932)))) (node (node (node (node (lf 286739) (lf 112162266251316) (lf 286739) (lf 286739)) (node (lf 26391299309604) (lf 1130485979237498892) (lf 26391299309604) (lf 26391299309604)) (node (lf 8120901719) (lf 7453367386077380771848) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 1044946175633473578) (lf 3293467) (lf 3293467))) (node (node (lf 2214731785) (lf 116561118134336) (lf 2214731785) (lf 2214731785)) (node (lf 8120705077) (lf 1130525562998865952) (lf 8120705077) (lf 8120705077)) (node (lf 123709622460577) (lf 8191246158425383026700) (lf 123709622460577) (lf 123709622460577)) (node (lf 918828887084204043) (lf 8191291228506517274698) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 1946370060) (lf 8855473085556978401338) (lf 1946370060) (lf 1946370060)) (node (lf 46734412128323) (lf 1130514569895690302) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906726061) (lf 7969849208440028119066) (lf 15906726061) (lf 15906726061)) (lf 105563585773596)) (node (node (lf 810740302977712260) (lf 9150639019429028773972) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323589) (lf 7305586267904576503816) (lf 130306155323589) (lf 130306155323589)) (node (lf 991351) (lf 7231979450987862016036) (lf 991351) (lf 991351)) (lf 9150539916047970631720))) (node (node (node (lf 4630618117) (lf 9150449850652492824628) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 1130517865075179532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51683154018330) (lf 7969930263337716285448) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162411) (lf 1044957171152568368) (lf 3162411) (lf 3162411))) (node (node (lf 12013756563) (lf 14227783764) (lf 12013756563) (lf 12013756563)) (node (lf 32438948806682) (lf 134705745002532) (lf 32438948806682) (lf 32438948806682)) (node (lf 802852) (lf 6493974572352735019030) (lf 802852) (lf 802852)) (lf 16107044875)) (node (node (lf 6375596059) (lf 1116998268757917760) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504384708614) (lf 1130514570432561222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943847) (lf 7453223284083444187168) (lf 16040943847) (lf 16040943847)) (lf 8633995046589074866204)) (node (node (lf 2751782949) (lf 8634085152666482901082) (lf 2751782949) (lf 2751782949)) (node (lf 1663175) (lf 6125039683181291503624) (lf 1663175) (lf 1663175)) (node (lf 2056379) (lf 7674755351953225105444) (lf 2056379) (lf 2056379)) (lf 8043591158634331406380))) (node (node (node (lf 1122313) (lf 981883680853770292) (lf 1122313) (lf 1122313)) (node (lf 62125695672337) (lf 1103500666028621846) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 8781587032269226901566) (lf 3244351) (lf 3244351))) (node (node (lf 10256777031044682629126) (lf 131956025983066) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12886466746) (lf 1130534359494672422) (lf 12886466746) (lf 12886466746)) (node (lf 135805189808295) (lf 7969786155846221561878) (lf 135805189808295) (lf 135805189808295)) (lf 1035940071326973963)) (node (node (lf 123158188531868) (lf 9150539935839179931724) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979623499) (lf 1103500669920936016) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919587536) (lf 8191210140623480274976) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 774711500656181288)) (node (node (lf 128104984289445) (lf 1130480481410842632) (lf 128104984289445) (lf 128104984289445)) (node (lf 15101206733) (lf 6272640657369000624136) (lf 15101206733) (lf 15101206733)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075)) (lf 8043618180232095678508))) (node (node (node (lf 112710479093893) (lf 8855473082258443518004) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 138004279803930) (lf 1466419) (lf 1466419)) (node (lf 15101321435) (lf 7674611223571009454092) (lf 15101321435) (lf 15101321435)) (node (lf 3342703) (lf 8781623064364780814404) (lf 3342703) (lf 3342703))) (node (node (lf 50031738740763) (lf 8855301948771138011194) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 1103489672657010736) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 8781587010278994346006) (lf 1925227) (lf 1925227)) (lf 1117019159478976523)) (node (node (lf 1351717) (lf 1008922871206690900) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 5534653800828964536328) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1044949473497317408) (lf 2007219) (lf 2007219)) (lf 11274993704)) (node (node (lf 90068884532267569981440010) (lf 1103489669972656136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5906276434) (lf 8781415865796572561416) (lf 5906276434) (lf 5906276434)) (node (lf 3162383) (lf 7969930279830390702118) (lf 3162383) (lf 3162383)) (lf 1008900880974135340)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1103472078054785036) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967257) (lf 1044942874816839688) (lf 8120967257) (lf 8120967257)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089))) (node (node (lf 5436088337) (lf 126456722931776) (lf 5436088337) (lf 5436088337)) (node (lf 171531867521076) (lf 1130496975964553252) (lf 171531867521076) (lf 171531867521076)) (node (lf 1013431976446263456) (lf 1044946173620207628) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 12080021515) (lf 8781623070961850581072) (lf 12080021515) (lf 12080021515))) (node (node (lf 10537361549) (lf 8265060184905422045248) (lf 10537361549) (lf 10537361549)) (node (lf 696389) (lf 138004280098878) (lf 696389) (lf 696389)) (node (lf 1080994218401956012) (lf 7674737332057157451802) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 119857237147676)) (node (node (lf 88859811084653856798556166) (lf 1080983764853276758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 8191029983444245594120) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 8191210142822503530532) (lf 16712130791) (lf 16712130791)) (lf 1116985074618384424))) (node (node (node (lf 11074084997) (lf 8265060178308352278580) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 1130534357749841932) (lf 7449485359) (lf 7449485359)) (node (lf 121510733439179) (lf 8191327221019652587528) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309867) (lf 7969876249829001691198) (lf 3309867) (lf 3309867))) (node (node (lf 1745043) (lf 128657088397396) (lf 1745043) (lf 1745043)) (node (lf 102816351084699) (lf 1130507971215212582) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808136231) (lf 7305649325995941199894) (lf 61029808136231) (lf 61029808136231)) (lf 1053944574500093959)) (node (node (lf 1318945) (lf 8855419045659984740416) (lf 1318945) (lf 1318945)) (node (lf 5973270597) (lf 1103503967784779846) (lf 5973270597) (lf 5973270597)) (node (lf 7584202832) (lf 7453232291282698944544) (lf 7584202832) (lf 7584202832)) (lf 1053928081825906716)) (node (node (lf 2751782921) (lf 8855473103149164445786) (lf 2751782921) (lf 2751782921)) (node (lf 1958087) (lf 7453205256490795139080) (lf 1958087) (lf 1958087)) (node (lf 2007261) (lf 8191327236412815376420) (lf 2007261) (lf 2007261)) (lf 105564659515436))) (node (node (node (lf 11275411588) (lf 1080962874132316212) (lf 11275411588) (lf 11275411588)) (node (lf 91882494649641645491191848) (lf 1130491477735243802) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101304989) (lf 7674566187574735667212) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 1044957172092092478) (lf 3211591) (lf 3211591))) (node (node (lf 1777815) (lf 131956428636256) (lf 1777815) (lf 1777815)) (node (lf 1564858) (lf 1103490771766001706) (lf 1564858) (lf 1564858)) (node (lf 9076843046387410583718) (lf 7453340372176197894166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1035944469373550603)) (node (node (lf 2886000675) (lf 1117004865827684428) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519691929477130) (lf 138004280246352) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1085497268139327664) (lf 8191237162221244547104) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 9150359772062875484200)) (node (node (lf 1044931881915957412) (lf 1103469878763061256) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429430988) (lf 7453232278088559411208) (lf 131956429430988) (lf 131956429430988)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163)) (lf 918828887755554860))) (node (node (node (lf 112160656171140) (lf 9150666023434607001652) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550840499) (lf 1130494776672829472) (lf 12550840499) (lf 12550840499)) (node (lf 53332690018337) (lf 7969786150348663422988) (lf 53332690018337) (lf 53332690018337)) (node (lf 10469212171) (lf 7674755370644922777670) (lf 10469212171) (lf 10469212171))) (node (node (lf 102814874558611) (lf 8634031091878768312378) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644392003) (lf 1103496269726875696) (lf 6644392003) (lf 6644392003)) (node (lf 60480320979018) (lf 7010483408616565243930) (lf 60480320979018) (lf 60480320979018)) (lf 8633832917002489233436)) (node (node (lf 3557138469) (lf 1117009263874195540) (lf 3557138469) (lf 3557138469)) (node (lf 44535388872717) (lf 7231754255613330292744) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 8781650066171335786528) (lf 2023603) (lf 2023603)) (lf 128654135607336)) (node (node (lf 129205167022243) (lf 1103492968507588616) (lf 129205167022243) (lf 129205167022243)) (node (lf 9003002018649834406084) (lf 7674638242969750470664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293455) (lf 1071984265803972646) (lf 3293455) (lf 3293455)) (lf 8634058105779951190060)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1130500272888872972) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950553) (lf 7969885227341442498568) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 1044942877501194288) (lf 3195173) (lf 3195173))) (node (node (lf 3422773267) (lf 116561923440716) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 1103489671851704356) (lf 1531963) (lf 1531963)) (node (lf 876643) (lf 1044953870201716748) (lf 876643) (lf 876643)) (node (lf 1053941275965161483) (lf 1044957173836922968) (lf 1053941275965161483) (lf 1053941275965161483))) (node (node (lf 14832345229) (lf 8043735284817523802176) (lf 14832345229) (lf 14832345229)) (node (lf 116561924366530) (lf 1103492972534120516) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584211047) (lf 7969903251635556663322) (lf 7584211047) (lf 7584211047)) (lf 7084387479601361141788)) (node (node (lf 127004935774371) (lf 1080987063388209238) (lf 127004935774371) (lf 127004935774371)) (node (lf 8707800064226900869260) (lf 6125012661583527231496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905775456473) (lf 8191237164420267802660) (lf 136905775456473) (lf 136905775456473)) (lf 8634112146776456478760))) (node (node (node (lf 13221601413) (lf 9150503893848021368884) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1103478675795738646) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 1071984263790706696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 7969885257028256448574) (lf 3244337) (lf 3244337))) (node (node (lf 1745053) (lf 15033172054) (lf 1745053) (lf 1745053)) (node (lf 1126002723126591642) (lf 1103492970520854566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805726957799) (lf 7453232285785140805654) (lf 135805726957799) (lf 135805726957799)) (lf 105558888153099)) (node (node (lf 10625756950164884652048) (lf 8855473088855513284672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973270537) (lf 1103512763877933126) (lf 5973270537) (lf 5973270537)) (node (lf 132507192107185) (lf 7305703374689027883040) (lf 132507192107185) (lf 132507192107185)) (lf 9150593952646429409308)) (node (node (lf 3288670217) (lf 8855473106447699329120) (lf 3288670217) (lf 3288670217)) (node (lf 6510223437) (lf 6125057697579801018376) (lf 6510223437) (lf 6510223437)) (node (lf 7986864191) (lf 1044928583178731558) (lf 7986864191) (lf 7986864191)) (lf 119858310889516))) (node (node (node (lf 614411) (lf 8634058110177997701172) (lf 614411) (lf 614411)) (node (lf 106114751766697) (lf 1130500273828397082) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265136760400524181660) (lf 7969732107153134878732) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195211) (lf 8191246189211708604484) (lf 3195211) (lf 3195211))) (node (node (lf 1777825) (lf 136354877866086) (lf 1777825) (lf 1777825)) (node (lf 35738356162593) (lf 1103496269324222506) (lf 35738356162593) (lf 35738356162593)) (node (lf 132506789404841) (lf 7674728322658879438870) (lf 132506789404841) (lf 132506789404841)) (lf 128649974693899)) (node (node (lf 11476967587) (lf 8634085144969901506636) (lf 11476967587) (lf 11476967587)) (node (lf 15772262603) (lf 1130525566756962392) (lf 15772262603) (lf 15772262603)) (node (lf 811091) (lf 7969885240535582031904) (lf 811091) (lf 811091)) (lf 7822230227550390878248)) (node (node (lf 1400875) (lf 1103473177297993736) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1044926382142177288) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913)) (lf 954857684774584364))) (node (node (node (lf 253969) (lf 12482953274) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 1130507970812559392) (lf 12550824083) (lf 12550824083)) (node (lf 53332622901280) (lf 7969849200743446724620) (lf 53332622901280) (lf 53332622901280)) (node (lf 954848888546885643) (lf 1044949476047454278) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 119857237680274) (lf 8265123232001670463546) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 134705745100848) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 7231871359099246788634) (lf 131407411765419) (lf 131407411765419)) (lf 8633850931400998748188)) (node (node (lf 99517145063587) (lf 9150566961834990714964) (lf 99517145063587) (lf 99517145063587)) (node (lf 42336164282380) (lf 7969624018563054534664) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 7453232293481722200100) (lf 1859795) (lf 1859795)) (lf 8633913988392851816488)) (node (node (lf 1053944578930204834) (lf 1103500665089097736) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7969849217236121141290) (lf 3227927) (lf 3227927)) (lf 9150593961442522431532))))) (node (node (node (node (node (lf 286725) (lf 9150666019036560490540) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 138004279656456) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 1044939576281907208) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 7674755355251759988778) (lf 3195163) (lf 3195163))) (node (node (lf 2214731789) (lf 131953878499386) (lf 2214731789) (lf 2214731789)) (node (lf 12148170917) (lf 1103496268653133856) (lf 12148170917) (lf 12148170917)) (node (lf 123710025113761) (lf 7453376395475658784780) (lf 123710025113761) (lf 123710025113761)) (node (lf 1116978477548142603) (lf 1044957172628963398) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 18143888236557) (lf 8634085135074296856634) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1130511271360757822) (lf 15235375299) (lf 15235375299)) (node (lf 9224444022773874507946) (lf 7453277323980437848090) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 8043591149838238384156)) (node (node (lf 99517413499013) (lf 8855473099850629562452) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 6051207670890045292552) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 8191120070829955956772) (lf 2007253) (lf 2007253)) (lf 9150503887250951602216))) (node (node (node (lf 2483101701) (lf 8486367063997741006900) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 1130512367516958732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033349713947) (lf 7969903241739952013320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 8191327243009885143088) (lf 3260711) (lf 3260711))) (node (node (lf 1728659) (lf 128656551526476) (lf 1728659) (lf 1728659)) (node (lf 34088820293674) (lf 1130517866685792292) (lf 34088820293674) (lf 34088820293674)) (node (lf 15772442819) (lf 7305604289999667413014) (lf 15772442819) (lf 15772442819)) (lf 14630469643)) (node (node (lf 6375612447) (lf 1008911876090413120) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366468) (lf 138004280148036) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507192090855) (lf 8781623041275036631066) (lf 132507192090855) (lf 132507192090855)) (lf 8486367050803601473564)) (node (node (lf 15436406946) (lf 1117021358502264918) (lf 15436406946) (lf 15436406946)) (node (lf 1712327) (lf 7969687068957837836296) (lf 1712327) (lf 1712327)) (node (lf 136905574121688) (lf 7969885242734605287460) (lf 136905574121688) (lf 136905574121688)) (lf 7084360466799689891884))) (node (node (node (lf 188423) (lf 8634031088580233429044) (lf 188423) (lf 188423)) (node (lf 26941055115281) (lf 1130514567211335702) (lf 26941055115281) (lf 26941055115281)) (node (lf 9224371956382669815962) (lf 6125012663782550487052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227961) (lf 7969930293024530235454) (lf 3227961) (lf 3227961))) (node (node (lf 1252017190627065862) (lf 123159932829786) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4228341807) (lf 1130525563401519142) (lf 4228341807) (lf 4228341807)) (node (lf 127008828350631) (lf 7010555464011580047382) (lf 127008828350631) (lf 127008828350631)) (lf 1116998268757737479)) (node (node (lf 15100813469) (lf 8486457149184428113996) (lf 15100813469) (lf 15100813469)) (node (lf 48383880888328) (lf 1130525565817438282) (lf 48383880888328) (lf 48383880888328)) (node (lf 132507057856689) (lf 7453340377673756033056) (lf 132507057856689) (lf 132507057856689)) (lf 9150666010240467468316)) (node (node (lf 128104984289447) (lf 9150666050922397696102) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965201) (lf 7674584199774221926408) (lf 7583965201) (lf 7583965201)) (node (lf 7919616062) (lf 1044931881713664038) (lf 7919616062) (lf 7919616062)) (lf 136350985551916))) (node (node (node (lf 81000833945388945089052676) (lf 8855446060660679245876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275011240) (lf 1130514567479771162) (lf 131953275011240) (lf 131953275011240)) (node (lf 6376087639) (lf 1044926382410612748) (lf 6376087639) (lf 6376087639)) (node (lf 3342687) (lf 1044949475913236548) (lf 3342687) (lf 3342687))) (node (node (lf 32437539397651) (lf 8043645209526441345082) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567392) (lf 1130534359763107882) (lf 12953567392) (lf 12953567392)) (node (lf 131957033582760) (lf 7969903249436533407766) (lf 131957033582760) (lf 131957033582760)) (lf 1035951066443415563)) (node (node (lf 15235080355) (lf 9150639015030982262860) (lf 15235080355) (lf 15235080355)) (node (lf 15772246211) (lf 1130534363252768862) (lf 15772246211) (lf 15772246211)) (node (lf 2056437) (lf 1044946174962384928) (lf 2056437) (lf 2056437)) (lf 105564391079976)) (node (node (lf 90068884478223274941366282) (lf 1130500272620437512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981901281160872082) (lf 7674611221371986198536) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 8191264187117543702566) (lf 3244301) (lf 3244301)) (lf 8855392013067104190508)))) (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (node (lf 26391299309580) (lf 1130488178260787212) (lf 26391299309580) (lf 26391299309580)) (node (lf 6510288981) (lf 7674728314962298044424) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 8781559999676346351658) (lf 3178785) (lf 3178785))) (node (node (lf 3288473609) (lf 12885606464) (lf 3288473609) (lf 3288473609)) (node (lf 8120606761) (lf 134705744969760) (lf 8120606761) (lf 8120606761)) (node (lf 1013431976714764496) (lf 1044943974596919308) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1035922479140667403) (lf 1044949476315889738) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 2147721228) (lf 8855491099955487916090) (lf 2147721228) (lf 2147721228)) (node (lf 5704818755) (lf 1130517868430622782) (lf 5704818755) (lf 5704818755)) (node (lf 16175177933) (lf 1044939577489866778) (lf 16175177933) (lf 16175177933)) (lf 112160655638556)) (node (node (lf 810742502000967812) (lf 9150666041026793046100) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 7453160220494521352200) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 7453340379872779288612) (lf 974951) (lf 974951)) (lf 1008898681950879784))) (node (node (node (lf 4630814725) (lf 7822338320538517733428) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 1103500665357533196) (lf 3288719403) (lf 3288719403)) (node (lf 50033282596890) (lf 8191291192222633558024) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195179) (lf 7305793463174249873470) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 119860995244116) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1130534359360454692) (lf 105015911276715) (lf 105015911276715)) (node (lf 6577225764) (lf 7010483406417541988374) (lf 6577225764) (lf 6577225764)) (lf 16643981319)) (node (node (lf 4228112407) (lf 8265123235300205346880) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 1103496271203270726) (lf 15503777987) (lf 15503777987)) (node (lf 131957436268774) (lf 7674584212968361459744) (lf 131957436268774) (lf 131957436268774)) (lf 9150503880653881835548)) (node (node (lf 22542605918217) (lf 8855446081551400173658) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827019) (lf 6272613635771236352008) (lf 1827019) (lf 1827019)) (node (lf 2056429) (lf 8191264186018032074788) (lf 2056429) (lf 2056429)) (lf 8264952087519248678956))) (node (node (node (lf 2751602697) (lf 1008905279020646452) (lf 2751602697) (lf 2751602697)) (node (lf 62126769446953) (lf 1130525562327777302) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853149) (lf 6272613637970259607564) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 8191327250706466537534) (lf 3277119) (lf 3277119))) (node (node (lf 1237138) (lf 136354072559706) (lf 1237138) (lf 1237138)) (node (lf 12886466746) (lf 1130500274902138922) (lf 12886466746) (lf 12886466746)) (node (lf 9076870068535266394310) (lf 8191147084731138834454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1053954470104891403)) (node (node (lf 1335331) (lf 981896874993303628) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1103503968455868496) (lf 58829979607107) (lf 58829979607107)) (node (lf 1085498367919587504) (lf 1044939577892519968) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8043555127638289121320)) (node (node (lf 128104447385737) (lf 1103464381204840456) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948557) (lf 6494001586253917896712) (lf 16174948557) (lf 16174948557)) (node (lf 3195139) (lf 7969849215037097885734) (lf 3195139) (lf 3195139)) (lf 8043645201829859950636))) (node (node (node (lf 112711552835717) (lf 9150620987438333214772) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1130534358689366042) (lf 3959857203) (lf 3959857203)) (node (lf 15034212570) (lf 7969759128750899150860) (lf 15034212570) (lf 15034212570)) (node (lf 3252619) (lf 1044957172494745668) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 8043699252721969889338) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 1103490772168654896) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 1044953870872805398) (lf 61030076801099) (lf 61030076801099)) (lf 1080992560946429963)) (node (node (lf 3557072931) (lf 1035944469373567060) (lf 3557072931) (lf 3557072931)) (node (lf 44535388921925) (lf 5682227753418909384712) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 8781587015776552484896) (lf 2056439) (lf 2056439)) (lf 119858042454056)) (node (node (lf 102815948431523) (lf 1130511267736879112) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704925252) (lf 7231916385199915925512) (lf 5704925252) (lf 5704925252)) (node (lf 3211535) (lf 1044949473899970598) (lf 3211535) (lf 3211535)) (lf 1035922479141011500)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 1130493675819008012) (lf 97318390292621) (lf 97318390292621)) (node (lf 136904298930389) (lf 8781532959386884407304) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293473) (lf 7305793455477668479024) (lf 3293473) (lf 3293473))) (node (node (lf 5436219409) (lf 128655746220096) (lf 5436219409) (lf 5436219409)) (node (lf 171531867422760) (lf 1103478676735262756) (lf 171531867422760) (lf 171531867422760)) (node (lf 1013430876934635680) (lf 8781559983183671934988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 918833285130780683) (lf 1044957173300052048) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 14832345243) (lf 8633995066380284166208) (lf 14832345243) (lf 14832345243)) (node (lf 5704884293) (lf 1130534361105285182) (lf 5704884293) (lf 5704884293)) (node (lf 1957999) (lf 7969885237237047148570) (lf 1957999) (lf 1957999)) (lf 123155772080156)) (node (node (lf 10847144904496058220550) (lf 1117012562409111638) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886822541) (lf 1044917586049024008) (lf 130305886822541) (lf 130305886822541)) (node (lf 16645021926) (lf 1044939578160955428) (lf 16645021926) (lf 16645021926)) (lf 8634058103580927934504))) (node (node (node (lf 13221568645) (lf 8486421107193269551156) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1130488178931875862) (lf 3154468903) (lf 3154468903)) (node (lf 121510733439131) (lf 1044953869933281288) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326251) (lf 1044942878440718398) (lf 3326251) (lf 3326251))) (node (node (lf 14295670931) (lf 131955623329876) (lf 14295670931) (lf 14295670931)) (node (lf 1126004372998078634) (lf 1103489671985922086) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 531485236082262086) (lf 7453223278585886048278) (lf 531485236082262086) (lf 531485236082262086)) (lf 1053944574500093963)) (node (node (lf 35736342732817) (lf 8634085138372831739968) (lf 35736342732817) (lf 35736342732817)) (node (lf 4765294601) (lf 1130525565549002822) (lf 4765294601) (lf 4765294601)) (node (lf 7584202800) (lf 7674593220167616217120) (lf 7584202800) (lf 7584202800)) (lf 1116978477548617756)) (node (node (lf 3288670245) (lf 8855491117547673960538) (lf 3288670245) (lf 3288670245)) (node (lf 1958111) (lf 7674566185375712411656) (lf 1958111) (lf 1958111)) (node (lf 1941725) (lf 1044953871812329508) (lf 1941725) (lf 1941725)) (lf 112161729380396))) (node (node (node (lf 106507) (lf 1116991671688151092) (lf 106507) (lf 106507)) (node (lf 91882494582086001678942224) (lf 1130493676758532122) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832804045) (lf 8191075021639542636556) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 1071984267414585406) (lf 3227975) (lf 3227975))) (node (node (lf 10805764233) (lf 136354475212896) (lf 10805764233) (lf 10805764233)) (node (lf 1581121) (lf 1130512369530224682) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 7969849206241004863510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1053958868151468039)) (node (node (lf 3422904355) (lf 8634058123372137234508) (lf 3422904355) (lf 3422904355)) (node (lf 12175328519691862294538) (lf 1103512764549021776) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 974947) (lf 1044942876427452448) (lf 974947) (lf 974947)) (lf 98967321215016)) (node (node (lf 1044928033423917192) (lf 1130491476527284232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935)) (lf 8486421102795223040044))) (node (node (node (lf 112161729912964) (lf 105565599039546) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170915) (lf 1130496975696117792) (lf 12148170915) (lf 12148170915)) (node (lf 53332689952801) (lf 7231979437793722482700) (lf 53332689952801) (lf 53332689952801)) (node (lf 837755296490422283) (lf 1044946177512521798) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 120407060603027) (lf 9150539925943575281722) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 1130517867491098672) (lf 13356277955) (lf 13356277955)) (node (lf 60480320978986) (lf 7453205266386399789082) (lf 60480320978986) (lf 60480320978986)) (lf 9150341751067296202780)) (node (node (lf 3557072901) (lf 8265123246295321624660) (lf 3557072901) (lf 3557072901)) (node (lf 43985633099844) (lf 7305541231908302716936) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056419) (lf 1071984265401319456) (lf 2056419) (lf 2056419)) (lf 131952670539816)) (node (node (lf 102266125508770) (lf 1130514566271811592) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232775721031) (lf 7969786148149640167432) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 7453277332776530870314) (lf 3326223) (lf 3326223)) (lf 9150566939844758159404)))) (node (node (node (node (lf 1597603) (lf 8633913994989921583156) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1103486371706159116) (lf 130304007577765) (lf 130304007577765)) (node (lf 136354476007636) (lf 8191246156226359771144) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309861) (lf 7674737344151785357360) (lf 3309861) (lf 3309861))) (node (node (lf 5570256915) (lf 13690912844) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 1103490771363348516) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181492323) (lf 1071984264059142156) (lf 7181492323) (lf 7181492323)) (node (lf 1080962874132037643) (lf 1071984269562069086) (lf 1080962874132037643) (lf 1080962874132037643))) (node (node (lf 990879889489084556) (lf 8265096213702441074752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 954875284410613892) (lf 1103496271069052996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584210991) (lf 1044946174559731738) (lf 7584210991) (lf 7584210991)) (lf 7527109337371195686940)) (node (node (lf 11275657378) (lf 1117015860944044118) (lf 11275657378) (lf 11275657378)) (node (lf 8707854109071898132620) (lf 7231817306008113594376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1121531563521933528) (lf 1044942876695887908) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 8855473075661373751336))) (node (node (node (lf 1351813) (lf 954862082821095476) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 1130507970141470742) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 7305586270103599759372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260721) (lf 8191246185913173721150) (lf 3260721) (lf 3260721))) (node (node (lf 1482885) (lf 15435874390) (lf 1482885) (lf 1482885)) (node (lf 1564735) (lf 1130514568285077542) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 7674593214670058078230) (lf 131407277777095) (lf 131407277777095)) (lf 981890277923356683)) (node (node (lf 10625756967207516225564) (lf 8855491103254022799424) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5973352517) (lf 1130534361642156102) (lf 5973352517) (lf 5973352517)) (node (lf 132507192074449) (lf 7969786161343779700768) (lf 132507192074449) (lf 132507192074449)) (lf 8634112140179386712092)) (node (node (lf 97318121824421) (lf 8855491120846208843872) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965261) (lf 6493992579054663139336) (lf 7583965261) (lf 7583965261)) (node (lf 7986733119) (lf 7231916401692590342182) (lf 7986733119) (lf 7986733119)) (lf 123156845821996))) (node (node (node (lf 1155085) (lf 8855419039062914973748) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1130507970409906202) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826911) (lf 8191093036038052151308) (lf 1826911) (lf 1826911)) (node (lf 3244363) (lf 1044943978355015748) (lf 3244363) (lf 3244363))) (node (node (lf 1777801) (lf 131957099724906) (lf 1777801) (lf 1777801)) (node (lf 4362477601) (lf 1130517867088445482) (lf 4362477601) (lf 4362477601)) (node (lf 136904835915945) (lf 7674737329858134196246) (lf 136904835915945) (lf 136904835915945)) (lf 1008926169741606923)) (node (node (lf 12013838499) (lf 8855446073854818779212) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 134705745428568) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 1044943975939096608) (lf 811059) (lf 811059)) (lf 810740297675210792)) (node (node (lf 32438747504683) (lf 1130494775062216712) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 8781397851398063046664) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 7969885243834116915238) (lf 3260681) (lf 3260681)) (lf 8043735273822407524396))) (node (node (node (lf 385041) (lf 119859250413626) (lf 385041) (lf 385041)) (node (lf 837768498751226002) (lf 1103489671583268896) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332622835744) (lf 1044939576550342668) (lf 53332622835744) (lf 53332622835744)) (node (lf 85767678558219) (lf 8781587036667273412678) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 119859250954395) (lf 8486484160886587736122) (lf 119859250954395) (lf 119859250954395)) (node (lf 13624729795) (lf 138004279984176) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498250) (lf 7453232287984164061210) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 9150359765465805717532)) (node (node (lf 99517413499043) (lf 8634085149367948017748) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633050636) (lf 1044912088490803208) (lf 43985633050636) (lf 43985633050636)) (node (lf 1859763) (lf 8191102056431446442020) (lf 1859763) (lf 1859763)) (lf 8633941009990616088616)) (node (node (lf 128655344099490) (lf 1130522262853320712) (lf 128655344099490) (lf 128655344099490)) (node (lf 4353854988144777773126) (lf 7453340364479616499720) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3277079) (lf 7453367404769078444074) (lf 3277079) (lf 3277079)) (lf 8634112148975479734316))))) (node (node (node (node (node (lf 548869) (lf 102266661453876) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 1103512759717183496) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288983) (lf 8781505937789120135176) (lf 6510288983) (lf 6510288983)) (node (lf 3244315) (lf 7969903260431649685546) (lf 3244315) (lf 3244315))) (node (node (lf 3288473613) (lf 136351925076026) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751396) (lf 1130517866417356832) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709890961617) (lf 7674737324360576057356) (lf 123709890961617) (lf 123709890961617)) (node (lf 11274616843) (lf 8781650087062056714310) (lf 11274616843) (lf 11274616843))) (node (node (lf 2147721242) (lf 9150593969139103825978) (lf 2147721242) (lf 2147721242)) (node (lf 8338874188302428700867) (lf 1130512370872401982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177963) (lf 7231979445490303877146) (lf 16175177963) (lf 16175177963)) (lf 8633886960198017777692)) (node (node (lf 810742502202319010) (lf 9150621005030519259220) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793849485) (lf 6124994647185017716744) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007221) (lf 7453277329477995986980) (lf 2007221) (lf 2007221)) (lf 8043735271623384268840))) (node (node (node (lf 4630585349) (lf 8633941016587685855284) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 1130514566540247052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51683154083914) (lf 8191264170624869285896) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309863) (lf 1044953872617635888) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 131955086458956) (lf 10403111059) (lf 10403111059)) (node (lf 34088820293658) (lf 1103500666968145956) (lf 34088820293658) (lf 34088820293658)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787)) (lf 15033171979)) (node (node (lf 2080595991) (lf 1053947873035206720) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1103512763743715396) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 7231862355198526914592) (lf 16175194347) (lf 16175194347)) (lf 8633941003393546321948)) (node (node (lf 1384489) (lf 1117024657037197398) (lf 1384489) (lf 1384489)) (node (lf 1827025) (lf 1044919785072312328) (lf 1827025) (lf 1827025)) (node (lf 2056427) (lf 8191246171619522560036) (lf 2056427) (lf 2056427)) (lf 7527082324569524437036))) (node (node (node (lf 319495) (lf 8855392017465150701620) (lf 319495) (lf 319495)) (node (lf 62125695672361) (lf 1103496267982045206) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (node (lf 3277113) (lf 8191291221909447508030) (lf 3277113) (lf 3277113))) (node (node (lf 10256777031044682629126) (lf 126458467762266) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228341791) (lf 134705745018918) (lf 4228341791) (lf 4228341791)) (node (lf 135805726941383) (lf 7305703369191469744150) (lf 135805726941383) (lf 135805726941383)) (lf 954875276826345483)) (node (node (lf 123708011454621) (lf 8634031101774372962380) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 134705745313866) (lf 1663051) (lf 1663051)) (node (lf 132507057660081) (lf 7674701306558673305632) (lf 132507057660081) (lf 132507057660081)) (lf 94569274638376)) (node (node (lf 128104447402121) (lf 9150666053121420951658) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 8191093033839028895752) (lf 62128917192721) (lf 62128917192721)) (node (lf 7382745150) (lf 7231979452087373643814) (lf 7382745150) (lf 7382745150)) (lf 7084387488397454164012))) (node (node (node (lf 81000834017446539126980612) (lf 9150593965840568942644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 1130517866014703642) (lf 131954281685164) (lf 131954281685164)) (node (lf 6376054815) (lf 7231889365801174908940) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 8191327254005001420868) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 8486367067296275890234) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624206496) (lf 1103486374122078256) (lf 106115624206496) (lf 106115624206496)) (node (lf 136355080093864) (lf 7969930271034297679894) (lf 136355080093864) (lf 136355080093864)) (lf 1053965465221333003)) (node (node (lf 12013887651) (lf 9150666036628746534988) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 134706148212846) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 7969930276531855818784) (lf 2007267) (lf 2007267)) (lf 112161460944936)) (node (node (lf 90068884532267570048622602) (lf 1103486371437723656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 7969759126551875895304) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 1044946175365038118) (lf 3293453) (lf 3293453)) (lf 9150539918246993887276)))) (node (node (node (node (lf 548899) (lf 12080300084) (lf 548899) (lf 548899)) (node (lf 24741830492172) (lf 1103469879031496716) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526963769429) (lf 7969876220142187741192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 1044953872214982698) (lf 3211553) (lf 3211553))) (node (node (lf 5435957257) (lf 119859653066816) (lf 5435957257) (lf 5435957257)) (node (lf 8120705065) (lf 1130534359092019232) (lf 8120705065) (lf 8120705065)) (node (lf 1013431976714764448) (lf 7674755338759085572108) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1053936877918584843) (lf 8191327260602071187536) (lf 1053936877918584843) (lf 1053936877918584843))) (node (node (lf 10805813403) (lf 9150639005135377612858) (lf 10805813403) (lf 10805813403)) (node (lf 5704884293) (lf 1130525565012131902) (lf 5704884293) (lf 5704884293)) (node (lf 16175177901) (lf 7453367395972985421850) (lf 16175177901) (lf 16175177901)) (lf 116558702215196)) (node (node (lf 810742502202318980) (lf 1035947767908483158) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301325) (lf 7674521149379438624776) (lf 121510062301325) (lf 121510062301325)) (node (lf 974935) (lf 7674701308757696561188) (lf 974935) (lf 974935)) (lf 1035920280117755944))) (node (node (node (lf 9463472261) (lf 918833285802065972) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1130525561656688652) (lf 3288719399) (lf 3288719399)) (node (lf 423388398255423514) (lf 1044949471886704648) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3244331) (lf 7453367415764194721854) (lf 3244331) (lf 3244331))) (node (node (lf 1286291) (lf 123159530176596) (lf 1286291) (lf 1286291)) (node (lf 105015911276699) (lf 1130496976098770982) (lf 105015911276699) (lf 105015911276699)) (node (lf 557092) (lf 7453205264187376533526) (lf 557092) (lf 557092)) (lf 16643981323)) (node (node (lf 6375596055) (lf 8486484164185122619456) (lf 6375596055) (lf 6375596055)) (node (lf 15436669122) (lf 1130517868967493702) (lf 15436669122) (lf 15436669122)) (node (lf 1974385) (lf 7231871362397781671968) (lf 1974385) (lf 1974385)) (lf 8634031075386093895708)) (node (node (lf 3288670247) (lf 9150593986731289870426) (lf 3288670247) (lf 3288670247)) (node (lf 1958091) (lf 7231844327605877866504) (lf 1958091) (lf 1958091)) (node (lf 2056413) (lf 8191291207615796346916) (lf 2056413) (lf 2056413)) (lf 8633886968994110799916))) (node (node (node (lf 9740061023700435124228) (lf 1035926877187522612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695639569) (lf 134705744887830) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101305045) (lf 7305631306099873546252) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 1044953873557159998) (lf 3309887) (lf 3309887))) (node (node (lf 1319063) (lf 126458870415456) (lf 1319063) (lf 1319063)) (node (lf 12886466746) (lf 1130507971483648042) (lf 12886466746) (lf 12886466746)) (node (lf 9076870068535266394278) (lf 7231979443291280621590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 116554004594699)) (node (node (lf 2617548835) (lf 1008918473160179788) (lf 2617548835) (lf 2617548835)) (node (lf 12175256454401242972170) (lf 1130525566220091472) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1085498367919390896) (lf 7305793446681575456800) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 8486276985408123666472)) (node (node (lf 128104984289417) (lf 1130485978969063432) (lf 128104984289417) (lf 128104984289417)) (node (lf 16175079633) (lf 7231871349203642138632) (lf 16175079633) (lf 16175079633)) (node (lf 3227907) (lf 1044939578295173158) (lf 3227907) (lf 3227907)) (lf 9150449846254446313516))) (node (node (node (lf 112711552966797) (lf 8855491096656953032756) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187619) (lf 1103472079396962336) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 1044928581433901068) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 8781650085962545086532) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 8633995063081749282874) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 1130512369932877872) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1071984264730230806) (lf 61030076604459) (lf 61030076604459)) (lf 6641584557038233780252)) (node (node (lf 3020234789) (lf 1053958868151484500) (lf 3020234789) (lf 3020234789)) (node (lf 44535388921869) (lf 5903588682303826657288) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 8191327234213792120864) (lf 2023651) (lf 2023651)) (lf 123156577386536)) (node (node (lf 129204227498147) (lf 1103490769484300296) (lf 129204227498147) (lf 129204227498147)) (node (lf 5906276420) (lf 7305703361494888349704) (lf 5906276420) (lf 5906276420)) (node (lf 3244303) (lf 1044953871946547238) (lf 3244303) (lf 3244303)) (lf 1053936877918928940)))) (node (node (node (node (lf 1597573) (lf 128654940913716) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1130494775330652172) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 7453376393276635529224) (lf 15101272277) (lf 15101272277)) (node (lf 3326241) (lf 7674728336952530599984) (lf 3326241) (lf 3326241))) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (node (lf 171531867521064) (lf 1103486373316771876) (lf 171531867521064) (lf 171531867521064)) (node (lf 1859683) (lf 7969930265536739541004) (lf 1859683) (lf 1859683)) (node (lf 98961818288139) (lf 8781650092559614853200) (lf 98961818288139) (lf 98961818288139))) (node (node (lf 10805813389) (lf 9150503900445091135552) (lf 10805813389) (lf 10805813389)) (node (lf 46734412128261) (lf 1103490773510832196) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129856929895) (lf 1044943975536443418) (lf 62129856929895) (lf 62129856929895)) (lf 128653330300956)) (node (node (lf 10847144907794660253702) (lf 1035951066443415638) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898132676) (lf 8781325793804024987656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2039929) (lf 7305793448880598712356) (lf 2039929) (lf 2039929)) (lf 8634085125178692206632))) (node (node (node (lf 1155205) (lf 8633995059783214399540) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 1103472078725873686) (lf 4228243499) (lf 4228243499)) (node (lf 121510733373595) (lf 8781623031379431981064) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178801) (lf 8781532989073698357310) (lf 3178801) (lf 3178801))) (node (node (lf 1286277) (lf 136353669906516) (lf 1286277) (lf 1286277)) (node (lf 1126004372998078618) (lf 1103490771497566246) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 531485236082262054) (lf 7674584207470803320854) (lf 531485236082262054) (lf 531485236082262054)) (lf 918839882200645643)) (node (node (lf 53330676293661) (lf 9150593972437638709312) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973352519) (lf 134705745281094) (lf 5973352519) (lf 5973352519)) (node (lf 62129789599792) (lf 1044926383752790048) (lf 62129789599792) (lf 62129789599792)) (lf 8634058096983858167836)) (node (node (lf 26940786647049) (lf 9150639022727563657306) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978771065159878) (lf 1044923083607244808) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 137455329968348) (lf 1044957170347261988) (lf 137455329968348) (lf 137455329968348)) (lf 116559775957036))) (node (node (node (lf 221195) (lf 8265123228703135580212) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 1130494776270176282) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832803997) (lf 6272631652368769122316) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511))) (node (node (lf 14563942551) (lf 128658296356966) (lf 14563942551) (lf 14563942551)) (node (lf 4362592305) (lf 1103492970789290026) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 8191210135125922136086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123151745466379)) (node (node (lf 6644129827) (lf 9150566957436944203852) (lf 6644129827) (lf 6644129827)) (node (lf 13758980291) (lf 1130534362313244752) (lf 13758980291) (lf 13758980291)) (node (lf 974931) (lf 7453376406470775062560) (lf 974931) (lf 974931)) (lf 7084360464600666636328)) (node (node (lf 1044931881915957384) (lf 1103472077786349576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 7969741112153366380552) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 7969876236634862157862) (lf 3178761) (lf 3178761)) (lf 8633995055385167888428))) (node (node (node (lf 112161730035853) (lf 112162668904506) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170899) (lf 1103478676466827296) (lf 12148170899) (lf 12148170899)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (node (lf 864776894657298443) (lf 7969930297422576746566) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 120409073885339) (lf 1008908577555529786) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 1103500667773452336) (lf 13624713411) (lf 13624713411)) (node (lf 60480320782378) (lf 7674566195271317061658) (lf 60480320782378) (lf 60480320782378)) (lf 94568469331996)) (node (node (lf 88253503491431971867082756) (lf 8634058127770183745620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 360330306353922060) (lf 7453115184498247565320) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2056403) (lf 6494001601647080685604) (lf 2056403) (lf 2056403)) (lf 136350717116456)) (node (node (lf 128654404575394) (lf 1103496267042521096) (lf 128654404575394) (lf 128654404575394)) (node (lf 52232775720983) (lf 1044931879700398088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 7969786166841337839658) (lf 3162391) (lf 3162391)) (lf 8486511174787770613804)))) (node (node (node (node (lf 106663500726404) (lf 864790090273521716) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577741) (lf 1130507969470382092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1044943974328483848) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 7969885249331675054128) (lf 3162407) (lf 3162407))) (node (node (lf 1237139) (lf 119860458373196) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 1130512369127571492) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772475619) (lf 5903651740395191353366) (lf 15772475619) (lf 15772475619)) (lf 12482723851)) (node (node (lf 2214846491) (lf 8634031095177303195712) (lf 2214846491) (lf 2214846491)) (node (lf 112163408068740) (lf 1103500669115629636) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449960551) (lf 7969930273233320935450) (lf 7449960551) (lf 7449960551)) (lf 8043618171436002656284)) (node (node (lf 126455112851618) (lf 1053968763756265558) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707854107422429315212) (lf 7305604282303086018568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708437736) (lf 8781532974780047196196) (lf 136905708437736) (lf 136905708437736)) (lf 8855491090059883266088))) (node (node (node (lf 1613957) (lf 8043735278220454035508) (lf 1613957) (lf 1613957)) (node (lf 7449600047) (lf 1103490770423824406) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675162) (lf 7453160222693544607756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 1044943977952362558) (lf 3309873) (lf 3309873))) (node (node (lf 1745029) (lf 15704342614) (lf 1745029) (lf 1745029)) (node (lf 4362592315) (lf 1103496269055787046) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 7969741119849947774998) (lf 131407277777063) (lf 131407277777063)) (lf 1053947873035026443)) (node (node (lf 10625756967207516225552) (lf 9150639008433912496192) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436383241) (lf 1103496271471706186) (lf 5436383241) (lf 5436383241)) (node (lf 132507192074417) (lf 8191147090228696973344) (lf 132507192074417) (lf 132507192074417)) (lf 9150620974244193681436)) (node (node (lf 92919941079177) (lf 9150639026026098540640) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448785) (lf 7231862342004387381256) (lf 5436448785) (lf 5436448785)) (node (lf 7449862207) (lf 7305703377987562766374) (lf 7449862207) (lf 7449862207)) (lf 126455380754476))) (node (node (node (lf 24740957921293) (lf 9150566944242804670516) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607917) (lf 1103490770692259866) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 7231871351402665394188) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293515) (lf 1044946177378304068) (lf 3293515) (lf 3293515))) (node (node (lf 14563942537) (lf 136355146301546) (lf 14563942537) (lf 14563942537)) (node (lf 35738289045536) (lf 1103500667370799146) (lf 35738289045536) (lf 35738289045536)) (node (lf 136905372803241) (lf 7969885235038023893014) (lf 136905372803241) (lf 136905372803241)) (lf 1035947767908483083)) (node (node (lf 15235063971) (lf 9150593979034708475980) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 1103512765085892696) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 8781541979780278698016) (lf 679987) (lf 679987)) (lf 8633886966795087544360)) (node (node (lf 58827831877675) (lf 1103475376321282056) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 7231889363602151653384) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 1044943976341749798) (lf 3293449) (lf 3293449)) (lf 8265096202707324796972))) (node (node (node (lf 385055) (lf 123157785346106) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 1130512368859136032) (lf 1482805) (lf 1482805)) (node (lf 53332220182560) (lf 7674728317161321299980) (lf 53332220182560) (lf 53332220182560)) (node (lf 1008892084880637963) (lf 8191327255104513048646) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 981886983818403986) (lf 8634058113476532584506) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161600707) (lf 1103512762401538096) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498218) (lf 7674593216869081333786) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 98966515908636)) (node (node (lf 99517413531813) (lf 8855446078252865290324) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510062301387) (lf 8781280757807751200776) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 1044926384021225508) (lf 1728691) (lf 1728691)) (lf 7822338313941447966760)) (node (node (lf 1417261) (lf 1103503963624030216) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1044942877098541098) (lf 3293463) (lf 3293463)) (lf 8855473077860397006892))))) (node (node (node (node (node (lf 548871) (lf 105565196386356) (lf 548871) (lf 548871)) (node (lf 216197523944275980) (lf 1130534357481406472) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 66526963769431) (lf 7305793433487435923464) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 8191264189316566958122) (lf 3277083) (lf 3277083))) (node (node (lf 5435957261) (lf 112163071557696) (lf 5435957261) (lf 5435957261)) (node (lf 4362510377) (lf 1103500666699710496) (lf 4362510377) (lf 4362510377)) (node (lf 123709890896033) (lf 7969885229540465754124) (lf 123709890896033) (lf 123709890896033)) (node (lf 11543085067) (lf 1071984267951456326) (lf 11543085067) (lf 11543085067))) (node (node (lf 17594132414476) (lf 8634112156672061128762) (lf 17594132414476) (lf 17594132414476)) (node (lf 1613893) (lf 1103492972131467326) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 7453340374375221149722) (lf 15906726093) (lf 15906726093)) (lf 9150395794262824747036)) (node (node (lf 774711505958748292) (lf 8855491114249139077204) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121510062301381) (lf 7231799291609604079624) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023543) (lf 7969786163542802956324) (lf 2023543) (lf 2023543)) (lf 8486457129393218813992))) (node (node (node (lf 2483134469) (lf 8855301945472603127860) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1103496267310956556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51683154083866) (lf 1044946173351772168) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326247) (lf 8781623053369664536624) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 136353133035596) (lf 14161207443) (lf 14161207443)) (node (lf 34088820228122) (lf 1130525563267301412) (lf 34088820228122) (lf 34088820228122)) (node (lf 802884) (lf 6125039690877872898070) (lf 802884) (lf 802884)) (lf 15704342539)) (node (node (lf 4228112411) (lf 1080969471202082880) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 1130534361507938372) (lf 6912925767) (lf 6912925767)) (node (lf 16175194343) (lf 7305649331493499338784) (lf 16175194343) (lf 16175194343)) (lf 9150449837458353291292)) (node (node (lf 26940786663461) (lf 8486511200076538052698) (lf 26940786663461) (lf 26940786663461)) (node (lf 1958097) (lf 6051252706886319079432) (lf 1958097) (lf 1958097)) (node (lf 2056411) (lf 1044943976207532068) (lf 2056411) (lf 2056411)) (lf 7822230229749414133804))) (node (node (node (lf 581639) (lf 9150539922645040398388) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 1130517865746268182) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853205) (lf 7231817308207136849932) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 1044949475510583358) (lf 3211583) (lf 3211583))) (node (node (lf 1252047977422446598) (lf 128657491050586) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 11732417495893935505438) (lf 138004279902246) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407143297191) (lf 7453277321781414592534) (lf 131407143297191) (lf 131407143297191)) (lf 981896874993221643)) (node (node (lf 15101075617) (lf 8855392030659290234956) (lf 15101075617) (lf 15101075617)) (node (lf 50032947060803) (lf 1130534361910591562) (lf 50032947060803) (lf 50032947060803)) (node (lf 132506789224625) (lf 7969849211738563002400) (lf 132506789224625) (lf 132506789224625)) (lf 7822194198753371848744)) (node (node (lf 97318121808009) (lf 1103458883646619656) (lf 97318121808009) (lf 97318121808009)) (node (lf 12396716473473078755344) (lf 1044925282630533128) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3162371) (lf 7305766428382346068006) (lf 3162371) (lf 3162371)) (lf 7527109346167288709164))) (node (node (node (lf 95118293049477) (lf 8634112153373526245428) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685160) (lf 1130525562596212762) (lf 131954281685160) (lf 131954281685160)) (node (lf 12913153249393756520478) (lf 7453250294686092181516) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3309935) (lf 1044953873959813188) (lf 3309935) (lf 3309935))) (node (node (lf 50031738724379) (lf 8633941019886220738618) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953452704) (lf 1130507971886301232) (lf 12953452704) (lf 12953452704)) (node (lf 136355549880488) (lf 1044949472826228758) (lf 136355549880488) (lf 136355549880488)) (lf 1053968763756265483)) (node (node (lf 15235113123) (lf 981901273039814740) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995074) (lf 138004683096174) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007251) (lf 8191291205416773091360) (lf 2007251) (lf 2007251)) (lf 116559507521576)) (node (node (lf 90068884532266470469812234) (lf 1130507969201946632) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48384216547396) (lf 1044928581165465608) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326221) (lf 8781559997477323096102) (lf 3326221) (lf 3326221)) (lf 981879282807259180)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858847760436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26391299260428) (lf 1130491476795719692) (lf 26391299260428) (lf 26391299260428)) (node (lf 8120901717) (lf 8191237149027105013768) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 7305766433879904206896) (lf 3244321) (lf 3244321))) (node (node (lf 3288604689) (lf 123158187999296) (lf 3288604689) (lf 3288604689)) (node (lf 171528109326376) (lf 1130494776941264932) (lf 171528109326376) (lf 171528109326376)) (node (lf 1013431976714698912) (lf 7969903243938975268876) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1080958476085461003) (lf 1044953874765119568) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 88521223397517) (lf 7822338327135587500096) (lf 88521223397517) (lf 88521223397517)) (node (lf 630853) (lf 134705745215550) (lf 630853) (lf 630853)) (node (lf 15906480301) (lf 1044942876024799258) (lf 15906480301) (lf 15906480301)) (lf 10469687324)) (node (node (lf 10846892702916925472774) (lf 1053962166686400598) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323533) (lf 7969669054559328321544) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 7969849213937586257956) (lf 7986798679) (lf 7986798679)) (lf 1053934678895673384))) (node (node (node (lf 1122437) (lf 8043699249423435006004) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 134705744805900) (lf 4228259887) (lf 4228259887)) (node (lf 122610379350171) (lf 8781587002582412951560) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260715) (lf 7674728344649111994430) (lf 3260715) (lf 3260715))) (node (node (lf 1482899) (lf 126458065109076) (lf 1482899) (lf 1482899)) (node (lf 105015911211163) (lf 1130500274633703462) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 8191075027137100775446) (lf 1892455) (lf 1892455)) (lf 1008908577555300359)) (node (node (lf 6375858207) (lf 8634058116775067467840) (lf 6375858207) (lf 6375858207)) (node (lf 5436399685) (lf 1103500669249847366) (lf 5436399685) (lf 5436399685)) (node (lf 62129856716849) (lf 7305658338692754096160) (lf 62129856716849) (lf 62129856716849)) (lf 9150539909450900865052)) (node (node (lf 26940786663433) (lf 8634112174264247173210) (lf 26940786663433) (lf 26940786663433)) (node (lf 1827015) (lf 7305631303900850290696) (lf 1827015) (lf 1827015)) (node (lf 2007277) (lf 1044949473765752868) (lf 2007277) (lf 2007277)) (lf 9150395803058917769260))) (node (node (node (lf 11342520453) (lf 1053941275965440052) (lf 11342520453) (lf 11342520453)) (node (lf 91880723694654925561987088) (lf 1130534358420930582) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305037) (lf 7453205258689818394636) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8781623061066245931070) (lf 3350935) (lf 3350935))) (node (node (lf 1237129) (lf 128657893703776) (lf 1237129) (lf 1237129)) (node (lf 1573055) (lf 1103489672254357546) (lf 1573055) (lf 1573055)) (node (lf 8781695141208057757862) (lf 7305766419586253045782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 981901273039798283)) (node (node (lf 2885984291) (lf 1053954470104973388) (lf 2885984291) (lf 2885984291)) (node (lf 12175328511995280900106) (lf 134705745363024) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1085498367650955440) (lf 7674728328156437577760) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8633850937998068514856)) (node (node (lf 792726454291169416) (lf 1130488177992351752) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353741) (lf 7305658325498614562824) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619)) (lf 7822338316140471222316))) (node (node (node (lf 94568470126724) (lf 9150639001836842729524) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187603) (lf 1130493677161185312) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018385) (lf 7674638245168773726220) (lf 53332690018385) (lf 53332690018385)) (node (lf 3219847) (lf 1071984267817238596) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 8486457139288823463994) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570650179) (lf 1130514568956166192) (lf 5570650179) (lf 5570650179)) (node (lf 58830516477995) (lf 6125039693076896153626) (lf 58830516477995) (lf 58830516477995)) (lf 92369446043676)) (node (node (lf 3557105701) (lf 1080980466318360660) (lf 3557105701) (lf 3557105701)) (node (lf 42336231399437) (lf 6124949611188743929864) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1044953871543894048) (lf 2023635) (lf 2023635)) (lf 126455112319016)) (node (node (lf 129205167038635) (lf 1130512367248523272) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804037) (lf 7453277314084833198088) (lf 14832804037) (lf 14832804037)) (node (lf 3260687) (lf 1044957170481479718) (lf 3260687) (lf 3260687)) (lf 1116987273641639980)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 1130496974353940492) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885013) (lf 7674737322161552801800) (lf 16711885013) (lf 16711885013)) (node (lf 3178789) (lf 7969876242132420296752) (lf 3178789) (lf 3178789))) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058732654632) (lf 1130507971080994852) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 843875) (lf 1044949472155140108) (lf 843875) (lf 843875)) (node (lf 1035926877187244043) (lf 1071984268622544976) (lf 1035926877187244043) (lf 1035926877187244043))) (node (node (lf 121506840682637) (lf 954868679890862144) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 1130512371275055172) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211051) (lf 7674755346455666966554) (lf 7584211051) (lf 7584211051)) (lf 136349911810076)) (node (node (lf 10847144907794593103878) (lf 1053965465221333078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 5903651732698609958920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121139288) (lf 7674728330355460833316) (lf 8121139288) (lf 8121139288)) (lf 9150593959243499175976))) (node (node (node (lf 11074117765) (lf 8855355988668131672116) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1130496975025029142) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 1044957168468213768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 7674737351848366751806) (lf 3211569) (lf 3211569))) (node (node (lf 1482909) (lf 14630469718) (lf 1482909) (lf 1482909)) (node (lf 1126004372998013082) (lf 1130512369261789222) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407277777123) (lf 6272640665065582018582) (lf 131407277777123) (lf 131407277777123)) (lf 954868679756480523)) (node (node (lf 10625612834976808796176) (lf 8634112159970596012096) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436399625) (lf 138004280164422) (lf 5436399625) (lf 5436399625)) (node (lf 7583957040) (lf 7453250305681208459296) (lf 7583957040) (lf 7583957040)) (lf 8634085118581622439964)) (node (node (lf 2751766537) (lf 8634112177562782056544) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 8781370829800298774536) (lf 1712209) (lf 1712209)) (node (lf 7986864223) (lf 7453250308979743342630) (lf 7986864223) (lf 7986864223)) (lf 11543429164))) (node (node (node (lf 352267) (lf 8486484157588052852788) (lf 352267) (lf 352267)) (node (lf 91882494649641645491159056) (lf 1130496975293464602) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832738461) (lf 7453223273088327909388) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443))) (node (node (lf 1319049) (lf 131956831289446) (lf 1319049) (lf 1319049)) (node (lf 4362592289) (lf 1130514568553513002) (lf 4362592289) (lf 4362592289)) (node (lf 136905372803303) (lf 7305793441184017317910) (lf 136905372803303) (lf 136905372803303)) (lf 126450683002891)) (node (node (lf 11208532131) (lf 8486511192379956658252) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 1103503968992739416) (lf 14698520779) (lf 14698520779)) (node (lf 974899) (lf 7674737335355692335136) (lf 974899) (lf 974899)) (lf 7527082322370501181480)) (node (node (lf 1044931881915941000) (lf 1130493675550572552) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107603027) (lf 8191102041038283653128) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1044942876830105638) (lf 3211529) (lf 3211529)) (lf 9150503889449974857772))) (node (node (node (lf 918828892453707908) (lf 116560715481146) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824099) (lf 1130500274231050272) (lf 12550824099) (lf 12550824099)) (node (lf 53332622901328) (lf 7674701295563557027852) (lf 53332622901328) (lf 53332622901328)) (node (lf 918820090991050763) (lf 8191291226307494019142) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 102265051635858) (lf 1116994970223034426) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161584323) (lf 1130525564072607792) (lf 14161584323) (lf 14161584323)) (node (lf 58830449360938) (lf 7453223280784909303834) (lf 58830449360938) (lf 58830449360938)) (lf 7822194192156302082076)) (node (node (lf 95119098552483) (lf 8855419056655101018196) (lf 95119098552483) (lf 95119098552483)) (node (lf 43985633099788) (lf 7674476113383164837896) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056371) (lf 7231871364596804927524) (lf 2056371) (lf 2056371)) (lf 8043618178033072422952)) (node (node (lf 128655344107691) (lf 1130517864806744072) (lf 128655344107691) (lf 128655344107691)) (node (lf 48934106488855) (lf 7231979435594699227144) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 7231979454286396899370) (lf 3211543) (lf 3211543)) (lf 8634085127377715462188)))) (node (node (node (node (lf 1089541) (lf 8043645206227906461748) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1103489670241091596) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905995) (lf 8781541966586139164680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211559) (lf 8191246178216592326704) (lf 3211559) (lf 3211559))) (node (node (lf 1269907) (lf 123158993305676) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 1130514568150859812) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 6125012669280108625942) (lf 15504007363) (lf 15504007363)) (lf 12885426187)) (node (node (lf 2214846487) (lf 9150539929242110165056) (lf 2214846487) (lf 2214846487)) (node (lf 116561454579844) (lf 1103503967650562116) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960495) (lf 1044949473094664218) (lf 7449960495) (lf 7449960495)) (lf 7527136358968959959068)) (node (node (lf 126455112851618) (lf 1080990361923141718) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707854109071898083468) (lf 7453178234893030866952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905708437720) (lf 7453376408669798318116) (lf 136905708437720) (lf 136905708437720)) (lf 9150638995239772962856))) (node (node (node (lf 13221798021) (lf 8265096207105371308084) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1130512368188047382) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029609626) (lf 1044917586317459468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178809) (lf 8781541996272953114686) (lf 3178809) (lf 3178809))) (node (node (lf 1745077) (lf 16107044950) (lf 1745077) (lf 1745077)) (node (lf 4362592303) (lf 1130517866820010022) (lf 4362592303) (lf 4362592303)) (node (lf 135805324288199) (lf 8781397859094644441110) (lf 135805324288199) (lf 135805324288199)) (lf 1080969471201902599)) (node (node (lf 10625756967207516209168) (lf 9150666030031676768320) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973254153) (lf 1130517869235929162) (lf 5973254153) (lf 5973254153)) (node (lf 132507191877809) (lf 7231979448788838760480) (lf 132507191877809) (lf 132507191877809)) (lf 8855491083462813499420)) (node (node (lf 128104447402149) (lf 9150666047623862812768) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192781) (lf 7305649318299359805448) (lf 62128917192781) (lf 62128917192781)) (node (lf 7919747166) (lf 7453277330577507614758) (lf 7919747166) (lf 7919747166)) (lf 128654404042796))) (node (node (node (lf 42334217805837) (lf 8486511179185817124916) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607913) (lf 1130512368456482842) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510338139) (lf 7453232280287582666764) (lf 6510338139) (lf 6510338139)) (node (lf 3342673) (lf 7969930296323065118788) (lf 3342673) (lf 3342673))) (node (node (lf 118757994446984) (lf 136355548954736) (lf 118757994446984) (lf 118757994446984)) (node (lf 106115691323553) (lf 1130525563669954602) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355549880550) (lf 1044943975268007958) (lf 136355549880550) (lf 136355549880550)) (lf 1053962166686400523)) (node (node (lf 11476983971) (lf 8634112166567665778764) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 134705745477726) (lf 129207314784459) (lf 129207314784459)) (node (lf 64877763379250) (lf 7674755349754201849888) (lf 64877763379250) (lf 64877763379250)) (lf 9150395800859894513704)) (node (node (lf 58827831894059) (lf 1130496974085505032) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 7674755353052736733222) (lf 3178765) (lf 3178765)) (lf 8486457131592242069548))) (node (node (node (lf 9961448981879765155846) (lf 126456320278586) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3557187621) (lf 1103492970118201376) (lf 3557187621) (lf 3557187621)) (node (lf 123710025212121) (lf 7969876222341210996748) (lf 123710025212121) (lf 123710025212121)) (node (lf 1053928081825431563) (lf 1044953874094030918) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 119859250946194) (lf 8855419042361449857082) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235342531) (lf 1130534360165761072) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234301610) (lf 7453250302382673575962) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 7527082315773431414812)) (node (node (lf 95119098552453) (lf 9150593983432754987092) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082829) (lf 5682272789415183171592) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 7453250307880231714852) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8486421100596199784488)) (node (node (lf 26941055131685) (lf 1130525561388253192) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348821) (lf 7969849198544423469064) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 1044943976610185258) (lf 3326231) (lf 3326231)) (lf 9150620983040286703660))))))
set_option maxRecDepth 524288 in
private def p30381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4403f50018bd601fa7ffcacb053e2b9a7fec5a50b5208440fc4ffb9f6604da7fcc5d90bc53fde04b80c29feb0a7c0f04ff387b211742134ff180ae07827f7c5270ae615ac2d584cb1fdb0e8c2a44feb83f6089a7f4c5a50b523d4a7f3c0410112047c09b80c31fcb3d9c3074fe38cca18ba7f0c02f00a1179e32f864f0bcd179631886610bc93f7e10c826082c716240b14fd184323e822e9c5d30cbd3f2609882e28c3b299419b8a5e8b3f167c2d385a90c3a027c07e810d1fb23f6c15d82e28c3b167c15d8fd91fb63f244e7861d034a06c40db8a531e0229527e4c0d705c5167e78985a50b3e224c2d385a91f92296a2cfc59f0c393d967b3862c8b3f16a416982cb0ac6169c2b585a5051a2374463859f083222f42358463161918762d2861d0ee117c62f8807e9e830b347a04ed384d60a9230ec61d1fa23c4c7ef818d1da628ec7f08a79023e010c57385a70b5203fc00b8fe3159a08ac02b8f649fc716942d481fa9fc3169c2d285a901fe3d2400b81fb0b56169411287be9da73b4c7ecc2d30b4a16a47ec4fdf9e2616942d48a5b1fbe0b4c7eccfd911013f7e7898a5b1fa23b4e1708fda8c5318a4769824e9fb716942d48fda9fbb14bc4854fdb9fb2239a7eac0450b4a16a4788818f1f0e295a7e8c61d1e263f447ea8a5b1fb609647ec4fdb8b4a1efa7ecc5a5057a224a7eac5a70b523f242d28fd511253f5e0e18b109fab3f4415e8fd11faa07245884fd58b4a158c2bb8285152e205413f82a49fa713341d884d08c3b18747e8c5a50b5222027e6c58d1f9711842e1461d8c3a3f2c77d8fcc9f9f027c07f4fcd83fa16942d481f714ad3f2e15d8fcb057a3f342d28fcf05c2224a7e7c1c914d13f360fe8a530406282c2d288931eba0b8a7e5c2bb057a169c2d285a911263f26171814101f5187615381db0c3a3c4c52d89e71f963f2450e4fcb8406080454b81c715cd18767898a5b1f9629e47a48a1d010218727e5c0890c3b3f2c020804d0baa19b430e8f1115623f2450e820304022a5c0dd8ae69f93169c2d48fc89f97169c2d48021143a3f2604f811101f93f1e52b84ed14c53f160d68a549d7b3af44e74fc3835a2b0a77dc09f1df53f060f18fbf80fe3ce43154fbd8cda18a27ddcad707522b4a7dcc1510962065a7dbc66b0c413ed60618a369f67183c2ecc66b0bb13ec64f983a913dd3ebe02180c980fe3d840644fad812601fa7d5c51704ad2cde2588b369f53169446d851911a93e9e55d84b11651178633785e084a73c1c1294fa5874215327d1c3a116593e8601b806e9f3f015c02281511f0a078c30f8f9d8cde18aa31ec63d0c413e6e0a282e69f3301147c24f9787462cfa7cac30f09593e4e1d28a669f2317a433685de9f1f0e2c01c80729f1b021410282529f1700b403745f38b52169428b89068ba701fc2e985f28cab189433086549f1301140238ab69f0f052c0fd4f8582a206427c1c2ed07f20ca27c0c01703f53dfe7a48a769efb0e8c26a4f7b95de0ea45764f79804202047ac4f7787522cca7bac04d0002030a7b9c0311d85095604982549ee300c40284f6f80c2093c7b6c5e11ed719bc31b4f69812e3cf27b3c66b0bf124e62d2893b0a3a24e27b2c08f05b63c227b1c2db15113d862fc863d8cd617b212ac07f0a5e17c412a85d18ba218f27afc05500ae295a7aec1151e0917d633685f49eb7010c01180891eb30134786c07f1e1a17527abc2e7028201ba7aac14105cd3d4e0af81fa9ea30b4c09b4f4f84b201427a6c2d305953c86790861c9e9704940614f49821e3c9a7a3c1bd00a13d16336861c9e8719bc3014f418b5616a42d282251e7f08a40ac81fa9e7b030c2e7c5f90b9e3cee2f6807e9e7319bc2f54f37875e2cea166c5a905be0b3279ac45f132d3cce02b822b05b6023c7964f318c3a19b43054f2f85a63cb609b807f1e573c343054f29805a0142793c5a90b4e03ea2fdc5fb0cca188a792c0c3009a3c8e2fa8f218cda175278fc1c316cd3c762c585be9e37010c0614f198ba2189278bc49909e13c5604881369e2716a41684f0f8c4a01fc2e885f0831b16a42d38f0e830b0614009818c9e2305440c74f0f814a03fa786c66d0bd13c2e0498f09849e3c1e31a85c98b9217a403f4f05806a01ba781cb3b07522d1a3a5c5a70e96118c3a44f0182ae066a77fc5890b813bf601980509df716a42d380fe9df3051c17341638822165a0b0c16102c615fa77bc4171dc93bd62c185b49de716242e14ef189ba09822c7c58f064e0fea2cdc5810b353bbe2c485969ddb056c00e4eeb806e061a774c519064e39ea773c405064e3a02772c5810b3d3b8e2c084d70b2216722cdc4d70b353b862d482b5056e09dc0fa4edf8ae6159475c4edd88023b6e1ea83e69db30ae476bc15903e93b562c282849da719b431a42b98b520ae2768c33518393b3e138828482b7056c0ae857e9d9b0ecc2a443e381460f8a765c44f07353b262c885a09d8f143c2da45a38b02168a762c1c700a13b0e0e580509d8302bc0bd801c9d7f121c2da4ebd93e610844ff4ebb8aea159c75cc4570b693ade1a484249d6b057c0f94eb3889e16d2758c34908553abe2638ea89d5b02ac07c4eab848e14da754c15f03453a9e22e8ea587b21092751c409082222e2750c76d080e1da2494c929080a24d274fc24704113a761dd83c112b9) (ReplayFast.packedGroup 6 0x2c9c5188101216300e403850af824e01542d285a9075a0ec45948ab7047201fc2f485eb0cda19bc2ef86030c56196458b834d000a0d2c816cad30c9a07dc51181fd00c92c5e11c805506d20dac1b68b171446193401c8ad3205a01ca856caad0c9a2852842ca1d0c9a2b32822c09d0195242e1d28b0a921316a408e82d114f11e761d282cd16151e6e3cd851d0f3903962d480e5208a0ebc48482d1160924262d480e5208a0e9419b90848ef317cc28c890a8be716a42f9890881cb4114072808d0ef242a2855c4ed110142a61d283af16591de682283ab0ef141a659f8b5509da41a2853c3a5214b28a43268adaa0fb2b8c3268a308ef303940468081011641141d283b3151e2cfc5798a290c9a2b6c14f84ed20d2022c0468af30b4a16a4025877903862d420a9c62b02a541a619285730ad616942d49069157d039607283ab20893cde16c88e681cb039411a8127208a0154020807f0bd619bc3158f37214a054c83e50a59e6e41bc82250a3824e015484650a18a7a2d42837c3af07662cea79bc0e5046a0154093804100fe17ac337862b1e6e054c82283a520dd054e14f823500aa054a84cc5b90abd3cde8228337151f0e941d98b5481cb41141d5904501ca3fa484d83479fd24262072cf37047a049c822909d01ca0d1c547507d875e2ca2547d045024e01545478a9d875e2ada547c23d008201fc2d285a903f6052c1d785ed0cd6188411e804115da06bc0c74347847a049c02a804100fe0d1c5578a138bd219b42ea80410b4a16a40fd8159151e008c0da804c868f01042d285a909620cdc1d281fb15e6052c83e40e580aa010403f90450b4a16a47fe864d03ee07ec0fe814b01ca0ebc59485eb0cde172c2f4866d0bbe01540208a9d1446008c1a340e580aa010403f85eb0cde172c2f4866d0bbe284c011909f1576285417680e4a13f010425881ab2069284e2f5866f0b9617a433685df00aa010454f8a1305da0084072c0e500c1427684c909b875e2b4a84cc337074a2b6a79bd04507663cdc19b83a516a9425e2f4866d0baa2b8c7f48ac9204e408284ac1af0c49424e1178239155d424602085a50b522adc5698aed03f606bc0a58190a11b025c7d7505f83fa061a822d04520be41c61d48b33066e0e845a6505fa0e241145b180551686417c044808b010202345448af7145a2d341668b0d0c9a2b7c276829f211a2d842d285a90386151c3bc8263036e0864553508d8b4a16a40458af7010228b43268adf011a2d3403d8b63158605440f4862d0cd6188484685191216423e2a38b60a11b01ec020804b1f0941de5618b630ae615ac2d285a9166641a626a84b1120d417e8228b430b5241dc838904516c601540208127047a01fc2f5866f0c5641a47f4905f15bd42260f4800901d541a6838904516c601540938041047a01fc2f5866f0c562b0c8348adf09da0a7c0a881e8a0d34114561907116c601540938041047a01fc8348af7035e421c29790891699422e275855ea1132bdc0d780410b4a16a40fd814b074640d42588b32a10f08f403f85ed0cd618842d285a904a641ce0fe81f90296063a834c5eb0cde172c2f4866d0bbe411402a80410b4a16a432681f703f628b40fe814b00420d1e8418061068e0396072800ea08b41c483990691e26415c19b9044a10b0b4458550698b7a0ea459d833720d12c4e7898b12a07b40f459d508380420192839d071084216a48259072a0e30e9c8388b4d07620cdc59950818116020450c507f866e2c2a83ec1af206941ee512822520f30804821507785a22c3283ac3a7169941ce1688b08a0e3108483883ad07622ca2838c3a708420eb4837c337167d41b62a38b10a0c73fa4831506b96c60fe4527506987422d52833d061168d41165868b0b08424112832cadf15b610841d08ad6a03716f480d506382aa2b32830c5bd1685417e14f815389da108c0f485b902a5417652584211485416e5b184211e05416659d85bd1665173633585cca0ab3dd482a5057960a2c341d484211611415656682371625414e1fc80c482ab4124571415382aa054c2af50518b3e3f1c535504f944a28c4210904d89da0d4a825c5bd168d41262de8ade9eeb08d47ba434b846a0a7c005800d01de0d2c0f445b78b7a2bda150c5b70542157a823c3f91f5d41161d08b08a0870b6414f87c4a08340741178acca07f40fc11d823d156140fe5648239162540f61998b269eef3ddc5a1503b8b7a2b3281cc337160940ce15085b7206540de27688fca06b3c3c0c8503385de0bc42af503183620642817c08b0c491d8615e8760a05b054414f81fd03c140ae2a38266a053169c44648e188c62382813c0410356008c0265025853e0b1a811c5d90c7140865718ffd1555407e2d6805700b229cc56b8fbb07420fe42478adb08e61b5280ec23504562b9a80dc4ed16853dd611e8ae29e4b0b6412b462580823dd43308625031e00240018f249eeb01042ee85fd1ee918f631e8194a033169c2d482bd10f5405e2de8ae2a02b19943255013843240462a382629e5701fc795813c8c0b025c0928057053e03ac7fb8f670c09403e7ec88e69e73003c03f8f390b9540363308630a01714f42955009a01229aa7fec1591ff9402614f8ae28c13049c02a8608a00f0624802c159044919362d285a9042607da304c2c701d619343308608a007)) (q (ReplayFast.packedGroup 6 0x15ac2b984d501ca01542d385a50b5223f407780ed11f60024080851d03c240f40fe8201007a01bc51849b18ad62c9c2b9832509aa40fc1a58f110f3a039402a80410b4e16942d489b115622b3458981af096226bc81a814b0a2e094e0fc81fd04a526c61a58b271e220154020903f00fe1e744d88a13155926c6072800506962c9c4d88f1100aa010481f807f0bd619bc32c879d0b4a16a41d29037121324240fb503795c640ec82649b18ad615cc19284d50b4e16ac2d28abf0a9a2d5425890a113613c46093890b162d2c9e59383a7000a0d2c07285a70b522c2c14f82e12032238a593c3a70f3a0d2c2d285a9157e2b6c585823903ee049c484c1fd21211e7678980050f3a0d2c47fcaf3074a24223cec00506960e9c57945b7853e21ea1a5cf130b6e0edc00285ab1e22153419b80e5164e3fa482a879d024e0d2a3cec5a70b4a2c4c5828acd0a5e0ea43ce434b80aa010403f85eb0cde196431586031fd20edc00285ab1e22153419b80e501c2169c2d488ff075e0d2a47fc5a70b522cec569852f053e23fa593c5b7076e00142d58f110a9a0cdc0728b27075e2c5c2d285a701ca0cdc78883b7000a16ac2a685b7164e0ea481f8055008216a481b8b1315622c2429781af1366094c27681fd215f07dc566503781ca0cdc78883b7000a16ac2a68b27075e16942d4903703ee07f484890b2a15316f4561509180aa010407281af20323c2281bc055008201fc2f5866f0cb218ac30183b7000a16ac788854d066e039407085a70b520d2e81b85bd1e062b8c804834b11fe0eec1a64b278ae615ac59d84d5164d16de0028f11066e2b9c5768aff000a0ebc2db4f118b520b4419b800501ca015402085a70b4a16a485490911fd241041d983ad07622c5c5948b33160a2b4c03f829f0bd623f433784ef0b763c42848c337215200140728055008216941d983b1162e2adc5828239035e01fc2f485ed0cda19ac31a8621212212bc295852d2032095a848cab700823e1484850a9800a0ec457650a18a2e26ba593c52f0131242657385b715fd1e7658484ed13650b3628b88fe8133169c2d289b30a3a26c2002cb27000a049c48482cd0f3a2c5a002c5a905a2026459380051fd20394818d0a9206241d484b909b8b7a40da84bcb0b07462c1283ad03116aa0e8c59d507195b60e8c5695031874e0ec459640998b520b4404c434780fe0bbc2f54099964e00147f4805500820264816905500fe17ac3378659164e40b40028fe901ca01541a3904d074a0eac5479031167d40b61d9907481332c9c0028fe901ca0154020902d20aa01fc2f5866f0cb20264566906d96162c4c1d090311611026602a804100fe17ac3378603164e03942d385a50b5241b414f88fd01de16f42dd809b01322d541d0904b09de157a830c29d211540b602a85a70b4a16a41d683a7167e2c2c8168adaa06f169c2d285a916662b7c5b183a9053e40dc5a1504d81ca01545b18adf20e240c45a14b278b520b4459350339fca04f2818c2ed20992c9e19b8b27024e2c5c1d78b04964f0cdc0028fe92062415407280550082169c2d285a900fe17ac3378659164e2b345828b1307520ebc5848b0d09da418481988fc964f00147f4903120aa0154020807f066e0edc07285a70b5616942d48b270b7a425c14f88fd09da145c28e88ff11f615242608b3307562ca284bd09b15bd0d1e7f4834715bd41b62de9096a06300147f480e500aa01042d385a50b520ecc1d683b1162e0cdc5828ad316662ca4816c29f046a23f403f84ef0b7617ac3378f118c0640b40774b17824e04a458641df876e16b40988473091e077a161ca79046a29ca0efc5a70b4a16a447c89a903be0b0c56640059e26001231ec63d00fd065e1198f10800b00140cb8b0b156203942d385730ad616941d183a7160a135458984b1135e145c83689b0832f065c00280e50b4e15cc2b585a50b520e941d783b307562a3c8548abf167e135425889af11f613b415e8517213a24b44d8825d03ed065e0028b17207e065c82c83a31f0f2d342de8b54832f15cc2b5832509aa42cc0938055008201fc2f6866b0c4203942d385a50b5240c425888fb053e16f456f8f87032d40c60938055008201fc2f5866f0c0603942d385a50b522d8c5aa90970742412c14f88fd01de13bc2dd902d813602642af4b17824e001402a8041075a0e9c1d88b3f169a2afc596823900fe17b4335865305423e0c8228a468543169425790a10a55001600282a1075e40e2178c65105df19bc32c400585420ebc1d9903f000a0cdc55b400580aa049c020807f0bd619bc32c862b0bd219b42ef83ab075e03942d285a9066e41bc5948b1706a20d34276800520590a8619b80e500aa01048188b0d160a04a41d483b1161240fc589807f0bd217ac336866f0bbe180c32c9061000a002c17782f101de42bc1508acca15f16942d4864d03ee28740fe836d00c94186826834d159a0db43268a1ca0630cdc07280550082049c857903f00fe17ac337865920b20ea45939031216a413483050b58b7a2d0c56f834d0c9a0db45165031866e010407290af00aa049c81f807f20b242cc2f6866b0c420ba4006832d095e40c2593c5eb0cde18ac301812700aa3c0c84b834b164d42ce56185bd15912c9e2f5866f0cb2180c09380e500aa3c0c84b834d053e0da41b5836d01da) (ReplayFast.packedGroup 6 0x63406480ff0c3a02541d083ab04a601fc02b8053146e2b7c50b8f49203d094e02085ed0cd617e419b8a4720a62d320c6c18d01910396061800501ca05561d5804a81cb026484980c307520d1400280e51ef6297c55b808b031a2a72072c0c3075a0cdc1d083ab1f0d03261d58a28818703940618fe91df60552061c0c901ca0264002903f04a60634061812b00960ebc51f40c381ca40fc04c80c90186094e0028a6b02aa29645318a5f14aa016412983af0095094e0d7808b000a167c02085a50b5201fc2f6866b0c4218f40c785150296094a064c0e5013200142cf82c51fd205540c6861d1e223dd42f981550b4e16a407f8095031a00142cf80410192016403f85ed0cd617e45938f1f09da41ac0624f1f8082414c56f4b27964e293a064c04115ae290c5a1805707f2032247fcaef159613b457f42c5800a0b1402585f3866e23fa162c09901ca40fc16280c38b4e16a407f8095002e063430e85a50b5207ec06142c5864a15ac2b984d5000a16ac5358a6314aa12c478f804b074a153416285f29e3f12c402c800514b206bc04580410c792a7684a8a3e9363107c2af461d8112022c7bf908081cb169c2d48fcf01c90a8680e90411595039600283a70762187204cc0050b3e0a840728b13013213b458483a9160a0e8483f409981ca026247dc3af13610556002905081cb00142cf80e502aa3fa447d907520e213b47a18f97165123ee1508fe911f6169c2d480ff002e068c2b9856b064a3c7a47dc0050b3e299453583a11f8d055600280e511fe012c150859f0b4e16942d4903f02aa41d454e818d01fe005c04a81fb20e213b447d8f4387523e8a47dc0c311f60e8c5944a9d94ca0e8c52f48ff800a167c2d385a50b520e9454783ab14ca2cfc07f84ed002e07ec56d4155854203940aa83a11f0d0556002804b054240fc2cf85a70b4a16a447f818d01fe005c04a81fb018602240408155153a13b45408f49144923fe002859f0b4a16a45358a5514c63f1c02c8ffd0c9a07ec5298a0b0296020484f40e5854200142d385730ad616a419b88ff009603947f48f751e8603fc00b81a31eee0ea478f4f779fd200141db859f076a13040aa8b6709da3d862de8f7681cb001419b88ff00960a8481f80e491ff00142cf906f075e0eac47f84ed1651039604680410b4e16942d48f43031a03fc00b809503f6030c1a283a91f7628fc02b8f3c818700142cf804101ca015c03f85ed0cd617e47b084ed0186290a7b0c0410186293a072c04101ca016403f8f611f693d0e04680050b3e01042d285a914be29ac1d48fc714c63ff432681f700b2294c50581fd00fe008c1b68f9100c93c7e26581c303353c460958a4f14862c9e2768a36953b2a347a48a3094972b8c2588aac9453001453589b18b7a299a484c23915590a861d382a116160ec481c42a1874e0a8447dc005011202040468a8514523d2453242a191f608d400283b300960ec41d683a712120cdc1508b3e921300142d385a91f9e297a47dc3a711f63fa456d83b1066e23fa04cc0050b4e16942d48a5b01322b3247dc909000a0eb41d983b111f623fc072804b04720a82484c081011a4292150c059000a010403f85ed0cd6194c19b8a65205a0a840c68f83148d23fe00285a70b4a16a452f809915a523ee00285a70b4a16a452a80991559039600285a70b4a16a45318ad701333e0407f404b825604bc525818d14cd00167898005011a022c48488ff01320394002808b0102023448489b10b4e169447d83a1153a2c4c58484ed00963f5c3c94a9d81ca00140458081011a24244d883a10132169c2d285a9053e23f41d2901b01ca242447d85a90b4e012c78f877691f702640728005011602040468909136223ec58983a1161213b41d18a1395622c4c2d385730ad6169426a8b05096226ba47dc0e511f60266002808b011a242447f80050102023448490a7210a418c0028081215a0234853890920fa0394002808b0102023448489b10b4e15cc2b585a50746135482c84b1135e145c2de908f013126c62d385a50b522bcc5858b55214a0a7c2de88fd169a13b41d58b3e92130e9c48446519e861942484c005011a020404580e515e62c2c85288fb853e1e72025c04b00091e762d385a910f5196616c88e286970b84166d0192051002e1d484d4800b3c4c1a580e511f63fa481889b112120d2c788805500821e7400288fb1fd2410403f85eb0cde1964072906d136224241a58f1100aa01043ce800511f63fa4820807f0bd619bc32c862b0c06039414f80ef01da002c004810103c207f410081ff059a01541d283a1209a413c2de806f00762aaa166c5a90b4e169447e85ab0a9a0b345aa49b192120d2c788805500821e7400288fb1fd2410403f85e90cda18d40728ae3159a41042d385a505c20b540dc8fab125d24261a58f1100aa01043ce800511f63fa4820807f0bd619bc3158603121226c41d38b0a93630d2c0728055053e03bc0768009020207840fe820103fe0e9c5148fa1154524267f483a715b523ee47d890901ca0d2c0ec9030921323ec1a5909711f62c9c4848ac9153a42a2484c34b1e222c9c81f890911f62c9c0728ae3213a426a484c79d0b4a16a448448fb86963c4402a8041164e40fc03f85ed0cd618842f5866f0c56180c3ce8325136223ec14f8ab1162606bc2588f8491f7))) (q (q (ReplayFast.packedGroup 6 0x41ea129c3a704a517be2f7807e8c9701140259093024e015447588fb0696108454482d9011e01fc2f786650c96409247dc7c715ed23ae1db906506951c762d685ab0b52089408d88eb053e1c743e48421151241e451647c98b4e16a447187c905b20804507471d8b4e16a453b8a1915ee040c210871c91d7169c5658a1714e62b7c08182d908421c8232cc0050b4e16a44ef89e313a63af414f865884a7012c2d48253155a2abc450c29f05c2193616a88728c7b1f1c56142538096094c1d980452126049c31e864d053e05443e38b4d00aa2bdc049807f0bd619bc31581e103fa3d72326c7c715bd18f62d685a70b5616a4112839b0c7a0a7c450864d15e62d3410084210f91228651687c788420d2a326c5a70b520db43e388eb0402108457b463d8b4e285c56f8adb084218f2129c04b0c9a424c172825307662206022812700aa1c6c14f8151110217ac33786030c5607840fe8f8b019e040407680eb012e4172440c87b15e62a14047807e90f701fc049809114ed1c6e2d6848f0b4e2b2c5398adf15b60b6421084731255094e02582e50b5a16ac1cd811b076616ac11285ad0b4e16a4247871b053e094c210871d11d623e447187c900be04d4507471b8b5a123c5658a1714e62b7c56d836d05b211cc488464da126049c02a800513b627dc4ef89e3008a024c14f815100fe17ac337862b03c207f410089c91eba0a7c1d980e48c0b2c2c58485ad0b56169450e839b02360db408187288b9b004c02842c589da403a14dc0450c09063621085bd0319094e2d48a2d15122d34081836d0e3503962d6848f000a169c2d48ebd13fe27dc4e9809988e623e2025c04b01ca296c53588fb013203940258a6b14aa298c52d864d0b5a15cc2b585ab09aa297c258887b073616f47c940e58b5202642d281fb000a03944f385cd1621039602a804b0b5202642d281fb002607dc0fe864d1ffa076409380e5064a0ebc1d18253053617341628f61168d0b162d585490b5a0e6c162887b0a3a3ea22e6c0130b6d0a6e2b9856b05350b162d38b5520fa416c31e4253800a27cc00289db008a094a072c04b207e02642d2864d0b5a169c2b9856b0b56135416280e508b60e941cd85cd14862d1c7d38b3f144a231446a88a1010e428c1ec8eb68b9b16ac2d6864d073616942d481f703fa07ec2b5857309aa3e240a581d90b9a19340ec85a510f6241c8568881157d21ee2d385a510f62312483c5a509622cb4511888186da1474451487b91aa0d2445045cd80aa293c5aa907d20422cec04b85cc81cb012c83385a9013216947fe864d03ee07f40258055024e21ec2b5857309aa0ed407282c50ad615cc26a8ac70b4e220446288b7166e41ac59d48818b4a16a4210842316c62cdc46a887f09d60a7614e909890f73e2400289f304a60e943ce42c58b5202642d282c503f51e760028a070be716f44ff404b8b5202642d281fb0c9a16b42d583a707360ecc1d8804b14ce297c5318a6514160b141b68a3307f2226a025c09907620ecc2d585ad0c9a0e9c1cd85a90b4a07ec0ec85a700962c245859085161a2c14162836d084228ec1fc894a8097015402583a70b4a02642d481f703fa07ec3268ffd1f120ecc2f982c50f3a2aec5218b29167e28945a18239012e0fe40438fae8f3b0ecc7c480550c9a0e9c2d485a503f6052c00981f703fa3ff43ce809710f610847a782cc90f72d345998aa7145a1736176802706da021c032800f0b9a178a3cec5ab0b5a0e6c2d3905d148e282431ec36d113917ce002825313e50b1600b80ca84a700144ed89f713ae272411c802706da021c0aad00300c902662b9856b0b4a16a404c804b20a2049c58b8b0915622b3458983af09da13545828a13096203a4483404b82aa296c1d9804a82ab0ecc58b4099813241441298155058a2c2458984ed0be518760028fe113cd17ce19285a70b4a231c1d790568b73069402842c5858a2d1c2de83af16850b16192829f0b4e16942d4887b11021084276906f16c5055612980990ad615cc2d284d502aa2c245588b05162612c427688d482ab15ac04c857309aa094c82885a9053e05545a38fa710fd0556129809920a205541d2829f058a169c2d4887b0b5a16ac2d285a9110213b41a4887507362d9c01685b7839a0142162c0050b4a16a48558a0682ab0a7c3ce842102aa2d8a129c09920a22b3456b8ae304a60ebc824429b80a20734266425395c6169c2b9856b0b4a16a456984d5149621fc46288d501930a7421185b921150266822809914b6298c52b83b11466167c27785a70b520ecc52f8a6707f221e445b85bb053626c204cd045058a0ec404c8f5f0b4e0ecc2db80c916122c145868253147503261d983a70b520a7c064879d20ba17cc5948b4307f221e22f9c5a920ba1084599887907ee03745ac40c99f121e7482e85f3012e2ca45a180c9208d17ce210905d151240b404b80911e7916de00285a70b52279c75e85b6858b2b5c1d88a370b4e0ecc5698adf04a70fe421088b6831b2d8c2d6848f16aa169c2d4829f0b7a23e42398a8c82ab13b483b40e5839a151c27140c9967e024454040c3800a274c04889f68133026411a8233156102664848acc800b3c4c002409587662c32002c005012a3bec52d40958132001406180e51fd20a841d68155068a025478183ab1ec102562d380410b52) (ReplayFast.packedGroup 6 0x3c22061cfe9000a278c32c83b30c95025602580050ae615ac129809513ce070414e80951612012c7f48acd04a62c4c276800513ce070453c8f290c090256129804b000a15cc2b5809513e60704061829d87460a742a385e88187025400289f30096094c1a5409580963fa47af809504a6030c27583a3038217b42a3829c8bdb15cc2b585e9899617362e6819c89d7012c7f48f5f012a094c061834b8b560a741a5854880ff16942d4807f008e1ac42768b3a869707040d089070587004c0cd429d83820b8c13340c3824e3fa482a80050b4e16942d48a0713be13b414f88fd0d62054c33785eb00fe0e940614253876602520f0c1c1034f17340cd418d800a280a04ac04b000a0254072c9e70382187204ac04b1fd202545a18ad7053e412c5a18a810b5a169c2d483a7091e2cfc23988f908c623d204ac04b1fd2025417180e515122b7c14f82d70319039680b829f0b7a063416b8a8c812b2c5c0258fe91ebe158c2d3856b0b520e9c04a83b1019203940e082e304c2099c0fe853d0b3a077c0d3809114e62a2414f84211202238c146877683bf169c2d48a85169a2b6c210829f05ae238a0d3c07f0bd619bc315860316c21084570829f1fea002407740e5846a0b0c56f8adb0842077a064c5ad091e16a40238ad316662cb453e829f08e61aba04cc5a70b522a445538a6f053e108404c4095800a277c14f80e48097012c04a8a63034e078452c83a514ca00144e78a55008a016452d909301923eb409580d3146503262f6866b0c4203220f0c0950096299c52c8a5b05c20d2c16a8463111503260648a54834f012c04a8a5914a2023c52d812114aa01145318059212601fc2f6866b0c4203267e28fd4812b032404a800501ae279a04ac0c91562012c573822d008a2c2402a8a79023a023c04a8b1300fe17a43368635034e0b6c0d682570a5e242a0d3ca79023a0154573808f15620114116807f0bd219b431a8b1305ca2c2400289e70b4e1694586842116223dcc0d38a97029a0b6c81a82570a2a24ba04acae714f2023c08e82e5156208b402282db035a025402a85a70b4a16a42108f0911c624bc0fe81dd215d069e00289e7034a069c0288031152d032602a804b000a049c84980c90c7a0e940f089f315762bbc59f8045012601fc2f6866b0bf2034c7fb8a4283c3094c02580c90c7a0e940f082e10b560e942a685a9053a3f6415e84ea858b16942d4829f05890786849812700aa16942d48aff15922d54022809300fe17ac2f6866f0cd618ac31081e105aa06b48398f0883c30154571900902a207840fe82011eba28c2211c4230abd1c9600285a50b52277c4fb829f09da3f72329c3af09a918f612990670ca6094c02589090c7a23ea2f9c0050be5194e02582e08c7b0b5414e44eb8a2e220a14ec2cd084616a414e8fda84ab16942d488ff1ffe403a0c6c5a70b4a16a447188e7084213b45b140c98096094c849812700aa032455d8aef168e2a0416c808f031a412c5a182550e4906365778a8105b22d1c17285ab0b4a16a456b829f11ce238428b83a50a9a23a2064c04b05ca094c0c6887b0c7a1c9432982d5075e032214ec4eb053a21ca064ca8d14e2169c2b9856b0b4a16a426a8a7d096224b447280c9126d194e84982d90ca62b242b9856b0b560e941d7854d157e13543e44653811e0b6409380550ca6095602285a50b520e940fb81fd042a095478481a71545194e16c812700aa01142d285a9151e07dc0fe82151e16069c555463d8096094c440879d114218f401689090696049c02a808f008a424c03f85ed0cd6194c17287c705b224e41d18045024e01545a6852f0b72421a49cc423008a15cc2b585a50b52135459982ed09620ca447289370b1a4182484c7c716c5220617285ad02362204450c7c7151122062d385a50b520b6444087c70e3228b2440c5a716c628c421081030e4121ee849812700aa00144f18aaf15fe1f1c57b8725005a011400289e314ee16942d483a5075e07ec5798aed0296024425885b920691c962d585a50b523cfc0fb418d80960b941299093024e01542b9856b0b5627240c6864b0e4a0e941d7854d1f12135443d829f11423eb42f5866f0c0618ac440800902a203bc0a98ac8910300b40f081e903fe13b45558ec316cd21ee5718a7315b60b643e4c52f12711c96025825305ca27242d685ab0b52089408d8725121206341d2804b04a60b944e485ad02361c9414f85ab044a1f240c68151008a0a7c849812700aa0ebc440866f0bd621ec450d0691659220614f80550c56054c0f0820114611c962d385a50b522b8c5398a1705b21c6608187210e320324392464b800a16942d48a0713be274c276829f1e6d0636025825305ca2284325871d0cb2424c440818d1585272684985a70b4a16a447f8aaf15963ffc57f86b111fa16f40a98af70cde187c1d78fb915d9094e0259093024e01542d285a904a607dc0fd81fd02b2275c1d383b115762bbc54f8b3f1f12069c4e449d78096169412985a903ee07f4849812700aa0ecc1d88f8911f60d2c210902d1f86272604982d51e1126c62d685a70b5229dc57b8421074e123c579847312560af447c490994e241e450a464b8c9618f2483c4d900a1228602582e5155a192c38d4253809616a41298aef11422b5a470c5a70b52238c4708b4291d72b5c57785ab0b52)) (q (ReplayFast.packedGroup 6 0x1c96392862c926f34a47b98d62871f0e3c03948e18f4623823e4c38d0f461f22496c7a319c124a628482229217188c30c828e92131e8c61e49078c06241c5d880cf11f5241e06b8901819a1e8c5c548ff83fa1c7247dc7a3195923d619a8c1491c3290452185b48f93290c520860519c11e8e0cb85fb0e311c760f1862d1f6e063a301c6030f462382301c7c91a62023c3018bd10e3a023c08e82db10f635e401b88eb03fa23d447cc10100dd23d60208f3291d708ac02b824f0c0218e400187a891d30bcc18e48e785e60c7a472c14f00461f12301c7c91a62023c301871d98be040c16d82010456015c38e80030c011796013814f00c217940f146039a62023c01682db0c0621ee02b81ff029e18023e4c7c910f6035c47048e38e3232e243dcc5f010a035c5e88021019a21ec65c48e183722f422f4c0710bd20522450c21f0b690be617c82f70afd087e01b821f072601ca440c21f0b6921ee0268f230e311f2606b8bd10372035c5e8808b0f8e35e401b811500e21f2406c804d1bc200941a08dd10716377a439c3930b691f2e16481e48f9317742e8803715762ae4115806f00e207f410f824f05a63acc0a447c7811608ac01181ff029e1f160f1862d0f53176402647a3836637947b98d788f3b00842fc47799e321774026477787ae1d2e18683e68e4b3edc0cb460184561802166c01505991c760298f6e82ab014c0aa466f808a40d2336c11f1eb519ae05d8ec0854308d41504669845e3c92333c053210519961198f9e8cc70d04768404d80820132075c05501d5063e022818e80cb014c03241e780ae079a0f1c05703c503be02a80ee80c3014c030434f80b20d3a194c047065103b602a80ec832701140c94191808a06420cac0450329031602180c4818f010c063434d80b20d321a8c05906a1018e029806283d3015c0f4435380b20d4a0f2c05703c9190e33586428b8f19b42e346578cda195a327c64f0cd1198632786628cbf193c32f46458cc2199a30dc6610c35186633286448c231994308400f8cde003a2e5c66f0c31003e2e5800e8b8f171c00745f9811201042fc471b853e049c11a82c6832f01140cb4719812e010c7a546b18b023b2227ec5a509f90ad62d482b4887b169c21e45018b4a140221fc5a7087d11062d384408877169c21d43f18b060fc227fc5a509fd140e2d2850289f7169427d459d8b0216722d0c5810b410ade2d482b6856716a415944438b4e110a357c345037919760028fb08b3716442cd46598b0a3b3a326c005140d192e00289fe8c7b00144fd4631800a27da315c00513e518a600289ee8c4300144f5461d800a2732303c00513cd18161c785b485930a6416446039af23b0c6f246018c52078a2fccffb009917ce251801c8bdb141c2da45eb8c5619bc32382c68bd30e3c75f45bb8a1e088a150c057024e0a7c15080ea8ac7158c09b45ad88e6378a2b1c0570c221834332866f0c5e180c84444ef9ed618aa275cfe5026d107e2878394869705346bf8f731c110c8609380451fed0b3600d818a858b015c0f481e5029e07f47d08d78858706bc81742a183d20a167f1860684a706b41294255824a1892129c1b117dd06f6789804a82a711843f340e58cda1802064cea31251030e0298085040a009c0304099a006018204ac01900220c7a025cefb009501fe0188ec4809700142b185a70aee15ac2d585a900963fa403f859f14b6298c4e78a5720a213bc04a8a59013207140de83b30b3a0b845298223050a299c16a81ff01921e8c2dd841f0f8a09ac2af409994b2296c17082d503361d8c0ab81b314a5025603f804b1fd241440618a6880ff012c03f8099012903263d487f305121f2a04ac07f009602545738fe9159a2c242d585a501922c4c27680e5152e088c0ff81b30e9d03960028f7113cd03265738fe9159a16ac0cd8157152e088c1d981ff03661d2c5864095800a039203fc04b00fe025414f81530192071417082a115f5054e04a829f00fe012c7f4815304a60954150c5a90c99094e2d482cd034212f41d982530c9a2bba129c42116c1054e03f82e08193025414f807f00963fa400285a70b52278c06482e102a60b544714153800a0ecc75e40c9800a278c4f985ab140e17cc1d2854d0e4901fe02580c91fd2415404a807f0382094c2d581531e52089a0a9c1c104c60b0c150407f853e049c7f48f5f000a169c2b9856b0b5616942d489f3140e17cc27683a511fa054c1d7866f13de17ac32382ed00fe0b140e1854909961de2162c00513ee281c27682c504c207f40f286310cc219741de834e858b0b4c1634095812a012c7f4800501ae277a150c1c10342241c7f740c980960784064429d80360c82129c1c11e0103260028a030187169425e900a812b012c002809513ce3f8404cc00513ce07145884095812a0b940258fe9000a16ac2d285a9013227cc5778a8115ae23ac16c829f005a239c47083b3168e145c28e88e911ca241c2a54099812a0b940258fe90b5616a40618099019200bc02881bd044609541628a8d155607fc82141df82ae061a064c2e51fd22b2c5718a7305b203240168051038a2b82064ca730b5a169c2d285a902361c6450b4099874e012c04a82e501863fa41508f5f07661c7438d89b1005a16b42478fe9076203240938051034a06f416681df0132108404981ff1ec6) (ReplayFast.packedGroup 6 0x7a2075c07d0466054412980eb18ea0a7c0f4862d1ece0c84076c0d3187903ae11981511fa23e2c0fe81e30c5a3d9c7db80d301ca0c8465981a9032d039638c8cd081c731d414f81e90c5a3d9c19080cf18790316093811d1a85026e0808f0481330a7c09385eb03d101f61298cfb1b6e03145e880e318be0794150807d1a620b1404c82371bce04740408021061617542eb85db01ca17843088061027207f40ed826501d603b429f809b1bbe11cc21240999b6e094c67d80c517a2038c62f81e5010201f4698811d0082015478682c5023a0a8404080210082015402681a504c207f404c42c5823a0a8404080210082015416985f9026e069430686110bc2379403081fd0bde08dc6f3853d04c501f61298cfb1b6e03145e880e318be0794150808100420b7c162807d046e379c18585d50bae03942f0806103b603ac04b8466858b094c6db80c501c6317c16281e488cf033465c430b809a06942e842c599f62f4416f82a1010200842f28d79058a0a8404082df004201340d2826103fa01842ef8fbd0f950b162eb85e100c207f416242a182060d2c69841e599f637240938db7053e08d40628bd101c6317c040802100820154129830b009a06940db8d79054209840fe8fbf03c90a8667d803b034a36dc6e4829f046a0a843238f9d03d207940a5905e8617372409382350102010402a8f0c858b178c13042a185a61c6a071c0c517a22aec55c825301c606940db8d791fa200dc30040e384a603145e88cfb157636dc55c82c51a62038c1508023004a35e46e88fd1043f087c08c85b48543022408e804100aa01342ed85d90c2204e479d82371bce0e9c1d985ad1bbd079e22985b48007079c2ea804d0002000c15041e7853e08d40728fbd0ac600240f440e38112010402a81011fa235e401a814f004601bc038804d03fa17544728fbd046a079c6e4829901ce038c2e382cb043a2aec55c82590b6a114c22483910f0a0c2c6e842c584a603146db8cfb058a119a08bc2df1fa200dc10c8116858b045416245e3839237922b1c29f024e03aa233cdc906970b7c16742c597a23f446bc802315762ae411a829f058a18b42ec804d011a377c7ae8035071a08742da4285846a0a7c16b8562818b33ec6db80d71a62031462f82530696020c0818027040601842f18f67019e238a062c25319f636dc06b8d310c06372408e8abb157200b40e38d79029e0a1403d80911bbe0e946f180cf01b60e3465c8de1012e0fd406285f71f3a078c0fe860500e50a1655c8abb038e35e408e8467050a08dc6f380cf01b632e46f08097139e17fa0e3c02d038e3f44300c21904c601cc2858eb8850b119c0a780cf050a32e2233c11d00aa04047c58fd103fa35e406780db029e32e46f08601046e379c23385ff8766378a233c097023a0fd423880c50bee17fc7ce866103ce039c233460180863f02142c11d00aa010c04b85c9050a182c14c86008c0708d414f82d70c06317c08180830ac5180e16b829f046a180c0678cb9012e1822301c2d7053e08d408082c50c5e405438d4563823a158a2e8c2670a7a37921a5c07f1af1045e0398265022e142c2da42538696340c6f98dbf0ba2094c3d19045198d17461a58dbf0ba20d2c6f98dbf1a061e8c0678cc68c033d3409b45fd8bc218322e8c1a503523dc46c242f985f20c7a1a5c6030c0206b467f834b1a6e047416d85fd17c2174463386138042040c2fc45d1845a06b4047811d05b6095466086131c0600d42e846138682034470245d1811e1ea408081370bf2184c01285d11bf6093c1c587c68f5301bc03881fd0716093c6fd8639004a1ea22fecd3719fe08b40d682db0bfa1c640678cc08bfb047404785fd0bea1744305824f026e07f408081031f16319a1a5c6030c0206b467f822d11f2022c5f087c50e3217f478c834b031d23e6300860319fe035c5f0822d035a09540668cc090f71c642fd81948f8b034c66046018c06054411686010402078c3168fb7035a065a300c6030f8a06b4624815100ae27fc04782db10f6180467b81fd006e23e408f8ca5019e2e7c5308a6300de01cc08c89fb0c0a345a4fdc0d113f523e604781ad11f127fe30187c5035a31240a8822d19e623fe47f8f5c93f70d0468c49f78baa241e7a281968f8b180c3e281ad1212241c5ba80d1191e0d0464689e786720e8c6414907835a033c48447c58f8a180c48389e7035e047404788f982a2015c16d860103fa23e24f9c5d51f7a27be0f4829905a123e601a88f893d73ecc09c49e7811e06b416d887b178200dc0a880570c0207f408e88f991f2279a485c90b032d241e3e28603120e04744f3c0451e65241e3e2860302023e2c0fe81ad120d179610185e493c709ac151460399f6180c6db49df83fa3f024edc475027115062a085b4871b04641c6807093af006c18e49d38b0216d24e7c47107ea04e47f280c4939b0fe40624907811e054402b82db0c011f1630181ad0f8923ae62b8f7319211f1e0fe80728f8b180c0a8822b120e022c3e388eb0f8a313a4e4c1511f7a0b2616481e891d71f1c483808b0c06054411580cd12121f1610080210f891f1e3e386030f464114656428581d60a140f447c7920e180c04580050f8e00dc7ae8115019a03640fe88eb05a61e8c5208ce30bd20d0449647c78f8e1e8c0668cb29363175449ccf45031d)))) (q (q (q (ReplayFast.packedGroup 6 0x234040801f14c2345c624807d806a04ca03dc38d0b69007e001809901020234044807b00fa094c04d8c4f003e3232069c1b1032d007e00f8c7505be034c0d2902b1921034e48480d513ce323a00fc1b1003d026e0018099011a0224002807d04a600d40d8809b14fe04cc6af409b806a045406680710f9224b204cc00304a602645cf809b14c2298c01680d719e602440998d168137312404180d719e50266001807d04a6026404d80d316ea021c0418c2117620b7c075809b01a62dd404189011761034e06980d701c9034e06b80cf01c5026e04d862b13e2071c06981a918422f0404881171761071e4f8862b006a1e8c5c580cd176202446108133871a03b42da409b806a16e4067809b006a23ec048892d071a2384076c21d071d026e08a809a81d706948158c2681cb039404181a911d503960d4893681c7242404188fa81a706940d48bc12026309a04dc2df005a034c0a48f8b00e20374227821d079216dc47081a504ce3b342454099800601f404c809b01ca071c0718b7501062ec2072c09b013201f40a8800300f603945fd8bb1053e07a40f2862e81cb00d407185b90f46033c66840e382a201ec14f829b03d218bc80a80cf03b632b204dc07d000601ec075409980fa0544001807b01da0a1404d8c4f18ea04cc04c409b84a601f4001807b02023f4404d8bc10352038a04dc07b013607f40a881e30c5a3edc07682850202033c072819683cb40540edc2d70e35071e63a80831a85007e0a8801e81cb05440ed81c702a23f447c581fd03c618b47b380e50642158a0e3cc75038e30f20edc15117f62e2c0e3c29f06423d940f440e382a22fec00fc29f0e4a07a2001c00304a601f400f8cff0362038c6338021009a17542fa87191982071c06681db1a6d038e0e381b119fe2b5c56a80e3022a046469b81db204e01346bf8025114237ea0edc11d00aa01142ed85d90c2204e479d823b1c160e9c1d98e0308e6381a0e3c1b119fe04040718c670042040c0268d370baa17d406681c681c706c467f8ad715aa00d47e8806f00e235fc0fe821d029a008c81385d50bae17d42e5871902ea330413e809d03ce0302062c14d1362409a00fc00304a62f8467f80c518ce038c06b80cf01b634dc2338cc11c0a025c38c89cf0bea381c30583a5003d071e38c8cc081c7040c06b8d36818b03147948be0818b2f840e68e08803f276c701400380fa094c0718003003e03140d8801f14c2001448385d5204e013467b80251fa2087c686401f8362071c08e823302a2076c00f8c4f004227cc026401f803e076e0e38129000a076c0f282df05920e941d78219066e0b147ef8d9e859336ac5a08116858b001419b82c5022e07245a242c59b560ebc6cf42199b522cf408b41e5825204746b083a5075e357c19b8d5483b708cc0a889f3204d071e0a8823303b627ba00fc23305be27242ea804d00420334484400381c6000c129807d003e03160d881e51891007e683801f0362048467989070baa409c67b81151fa1007e68380c519e606c4119815105ae065c30f86231e323e7430885dd03c604dc02681fd0202007c03740c5846605440d888fe8007038c03e81b101c601f41298003038e033406241c780fa038c1198151038e076c0f4829f0431076e1198057008a3efa0e3c25300fa038c1198057008a076c0e3803500de04641628f0d160e00140268025114238b2162c07d01c6076c6c589f7204d0a86283850083b708cc0a88057008a076a10ccc7503cb00844fb804c800708cc0a8821919a20a7c00181e9020218b42ec9027009a32cc01081e4843308cc12a41e59fa230f20e3c1fd043223946c540e380fa094c07181c7173e0b140f281a900fe33da0f2c23302a20a8408f8cf305be065c0f2861e854308cc02b80451e1e065a0f2cf9d0591071e0e3834b176204740f28b7502060c2a0f2c11d0466054402b80450616277c04d41c7838e033c06b823303ca179415081a508ce08cc0a88057008a1724800860b1f3a078c0fe85ad04c23d4465642a180fe1e8c65941e5820632b401781e4838f035c06781c7121206a403f8c56838f119c15085ad1482290c0e385628b5b08cc02b80451ed1158e0d48cb28543119c15087a3195a0c2e1198057008a3cbc18542a188ce08cc0a8804502020a82233c11d024a32b2185c23302a2015c02285f1201a0b22150c05713be3e2a071c07d04a6038c68382a1173d0b160678ca485430a84624802f058a08cc0a8820303c618b47db85b9032d0a8606b8cf3024208cc02b80450542040416b8f2c858b33dc7b98d1a854308cc0a88fd11f1633dc0fe81a90e39038e03e823302a2015c022825301c603b40628285054208cc2f2830b00fe362a142c23302a2040c5d88d43053e07a43168f670642033c65640ed846603ae0a880d717f60a7c0f4862d1ece0c8407640e380fa08cc0a88057008a038c07580c505420b1463a8285189d0b1603e8253061600b4162805086170a6c0678285195903ae071807d01d62fec14d80ed819a2e2a075c0e300fa03ac63a829b01d903ae08a80ea858b073472041e58b721e8a071c07d0466054402b804503ca031407182a197f6076e14f81da81c708cc0a880e302023e2c0fe802d00a2054411981e30c5a3edc0d2819683cb040403e823302a2015c02280eb17f60a7c09381db9f7e) (ReplayFast.packedGroup 6 0xdd61ba86930a0e1a6234dc4131dc90dd6589869b00b2014c1ba4b178b1a16fa589c5050d3316b434c4b11861e0de2586c49714c12c2e26d8a28961312645304b07802e00440c44b0582ae067a57fc57b09a11de63bc819495f709c415a4af783763c02579c03b01812b26189800c955b0cdc5644a918572084476c4663952230b43318c3295232ab454844eb812e040c04184ea831f053411c818e95df05640c34aed87b610f2250c4a100392b9e15c82d095c7022402644eb823e0b5c2758f1a95c3141c251835d09f52a762288a9c95bf055c0d14adb807201ba0c8c4b103212b5e1978c2a95ab0f5c1f34ad38b06106a566c4850b690a160418284939b04b44e64acb8622100472b4ac99cb60cf473c4ac788920e6a561cbad17660cbc5d74abf983a30441978c2c93d727ac0264abb840a01922e9c5d3078d2ae628c84b2956f396c19f8e7e95630ccc19c8e66955f2cac19e8b14955b0ce419b8e8e955708cc7cc40c583560312553c5cb0c6d2a8e60e833118212a7e1988bec953b14342da46af823e04f2315c6af0c550dbe610836f16ed2a5e6a683371a9d2a4673c83411cfd134e2c28eb8899f134c2b684ce951f047c6774a8d8aba155c1fd4a89872216d2542c35f09f52a06287806d073d29fe092908c94fb05c42564a7985763f3253bcc0f066e3962332c4490cc1193e2c685c28c670cdc61b4627866e39f22f8cdef1d0612c474d452184220982210c44b0b6909360a6819184760642124c45507e105860b0819a81df10840774245821e01ba121c15f03e9029e05380ca83c7011c258805909da05440f1866f0322199431382490c9e14820f1c24303c618cc7ce864f200209342904243848a090c2f8852094e716147634a719f9e046a537c5a90b6929a61888a678932129a532c451091d298618784a694b3290c2ac84f094a716cc528c11b149f00d40394a4b892e129a523c05f06f5290e22f84249483143c0368224947f0b8411f8532947715f476a4a3781ae0b9a519c313095928c61dd8530945b125c2af4613823a184a514c5910b3928961dc8476944710647724a1d84be3be250cc14705c5285e2ac83ea942b0c4c2534a1382d212b2507c4570735282e12f85509413050408d464586220f9a2f8c6450be1281e010804c940712dc2bf49ff82da1ba24fdc499095127de22d8ef293e701fc17349ef88be109a4f3cd091a8e040c63c49df82820b8a4edc1430235273e18384ac9393057c0ce49b182ae06ec0ce477d861e1df2194c5530ab20fea151c1dd054505960b281670afd0bc6176832905e20d4a49bc2ed09620ca2496ccfb06de33e2484c1ab029a05d2483c2af01ed177e2c585c086a308440ac81f283d307a45fa81b11b8507a60d681b917b103a618884ac801b1264255400789da08dc043836d00c6177c7de8657069e0d44003800d058a03a40f449018a0e13f2277c22b049e13bc7f848ff8a5e095a052c0a50195173e08f85cf018d23ee15781f291f313cc475c2bb03b20aca472c4190b45238e15d8fc88f8b051c3d4c44d0bed1e161d284928dd3125c25446e387aa0ffc1f446dd8832114424646d7889a16d2368c44d07e11b2604f80f68d2f145c2e040b381661e1437483fd0d921b8c20b86970da11b263c284190dd11a5e36b846107aa3b7423b83fd0b1a0cbc1fd468b87b60fc22f7c5050b6902ce02a80590bde1b8c05987c50da2111c21486dc8bef124c1d2848c86eb0c3c1ba45ef8bde02ce05985f70da20c443d445f78bee0fc22dcc3f10ade3b92059c6c90d2e1b441f780b30d16143c3c286e90b0216d42d285b881671b2405986d10d2f0c1c3d440b3807a0c5c470869701660074139805300ae08340b48ed491c3014c02b88a182e208321bac3bb06e91b26364830700b2014c1bc4323807a0c7218cc319002a0c8a3e5c3c10a6d1f2601c838387060bd418d47c7861a0de23e2c7c50bde1b8a3e2c05500b2014c18586dd08921b241dc830d06e91ea676e86d68f0b3bbc20486d68e4b117c23c442d88c610b2153c2bd054d1c762d385b48e3716942da46e784be152a330c5850b69191e0f782b88c5f0ff424544f58a2e13d2316c14505c51816224835f0875180e22580f5087910a622f84288bef015402c83d307b617da300c25f05cd17fe1ed843a8bfb15842da45fb8ace16d22fbc42b0db9082e123820a8bdf015402c8445089a17ba2f9c25d05cd17be36e830b0da117ae0f784fc8bcb07bc15945e383de174613882b28b8f09742a642a984d60aa22dcc6e70b5b016402b83208ac709641704467877e0dda21bc05500a60e3e09a81068643126427b430b87ae10aa164c2af05a10b1602c85c8853711242204285826e17f40304253811a02040458c6e843f127427d42198432387419f8e1284330ccc19c8e1683cf324c2588c8283cb00b403841db814a03da0e3c50f0739065e21b8eac82730984132853d03a504ce03085fd0271045e01985b681db0b6409085f881d7027c08680f6815703dc07d80ab087503961d8830481c712942f9409b88a63bd203ec4550b6901ee17f82fd0afd00161c485b48007094c001800515aa2b5c03d8be1011a0204701807d18cd026619085fb031d01ee002800304a6035c69b80911c06020c6338ad5005a03b456b807a803f06a40a6818e800b000c1298099000a)) (q (ReplayFast.packedGroup 6 0xaa4481459f875a23f40ec859f121a278c49e459f80da115c4e9864b01c2167a325c11b01ae3d04325864d0b7a181a4f1c2bd13c523f603688fd1413051453548fd875a3d4c1d481d9068a01b447e8a09155a1cfc4de4aad8b223b7c26a4a0987ae2ab4504873e955b240c4db826b092e162c2af4a0988ae274c2b58c6f192523f622b88fd05530aa40708a0893b707641a28d29064201b422b88591ac6276c5564d6388ae051424683fd192535860a18a6a9a5307641a28d289abf07641a28ab09a9b0a24692893291e30e041ab88f09a870a244444d0d881a324a478c79311e1324e1eb83e891e3324c6a68d0d198e324c6a68d0d068a350c6928bef028623c26a1cd4d1926261c686cd0d1a86058c4bd4d439abe01b422b83450282350c08d4d5f9a1a35562c489a9081a165a6a8c259045135362d484571aa235344e989889a9b01b422b83451a4a35346aa49db81c2276a6aac3d7068a109423189969aa3115c4e989b49a9f0ffc4d14c9383b20d14190806d08ae0d1442c8843192635364ed8d4381c20c2a686c14511e30e84532481b889e274a1c0c3810f2707641a2832087030e0440d83450f2623c439683d7084a118c39848f183b2343468188f09a6f0c441f5479386ae0e0440d81d911fa09ac14089e302de0aec15e87930ac624ba68bc1a90969343607382a8957705bc24b8aba90370e041ab881a885710ac27b481b83b20d1455883211036216438280e70615261e144892e87030e041ab834503b2261c6868d171a6307641904d17889e076468b89891dde0ff4144848d028e330268bcd17089e34c41eb83e907fa0f242454d319dde100c4c74d17936a0f5c212846313453436190886f1086314e2c4859714f3100c427498786421d744bd89891dde101c4b6475d8eba26f47778403132d1d76369873f9a4a26d2369c40d1ddd146e07082b4878b04d40854381875a0e841ab85810eba16a41a283690b6a113c1c2838114f20764190814903fa1cfc4c3897b12ea1cb448e86d308be04d46b38d711aa2314c1e2851b0a5e00a40aa82c105b91cfe0a4873f1352340e1888cff87ae0faa39fc73f19fe34944978135081633ee1e0847c8e7f1cfc49d8d0d136529e61d683a106ae1d7453c4b6184d20ad2596c3c10a612bce2c585190b7d29e60ec8345064216a42c085b5089e2bcc46785a301b20b8c53c88bc95e70d142d485810b6a113c1c28c9307022cb42c884db15e61e540b789b895e72d845838af296c308a411f8b611dca036417182bb1f9a33ec3c74cff8e6a117c1e083111cc12cb62d485810b6a113c46783a909c6096417082e7057604c467f8b2d130d33fe2058fcd0e4a263a411c823130d324e43088431a4a21625b3c1d50422074a538c591099526e6074897a904714644c048218a2e14744dc477b8a2e14744c1475d86ae07641a28cb307960eb43ae844f070215342a4825b0ef620841908cd112662474692892e9043096c1908c928ef7096c1088149075a07641a284d710420c8467f8933123a33ec3bd4821956220841908d169043207c41288211046117c188851d1cd91d761d68355079632cc2d481d9068a274c2a6823f0426096c1cf8d030916123c2da83fd026215a418f801101f20ad415d875d05ba0c845b3475d94e20c843ae4d038a9a32cc0ec83451a620c8412d85a913a6340a698c1d91a532ac4190885910c234961eb8a429a370b3c15a4ab788c62652435c40b1dde214c55b886a9a2f216438288611a1b117c09a83111aa1341e01f831e9a0733444494cff850e1dc267dc31102de366469284731b2d33e62b882b499ef117c679c13508f133be42c886119c73a9c4274cd1850e0a243cf4cc785122472660c321123920ee41f8ea7107532ce12e8cad879632961d6854c992720943aec75d10dd320e82280de955b2ab441244b3864e12ca63ac3111db931be1fe8ee498af2fd462b8fcd0512249262bcfcd13452eb65d6891c989f0ff41f64c3d828e123a5fdc5190bbd2fd64de8bef851224ca2e7c0430b9d2f0609a847c975b0a244c44b67927a0a2c3bd4b63849614da5b0c7cb130d2d6609a810496ab05bc2564b4d86422d1e202896c968b09741704b2d93022cb44b6493f826a24fa596c3c11dd12aee18884aa956f14747734ab18642210a556c2a710352a0620683ff10a51d76146875c94e33bbc41449eb811227aa0f1c22b03c529ae2288a708267020c099425583620952531c58b157123fe04988fe813308e404c42c3845a0b0a52fc3b7155929660138aba94af2ac455b4a558a2e2962077c12901dd1b760a186dc9213008c484442d87b210b2334c08f0cd123860238f829143112c5a2468f888e2382346c4571501199e04086668d13015402c8a630752297c02b8a571fd229541d68a6b0ae615ac596438d806a0e321bac68d0a0a1a241ba805300ae1424450868e885715642154b4581ea10fa5a1c5b3168303d459fc43d0afa0ae259dc05500ae0aa2346c68906ea014c02b85ad11421a3259bc0731667004c0fa4b2d89621354059468d8dd61434346468986ea1a2402c805306ee0eec3444b29882a122a593c57105652c4e0a28a6491c303d457646cb80b2015c27a469382de12a2344c8e10d26142428386888d272384349850f0b5a1a3234cc537026208fc17345b98b6616e2349c5ad0d95) (ReplayFast.packedGroup 6 0x233c69288c68c5f29a408387ad12220d146378801136a1cc41eb873f12c626f41f4844f0c5d1eb60838101070a0d9c3d2c019002a0302396c0e1056d1c7e2a6854904be27ec0b7875109ae1d321c7c44f079e29bc2478cad0ad20b7c77082b310de03e21bbc5610aca132a106c44f0e3d042e07c82cf056d041e3d2810b0a1614342d9834516861eb43f689450e5a1f8402f8171041a083c1bb81d9047e0edc59f80e1020e04c4247897b071e0b9c48e47ed8f5a1e940858ab10a1a142c24c8a610f9d1eb6085850d0a162d0c3d287a710561c0402f850b146620aa3d2c10b0a1614341a28b430f4a315c285850d0f5a1fb46a7c1711a9b0a045d6c55b09511ece2d9841909151e963d28ab11256042c286850b0f651e9608583450f4a331c1a28bad0a1631bc7718838975b331c2858bac8f4b042c24c850d0a1628543d24d4388c216fa5a1c5b3121e2d0a259c49b0a3a12ca694c40912d9343612f82e099ef15bc2ce4439887215fa677c51309ae15225a0c2bb0b851e4e12f854c82170d5c085462f879e18ba38fc3cf09151bde1fe8eee8deb0edc289854882171e4c5a0810b0dea1c7c38086f715621cb2660c17109511c7e08586f50e3e1f844a2805f14670d14588471f8dea042c385c71f0dff2ac43da46f58f262d040858cc10dfe28cc085879319820d145a086f5198e1c2a37acb410de91bfe37f870499a315c42ce4cc786260c841bc820315912d062258b409983042c5348ca5868a1fb439888a28fdb1f5418983eb07aa1fb259bcb4d0ffd2cce26e859c956305c44fd490f966e03d408d8ee102820b3a41dc58114dd1e4e0858b370b5220ec4878d5f0f261cb422580f50236274c4c48141198d243e41d810b03b22ac43c9890e95630d140ec883b1561243e3f0890f128920ee41d8b3302161e4c62bc70514671be4394817114652cce085886f166604040604c5382e22b225fac3d307d124ce22289d292230e841d688f11de21522487c17100be0832437c01703e91eb63d688350e630c4c02f8378886b00dc038410b8b521cc408589d3086a0adc48882ce908722d4325cd431015042e08589111086192c08589110e3e22d414488259612243a38fcb09105515762ae82808da70a2438b410b8c96042c369871f0c9624444898933088a0c4c62789da8e3f0d1438f828912c60c4c412825b19a11c7e629886e8da7192c41d873112220d143698bf512561c7a5fac6ff0512315a369c7310da6111459f80e1020a04c45fa4c6f881e3bba5fac3a1091d1b4e48886d2964f0b3c593410b8216244612e88f08da71cc4325834502161b4c4de8933051221822aec55d07d51b4e3698bf512b91b4e3698bf512211b4e1448bf51061042e325810b0da6258c1898d4f07d9042e398864b10760d14369810b18af2fd4395410b82162fd448a410b826a2d6408580e100b60adc11282bb18ad2fd6189837917ea003262bc23f05b92fd60b4805b044d2eb64198b4d8a3a3c5a421cbad108529e60eb81e5045123c61d08ca48e631cc43c988b08e631cc412e81d90c960d1419088f1114529c6771883291e30c4c412c37900b6284c1144731904a076441d85a9068a1cc466083210e5a25b447884091312274c2228b4d12f523c6144898913a61114478897a92e7135c538473183b2192c41d85a9068a25cc4e984450e620c8453c83131dba102c4cb4a79929e0ffc4ac473183b20c843988a79124a1b8c49947318e6224643944a798642213c53c4a8184b6154253cc94f11e225624b9c82503b2192c1a2832112e6103c4b189a314d70c4c76e4973864225cc41e892492e70c84144892392c6213e18983ec907b0f541f4482583b220ec2d48345156220f44e98445064221843828825109e04d41ff886a907b0d1432581d91562248c41e46ff8dfe24ae1898a6692470c84427883514f224661ea874a91e304d4435c46108f121567218e39065e38c241ec32110dd20ee225870381ea10f42b38a6e8c9711241548b41070b0aa41ab8cb30e060e14112822704b60b3c15982b704ee192c0c44703855232cc2d489d30e060f3c247848b14de04c41fe856905660aec1d6854d047e1c8416e881d9dde247a390c31107d91c0e1548703057215a453747038b52274c154835719660d14070864b01f209e415982bb0e061c8441d897312fe20744b4483b90760a244bc8a6b12e120ee48c891f103f117c7794721907620f2381c3ad0796005c1d482a9068a1c0c3908bf510aa207c12d8189044e016c14481090e71215649588fd12451c861a282a907520f2c1d68703002e315c390881f04b60624113805b071e0a2414386f28e43207c12d8189044e016c084830b0e41207e111816913f51c0e381886510aa212c40ec58911e11c0e6778017150221ac12d8189044e016c40e881f0b120e3c3818aad88be170a40fc70719ee217240ec81f103a29ae22f864e90d7088c2a78b0709b2106c4354a098812165a4f1c59109a9276e1d0848a930f160c537493d85161dca486c28b0ee1240e231842491fb1634478c4630b8519364978ea71249192e00880f88b3f0bd420b83f087031044204899685530d5c0ec83450702115c03688f11f0203fc08d814305520c841a2897b12ea3a9c4b642a993b61e4c036859f055235841a28d4d130d0aa60368a0903b2355403684571a1a))) (q (q (ReplayFast.packedGroup 6 0x234a42bc411123520fe41f88650816211a41fc411081e20fa420c40f1159209639b881f85120a2c3b141638756058a3fbc81f081610443fb481f904a103c40f482592d210244bf481f8802266a3fbc40512e11fb6230845f10911d761a4864c8e8320dc42d886d08eb0d24278447184f20ad2237c46f1c8a11d46a4446f88e211bc6a2473b9a8e390c2398e4a84f309dc13c801c8e6f1dd414388968e6b0d2452a473180863da224dc49b0a3a23e42ef472d88c22c5a394c5911ded1c7e2aa82bb09e6109c0ec872c8e2b118449046f988c62c5a347c3d307e113d64698289111d13c622f8429148603842ac855509ee170c0ec87ec871f13d41c781d905761cb4278464d87b2240a278c8c3085a22e21c7c51709e2154c2e0436789b61ac2181c32714c50aa606c82e28217162c28c8d42820f041c39d82a90216058c430834519c62162154c1630e620d9c18183ad0752042c1a282a9119e1be41a2873485530eb41d082a90b8e042c5f78163075a0e8408583450b8e0a2432642a982c61cc41b38303002a006c1d683a10752042c1a2807303160aa4347838f0df325cc48e8ea7129e2c344ce468f935226f43fb897302e2265c4db8463064e36921c7c9b51002258c0b88a7d08be1d746d642a98e62042c0b183670032041c46780b901f23b8415d85890b86117c4634163820e111c0b1810705520e3c1548107088e16a42cfc50b13a50aa6083810b0e62111c1ed843d0b0629bc28680e10d1e167c37c89630e820aa440046f98d1e1c5422383db087a03841a28eef07fa101c1f88307129e041423a83728c5f1434537459f92b21cdc15487f68217041c085859f089a104c4ed459f8216041c31783a90e160d9c1d083ad0036005418182f512e6167c2d984550a9201c426e818907420d1437c83450e520e841d68ab10b2a0d144888b4d0e3d1ca669882268b3f18bc083810b0e160d9c180859e8df31be4394845f169a20cc18788668e4705c4140462f820e042c317838f882e0e3a37ccb4d10bd18be08384471049042e3918819020e1be4085850d0b061154537410b8c5e1cc41d683a10df2171c08546f9820e02e431787310e460d9c00c80f900360c0c1d683a9068a1be45588b368e9b118c22f899a8e4718bc39883a10e46041c3a6884101720d9c00d83ad0742171c181801907520d1407c8ee10df20aec5a6885f103e215a3a6c62f0e62041c05c810b89320d9c00c834502151be63a685710df11d360fa82b88e4718bc083874d0e4521062268c3c8e9b02e438583a1075a171c1b3801b03ea0bd4181830100320ea407c82b90ae21be41d083ad0b8e0d1442085b311e2097c55889fb169a05bc3a64841868a0fc406c82e704be2d34145876e8e4718bc398836706060eb442083a9020e0d1405c8019003603e41448b4d0e460b3c67c86f8908318bc1a2810109321cc41b380190217042c41ac1d909ed20962858986903b03843f6c2bb056d1cee22681628e63041c385c5830a16114c53746ff8af60aca317c1070b060f6c223868f087a0384537850d0a1618bc37f870710720aa43d746ff8c5e041c5588583088e29bc28687c28c5f041c223858314de142c317438f888e0f6c1c746f7882a1f12317c3db088e1bdc1c7c3f1070b0bd419142a980be04220b1c3a11651041e31788b105521bfc083850b02c616041c28a6e8553041c28581630c5e16a41a289d306fa0aa46778f16820f041c0b1836706060ea431783ad12e60d1439d42a9969a21020b1c2a90e16058c1c786ff8c5e1bfa1c7c50b1965058e385850b055218bc08388470e620e3c0b1883e8e63142c12e87308e170aa431783a1075a171c385475d86e2316a39dcb4d115d171e28685c685531fb41d0862f05522094227848b07fa2072154c107074218bc39d88350eba18bc1548ab10fc91d761d4834506ce0eb418183211e2e076428e89850eba2c9c265483585121cea154c50b05511fb6317873b020e1fb431788888fdb0d14144897912fe3a9c4b8475d89b227ec533816f0ef91cee317880a8e6b26f44d18ea713691c161eb83d5132518be083862f0a1a142c1b3801b03ea0e842d98705091e051c00c814302151c16317850d020e142c1b38303075a0ea41a2875d12e61c1441a8735062629f458687fa8e6b256469289528e5320bc58688568e0b0d14083862f0a1a142c3828d250f76331c44f47058f72331c44e46f98996135426c819a8c5f041c39a83a110de29a431783a90fda24441c78b1306ce1c1437c8729075a23c400d801506060bd40b8831304be066c0c589731b2a36746bb84b10e751fb639a886f0b0229a43178a6f070a114438288f104b61fb239ac10714d221bc2c0862f068a290439a87e1074228ca39ac7371a4a1cd2519c3a906ce0eb448888f1002a0c0c17a825f146529060838a6910de16041d48a6f070a0d9c1d083ad11e2005418182f504b628ce4b98051123a0c4451984631e6928ce53b8e6090cf0ee47304835906a2c34433491d92a62c344d7486f8c5e29a43ae83a118de1eb43a047ed8e521bc41898b548ebb29a408383450eb91bd62df86f508ed191620586448fc316a475c438588ae0e121c7c3a116260e3a3d6c14314c90aa615483850d1a01b417a8d07044d1cfe28e8f1c8e630e141548a408c5f1eb453481070c5e04041a28ca5071e) (ReplayFast.packedGroup 6 0x1d863b087628c673a0c3198e92922f07cc280490f84e609d400e48c78ff2102c3f2489f97260fe460e487988c2264a437c3d908c6163a42ec06d141d216615e887890af20fc42b828910b222d242bc857123e102c49a4857881e215a42dc143092121262c588d890430b5416b8d3a903f25f4200899881470af444240a18142028c2bf47ed8b121fb20e3c457038d207604f811a8fe70eec29b47f187721fc239bc7b90e6d1fc6186840b1cbd1c6e284871a8e6f1cdc40c47b9903e216a23ac5090b4a1dda087c00d08ea043a325c31114f911d60a9845107fa05143dc416387563b2a087c00d07fa054c22884750a160f3c0b18493091615a468d810f07560e6a23ac0b9016e11d4006840f0c951f6e2078d2888eb1f6c3e188dd08ea237a3edc15302861f6a3f3ccd9170e0cdc66b47d181ea11023bbc4510b69003605c800c8e2b05c40b787508e07139c265468f8286124a269c5711dc91036179832c801b3bbc006438f89e23b52006c38f081a09c440c88b514d220044d1817107aa0c44006440d82a615c451143e7900605c4438438f871e134c45a868f07ce1ddc20689508d1f03d448744d382a611442d489d30a22134c0a2845108320f3424944d39a3603d4269868f0fa210343bb894e8d1f254c4c7891912e9134e68d80f5016e134c3478c9311511a3e68d80e108c60f6421344d389a6259c3f3894b18a62122269c83d11550e3e38a88dd071e1a3c2d4850b09a61c0c4298ab10fdd1c0e20687f315622172347c50b0e06054a1c7c68f11960e3c20689a4871f145c37c838f0fdd1fb62c688c08e07114423487028fb7114420c87b98792124a38ac7150f72324c3e8c40d12d91ee638a8a690b52054c228859f0f7210344b747b98a2e1be41c787d88e2b16a40a984510b3e1a3c3dc85870b221c544c789b3135e0c9c24b8ab88e2b29a438a87da8f73288c0a9471588ea25da347c15306ae11a445043e7932624644aa400d87ce00344c4464f8a2a0e3a28dc1591dd51036231840c82a702e40a944a1893e1282206c3d911fa0aec28d842682a710340a987f68c130c1c34744958036061a206ceef0929101e203840d0fb1180e28e891c8a3f116c23c44f182f2060400e449b868a109224ac49502a61f0a24ac0b702a623745588153103111d628b838e88472234144880e871f27ec29981ff1239058e28587e082a7054c467815302c60e3c05b88c3053204041698499117216341ec846311fa157c40885bf084e09bc28f8608871f054c0b1838f1186227c3ae88b8871f054c05b816308ae16a42cf888f0f7623441c787f102e220420b1c44b01ea054c2c0896914de125430185110af215f415c81d904860d5c45083b3075e278c410891c82a7054c0b1849b0172108c43787b8884716a424c87150c9e1fb423a84f1084633043e847ed8fda1f9c4b38c5312951fb644e88ab06261c7e1ff8eda8e2b126438a871f09e2108c45f4715916e118449888c8892b03d42c0844b14de16a43278494893703d4301857d056a0aec7e688bd01ea0ad415d8fcd0572076424d891d0a2e1c5477188ba82c7054c05b81630fda25cc43785c282c702dc4b980f50c0615f415a82bb118e058c40e48c7857616042258a6f0a220d5c40ec8a108b6170a3dccfcd11791c567e688be8c9f115c2cf44958282294a0a9c64f12d2054c05b84950e291d061878a7c892b1d0423a88bd08be16347e6881d1d4e3fcc2df82bb0486108c0708513092a125c15a88db11aa15c426b84cc8e83117c451849909e2108c3e888a30e7e2ac43a044238b1a3f347f987b908451d0653887408f730aec0708b608e2b02dc32789690f7222744638715017222aa417c30714cd1c56564817110920ffc41742478076077a0a9c64f12d21c541238152922315542134247848e1c7c3df4247848e1c7c48b88a2903b3fcc40e8fcc82a725a4327871502a6091c4888953122f0efc29b49118a2e2cb238ac715124214b438f8925122223e620284768e3f117c24c85170b8a1c7c2df47f1868a091c107805b1d3e00342768307127623e2327c64f01c216a422b859f12d2245c3f888c91fe6217c05c896e8fe3249c0a98ff30f6d054e0a987e712fe1fc2493c92708be3fcc42f84270aaa02e42df851712d9249e05b8457124e24c645b858d0b7e145c4634927848e11843f6898f02e2145c107800d1e2e23e402d8307068a24ea48bc917124e3fcc49849178e2a24847f9885f0172245a497c45f08c22642490c921125e25fe2c6886c8c9f25a44bf84570b52167c32782bb056a0adc13481d90e461efc3e089878a2e2472327c96908d626d44d489870c9e22f24dac96902a6170c2c687b682a7117c0a949a992fe02d405b81711a3609dc0c589871b220aac6c189a909e213b42e249a98c9e22da4c3c45f130b118445b497f92fe0aec770497f816e25cc3f685c292e71634406471588be1c524b4c96901ea180c2be890f921e0ae24b4c0f512d215f468d490f8896243a301c44b01ea180c1d5844092d303d41ab829a92c70f0423b493b876e0e5a48ec49909e520be4248919105d246e1dd8372922324ec1df891292070a343b248f9848e14d237ac58d08c21bd2437c2bb13bd21b628b85be90cf0504300486587ae109a14ec013053921862aa83e690bf0f5c4f7485b8ea60a3440348598816)) (q (ReplayFast.packedGroup 6 0x1f840a94bc187822f023f0c50f0fc1217e073885e9e13143412e8f0912691e1622887849e6b039c2134f3385aa14ca6a4c4511a9128262c68a089e5f143c5374f2d8b223b92765c41509193b0e7618e74938b0c6418f80391d95270e40b88950512237a4e0c9c1138614744e249c18a2e14644e04f2580a601047bc4f238102008402685d50bea04b41fc80c69e3f017c1074f1d8a3214c278cc45307e1134e2698ed49e23141c3f04f0f836627ea3ecc40b080a1f62786c40b0e413c2e15e8fcc9e1306140c4850d2009251e188830f128d2eae041808117553c1e08f85f888ef101422e84769e07302c1b68c0893d7047c4f542f9807a0be23bec3110ef906760e0819c9deb3a3c733833d18653bce0a385f29de314344d64eeb813e03e2774c03500e1360642c888a909736044254d7d9afa06c40d48bc6950b141c5424ec78ac215ac7634ee7802e00440c34edf8a1207bc1134eb38a163aca2f7c5a50bdd3b7629189b29db7143412e85509da3143c1144ecf90061fe41df87d6931b263423089a69d9324bc4d54ec5986230d42de8bfe9d87382c19e8c189d8314542984ebf84b20b9a75ec50903de140275cc35f05413ade283850f02a52176287885c9d4714ac238c3ad0a010dfe1bf807480d301a42384e9f86b23a6e283821e885f10bc07c461b889a0c622eec61b0bb939b625d84de9cb307340e084ce9c83056410881f49c5b05940fd4b2781162c9a70bc21104c518ee30c863a9c2b07f412845cd838a13042e64a03824208bc2e442f187f20bc225cc4b91405382e7058c0d066e397a705c32f066630a26c8c50d04b6364243fc891057a21fa704caa115320dc450842d993c20b644f24e0788ae0e52702c4e50a91380e2448ad29ae335c45a44dfba04e3c841264df5806a03021c1c0390b060e0a698c5831a6137ce01e80c09bcf11b420d4099829a02626f1c5810b060f343fb4de184b609746af4cd9807233626efc2f5063d35f66be81b717b1374640881710f7537261eb84249b8702a407b4dbf874a36fa099c1030265347e19b832f182113ae68f8e4719ce35a42758c969b7f141429285489b6f10642354dad8026006c18f4dab84be075a6d4c50f1d712f6e2b8857b09952bfe2b88afe9793036c2d148e1888a1102328cbc909da2f6a077c8e10ca203ba6cfc50d13a50a6e00c83df01ee0a6a6cec50f07920d5c7654d9983de01c41134d9182fa088a6c5c6590076334259bcb37027d361e2b285610b02139c26f81c309a935e65008d79169d36161098f8a8ccf3fe43334d8389aa137a6c0c3c110a135fe0a3841a9a8b0cdc19e8d45166935e619b8b3495a716045694d778a7a139a6b8c337165d359e26a84e49ac70a2c4084d61811a022c57841ab829a06ac0c94d5f8b02161439b4d558a8e139a6a4c14509193516590803f19b1350e54d8337154134f619f8341163534c61c583189a530e2c8584d258bc2018a67cc1a3039d33be2c088c1081e160c4544ce38b02160c3fb483f8b0a16042c1883f02e2231a66cc58311cd2b260498ac899af127427e4cd183de07c40c34a4388a6290a663c23f135101f62c1807c9967058426a4cad814200724ebc01313ad32a61398ed4994b06dc25648a186be2282650c3b30756087a635c0410086011c5c44aa7824a04745c041ff811608ac0a7802303fe06d41278aa702e9316e2d9811a967f2c9c0da8b3e935b160c2d389ac98b3111422880f8805b00b40394c57807a0fc2279c51709e510e62d4843905711f4624e87d098a70dfc5274c458a46087a5f8c4f903e90a7e0ec80e1053e0adc4794bef88be24442df4b8789ba168a3afc75f02e21d425b0c16f02da1e82593c023164d1b5e2c186d696ab05940f94b4d855e02aa5a1c41d01f12cfe811824e966f3ecc0264b2d82423282593c1b500992c5e226841509252ae60088ab895db015c02a8c44959308c478388fe9573006418e4ab1823e40cc78d473b804e018a318c0391f1e01cc318887288df11bc39d415f82be066a53fc50d044529de1af829a93b711a44ed843a94e3221c144880894cb00fc0c54a6399a23b5252cc0af003929561ea840307d1294e2d3844b13a5290e2d2850713a528fe15d8a3e94831274005821e946723c429284fa93df0d9421d49a9893226a425446658b120b8c15d869683ef169c332416783ee07cc0b384fa93c734f469c83f9195126d62238aec936712742f549af868a13ea4d6c4470b6926a648e816903b2088a4c9c50d04ba152a4b3c071045124de2f581ef0dfd17ae28485ea91ff08c447f47d18a0a259a0e3c06d038d1a2e22587d08cab021452c4399888e1a2a1cbc3990b660e5a0cac4b1126e19540ca499182fa3b5218dc03d0635263e0be865892ff295c61948219042384416d8d4692ef13d440848498b1221224bac52303f521e63a68879135911c600e80f108e125ce1dc896d88c211da4b4c10d1a35259e29184fc92a73ad44a9495592aa38c2100c2011bea31c41018d86840308040ff820518d5080662c82011b010a9615e82a492ab39942de8e6892a70ea4267494b8b6a3bec08d493b85ea007249ac25d04512106208884092630fe453f4927911a117c447492597e238541998e1a8843169c21049218aa20e9c2a549058f2e0ee43c140a38146225a47bc90508c223da48fc2f3121d) (q (ReplayFast.packedGroup 6 0xdc46474a09a08e282405f8c6f1161412628b851d11ad3bb60388eec854b222438688771156039c1525047a032411c2ca8a691085411e05f8a099412402a50bca17094d40a6165804a92cf40a44b350438a2e28c24b3c5850a1a05f412d8eb30176259a304c499094e18242af50419dd60ae281fc5a7088a3e62346c3b9106d180e346893b10b907760ee8602a07b22b44578f6b115525164c08b0d12893b061e08ec0a0770cb417e83f09f7310543c24fb184e23ee209dc5a902753c4622b8f109f57169c7d84f598b4a3eaa347c4510d1d32ae0118caa9893015462442ab85563d4259bc0411eb1280e0448b36853f0aec14f408f811e280a6ccc5091b312cfe0458b3e918f405c46c41a7834e231a81cc3bb1d551b5e28686d6a06f26444c7817d04b23d442dd5035881e10244545033860a15bc2685031861e2512735ce6b1d060ccc61b502f89820714816c3050742302a815c57b0ae215f418283ad09a940a62bb8990a04b3de41b083a508753b361e7850b1d9940861888898a03f161417c501d8792123a80cc5890b2e10242079018a03721047775019817e22a27eece0d121637b21c7c90f071d20760a2845110392ade28b872c927b24f440b438f94b2005c1c740ef828e320a04bc09701dd05de009817712cd10d6286843514fd1e061388fdc8de31bc43a7805f0f0126364c6845f156d405e448828910253f1e32c82711f8d2b7e12f81d715be07522a7c54f15ee133a80ac2cf04e2196476b82b2a02710d4111500f8a1e026a806c2cf0ba1402e4458289101940262228f4ca00b0e2418c500384b23e6a7ffc48f01b2122a7fec1470bed2ca622683b3165110d621a82249327264c1d38eda9ff711142da4ff9803600540c344ff8a9216cc21d416782ce13fa7fbc3db088e3d3404f84409feb141429185489fe7315c00e4fef887616c42bf4feb8b5e154279bc4531fd60fc418b8f369fd70f7479b431d98ae0c743684037844600dc1124fe98b6612142a44ecd9d9a08327f2c5b30a953f8e06a848e9fbf027c07e4f3587b2118c79a4fdd8cd63b527edc3651d793f6607a82711a351b9e29186e69faf0f3c2174fd580da115c08d4fcf84b23be26a4c517198d1e160a287851a913f2618c83048313113c5394037806e06220b2c16503f104ee79d858308aa04ea7e3ceeb1db13f162d982289e07038c281436f9e060dbc1b5837116e93f0e027831c9e233cbc788810e815702ac21f4fc1874e2c4a7dfc1b917993ef628789d28d1f10643474cc7998e14ca7ddc17d04b228dc0eb46ff83de1bfc75e4b4d969a0abc53b4b4d8a0e0d7c1d984fe91431814450857908920d7c75c8b4d087d27be7bc89ef00393ee6057838e9f6b05e427884a31ef53ece0a48c829d7711241af85070c0a10fc75d83e187c203da7d8c4490bd93ebe18b8f1881f70abc07d4f039e062dc27d6c3331ba53eae2838fa9889e19826bdc2d105c504fe0db81b11af504ee2f7815280f304fc03c813a9f4f0ccc6ab4f8188b216d266acf8119a93e8e2c38596977706b45dd4fa189ce3e7e79684e29f3314343304f97889a122a7c9cf8119a53e460f882b89f1716cc4ba4f89861e291a68fcdb903622f9a3f4c4090fd1297e0df8d8292eb2d5428047dd85a20b822e6c2d1168913261688d0c880f101c261ca5f1a3e3072203cc2d1cc60ccc73c440392ea13920d3c4070fd2100c3ee419981ae0e8c1d481a7037a06641d784c30992173406d8cad0d6212442c187f716b53e1e284821e9f0b16f47214f4780623d1a700ce671cfe0cbc747406580ca0f1a115c22b04623802624c05300b23122398c0550e612ac604b808f05b62ac22f3ce750a5e3872032c5e700c93e0e02b805300b2319a70fc3f707ea387a498c05512613e067c083f907ea38e27c0ce3b07ee392a7bfc76911820a344454cc385ae0b6c6614f7b8b4e15fc7bcc3e107be0072384c6ef0e120a3438b4cf1812e2ac2655c1b715c5329e1c890b0993f3af41d685ea993b0c3c48d4b7f9d52073a44fc89f186d2a3e547811d024a329a547ca8f193d2a9e5538b97023e2dfa0f6c509094a07b427e4b2d965a049408f812b19e12cb6596811d024e32aa596cb2d19393dde24083d09b870ab46e149438622250a7bac8cd064e22e27b7c49702de12aa72ec4a3094a3cda2ffc1070bfd37f67378dfd09da3972656c02f19591f663ec87dc999f0fcc1fa8cce9edb0e6c56d83949d370d7c74d4f6b8b162ab27b4c6551eda3e327afc0871ebd3d9628b85309ec700fc4734f618da61bf20bfc17702fe0072503c081140d3d7e1b6815494e30c3420583ec927f29c44534743937e24fc3a14f518ae215a47a84f5b882220427a8c5770afa38b27a7c1a910f53d3607b84409e9716cc27d4f498782291a79bc0b1017a00721adcf111e6d0a6e1ad829a93b711144ed4a338a0a28ca763c44f1d8d3d0e28781f68a37085428d4a7f84ba29fa0c7c1a9031d24d628689348bff111c2ff410d821a3baa622c50518892bb60298aec9e83141448b4eed8a1a3faa0cac23b03293b0e1d483a3073539561d884fa8847108c4654e0b80763bb2217c44f0925044e04f8113085d302e72a8e0b06720cd41988c0a9cab3b0c72a833f0676305a72ace550682301a761cec31cad3cfe226841309153cf62cb855314c13cee286807c9e6f) (ReplayFast.packedGroup 6 0x3641548fc7120e061c25082e70872056c8158dff086629ba4f9c2d104c60b82357c4e309ce41740c1c591030616142d48271015e03643c084a10afe0b9c1ef8ead152113462c28283015e2afa262c03f06320c7c0c48494897308640d7829f9baa0ccc6ed41ff8b2a0b4c13e807f1e8e3be43fb841b1bda38940d68f7102fa3b5c7ee409985a6051c06c80eb019a1fdc6908ceb186636cc09281b7013238940ff82c31c1a057c6f6409985be066c72680991bd9093e6e7828f189a190c307863f0bea1abc38c8a97067a33d2005c14708361fdc61982d304fa002c71281b9049e00ec0ef8aef1fb9093e712808b03720b4c13e81fd02f6066c6f6822d049e18e4321828e8017051c131841b031a16140c1821b14ae16d418f8319070e0bcc3314005a0320a7c32c84b9053e3b5405d84c50cb2035c02880db001600143fb82e7034a15c42bb857d05a6161413e81c11c5a3f72262c29f001602ec76a8273000a13140a380d90fee13440e98a5903460cac6598bda89a336cc61981b7205d131614f800b1d0d0a7e14f818102f205f44f98ef900fe06ec76b828301de0b4c0a3846d04fa069414b86430c1e001400580d1098a27042958d7319da30e404486ae898b051c057806f003a00140c682d30b0a09f424f84d1098a0c641798fa9089e133c1c483b3091d13162b784c50746385a4f9c2d304fa0a7c0d282970c32176c005817d030200144f9806f01ae106c3fb81a519313d4e0dd832b099e32ce1d3866293e727cc6594e17893e133c1d6830489a308442684cb380160bda64ccc33140e326214fc005001632cc7b881470fee106c619903705be385c2e88e4d1c1a1b246908a69053d32ce7b88cb320aa3be40778e411fa2001413189b1031a0b4c2c2827d043606245668319080e0ea41d88f52a0ab002c7b882f69967002c0028cb31df21fdc20d8c33206f38940dc902f94d21e22659c005001606347e88af705ee03bc7208283007602bc131818906320634169858504fa05ec10d8acd1966131620383a9098a3d4e82a9052996708442034a578fee106c2b9ce6718660cf474783a314ad0016659800501760e3c76a857b0afa196400584df0ae63be43fb841b05ce035c0e78f53205e41a47ae8200a05f40dc18c902e8ae7001400584df196602ec1c78ed503860cac2b9506f839a3a1e32c82f709730b4450c42f78836320a002c00b1966137c0be81cb030207240d282d30b0a09f477c82970fee106c32186190c7a18e42ed800500de41bc473831f05ee0a0c25c8e86a0df418c25d8c0a800b002c65981c91df2106c0e587f70c7a137c0c0858507a20e9c1d183a1071e127c52f856f060a0e1c002506994d21f92659c00b09cd2afe25f821180f60072005c2d3157e3dec005859d0ae23b5401d8a29160a14ac2d1905101b20aa41738fd1205608446598ddf1c82414a659c4070752385c8294211807614ac13e82111dae32ca68fc1b11bba0cdc6f5421184fa0844659d055081a0c7c17a8cb31a3e00845715055880e0ea468f905520cd347e0d88d1f1be213b46f2502b87a20b441318a911f5b3d0c7754f7b9ee241a26bac1b9036e06c46ba4bbd84c612241734a3b977e2f0c1978bbc896f12dc5e9400b801620be82f84d280173eb42c88ee500160aa22b9c82f205512de5e6832f179d002e7d6859120de0a0c55f8e1704c605ec0c1800b096e3c4c2c2857f1ef63ab4573400ba0de2afc0578fad0506098c0c1817b0b223c0451d8573001618aa51dc5910b0a0074250807b147541be7d6859120b63b927d6cabf09c5373e0d88c6198c20cf419b8dce98c33eb46ec4c5d98c20cf462e4b7196e22ddc1978b72a0db2f9461a84ed18452f465f5832f17d919463288bd0a0c3068c0ea49d38746414405d906107a23b941d0856f0ad615b41c789d3060904f6044813c97bb2f7460984ed181131363f3833d0666336a571c2970c32176c5718a071899419655382970c7e17d47399059010604f282ac5db0c320a5a55fc82f16160694169827d01760a5c32086430c320bbc31c85db20aa168c2ce8fbb0a5615bc2b8856d00de0e3c76a80db1dae4194833905307522afa833ca07192e0cf4640505581762c2c0d2906b20c2419c77284d30ade15c42b681c902fa14ac1c782e100de0ba476b906518160ea45738eeb083a415419f8341140e31f282ac36f20aa0d3419d8c08a0d7072c834c0db09a5419e05d8b0b034a0b4c8308ee509a615bc2b681c902fa14ac1c7806f20c641961d183a10609418e47f8253140e013463fc02518fd323e6478442a0c3416c0e4905f8cb2417616882a8a0b70364173505996d2415e38c8b6aa0ab30bc61084ed17c532ce6598337192d414e6138be709da30e2743c8ff140e325419b8c8691ff30a45f988ff186931366288337189939ce5c08719172d2a8e52b8aa29bff1444037839699673a1c73984ed1bfd24be4978cb28967163425950519df21064269807f01dd3b261dc896493a70e241c389d2996726642318ec89477161426a8cb315ee28ea827c0bf07d226225a3c4011345265e1fe80bf09a6412c077897b92f6102c200899692f72d1c4bd504d87760c34523504b81ae27ca823c0d905ce08fc46d89bb8f96265c63a897a934326ec7e689a093730f044dc437d87a20e8c1be8304991f0ebc182436b86d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c77580d3035e0ea41d883af09fd07e65ec8be7176a2dec5c9889f0466020c2e741e39a3e2b8c14b8001004218fc2fa8633187e273464540d39dd6107429f83a507460f2c1d08c6b03c60c6c17480d320a6227c45e40d383f206c414b863f0c323d142ed8a0701a631b20fccf8318c637bc69a8de51b7237c4040812309da0d4c11b834683c7078c8298bd91162304460e8c39061a08aa0f1c1e303621df46fe8e5b1cde12c43cc41e39bae0ccc6ee41df80060b8c2f98ed705062b9a0d7c0fd080d00160018005000f00bc06b860100a10016001800504be13640038ed504e633e2003c003000a18040668283015e02ec0be806f1dae06fc0bc84dd143a106c3fb863d09b2097c29682d30b0a001c08684f106c2164c80f8211053e302c0d7853b074a2fcc5c78c19184630d45f28c31025a078a003c003000a0a0c0be8d0d1dae2b9a002c0030b0a00140038ed50afa15dc2b880bb03be3be417087f70836058415584b914fe01bc1008749107a1d1a0efc007000602ec76a827314b215ec2b880050a7a066c6b3832b09c905ee11b81f8800f00140038ef908361fdc31e800305ce0b4c13e803b1e0212e40bd8f5d1dae03f40ef8c0b07520e5c3be8c0d027a37520efc52d0a760e841d183cb053e06bc83686f116f106be10c822d035e008463f417b850602bc01d858502f6143433584e50a4e23c424f8abf0b8e12dc26a4007800609740578ed70a860014065800702960b7c2e880f68297037c0ff841a800f0014001853d0a8e2bdc12e803b01fa052c1d48fd11dae14b4169827d000e051c16f80d90fee0ebc762813d049d001e06f841b08da001c09e8f8303bd093e6ea833d1bd1077e0228aa703be093c0fc8b81172e2ecc0438730849f2a9c5b68b6b16d22ddc0488730827b06c4485828f0c32176c5038c65067a31a2003c00717522dbc5c28b99010633c2003ca8f18ba001c696833d1a65001e0408021027a183c30a8f670cbe093c38c8103196e32ec65f80071971093e67e892d078d052e001825d007603f40578af71fa2151c29e8543000a09f4605841b055203440a581ff9e4e3164330414b892a11b463582df04ba3b5c1698aed02962a9c5b881df158607e60418f2a83bf08cc11d8be8829712540d8824f121602040448c4a800b20bc00290510296265c0fc82e705c20aec01d80d903be12e43c78fcd0f2900160a589970006001413141f9800609740a5899709ae00ec0c380fd00360cb412e803b030e006c77385470a86302c2cc82a9116207e478985850cc2382c21883e283f3097401d818700363b9c2c2862b17ea382a0a5c00309ae16540fc8f01007610cc250818701fa2bbc00d814b065a07fa115c4b1128507fe1fe852d05a609f4605853b074207fc115822d035a0a5c49c863e84570ff410c8a9f17b907fe1fe865103fe0ce4115821889430b841fe8ee50ae2143433588f1094212dc0ec85c70a26247228dc51b17a60cd45e7451b86720d046ec443387fa00ec26b825d0a8e061c07e801b065a302a0fcc00303f23c0401d82631906061c07e8aef003610ca25cc4b9035a06c45f944b997aa06e46e044339dca15c406684d7065a146c1708f5d0c7a165429682d30b0a09f4605853b0a820a7c1688ed90742044c836865b0972022c1168432853f0a7c5ea451b8a8e302a131cee50ae23c042ca852d05a609f40fe825d0be614345a2866b019a23c4250851b096e171c1d883b30c76196c11681ad04c6094232dcbf3199238747118c7103623c8a31dcbd51bb60cdc6f444b78ada15bc1e583a31f9112868098fad15cd06be04581af04af095c811804c83ff19440ff808b037210ce12b82638c760a5a0ffcdbb066636f20fcc0030b3200142c2803b01b20a0c154818705ce05742a182d10b5229bc76c8fc7086615fa002c00301b217ca001c003000a0b4c13e815b03f2063477c807f1daa19647a881e1005e036c02881a5039a3f720fcc00302b60014169827d12f6106c1318fe1034a07fc76a865904e6035c7dd81f905ce07047ee41ff800a000c0ad826303fe241a131c00304c6073451b42639fc2000a0adcf7b20d62f22001c00320a200140c6815a80070014001897b1dde268c4c486e31379000e1318003000a168c2ce8a290ae23b540bc82a90942418224acc61096d098e0018263092a414477c814720dd12561318005092a134c4bd815a892b00148234263a0320014483826300060694169827d000a406414b86190bb6190c31c81c91df225ec0be818102d2274c79682e10a5601bc15d88ff140e26844dc8c9484c7000c0c1c1c920b5056e77789a313120f548274003800609f40ad81831daa1964077827309ce026417b418d8fb62d1c4c441838006056c273800b1905056e7cf85a28007056c0018ed504e600140cd8d7d0ee1056e35784e68007056c01e800301fb125418f40038006056c18c86af083606340c4400382b600f400282d304fa406427184e706320c7c1b4801b00320ba417a818703063d0c07e8f0103f6000c1a7865b0437190c148415b9376165420d8ef904c626ec2ca841b015e00ec1418ef902b606341fe858502f6086c566818d0b0a101c7d18210937700143578907934631d44c446af800a106482344a1857608fc4dd89a082b71abc27384e30b221064773858513e616a41388ed90076) (ReplayFast.packedGroup 6 0xe05b8002826f2fe41978bfc800702fc00140fb897a073a022c3a9030d001e1d481bd157d000e2c2827d00061694003804501f63b5432c857d0ae215ec13980d7195a18040ad80db026e060c0a5836312e9052e0d282d30b660b9c2fb84df038207cc0a54183808a001c07d8ed501ae060c1d482e7032f07340e08afe8307011409b800701f6161476a857b000616942b880db02b6196406b82730afa0694169827d12ea16cc17381cd038207cc2fb814b8fee3f7209bc007008a035c75f41299dfe21e207dd04b008903be1ae838e81330e9c570838e812f14246a84045800e011432c84c9008a19643ee80070176011476a890f04e6000c04b80fb03a5025e00180070176011476a857b04ea09cc32c825903e6025c487813709be04a4077809918160ea425d8502826f01142698129808a417a04bc31912760a82022c0070006011412f80bb015e038c5194045800e05e405d8003008a025c0ea838f01f7128c0d1852906560d8c2658ae10ade3f2204bc045000e02ec00180fb012e04a40a387f7071e02643318f53081a15ca094c0971905040e1d383a11e05025e00380fb037601140bc80bb034a000c20d8d7f1eb20c6405780d1071e038c1698097080e0ea41d783b11e96123a04bc0e31fa20e8c7bb8485074e0d8c73589ef1dd6140c0a583510532040c5ec8c1d1726309c61c8ba50962025a081c3331ab634543098c8a81f7000c8288007017601141c780990b46167406882a901b20ba42b68b0b0b2a06ec7e8817d02f2069427482d304fa040c18c8ddf081a0da42838ae103ee0a841d980fb03c60a5c320863f0c860bbc2fa860f069e39cc8328c2508e63082081c4e9080e0ea41d882970a06190431f86430c3223ec17785f50c1e176c8338e7306de41645538083069e04dc0818b9e81330f441d38ae0808b001c0bc80bb000616940e48ef9008a137c20d809909a20e3c2948ae10632302a04cc00703923be402284df0176000c1e8838f0a522b82022c00703923be40df817d02f202ec0d2800309d20b4c13e859513a60b9c170806f071e006417480cb013201147b183191bbe0da428381f708d6043409482970c820bbc1a78183068223d20c1ce89184232346708f231ce104a631d818302522e8c60c8b7917e62e3c6188085045a24c2094c3371a26337473e8e1d02520b0a0c1ce211852339473a8d1d1d1a08b41298930808b128c174806f0b2a13a4169818318160ea41d783b10a0623ec6248197008a06bc1a0833b1736304c6078beb02522b220d7c2970c82186417785db035e0dbc1a78c20835f281c19f8c7c832f065c5e9833f1ba5065e1a0833b1799060e2ca8c0b07620a5c32186190c72176c83140998306001e7f0800680173a744b2898b0fe226fa003c00b000614142d282d30b0a065c05d809903f23b5432c8a63000e320c2be85710af609cc364841b033625d452c8f5900de35f417a81ae8133002c0cb80af0176000c28289930a4a0262108cc37036237ba100c5050a92077e1d084fa832f000c2c2800b0bde14140cb8ed50cb215ec13a8273017629640ef81470a4a13ec57081ff86ca11620efc5050be60b9c29e81f30401065e0cb803b015e077c27285050a463e9462241df8a0a097429e8098832f14140cb8ed50cb2134c2bd827301b20b9c2f9853d03e613f20cbc505032e0364772856d0a4a13f427d8d8b07420d442a641978a0a0b9c2f9853d007602bc04ccaef0401002e005800305a609f476a865904e602ec0cb81df0132066c6be82f71eb20c64038877d0d92052a0efc4e7032f002c76a85710b3a138c0058ed50ae21674139857b0cb2000c0cb83a9097613ec281850903e5065e0058ed504e6066c2b8857b000614a426a40d38bba2422050c1a917ad002e05080d301b2168c00540d383be000c01d80af01c6034c1d48d8b030f0ec428140d381a6077c001803b015e038c05082710b4a16146c582b919063bac20d8eb9088a0c642da8509177a101a069c1df000600ec05780e3014228a46c5813d0a12061c00d832d0142077c001905101a504f675184fc81a709c42c28d8b05723bac7d5831907a2101a050c1df04e2000c2d284e905a6161413e84e709c612bc24e85911b1615fc01d80a105f2174415c80a7032e03e478088a120a2034c20e843900ee0f4428183b1027a0dbc0ff8c0f15ae306a0ffd0210fce301c1788c08827b04f424a41df9af6077c0ff800a8403038c27e41ffa0ba168a0efcd7b09ce03647cf40d3893a142433583010a01001e76d8935071a3e62002c03d063d000e0018007000a000c2c280d301763b542b882730b3a077c6d581f99daa09cc32c85710b3a09f404c41df8aee0b4c2f9860105c6320c0cd8dc3083601bc6be8eb3063206be3be814b9aa6343c64086131821034e001800501a6097c0bc906104be18040bc8283132200ec05784c909e23b641958527021a153c7f2902481a70014001803b01a6051c06c85a30fee264c07e857281a7320c00182e71fa20b8c2f98ed701a6414405780d1035e14e40a58aed0762144c2c28005048e077c15d803b05a609f42038ddf0c56198423f81f91dfe078a0d7c58500060b9c06980050be6077c01d8fe9091e0ebc0d741df8a8a2b341d0862a81a7034420d800305ce001451489b10b3a15bc2ca8fd10be63b5c01d82d304fa)) (q (ReplayFast.packedGroup 6 0x65c0bc80bb071e1494570419780060592094c0451322002c00180bb04e60a6c05f82cb02ca04a40bcca0908361fdc23588791c9504a6001804502fa02fc05d800b02ca26442bb8a730a1e0e3c139829b0af615f416580ef049e2b8404c851302f2239c1c88229032e0ecc26f81291ca1065e0b282cb032e1fdc20d834682f30c141cb8e6d1d5e084c0e841658432094c390400b808a05f405f899104e6000c16580bb02ca282477680a306320f442648e2f00163a7406c87431a7d0596022817d0a12059412d8d9114f208a426c81e516fd059605d8045071e02fc4c8857b0a1215dc001866108b20d9428084fb0afa0c641828e6d1d5e2d9c06d87f70596393477780a2808b05940228179034f10645c34179808a059400182cb017616140bc8eb3071e0d540254179800605e405d8077017e0d4418c82cb030213245258c7312c21ffc02f873c830340d47774179817e011417884d90632000c50480a3017e0b2c2648e32808b0594022847f017e05e40c0841909a605a44fd84ad09520c4424b89808303000c141417982ca0604001804502f202fc50480a3034e05a44fd8906834f3b5413484b682f302ec077849d07d205e40f9418188320d9a022c0bf000606040d380450506134c0b489fb095a0c444a242839412270405185df086507fe1c78f7900320a0a022c1a7030202ec05f831903fe134c772816902f215bc2b68045071e0c141a284ad0952251c24b8c9d128507fe05f81ff02d20a7a129c0a3081e08620ffc003034e137c05f8319030202ec03b82cb1daa02bc2bd8273051e074c7ef81ff01ae033c1a883011c660cec27541a7830202fc00181a706ce282405184c914263b541348a17071906060b280bf00060ff420c8253030202ec251838e84a728242648a670861086644482bd10ed069e0d380bf06ce02ec2c2825302f20864150838e853f0be4256428f8b4a15f42b88275087108660b484a90ab603a410c42538006069c1b380bf093a169405d8ed5015e15f41348571087207fc10c840f06221c141f5421980060a920ffc31905963bbc05184c91c61069e24e818182ca106420a83fd030205a477784c9095906060b28419082a0ff42d280bb1daa02bc2be857108723bbc264825282cb02ec05f8003034e05940c0836703fe05a40bc86e9053621fc074903c83ff3b54057826904e60a3c15281f98622285a0c0c1a70006059458581f902d205e40c0829b0dd221fc1f141f9800602fc0b283fd1daa02bc05d826904e60a3c39082a482cb069c0ff80bf02ca05a40fc836709521ba424c89b7128a29c44af41f987fa07fc0b28169017e12a424c84ad0e4240c20b2c1a7017e0c640ff80030596161476a80bb0afa15dc134857100ee0594599829f06ce0d441e8821903f213443ec894511660a8c76088ee89a3086420581f991a207e42938c73149638bc533836d12bd08666c78c791bf20864718429f834e3b542b88b3307a2000c2bb80bf063207fc165858501b613443648351053e04dc2bd857d0752323c19641d38346074a268cb0b034d07fe0ff847f89a20fa62d28ed5017615f42b8857b07d107fe28181ff08fe02fc18c801b0946011429e853902d2069c1b383e28a7b069c0ff84d28a4f32740fc8a4b12ad07fe0ff85038a0605e40c08a5883ff069c23f80bf0632006c25181ff16160114293853986ca0f7c182452782d20f8e254855307c507fe23f8015034e161405f81ff094600641fe85a51daa15f42b8843916160f1e1e384a7128e2fec81e8a151285140e76a80af017609cc00e41ff8946006c7a081ff0bdd11fe0d38003017e2c2c1a8443394122362218c92313110a8625180190b4a0d947bc82a10b2610ca150c019093a0d947bc8f4d0b66245a0d3c1a702d211fc15084fe85370a6c52c42a1834e06040bc82a1034e10c40c081791e820d8c1c74431834e05a423f843109ff27ec46e4431800611fc05181a7017e0b2c268831907a210c400584c91c5d11fe05f847e89a306040bc80ef03e60a862518a5883e707cc15041a788623b54139857b0ae209a42bb857d000602fc0d3847f014613441c684f18fee1c82268c003014602ec05782cb1e820fa449d84c90fee38c2264c30f062225220d3c4311daa15ec2b882690aee15f405d80bf08fe000c05181a7096f0e34250ca6911b9069e00180a305960fa418c83d100ee002c6c68e4318ee38bc0d382050a6e251a23fc7f71ddd10e62c2843306ca0e3a219cf8b1e990e361c687e4886302fc20d43e98b0a03bc283897487c7170c254849713190f1e2ac83e920790e364c482a311e50d862d285ec86a7169c7fd435190fe125c2538b0d20410d1e7218bff066e38e2180c1f302050866101821885f30c3c81042f787620ea40b342f189b21f44622852312a5026e2d2809a85bf03e468d42a997fe0ccc71c404583e6011214fc5111f010a5e4be8dc913550a3e14d801c85070d9480442638fda170a129c3ed12e21cbc4bc8f3511e5093e1ae82a0848f0eac281422b844208a42848e2c84330c3c18887ce83f30c3c188894083ef236c53488b283c7075c26081ce837b0c6420341af8666368207ec03f01f9061e6b483371ab5060e551897e826f060c09b8333067a38da0c1ce2f17ee0cdc715415b867a0cdc709414b9dea052c19f833b1859052e60883411cc5) (ReplayFast.packedGroup 6 0x3bbc2088eef05fe0d4417f805f1dde1d043f4405f86563bbc208800705fe20c438987ab10c6017c418830f04e90cae195893503ca29fc12f8993039e1364754432b9dde10441958eef05fe0d46204894c86573bbc20882ff0f761d0477782ff000e3d6a186c50509b21b9a181c50905410c0624b830285ff1bdc00182ff053f0c041458765053e1d9a180c80b053e202217fc6f71f9e0bfc63788990e821ed217fc2ff000e3f3c637882b0e021e9c1dd8f8885ff0bfc0038845053e20da17fca190576051c77783fd13ee0f3424842fb83521df2178c3dd1f5d0b7e52f84e68553097421a42a58b4e3fba151cb4d114104960928730853f103c186829e854328c448d8513135d0a7e4308596853705142288a50851f0e941d9854c8507202481c87a084eb0eec1bd42739ac61db2129cf5b05163a82032c08700c902ae1af8a8508923af41d980aa849f199c503422b9b020c9c43f422786be2a1410fc3a71ed9084e130854c84033bf406f41ff817e31bc3b3828d111107de0c1853b1815067e003819f160a32a20f9c7ef00be25420adc92502b62f420dec1ef2081065e1a4842a82fb366401a8ede82f3125c25a409b8a0e026a0b2cac3152e0cf47d3414f889a1b4462b88e88227044c68d4137859e0aca099c3b11fd904a620b8b8681df04a407782a8825338ac5fb83391c6103be19f833117f101ee6a082db1c1d01de43a82bd110d01161d0839c805721540158e2f066a38aa015c331067638da00cc04f039d002e3bd8822800f02dc015800700163ec44c78003003209c416f844907be10ec1d98ae1202900ae003800b131e02ec00180ef2029001e005802b000e01dc02285a304e216a42c28fb100f60cac2c940458056001c00582710b5216147d8807b0656011203bc00b04e216a42c28fb100f60bf400c8003097e01144ed82de808b10642c940078056001c0058fb1003209c400182df07be276a003c0450056001c0058fb1003602fc4c780030b0a036c0de84850bde07d480640458056001c0d3800b017e0c6432c8fb1003209c400185850396011460585a90a82111416f4007801602fc18c802b0176001c7d880190036263c13880030b0a04a403b80999c02026473183351cb504a62d480db080e121456684810a2227bc16f4007801602fc18c802b0cb23ec40e5800708323b942b7856d2059001e0058659017e0c6401580bb1f62006400d82710006161426f8045000e01de68d82df18b20f7c1d283a1087501161fe80768057002c7d880bf131e000c2c2802b008a2ccc26e856f0ada0c6480a85ef08b208041b280e4808b002c01580451f62006432c898f04e202ec001858505be164c7da901480ef1c8444c8f3d1169011632c8fb1017e263c00184d90836011419584cf1e8e3eca022c523202900ae005898f01763ec400c801b017e09c4001802b00ee011417f83a9075e405416f8e550b6627ba022c3d1063206f406d804507a2380420584010132253440f83bb1cc501161e883191c02011404cc33b066239e203bc003131e19647d882710b5216140e5807700f616647d9407787a202fc18c8c0b017e0ff417c83ed008b1ed402288b280570f4400580bf131e02ec03b802b08361fdc18c8e011d1e399c1d4836b204100ae01584de808b22644568f490e1900ae00580bf1f6209c42d485850056136c2c8836706320f4403d80db080d00ae0058fb10176006400d8659017e09c42c2831907a2106c3fb80071dea3d1c195849f20660eb426740078396001c605400b808a05f400584d3008a26442b8800b166600ac09980bb02520e3c139817d02ca0a6c7ef80bf0aee000c0d280db01a236dc53983fd013214ac139857b0afa0b2c09b891f03f6068c2dd823f03ee053c6fb8dc5199a1e8c682414f86221f2c4564137826e0bd41c383b4826f0df409b4133817601141c78991001602fc00184db06ce0ff406d832b17b60e9c04c82cb1806391c19b8e3c81331c8410c402b81760114094838f132209cc0be800b02ca0a6c7ef80bf000615c4599857b0596093c04c8ae10a262c2c0a78ea9060e239c0a483b3208a04cc2d080df022e05e4237802b115a1004525899482f3292c43f413387fa036c0e7823f02660b2c0bc8533125d05e66008e3b066e3912099c3ed043104a6022817d0016134c001804502fa02fc4c8857100162ccc0b28133161604a41e8831904ea09cc2be82cb01b604dc1d48ee902f207ec2d9822682f30ff47a68129078d05d66028e35067a39220b2c41909a504ce05d8045017e0e3c18c8132829f15ec2be84f901c904ce28489910af615dc2be866108b20d9407284fa8253086443f80fb8622292a015cd091a8e334c5588e108017011400589910aee0624015407181f6075a015c00b008a259c02280bf00060b2c18c816500562824264807109be27042958e6e80e3264413985710aee15f40be80bb0b0a09f4257812900e23622094cee9045501c60fe81a500e207ec6398df7004e053c0ba86170b963d142eb8aab140e37140f08bf68057000c022817d017e059418c800b08da264413982cb01760e3c0ff8fdf025207f426f81d31b26342c7198ee901ae033c0158c7b1a962cb409941298a1204a47748228825314242bd85710a52087c17d84d503862f6a005c045017e26441398003059602ec005829b0252))) (q (q (ReplayFast.packedGroup 6 0x7341d7807f00c61e142d18259000e165a048cddd1bd60cd46f64089811239e47458e971d1e12c40ca840911b10226090818e80c736cc6d783351b4d002606d8001875e41141d98141074a0eac08081a505a602240048f0700023f9a004c2d302820eac1d289df0766022408f80b918d6037c7898259034a00246178c17184227d402c8063178602445e981c3080e36b40e98b0b083611b4228877705a218c462d82af16ee05ec5f14091823e053411d84b10cde21ec04185bb1741018e0e48c2c80130b4c0a083ab074a0ecc044811f18d604040d280911e2a183c3058f671f6e018c08c8009023a06ec0e18bc68013031c78d83270012064a08ecbb903922f6208ccc1f182a2efc162823b15ee2f3a031c2d3020205041d583a50766022408f8f150c16024405c8c6b04b2018c60f8c15058a08ec11b8bcf17be070c7548243080e3a7c18c406385a604040a083ab074a277c1d98089023e3c5430685e10c1e3d9c3058091017202d46358f1304b20464142811d00c50a160008f1a8233097c14b832f04b201cc08c828500b217242da83930986304c0e1823b09290a5e6c38a00850b27c44398c0880c7116c0a0810104be046c228844b20ae018c1dd83b906da0a5a08ec1011e2a182c0488111023a2dd45bd8b7d03860b1411d8b6e823b3c5430685e10122018c142836906da0dbc101829d11f62f82044c101034a02245ca8b8b171a2e2402c8091172607240e18b83170a053411d8191096219bc30f8623154e1784308811100f22da41dc873a811304040d280890b9e0cdc2e38023195617e450185d7023a0ee42f08ca300c6044461d45cf834a33a466d8ce70392070c65a8cbb1956053479081908b970d0419c8e368a37146c31d45c7866e32c40e48cde8b7704445bb45979ba20f0407f88de831f063c7988f14883b1074235459392c22bcc4b245898a0e3db22bfc185155215de3af816d0e2a1eba2b9c4191446168c2c884e28a9f10643c24503970e137430080dd15bd057628281ef04ba29fc01b815d193d0c0e1f983f919d50ab660c83f51711089e0878a088317043c43c418382960e8c0c1415982b2062c0038aee815702ac18188de815714b40558717044e091c23485028157237c055822791a60ab439688c08157040405585790a9e1812055c4490a0e02ac113454f86be141c13f856506a5152622d82628a2b1454663454587520e8c20683948a7f3c9c46580e714b514f60b8816d103214e600387748a4f0d144704503817222d475d84a0855b144c28b851911ba3a6c46c427b855a09ea27cce2309d7387c66583f3198913466678cd4899f2fe419a8bfc809716a4165804b068a181c115865c835706ac0408d250c3d12fe1d9865284270e8c1d88212896f169c2248fbc896b118439f449f880a21ba242c46112c50bf61d783a9065a0bf421d447f88920d7c7a6413f880a25ca078c3a91ca90286078813f014110e649d839a837b128c0de4435835a38a20decfdb037910ce1898a16886305bc4fd434388160d0a0e8c58b0a3207421a1c311078232941a141b78b1616343c641b38d3211f20bfc4610b1a21ac47185c2808b01141e840f1827e2f12071c0e31aea2eec5dc40e3836606a40db8bca80cf128c07880e302fe019c76f421f81ce3b4a0b3c359043e059a215c50706b20f247b64411892e33021f6c3d106320fb2207c5191e662fea1f6c4c907c6106c3fb8e5e87d736546cb833714750fa626f8e9281cb0f7407243e39d3a3b244df43df882e0d9a1e3ca67095a292c40a81710ff50e76283860506be09fa1cbc44f1ff90e46794805100660e7a1b5c1b7049d0c5e4e783f081cb0c5c570835d01c90a7e019831e81e715e407180f314ed09fe1d984fa848f141c22b85a50bf609fa087c00301ff026c087838f028a3e6c2f98259127a1bdc14f80ff06d5043e04d838f021e1e141fe862d02820a6c05680b5059235ec006810301c62c4c1d98246871f026c05c901a821f043c141c0b90135043e80d809b016a0e3c08780ad01c60a0c1d98fc0871f406c04d838d828a35ea1c3c50706b2059c1c0c50706b20e9c703437d84b23d52195c56b0bf90a0e570890103e2007213fc35f0d1503fe22b806d028a046c40e832b1b3a03fa0ffc35f1fed026e13f8007013607fa13fceef01361024805409b80060df404d8283070e114c2c4859707fa3d6c1c089fb04fe182204dc28301360e1e80d837d8506113c77783fd1ff90dae0a38665121a20521aacc630962322a1a8ce3d09623732104c17104110cae2d2850f089e16d42b28c9e86073eac2b2852515090bfe3c98e0485470d7c75e86ff0af20a8a141c2ff000e0a0c0018903110d0bfe17f805f02d22eb402f816905010bfe1418808854313644c9428380be05a47ca42758a2616fa129c31307d5017e02f825320321ee2129c00700be1654129893f04ea0a242ca8007138628245869017093a0c3c1508a7d0a121ec213ac05f0b2a001c4e1893f161a405c504849d000e201c141830f0605094e02f8a0904a6311426c83a11fe9094e2ca8007118e1654110cb0d127d074624b8d170dd1017e02f82ff0006094c777405f9dde104417f8eef06a2017c0e882ff06563bbc1108a31193a410c28983451f0e233a110c4091331074602f85950656137c12c81d703a20794754822080bf) (ReplayFast.packedGroup 6 0x107c77285a30142137429080e30b0e14a43c584b30f2914a626e8d4f0a7e0974294878f0a3a26a229fc749096a1d3a281c4dd0a06353c3a2441f9dca0284290856b02de14fc20f88cf14d222b229fcd4f13f622f437187bf11622c3480788a281c70e5c2d184dd1e5a142c2dc850d0a86141417381a104fa0614071877d078d038e06b80e28a0713743b485290ed90e5e0508497060e129a18dc0a10a323b942c3831a87130e241e8436f86de2ae218dca3f0b8102f651b80bd0b6d02867968ee50b0e140c1cb80a106362e1c6a7853f0b2e267c3fe84611682158a2cbcf2d1dca140c1cb80a10636353c29f856b1a9a05a41e085310a2e101c3f5899d012e3c344b5837d201e3ba229fc9950fea158c15d88fd134e31d41cc88ac86373cb418d876e8a5311845a08b448637140c0b78d4c81433cb405087bd1a9e140a050c0a11d7e0964183850304fa3b942b58f2d01ae0c6c80789d7142633e218dc53f000902861cb850304fa3b942b58f2d0b02068477e85290a7e0c6c25b8da908d626346f98b0701421dba29fc7a50282320a294c5a31e5a138c772856b07de367a1cbc7c5072d14862d184dd028e0b12219c7851dca3b1c1a343978a063cb41cb8d4d1a9e05bc3ef8fcf0f0d0e5e2818f2d086635346a7816f072e1dfc7e787d28a07140c00188110a421014001852102fe2042290c5211e5a213405f896a8a433cb429080031099148600185030dc62042281c1471906168c17381cd1fc113fe4578b0d113105760ae82d089a32e3c61883f91831133e64180bd00a1130e0038f7e897312e45f581b11b7512e60d68fbe892b143426e8a808857236408788c6883f105c79686e91199102608787c2872711841c94407880a25b21c9c3c111f10dbe00b8f370129018e03188c086db117c2e2435d9b0203ba1aac3b708b63cfa13dc28700d502a6054827a868f113c21540ff81fe1ee217bc0d310e10b8e2948e9e85bb141417b42c7874e2ca2162c4191fc2320a157cb051d5229fa14ec51710290a5e3b68293911e0a1c4084291938609f4003806a850b0974490425586aa326a0f9c1f30e65092e500823b966a0ccc59042398a7a1f0a0ffc3af181503ce22982f1065a39f423583db01d20e7462b80f303fd08de2278f2e84372824211893f069223720f6c44d1d95074e5b0875302e21d120dec59d0e6d06ae1788ff281d30d5c28584490b4e16d42b3844908760e942b3868b01d211242858f6c81d3142c22485a70b6a03a46f0850b07660f2c2a640e981d2112421d85670a161c72074c2a31e86041a035c8190eea03a43e180b700d6221413886590f0205a40de84fe80d7000c05b87170532225c05181ab11be092c10d88a70a1e02fc45a81d3142e14dc46983071a920edc2278533083e0e7c46e851300d60d740f68a588437225c12587f28357086c45384330355086e14c82cb0146225c05b87170b0a02fc45a81d311a640fc29f8eb283a704d442f88cb0156237478782dc81d303a40d5c0bf116903a629e80e883371dcc0038816832b02ac46541938a5226ca075c80d000e1da2069c0ff0b2a270a063c0b7059e063c06381930ec2372c0698bff01ae033c0cd8cd30dde02bc07b8d0913ce1e8c6c28df881a70b3c0c780c703261d846e580d31c2203ac0ca40d3818e064c3b0823f01a604c416e876281a70124167818f018e064c3b08dcb04fa351c06981ab0b2a1c2406f81db13cd06ae0c980c70ec20b3c13e818f1b96351c0698c79140e176c30c829281a73f447828d8f03fa034c65540eb811608b406680eb19a60954684419b859e035c0cac8210ec5064e06382cf031e3f840c98187817e061a0c9cdcb03622ffa063c2cf0ba2196401d80c719a23902063c65900760b3c13885a9031e357c0c98e111b8208e4063876310420b0406b80cd12d22fcc6648625011a020471085e918e1031e16781931c22063c6e08239053209f425c80d7019e208469d8cc902420b1c32480bf1ece190c44480c714aa0a420c9c2cf15f603841388195035a1d8c41082db12d2064a0cac65900760b3c2e8829904fa063c6e582d5045e066c0ca88968337165482282cf031e372c65e812b058e086c324419599a228220c9c1050ddd05960b2879a83231484806418f831e3c0439b8ca90335063e79681a0830f086463a8d8082f72c2c28141658a32145c3cc414d8cd2023c31a413d840a093a08ec4010011046628485e503de15ec09e40c5926a00ec784409988c210146794091868e172c267408989a23e4a031c28b1019002680588c0800305041d983a5075e00240e681c3039200040318d571aba2ebc6978d27011a08ec0624063801207340a082590172097c1d283af0766361c0008165038607240808063066e35ac6958d330632008c258836908ae06ac3188c5080c700240e6814104b20b8c82280b904be0e941d783b31b0e00040b283ab038618ac0e48101034a2edc5d88ba717522e0418c82ed029a064411d84b106d2115c30f8f4f0b6a001417785e1172e0e4c00d834f16da23ec2768bab0e7500260a083a500020ebc6ad8d69030e0cd45da80db1add00061d983a5000207341d780090132018c05c831880c700040e683a5075e00243c285a30756070472c807f0202069416980630122022408c8457169e2d4472385b51d6e0b4208cc25f074a)) (q (ReplayFast.packedGroup 6 0x22ec2308254854f1044151c7b70dc61ed2143c2171dc602840d285f304ba0abc25b80dd06320be425c4273851a03cc10b828708c209ca143c0f3051a09f40ac821701420ff40b7896301420ff445f88b304aa29ac3e084b7114903ce146828701e622540e8834311221ca444440f3850e0a3423682a3124e3b8c448888b080a0c9c37184b5161a22244498887082e03ca151c28d050e05bc151889506862224223841707b60c5a151c287051a3b8c448888b096a2c3423084051126221c2c783d307aa0e7472e8888851b0a1c13e81a505120a5c20c8a230ade16444458287051a31d4444428d850e224436883071edd0a2605083fd042e106413dc721115902ae13e81a5015605644124217882e0282055c16f086223740558f95114d082e471847a82b3056405081a500b2056405081a501fe082c202840111a6085c45a420b834a056405080ff00d631d445a820b042f051c267420b82b202840d280ff02da234c22e820b08d63a62105c15901420694105415982da0ff40ac84170832085c120c8ad18ea22e210bc217048209ce45f83431151090622e8c7512c622ca10bcee3042e11741ec82410b1e22ba120cee318ea085e45d880d157622a20acc1a50482085c0ac83fd0417139c0b681a50416016422e827308122d1415d826284e705b422e816f04ab25b453e84a9065e0ca210bc1a504820a2c10b4241834a084607f806a82b3069407f8159042e056410881a501fe234c4c98577030a05b402c845d08d636d20acc16d083228a46db81d302b108460b68211083228a46db8159125e07444c64159834a06840ac4211834a03fc46f81a501fe08444698217882a22d463a8058842306941e0847700b1082e13988d283a7117c23188b882b337bc0d481591b6905b60b681d3040f232c050841703d322dc0f3cc751155074e0b6828b0006203a0b6c1a5111a0a3413d81d3118610640b68a2283a72234143880f116e02fc37188aa82db164446281d10ad616044648b0d113a05b475988c282db2234143880f016e1c4445b846d080a261409a846b029235b20acc2111bde01fc21a410f8af23df2085c1d503d2264c3b98ef90eda042c3b440b3842e0562031c0ff0ee90166031876880af0c444214055800e136426e825f118d014e02a805305120a3434880070d09015634f810f00a7014c0e9869e80a7015434380530d4a10dc153405380a60f8410581a70d51014e342816d0482014c02b820680ab0a8c02a80b304a901562108055016614241f0858106ea0b7438d881b089a1b1c0f386ce80ab108402a805900a62c4202ac05500b20c2c28483e10b020dd416e871b103611343624421816616b402a80590dbe10b436c42a786ea19c2151c3750ce210dc05981d300aa016421486ba8167074c05984210a120f842c089ad1f561adc35a81e780b2014c3e340b383ce10dc0f3842106ea016402982a7054619dc05984670d0102ce1ba8421054619dc76e8b0d0165079e210850907c20dd416e893303ce19f2153c37503a6015402b8673054e19d2210c4210d961a9a210c42107c20dd416e85ad0cfe1bac6cf8445086e1b92210c42103a61af435a86cb0d8214344d686b714d61ae2210c44907c20dd416e8fbc87c30dd40f3868286eb1ab40e983e106ea1a8c02c86a51d4e1a821bac4211fb20dd452944218d3a1a7c02a8057054d082e02980570415107e1d6893687c3106422881430bed074e0e986ad05f7106405042dd9e4e1a220e9c1d305ba0bec370805500b210a217dc6a30142105c02a805906163a9c36642dd83a6095636d86d500aa016421641d38d5a074c2c081e7083e20ec210844904aa19dc535867a84ab112c223867883cf0154029810883a7000c2c081d300aa014c0848375084219ca0e9c1d3167620441c9869483a710cc35480030b02141421085cd03a636fc0f38ee300ea0b7412a81a104be248212ac0b305f6014c1d6825485f701640298c9083cf33dc30241d38b9a160428284210142135c26e859901660b740e9844906be079c17d853b0b110bee542806f0af2004423f41e780b2014c02b8c67158e3ad429d81e718bd074e0c285050842169c02a805300ea074c75a8b5507b60c641f08c4718860bec62041d3830a014c02b81d318a910ce001805900ae10cc19086b28867016402b8b3b0642205220fc00306e90fae3b384db115d0e662d4902886371cac48a813512b906be1f58a3b067a06ba0a5c63d0c3a0fdc31440e386320c7c01c8ed0817b198c206814a8143000c05e880d0b46038c00184dd017a0284796831b064e14844088461096a101458688150eae03cc41e87588637038c00180bd01423b942b6852110220c6c24b8b6109510c6e001841f096a2052071c00301c602f405083011019038e00180bd0636205407180a114d212d440887c510890c6e00180e3017a0c6c4088433073220da219ca430dc621121cccb0d01410c6e0508497017a1f142198845142a20da071c0bd0006214205ec0bd01c60c6c1cbc8bf18ea22ca05ec0e3072e0c6c2d18ee50ade1b441cc846b125e3c6405e83d10a0630c4746833d1cc9140e281833f067630aa281ce610682303a071cee50a42168c26e827d0142161c2b680e3083e061428185291a9e05bc3db832708c210146d183af1b6114a64ff87ba883f2d1464f82d081c7) (ReplayFast.packedGroup 6 0x61403f8d07039206ec7e9832d049500b60fe8081033e00b41d18115054e04e65178f8f049504560e683a3145e2cd47c782dc805b067c0168115039a2d3a08ac02d0102067c01981fd03a227d45958339169e2d240e18138805b02040cf803303fa00b40e88d79033e07f40408033005a07440e181150273160c2c0841b07fa067c0fe80810066074409c8adb035e026c29e4139833e07f4040803303a215942b085810b0616143d6845b000204e4421800909aa0f542c7842a822b302c56d8115190507462d885af075233641ca8a4e805b16c42d7802d03a20ea4151ccd9072907460e68b35039a0cd415740338b62160c2d78a2703a2287c18c8ec30736288417a8337063e00cc4e341d1867a28bc0e689c6833f02040cf81d10546045c7948a1f144e0cec06d8a2a854707f4040819f040616042c28287835a2752101c5b10b0616bc03a8a27066e0cf45108a1f1d860c6203ac5810b0a0a1c2c08585066e0cf41a08075035a2a6a03ac5b10b02160c2d783a919b20e5458e807508360ebc3d641d1969e28bc7948d79140206e666c81a8833f07f414581b8810307f42c2808103a20a2c0cf41d18102080c2c0858303a2139415181fd010216c42c085830b0a0a4c2bb8aa50e6e3ff43fb42a3883616c42b285610b02161439b815f097e30f20e8c1fd010206e62c2819f81fe06e2040c20303fa02040cf83a3166a16040e1854703a2137a0efc3a31669067e040805b0b62160c2d7819f169e2cd4761831916420cf419d82af1401067e040805b0b6216042c185af0b0a07340cf839f03be27d44f4833b06e213244fc893f00be093620d80010f59077e2d885650ac215a42c085830b5e159c69e8aaf07520ec427d81f500360cb41d784d9054a099461e841b03162d5a0cfc05b0b62160c2d7824c8103069402d85b10b0616bc19282a300920204199833703be35e458d8aa103860c6455e839b204e0bd42ea831f1e8a004c5f8819e83bf0a9c0ef8b2085470c9402d82a3054e28040ef82dd96420cc4157c0db16b50a9e2a383a71b0d0a8e2d885830b5e089c0e689f5065e27a4126c31907360bd400242278b62160c2d78b4f14020cbc5908319012a36b4019843883bf160c6d681df03e9080e1138202823b04744214227844e0934183858109420a8a126c5af0aca0932151c5810b06161453e8846844f16bc2b28227049b11c427e420380b616c42d7824d04063b0c15382a2840715942c085830b5e132410182a30752140411342a7849a080e1988333054e080c55280db13a90a9e56e80db13b90a8e54d820315a1093654c8203159d067e55e819f049a2d4a149c58501fd077e2b285af074e077a146c5810b0a25dc2c0858508c200220c5c58103150a2e2c08d54850f03fc2bb8aa084e716c42d783908483050c108c7a5000907462b28561074e3df20dcc5810b0a15fa0d8c5810a5627045b241ad81fe15da0d4c33d1641067e55e8b5309622caa0cac9d913da12c450240ab815620420c8c2771f2105d60ca88dc81c7341c071400180023d520b7c08911760d44729407b80f60b5416b8d3882db3ca449a414d8aca360a029c0530299023e029808e821b014c59b40f380a63ce2074c0530ba5003e029800e81bf014c80040c780a619b205dc8d3080a2302059ccd711b102ae1e0868c80d703a4236806b01560a345118591102602cc40684b3102902ce074846d01560a34035880d0166113c226880914d6202a059c0e9015606942c085ef0ae502ae03581a501560842035c1a504fa02cc80c806a816703a400181a51446106405f8591016622ec4578401018d02ce0d280e902b2288c2b8856b017e106400180bb064a0c9c05982cb06ba131476a40b3834a056400182cf016502ee0d280e902b2288c2b880b70b22106400180f30e1e067c0b68c830262346c07081048167288c2b880bb0832134c2c285d1056a029406f810d01660d4a0b6c0e91116288c2c8856d059621640b683af075210341d183b10f6613ec0ba851d117905b65fc81b11b8d03ce0d280e902b2288c2c8819f01e5056620c8f7109a503ce0748a230b2215bc20c8003034a03cc1d7840d0746276c0b680c708c6140a079c0e9083223940d280f3037206c428d8dbd0a8e15ca079c0e9017e106400181a518322f3c20081ad03522fb45df8191059608645fc40e981d202fc120816f01d202fc0ac80f303a20e5a12acc75117d074605f8ee303a222ec63a88ae83a302fc0e88f43161a226444d90210e3d07464ff82a282b303a405f824101d202fc0b680f302b20744459415982da05bc0748ee3017e056445481d18816324a0acc3d9093e191445740e983a205bc2ca815901e60a4c40b8ee3102603a4406849f02d903a67718813100e20342028327096a2c3440a88090a0a112407485450596201415e86e31c72105c40541d182de16540ac80030142204420b880d0dc6202a0b7c1a503a202ae14580aa81e70694079800301fe056440c821702dd03ce0d280f3104a07461c7806a81e70744079825482df05bc40840f383a203cc05f8811100e2f0405c86fc83a309cc1438ef703a216444664287880a3bdc2c8888b081e22ea139c2410782102c5b1888884ab09ec1e08343080e22a20b7c3431015056605580f3851a03cc10b827d02b209cc77180a107fa05bc14382a70f7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4016906080e3008c01685810b0616bc2c28071010a031c0658a0113ea130425e81bf13da2814114832f0a5e27a44e1809500723d5406040cb818e07f40428071004600b42c085830b5e161406584c1097a06fc1148d4301a62d4c595823106660ce459f8b1b164e0b4c18c80e307061754421836905d22cf432b8ad50699034e2c08585066e2ce4118852f167e0b4c4e140cb804602140388b4f01962d942638d78819706942b285610a26034c26540c7810a069403880230196031c26084c7169e2d94069c0d31a8a2aa2069c52f0462160c19e8b21063233641b48f69145d031e01180cb010a01c46bc84bd037e350c0638b39066e2d4a063c5650b0616bc0638b2b06662c6c59383190baa175c1b486570bc21954513838309f62cf412182ed069e13b456c40c78b02161406340cb810a01c401185810b0a28044fa84bd037e28144ea80c78a5e030e06983e6811f008c2c084e71af102160478071004613042638b4f010a2d92047c023011e12f46bc408f8aca15842c08702810b14bc040c06b0ee501c6011802d15f22bc44f084c1066e2baa026caa9005a16042d78585045206b2011c04d005a1604011807109be139c04289f9010227a419881e313d902064ea89f9005a160c2d78319071608a41e48080810b1604026802300e2139c01684df03c606940168583019603fc57a810b165d01c65008aa916b60e8c07f402380462b4c0168ef9059d019601681ce80470214701808500460ff401682e50b06274416c80418e422222011c02d0ac21614011804105c206f2020c023009a00b40eb4023821a0214032804d0b02139c08880d9005a0b940d285810b0616140388057005a008c5728a7515fa28e411e80c68047010459385d500462c040478a7a8047160c2c28319012a0e2c6f98101164e175c2f080230186286c0768a0c82230344042410d810a0194026802d0b02160c5498aa9152a139c11781a5021a2a6c1998a9906320e2c5088111146a0354792812114d904460168a93045e04ac792410d805a078a042c3a3009a00b42c180cb010a27e457a8b2f036a042e1998b1d06320e2c1b4813d14550216016858301fe27844f289ed045e011c19889e906320e2c1b489c7004e02141028155025e0e944fe40ff805a160c19f8339162a2bac18c838b036a0da409e8a208197275454d8339154902062c18841107d0196026808100ea2aa458780cb09120192065c07514022d6c19c81de81030f44026802d0b0216bc04082290716137c1d1824a81030da41d2804d005a16041d184df0272280457c8aa9161e2d7c0108085040a0104117812f02a901d62c084de80cb2804011802d15f206d41178a8b024228040168af90116043202fc037030901360268585030a00b42b285610b021cdc78083a709ce042c266842a809b0e9c02681bf02ae068c1d18376809b00b41d385650ac216040ea83a305bd01262c085830b0a015a019c5810b0616144218313127d00b60248581005a00cc0e18d76806700b401981e1140100b6026802d0b0202042c085830b0a01564218c75001101362b28561009a3f4c02485811aed013602480330b020ec42728b3514023ca41d38226809300cc2c08585009201342728a0116ca01440098015033a0cb45628b35096203fc46c404d806601340e18064809b01242b285af009a073402a83a9026613ec06581b080ab01340e680490b02161459a8b65158a12c4215404d809200cc2b285810b5e013406584fb07520654500805509bd013602480330b6216042d788d9009a15140ca40498b6215842c085af00ea01240e181cd09b2053452083a90196017c02640cb805a1604504808184b21022024c075006615842c085af0b0a0a2c2738de1030a020452082870b0a06142c08efd1e5209cc024408180ea16042738de103c216140c280330b020a1a03ac0330aca1584266837700ea0204500404d806616042c1804c8103014400a819880eb00cc032c1c11401013618c84c913d100ce01985af075216c4026805f9d8633641d18394809b01340d28033075216c42b285810b0616bc2c2831900ca07240e183b1074613ec02f8b1900ea12bc26f82fd05fe086a02fc583063200cc03283a31a7a0ea42d78565076213ec02681c90b020cf42648b4900be0934504407596362a645598b25011a37ea032c583063200cc1d18064809b00cc1d18033075216c42d7804d05463b0a026c04d0b060c64032c1a9169d013601983a90b6216042c185af0b0a139c2728de1188a061403a8ec30632012602481ad1c11012601685830f9e29a43ea4033805a16042c18585006601240268b2b155e0d0418c8b35165e0da4273841b0a5a378423681851536080c0118064809b0124019802d0b02160c2c2833706662d3c58d84e7063237841b4818504060dac550404980660a2c03580488067069402482a7034a01240e4803315361614011802d0b02160c2d78b2b155e0d040468319012a2cbc02683690836175412785f514420e0c4e280cb0f4a044451e871914b900ce0d28049039200b42c085830b5e0cdc19c833301022a8458d8b4900460c6404a841b06d2093c23680330706271406580d9148a160c2c28a8313d604043d24081834a0a9c024c049005a160c11d831906d235e41c5824f145d00b62b285610b0616140fe802d059a) (ReplayFast.packedGroup 6 0x12448c893e80db000404a850f00da0f240b1885a812b09f4000800d08a2023c4e1893f0626025449f83e500120c641dd84011cbd0256006800104fa24fc1898451011e270c1db8f1d08560f940c98319059e0e941d3895514ce0632006c27d0172210c0518001110a050c228827d1da6038408d8fd500b624fc189825319fe0de41e98527003d000604a827d01be0ff420a800d01d201ac00080c70e2a3e543c140e9908600241888a6b15aa24fc123801e8003031c00040df84fa1e1405c884301be007c004840114d60034123893e81bf1e1405c80dd9a06210a04ac27d071a02e4421814308a2028c16580dd0fda0c4404a85ab01be09f404e80cb13861a5c46e40df80120f541fe874b127d0256038809507321f2458140dd871a0b2c05c814308a2124c06e8071012a314c1cc40dd871a210c00484010622401471840db88be244455640d988323cfc58b80d703fd0356217861b0925034e2618008800b001454440d1800a1c6a067c00508e9032e0028360818f001478840c1800a2a7205ac00506b502ce0028f2e815b00143f0409d800a3aca04dc0050bdd0256002894a811f0014317408b800a0582042c005110101d6002854080e300142da40658892007a031c2830301000600288670c5a11440008c3d05363c4c16480b5015a1ddc081851080af00140a28da91df63f52021cf1d117500fe17780de803f07a405c801e8047144c28c80b2803f00fc446803f0046108c021801f08322e1c51185911192103c46240438086015c035876b116e04a40f340579192230c1c988b68093001411b40438136232a01fc09b040d00ce188802d989e0282012c58d07ea170a011c007003f01ac3b54017894a005c0f881911d7203e2002c0050b02160c2c280250239001600280cf00462d6c00f8063075e00fa00fc03300462d740168af5046200142d7852d0a9615347b98aa500ae06940e28ac1003e013c7db86391f1a28ac6988b1d00920b4c70a80c08047018c0328023074a00cc01680050b02160c5b28a4d15f22d3c59a8231008614bc049832f16420c6406e83691516047c6f380e8804701940318033005a16042c185af007e008c2a6403f806600fa032c3af00c7001401685b101ae036c1738b57091a0a3202bc5810b0a01360358062807f00142b0858109ce07140a64033805a16042c1858500663be44218c6f000a00cc2d8803f0286036c1d9848c807f16142c18211006616042c28583005a3be44218049007e001406e8070807f00b42c08ae914f60b6c44b40338b0616042c2802512ee3c344214025800a00b451b40238902106a002c023000a00b42d7828e8047013401185810b0a160c4218005007e00cc026802500ae0c6403280d500e32c742008cee80cb16c42c085830b0a034424688571639015e002803f005a16042c18585079e215c02b841b15e9015e2c185810b0a00fc00283cf10ae00cc026802500d6033404e80d1163a2d5c543838b1be6048c16d8a2b02021e72012c049004a01ac296802d05a60b9c1d380d500ca015c1188de316b90196016833f15e9015e0458256809b00cc01f8005009a015c5ab83a3166216042c1841b06660f3c18c8b1e80af0134019803f06720e8c598404d806600fc032804d07460ce451e404d80ca00fc002804d00ae2922032c03f000a01341fa83f900ae0e8c59740578b02160c20d802d0b02160c2c283cf1df224fc5358842809b00fc02685650ac215a42c085850ace00240c583a1054901360168ef90b02161400440338b6216042c1858513fa01344e5803313f20fd43fb848d028e0022019c03f000a00b42c0858308360f3c244831913d20b9c019404d807e27f406889f919de0fcc1d189ec807f013401f8005005a16bc2a685b10b02160c1d88057139627e47f1841a80af16c42c085831ae2106c24780d5148a0cdc51e404d805a001402685af0a9a0ec402b8065007e16042c1858500e227f44fc807513d901c60168feb0b5e15341d884d90b02160c2c28071066e2d245a5807588360fe450e800880e300b42c085830b5e2cc45978aeb025a106c1618ab503460eb400d89c480cb2c5458d833713d1015e01680050b5e153402683b10b02160c2c2830703ee106c50e805680bf12ec272404d800a01ac0168feb0b02139401685af0a9a148c2c0858305261e24534879e807f16c41fe848b19c5008e01680cd05cd0016026805f005a073c2c18065000a27a404a8319004616c42d785851a0e00fc00d82f5059a0e6c3018df4800b008c03289f5000a00b42c085830b0a0cbc4f68a0109be12ec502852f13863d54188809b13150196002804d034a017c011858100ea2af41168065169e137c2578b1b004a00b46b0877880cb008c2c1858506320254038806480eb0cdc1a0833d000a008c01685810b0a01946a284df00ea2abc58e84bb164a14bc82d89c280eb160c2c28319012a01c6683803f00360b3430187a480cb013402f8064800b008c0168af113c200b419e8ae90b060cdc57582f3000901362c08023009a01c403a84e7169d01d62c084e71a8901c62c08070809b1604026807189ce2802026c5810046023c2738b4f0372013202fc02d0b0216bc2c2807100ea13844e4805f1552088c0d6405f805a16bc2c2815700bd01d6016808500e201d40eb40c1805a3d5a042c157037e)) (q (ReplayFast.packedGroup 6 0x44207cca67029a292c07c830d03c503fe07f8a4701d9060619183f082c3052410040f983ae03e2099c13316e60d046424133866a0ce45bb411b823634441a08b9c82370cd419c8ba0816b046c408406780ce02d4099413b80d603a2099c13300ce04ec0a0819d0fee213a099c0670172075208dc19505ed03d6001821080cf02dc03340c5845e122a060c12f078204ca059c3d9033a0d24212845d024502b60b08320804f009c00682cf017202cc2f282b303b216a401380c1015a03d4062814d01c23ac424c84f7123a0d140c083c910b903160a683d7130e0312059c0b3004d036e3f6855f01a30f640d740ad804e050c01384510236009c05680b384e2019a056c0270572085476a806780020552013c0b500ce053424c8027045603d40568037056a15f411d8345049d02b6033814d004e08ac07a80ad047615f415c81d901662472056c02701ea0eac02481d480cf009c11580d0804f009c03380ad03de191c15b857b057600dc2f5812b0a260db2056c0b5004e0534056803701b605861a4819c81b7126412740ad8222019e05a8067029a02b40c5875d035102b60a6873503221cd429681de80cf009c323857b193d009e070802700d604f405a818b04a205340338c9e804f02b406d80b5004d036e07080db126e144c5f740db81c20aec06d40ad81c202b40ce8031006e09440a68161126e05542898bef09e909461a484290c9a06a2127c835056d093611d83ab003d027e04f8b4283e3092c0f18fcf092e07c4254424b8006013210fc2bb05f615220c6c0cf043e047a0c0c5170319042e114805681f3042c07c8a470301091e227901c803f10f400f4243887e007a11dc441003d08e6221801e846f0d5c00f423386be007a118c365003d08be234801e81eb03d400f422b8896007a114c447003d089e222801e844b169c00f421d87d605020b3c50702cd039625180e4837301ac0dc41ab88a606aa002c21d0009086e28c8532842320441088461033d084617b881115e6078c24e8211003e0f6c1ce4211878211dc0cf4195877e0652103c27d1085080e27988eb0d2d018e286803704fa1cdc12d820301c20ad415b826903b207bc140814d02d2247453c851d00c5080e5ac814483bf0634230872d156e077c28989b30299073e7b0810c82c300dc2f1412d82c204d4096419991761d24208875a82f30c9c3b741778ece1b8c3b6416d8606337c1fa8e7e82bf36041158acb04310576135811e82b71b4c0864151832a05c40cc410f80d6080a071c49914c224fa02fc06b027900de167803184ba3be412e8f5502a200c4010825d0a1a00dc18c80e30836017a071c50d050a2d1429d815109ca00dc010850d063200c40e7862100e2116412e9013074a0e840af82c9088615bc08740378a1a054401b803104ba056c1e5805e806f0084001825d0a1a038c00d8015006e3c246948ca70a9a154404784028063000c286803102d9056e010841a80bf15342a8805f1815054612e850d0ac6219c4c982a103c605742a68513076214940a6858b05a20a640478179123a069412e82d30a1a14b40fe81d902a208cc53f82251fe2072c6538f9d02b618dc128415d8542078c4338021074e0f2c1d182a9039e0c6475487f70836395c6ea84b11cd100867798ef1168a008416881f30576007c3f68aac804300845a2800302b900865a2802104ba143415081e31e26403c1548177040e07bc168420785763bc400f81fb1ed607ce030814d1612062a069c2d312ee02e403082d3038a034c20281f2838b116c2ff81c483e711e451281f280c713640f1402780c6009a000c0630001080e03185388047018c011417580c605d20fbc06311ed02ee03180ba83e7018c18d41f180c608e20f4c06303e5079e031829083c7018c46c41df80c6164a0ebc0631209075603183ec83a3018c1f141cf80c613220e2c06310f1070e03189c08383018c76740a380c6028a0dfc0630e9906f603186aa8377018c36141b980c60a520dac06312e106c603189a4835f018c46041a980c6266a0cfc06310a5067603188a68333018c3eb419580c620e20c8c06312a1063603189648317018c4ae418180c61bca0b1c0630e71058603186fa82af018c414415580c620620a6c06311b9051603188968283018c45a413d80c61e5a09cc0630fc904ce0318802825f018c3fc412d80c61f32095c063137d048e03188d2823f018c442411d80c623ca08ac0630f85044603188de821b018c393410b80c61e0a081c0630fdd0406031879081ff018c3d740f980c61d42076c0630e0d03a6031877481bf018c39940cf80c61c5a065c0630f11031e031872e818b018c4c540b380c6237428b88de812b018c40185171001021614e82f680ff0f6c00f4079889e032a018cf2900fe00c4803406d80da244a010c0211e7501b64a789591e1623b2030c4530165015e21d801e809326d400f402791be237439a88a6804305042d48d7a801b3ee41be8057001a01ac3be400d9f72015c18c800306fa153c0a2845108da07f408082d3001a139c6a98b2300f201c4307860d0bb217840248c810106018401380211b36412c608404996463ca4042821d1822366c5938e18801b03040628f290c4100060358001001a3ee402b80cf20061e0c3cf892b0f11003613e800d0172210a006c27d0002003403683fd0012) (ReplayFast.packedGroup 6 0xd3c02e803e8083008408780090532028c47e802105320b2c051800d021e00243f68041082a015422d804903b6022202ac0210146098a020c02100123f2c4bb402792ee008600686f7035e009c0108123037e065447c402780aa0084013810f00b60184020815502ba0034171814d00fe0a040588065068a3c5c0b880948083018402d802103a2010403e40618172003202fcca10045016e010805f033a0744187837b095a01ac02d8a6702d203a404b814c80bf0894807800c80ab015402f80610019017e02f8055004e127475e89b30a26019c0be87ed0b7e17040df82bb0462179401d827880bf05340108111001a1fb428b85bf08b606fc01183451e2d015602f8054810b101c0f4837a80fb06c4203812a80bf048c010805f032a101a02fc103021e00840068111078214c46a780f501090156010806700be074402a802100ce01f402081b080fb3f34230820a80bf0704081812f001e11ec4718fcc80b305c40a880b501fd01060108059008201ca02cc12f00ab017c0b1404180aa010420380de80ab101c081402180aa009c01084d9079606a2010c02700aa00840a68c45068a08cc0d781bf1d4900860068021021e06b44fd405580b20152039c191080e062a02cc027061a05340d2810f001a008443380f900b227ea013c00d03c6009c0a681f100e6008403e8103096a04ba03ec10f004e07c403981e3029a00342c5851d0b7e07740e281f680e707c4013852b038601cc0f880270386053412581e3021e01f412c850f135101f64fd80c30c9e0304298407387a2074426f8e96804f009c0f1832d00e6141c28281f109be0f440e8808a80e7003403980ad0042114c38585a500fa059a059c0bb07f502b603981f1004e0cb426f81e3016606fc20e80ac816713a40ba40ad9d060c9c57981b0815308cc0114073801a1bdc0398027065a137c0e883d103c6022e73c83271e3a06c2041c22900fe0602039c00d0dee092c039825f11e101ce006824b04be078c2c5828f004634340df8b40804f0034251836301161054072802709f600341d385250766074426f8023037e3a4a013c00d01160d8c251841501ca020c1ee8305002a078c28285090712074426f8073192e39e405c8026810700341d783a3004603c40df85050105022e1b184a3001a0f74045830507e216cc078406584520192045c3071496078a041c1d107d10166187815080ab01ac080813d03ae101a013c32703d1008e03f810a801f04bc2308102801b0154006800302a9003602c800f001a21f4786811c801f0034091800f029a022c04187ed03aa145c2df845f050205a4013400f80aa022c04182d309d207bc28487ed004616fc22f802702d2003a045c0a9001a022a054c1710159003600680551f9e04ea006c0a9028201540a3800d010631d450c821f048e41340c8400d801a031c63a80de80b3015402c814704fa032c75f80b2819709ac1408171015304e463a810280b3048c7868083072606d2006c0a900aa0df40548055001a09f403580cb027a1b8c02c40b380d6016463a80ca815302a4056c4ad06220502054c00102e2022e09c8f0d025d020e02a81110276287402a8083036a1fdc0bf88ac810713c40888055143a04ea038c10f02a90156087805480cb03dc11d405f831607447c44041861e3d22018c4631175009e32c8037006216a4013857b193e01c4041804100be16cc0328110810715ec01b8c9f04ee15f404185b3049a02a42b1408384460aac2b1405f8b5200dc013857b193e00c403885710afa022c02f80410b66088c15884bf0471010601b8031004e15c42bd8c9f0b5215f4045805f008101c60a6857b0ae215f401882590116017c02085b31a920442032c14d0a2a078a020c05708b612fc020405f829a0d141d683a909aa070c78b40419092070c2df4027804e00dc0188110804f00dc013814d09321fb410140278062009c2d4850903de24a476f823f04b201c40c980650342078c27081e51afa086c3b94037810602b405980630082001c02f803715f603840598027019e03745ac86e31115033e01380ce8083018c0418037004e01042be82b501c2041c08280d316b2222a083c083015a02cc4bb40418212020c05680b300c625dc0138041020b031c37180de808304340208cf3026a116c083810501c208e2086c40b1085034e23080d307fe210a069ccf301a320f44444063810602b40598109004e02fc0aa806101a607cc031810c8167089c04740ad815a0384084814d010602cc06880370ba207640cb819c81a3020c2d4809d015a038406881bf084d0376063888916b222b2059c0ad01c204240a680830b52055405980dd013a13d422f88651085037606e83d710850376758819c816704240a680830b521b5c03080b301a6222a056c109029a020c01b82b703b2037403080ac81bb020c01b8afb01b90426041803701b7149449b4083859e020c20f86fe810705340f38517010612643f68f170b7e0d1422d820303aa15f406d810a8107079c0a68499004e07f414c851709e63c5c0ec810f02aa056c349820703aa0a040b9816b037a0aec15b80e1046a0414084812105ae020c0dd84ef1ebe14d20dec5c10aaa34da0dcc55b0955003e140826d04de06f40a08175037206742ae8641062a0c2400741d58ab609a42ab82028353142c50541958782))) (q (q (ReplayFast.packedGroup 6 0x1014447404d800200440018573052d012e008800100d6222c0248b870ec50126000801107fa105c06840418022224201fd0491179002e188800a806f09e40f582b2804f0e940134033801a103481d4031864e101473a402d800200b4018841300663b3426e80370002104c22990451fae035c178859b065a052c2cf4033808200fc0198080808f0004209845b08c6009c7cb4041806e00fe40681a5033600ce018802d0066145c01f40338b1a00cc01fc079102900ce0008f6506aa16fa018c811006200fc0208099002200ca020c129000100fe000812910a2212c00083df008500ce2028485104d00c6008803100d61d52018c811013200da016c02d006200cc01f882d161a22ea01fc811007e0ee40358756807f101c4084033806200cc01ac573000100ce000844d082600cc06c86d10ade15d403a85a0806700b40188033045e00040088031089a104c01a849301ae2ae44eb802d00660ebc5a182cf07660eac01f809b102a07ec40280e70236340468c84ed1a4500fe008808f04c215342828ee0806b0004018802d0066120c1624033802200042268413091a035c0258f9711ca01d42714031800200c401681a700660edc79f845b006a2c345798836806b20cc1dd8868806700b440b8f1d102500c60008417170e02ac4088407101900b600083df00023b8c016402f8d360002016c0010b22288c40880ab080e00da010c8b3060222ba00ac06b0ecd00460008021006a02841fe802d026200c44568cfb0042004401a803f006222b400a802f12de260c7e684110576158c3f1403180660002016c02d062201040188021002200fc75f8015009200ba016c0111d7e00fc0108015005e00b40238049930610443f1404780620102016c02d000101061448000807f00040bd8011800201ac17d876d007601ac0108010802b00045858ee3010200c4000806b1616008417d8014807b162c2c688ba807701ac3b4403780d61d6a01ac2fb000100be000802f02f6000c0358752805f000400182fb102200bc018c001078202841fe81b2805f0004001802101420ff4428883d1089009e1d080228043085c00040158f1631d445640038006005200dc8bb08c22332001c0210005001e198833317fd000e00080270006288c20c801b059601ac2b580bf000e15cc04e83190efa38c45fb8339068238ac1d18e2e805301ac1568768804f001c7f040218036000c0c3401b802a00044729045003609c42d48003000e02bc0108015004e346c62c8fa100ea07fc7ff40278002001c0ac4015817e0052010c0b7017e006c1388ed50b52000c00380fd063206240b0401b800216640008a23082e0056035800704fa05dc07540118dc61d9a006c0010b4600040088ee50ade0fbc00640118002004405080150b3601ac05f8229033206dc1ec846311fa109c15d876101c20ad41348a2d0edd00560008f9f0023000405f8455014208a422684530b66137426d8ee507a210742b8856d0b0e008400a83a9065a0ec427d801b029200440fa830f026e01b403b869708de256a010c00101420b3a00ac0011dca15b422684dd08a60f4426d80bf0452005452580111176144c37c401580020284183830f1816035c0e68887002701ec1988820802308a42d983c7094e292c27d85590062126a006c6d107e2092478c800d0002168c00881e5039607347e2400d84921b440068051002300040508fb2801f3b94000400d8002315c2268013002206ac00a80a1005e00ec01a800d1f8a0e8c196800f0b36136c13340179cee3a3419c8c2a801f00042d085910179003601e803b006a302c7e283d10a8e060a004c6b10003000400481bf00521fb40d783d9016500260108001002e0034004806300ce043c49f8027061e005c1dc80848013043c08f8009001a02e40108017000200dc49f830f161a299c25384ad03c605342a981ad00820af42e18059001d0026087804d000e008400b803f0012010411081e2808300a40108c4509b2028c16583a91c7900fe0008017001a0744039830f161a299c1b981e3029a0d14284805e8013008400b80e30299000600680210002018c0878155002e06741878a7d022900060878155002e008400680010012073c020811f082a3cd403f814e806f00840a2401780420184006803f00c600dc003865902d23fe4773803b003a005c4fd814c806f008401b8027008e0024202886a808f018401b8021008e009c0e7800d004200fc031803700c200a40968135111603242308a8d0e45011e01b80610042204407681570132067a01fc07104fa008401f803780c200340108047006e0124038805500460ea4020405580420184023803701460632024c0610042011c01b83af0083010408f4047821e045403087ed02aa0d1c0b8800d00920534006802100121054229807f08c621b44e1850b079e08341d58f6c807f00244bb80a31f9900a603880290042019c051827d000200247e68976805300340878021064a010408f8063022a05543918021021e00341928041023e018c08a800902aa05c401f807f009225dc7e6872d047a073c023855b04de09b42558145078a0bac01482c100ba03ca024c4150da20c1c0dc8280807f0034010810f0012118c1ec83250082047c03181150fda073c0a28171008e109c2e184250b7e049c16a82bf05da082478f820f09da) (ReplayFast.packedGroup 6 0x4402f88bf002e008403f8821039a320a00bc017000a1ea200bc0750022002c00d800500da01fc1e880170066411417888bf074a320c044804f01620b5c16a801d13c60e9c01181cd03c200dc021401791ae03ec459401180ea00fa005c3b7000a01b403a801100161244249800f075e00342b8807f00f2018a005c017004e2344056800b005e2fea005c33b001500be01882d71ab200cc0554027802e0edc1e088bf064e1014230802f00fe009c16b803e805f35641d78d6c804f00ac1d7846e80230edc002806d00ea035400880ad002f23341e088d68023069403a806d060e0edc00280d5081a002c6ac80111906045c73f40119c3a0b6c0088e81076639f42398030802338741db85e700aa014c03f8e38801702a4025400780a20162002c06d00ea001c0248011060e00142958381004d00160088307000e012403f800500da01d400b83a107460f440e380390016054c0178071066238fa01cc3d108ae0e840e3850709f62b841c38045094a01a2017c00b02a601c472740178022001c024807f000a01b403a801b0676009c00b83a906b201f2013c005002201b418884fe8033393c16a8e26802f0c1c7038eb70a0e01c40058e4e8023001c024800500ea01fc03680030022009c1db80a307720f04452801707520ec41d7885d12aa008c6d68a6511ce068c00c4017800e012403a802700da001405183b90782229422b83b7002201fc09880170a560eb41d983810a0e21745078039048a1c9412140178a3e0ed44aa831905ea0a7c11b845f002d009e0088007026201b423e80a28023001403a806d0042012a003c003000a090406b800f0ae215bc03f806d0286028460580ef074a121c1d0801100ae027c0334005800a035c0034005a08a01fc002806d006601d419b83330036012c1d28327011202bc46b4007a08a00140368007171e0cd4198801b00960e941f98b90800f411403f800500da00cc03a802700360e94017804b117e02bc003402f87ee1342013c07f000a01b40198075076e0cd40568c0b0122235c020836f07820f0c15f80b9119a04940398ba2800b01b4019800d00ea023401383b706760d04025807f208a02a40178143058e15bc2b583f118ae0dbc06b807301222e2460f811b047a04941e183bd010e024c452813317da0014037402780360e9c03a83a500da00cc03f9045004e022471f88bb0a3222fa013d0450036009c1d3805f00ea0e94046806d006602bc45f803f080a118c46882d5057a3a1427c83c90172220c8248023039205f446d40af8036009c036853705aa010402c846315e50236036803300fe38e4046801b074a0e9c73e85bd1d010236036803301720edc8228cdd00fe38e402482c71d0208f406b80b1183201cc04681251a2502b61978327009502ae1e0827a81531014051ca4b1199012e52588ba8043100401040438096010a04dc06b0135028600187a5065901f6295832f0676002c740407398b22d0c0624063802200aa021c16f00e601f40b685f08013002402180631f41026e3b983c10131005e00b809b18360cd4618409b8682189a038c31100e10046008815e80030364000409980220a5a04bc2c500010256008818e8117288c00040858022099a041c01104250206008876080ff0044167407d8022360203cc011022501de347800080eb2e1c0004073802221fa038c011043101b61b3800080cf004468d40658dba0002031c59b0001018620c800080bf168c000405d89ba000202dc0110ec50166008888a80ab004435f404b80220b2a024c0110291010e26d8000807f004444a40318022223a012c4170001008e008826480370004025806b0036008c457821d1451008e000804b0006006c40580251e3a22cc24a84110f69006e0008025009204a41ef8031004615b45118e5d003500c600084170b720c1c018840f1eca3aac46a85090f7900c652588d68047000401283df007a105c0068129009200c401f83dd07e20e140218f3f0046006c0e9827509f5010e22d827f0b8616fc16a904900b100fe0008417001a00fc511856f063900fe0008417004a020c1ef8033083a074c0128e8d1cee0ce41988c2b1f863982018c001004a105c1ef80330252016c00d8055083a074c7468e771eea101402188be80370004012841707be00cc094804900ba00fc00d840f006100fe000802507be04a4295841700663a3473b8e951eea101401f405d807a116c2df9049007e101c467405b8002105c006832b1445016629b88da80ab08cc13f80a8804b004400080490006012c00a8417001a015414b8493019a3cfc1d7803b14461644035876f064e336c02c805b1c360b54012405b80020044001804b002a105c0068055052e124c79f83af0076288c2c8806b0ede0c9c1a583b31c6e39ec3b085190a3a1dcc3b880db04c1016603581791ce9015600080110092012c00a803b0172105c23684051f9a0b5c0a48d64805b00b43764031917e00c4468404b809601ac63a80ea809731d4025803b00023c7445d836707fa1c82025c06b18ea1da40008c7504aa125432587b68093004402580491115012e0008f2d0022012c44580551cea0c9c448405580220ec41d78e911d1a0b3c7c2404b80020044001804b0b220d9c5118297080a222a025c0010022222c20088890096014479f845b112a2bcc44840518022)) (q (ReplayFast.packedGroup 4 0x120c04b400d8076002c19383a30132101423083a51cf90006004801b000e0014001806b00761d1400583270002026c04c840507720614008850b0106368c0b887528003000c002803b00160c9c03580070e8a006c02f808b00ee15ac0068341080200540198001005a3bf40c28171177d003603b800b064e1d142718185092e02740088a15002a00cc01681711b45002e035876e800f001401d806b001201fc003800b010a04642958165001a1014026400d80d6001400c805a8017001c03f800500d6023c007800d0ae200542f2831114ce1dc2003c07f000a00ec03580090102001c042805f0a8e002c019840d002a10041888e308017024477e802a800f01ac002808100fe00ec00383a707620ecc1d6801b01120294053823908c6392c19a8e3a800f01ac0028081001200f4005850d0a9a0f34003400b80d60014040807f006a002a008c06b0ec9002e00180050076026404d840508c2006c1d28e4a800f000c002803b1f960262002c01300da0104005801b000a004c02c83a300220c9c28c83a7000e3a02002c005002601b4020400580260164008800515e6005e22d8463044e1232009c07f0016006c1d2800b0036001403683a3002e01ec4108013208a012c1fb83f3198632ba00bc017039a017a00bc00519050046002806d00ea) (q (ReplayFast.packedGroup 2 0x9400083fd002a20f401d400380c2000600080090746001c00280030076002c193800d00be022c2b7800f202201940358745007600442008015208a07b47ae84eb008e322410281851b49004603580951bb638741168e7d002e118c232848700ae007c1bf80a5190e3c9410280291ee6368a007c001000a) (ReplayFast.packedGroup 1 0x7e40018007000a22b4004805d00020ff445486f5027e142c44c4009800e000c456800107fa22a424288b2800f009400040058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30381 : (runProg 6 (evenMask 217) (s30381,get4 s30381 0) p30381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h74 h76 h91 h94 h100 h103 h107 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30381 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z6022 u52 52),Z1079,Z1079⟩,⟨(R u36 Z2244 36),Z6853,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3441,Z7672,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5427 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),Z6328,(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154)⟩,⟨Z2485,(R Z7014 u52 52),Z2485,Z2485⟩,⟨Z4111,Z7829,Z4111,Z4111⟩⟩,⟨⟨Z652,Z5564,Z652,Z652⟩,⟨(R u65 Z1703 65),Z6570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2770,Z7339,Z2770,Z2770⟩,Z4942⟩,⟨⟨Z904,Z5779,Z904,Z904⟩,⟨Z1955,Z6749,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7508,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z5144⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5345,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),Z6074,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2310,Z6869,Z2310,Z2310⟩,⟨Z3501,Z7723,Z3501,Z3501⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5459 u27 27) u91 91),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1464,Z6382,Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z7179,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R Z4335 u27 27) u91 91) u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5617 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u114 114),(R Z6622 u52 52),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2848 u39 39),(R Z7393 u52 52),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4983⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z5811 u107 107),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6774,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R Z3121 u92 92),Z7547,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z5193 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5377,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,Z6210,Z1193,Z1193⟩,⟨Z2346,Z6918,Z2346,Z2346⟩,⟨Z3582,(R Z7785 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z5479 u27 27) u91 91) u107 107),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u63 Z1563 63),Z6434,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2649,Z7232,Z2649,Z2649⟩,Z4459⟩,⟨⟨(R u76 Z796 76),Z5710,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1836 36),Z6662,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2916,Z7454,Z2916,Z2916⟩,Z5052⟩,⟨⟨Z1002,Z5864,Z1002,Z1002⟩,⟨(R u36 Z2047 36),Z6800,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7584,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,(R (R Z5219 u27 27) u91 91)⟩⟩,⟨⟨⟨Z268,Z5399,Z268,Z268⟩,⟨(R (R Z1229 u72 72) u87 87),Z6270,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R u63 Z2407 63),Z6966,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3756,Z7809,Z3756,Z3756⟩⟩,⟨⟨Z599,(R Z5512 u107 107),Z599,Z599⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6488 u52 52),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2714 u114 114),Z7278,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4643⟩,⟨⟨(R u65 Z851 65),Z5745,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1908 103),(R Z6704 u52 52),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u121 Z2949 121),Z7476,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z5088 u27 27) u91 91)⟩,⟨⟨Z1044,Z5986,Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z6823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7619,Z3373,Z3373⟩,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5316 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6036,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2250 36),Z6857,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3447,(R Z7676 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5433 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1407 28),Z6340,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2498,Z7019,Z2498,Z2498⟩,⟨Z4211,Z7834,Z4211,Z4211⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5578,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1717,Z6580,Z1717,Z1717⟩,⟨(R u126 Z2807 126),Z7366,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R Z914 u114 114),Z5784,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1962,Z6757,Z1962,Z1962⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7531,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z5155⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),Z6084,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6874,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R Z7730 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6394 u52 52),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),Z7191,(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4359 u27 27) u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z5623 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u39 39),Z6632,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2863 103),Z7405,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z5008⟩,⟨⟨(R u28 Z972 28),Z5819,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6780,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7552,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z5200⟩⟩,⟨⟨⟨Z141,(R Z5382 u107 107),Z141,Z141⟩,⟨Z1198,Z6218,Z1198,Z1198⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,Z7790,Z3609,Z3609⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5485 u27 27) u91 91),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z6448,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2659,Z7244,Z2659,Z2659⟩,Z4535⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5715,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1879,Z6674,Z1879,Z1879⟩,⟨(R Z2925 u128 128),Z7458,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z5064 u107 107)⟩,⟨⟨Z1009,Z5956,Z1009,Z1009⟩,⟨(R u103 Z2058 103),Z6806,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩,Z5227⟩⟩,⟨⟨⟨Z291,Z5409,Z291,Z291⟩,⟨Z1235,(R Z6288 u52 52),Z1235,Z1235⟩,⟨(R u103 Z2429 103),Z6977,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3825,Z7814,Z3825,Z3825⟩⟩,⟨⟨Z615,Z5518,Z615,Z615⟩,⟨Z1659,Z6502,Z1659,Z1659⟩,⟨Z2719,Z7286,Z2719,Z2719⟩,Z4703⟩,⟨⟨Z864,(R Z5754 u107 107),Z864,Z864⟩,⟨Z1924,Z6714,Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z7481 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z5093 u27 27) u91 91) u107 107)⟩,⟨⟨Z1049,Z5998,Z1049,Z1049⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6828,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3382,Z7623,Z3382,Z3382⟩,(R Z5278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5320 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z6046,Z1103,Z1103⟩,⟨(R u36 Z2259 36),(R Z6861 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5438 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z6356,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R Z2505 u128 128),(R Z7025 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z4255 u27 27) u91 91),Z7845,(R (R Z4255 u27 27) u91 91),(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨(R u74 Z683 74),Z5601,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u50 (R u36 Z1726 36) 50),(R Z6596 u52 52),(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R Z2821 u114 114),Z7378,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4958 u27 27) u91 91)⟩,⟨⟨Z940,(R Z5793 u107 107),Z940,Z940⟩,⟨Z1968,Z6761,Z1968,Z1968⟩,⟨(R u121 Z3046 121),Z7536,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5366,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),Z6100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2326,Z6878,Z2326,Z2326⟩,⟨Z3524,Z7772,Z3524,Z3524⟩⟩,⟨⟨(R u76 (R u74 Z470 74) 76),(R (R Z5469 u27 27) u91 91),(R u76 (R u74 Z470 74) 76),(R u76 (R u74 Z470 74) 76)⟩,⟨Z1490,Z6416,Z1490,Z1490⟩,⟨Z2632,Z7208,Z2632,Z2632⟩,Z4405⟩,⟨⟨Z758,Z5629,Z758,Z758⟩,⟨(R u36 Z1820 36),Z6642,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7417,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R Z5025 u107 107)⟩,⟨⟨(R u28 Z978 28),Z5829,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6787,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u126 Z3205 126),Z7561,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z5209 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5387 u107 107),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1204,Z6236,Z1204,Z1204⟩,⟨(R u126 Z2390 126),Z6941,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,(R Z7794 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z5491 u27 27) u91 91),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6466,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2663,Z7259,Z2663,Z2663⟩,Z4571⟩,⟨⟨(R u1 Z823 1),(R Z5723 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u39 39),(R Z6684 u52 52),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2930 u128 128),Z7465,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z5071⟩,⟨⟨(R Z1018 u92 92),Z5970,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6812,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3326,Z7606,Z3326,Z3326⟩,(R Z5259 u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5415,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),Z6300,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2461,Z6988,Z2461,Z2461⟩,⟨(R (R Z4063 u27 27) u91 91),Z7818,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z631,Z5547,Z631,Z631⟩,⟨(R u1 Z1678 1),Z6514,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7298,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4917⟩,⟨⟨(R u50 Z882 50),(R Z5759 u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1937,Z6723,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z7487,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z5098 u27 27) u91 91)⟩,⟨⟨Z1067,Z6006,Z1067,Z1067⟩,⟨Z2183,Z6834,Z2183,Z2183⟩,⟨Z3388,(R Z7632 u52 52),Z3388,Z3388⟩,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5325 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6060,Z1114,Z1114⟩,⟨(R u76 Z2287 76),Z6865,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3489,(R Z7710 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5454 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z7032 u52 52),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z4299,(R Z7849 u52 52),Z4299,Z4299⟩⟩,⟨⟨(R u74 Z696 74),Z5609,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6606,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2830 63),Z7384,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4966⟩,⟨⟨Z947,(R Z5799 u107 107),Z947,Z947⟩,⟨Z1973,Z6766,Z1973,Z1973⟩,⟨Z3105,Z7543,Z3105,Z3105⟩,Z5183⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5371,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z6190,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,(R Z6883 u52 52),Z2339,Z2339⟩,⟨Z3547,Z7778,Z3547,Z3547⟩⟩,⟨⟨(R u76 (R u74 Z479 74) 76),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u76 (R u74 Z479 74) 76),(R u76 (R u74 Z479 74) 76)⟩,⟨(R Z1498 u94 94),Z6426,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2644,Z7221,Z2644,Z2644⟩,(R Z4435 u107 107)⟩,⟨⟨(R Z780 u12 12),Z5644,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1827 36),Z6650,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2908,Z7437,Z2908,Z2908⟩,Z5040⟩,⟨⟨(R u28 Z987 28),Z5844,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z2041 36),Z6793,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z3229 63),(R Z7576 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R (R Z5214 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5393,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1219,Z6252,Z1219,Z1219⟩,⟨Z2396,Z6955,Z2396,Z2396⟩,⟨Z3663,Z7800,Z3663,Z3663⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R (R Z5501 u27 27) u91 91),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1614,Z6474,Z1614,Z1614⟩,⟨Z2699,Z7267,Z2699,Z2699⟩,(R Z4607 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5734,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1900 103),Z6692,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u57 Z2945 57),Z7470,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z5078⟩,⟨⟨Z1023,Z5978,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6816 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7613,Z3353,Z3353⟩,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z6316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7005,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4083,(R Z7825 u52 52),Z4083,Z4083⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5559,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),(R Z6526 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,Z7324,Z2761,Z2761⟩,Z4933⟩,⟨⟨Z892,Z5766,Z892,Z892⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6727,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),Z7495,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5111⟩,⟨⟨(R Z1074 u69 69),Z6014,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,⟨Z3425,Z7656,Z3425,Z3425⟩,Z5296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5310,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z6024 u52 52),Z1082,Z1082⟩,⟨Z2245,(R Z6854 u52 52),Z2245,Z2245⟩,⟨Z3443,Z7673,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5428 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u74 Z1322 74),Z6330,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2489,Z7016,Z2489,Z2489⟩,⟨Z4115,(R Z7830 u52 52),Z4115,Z4115⟩⟩,⟨⟨Z654,Z5568,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6572,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2771,Z7347,Z2771,Z2771⟩,Z4944⟩,⟨⟨Z907,Z5780,Z907,Z907⟩,⟨Z1957,Z6750,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7509,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5146⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5347,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),Z6076,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2313,Z6870,Z2313,Z2313⟩,⟨Z3503,Z7727,Z3503,Z3503⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5460 u27 27) u91 91),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6384,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),Z7181,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4339 u27 27) u91 91)⟩,⟨⟨(R u7 Z714 7),(R Z5618 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6624 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2852,Z7394,Z2852,Z2852⟩,Z4986⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5812 u107 107),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6775,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7548,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z5195⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,Z6212,Z1194,Z1194⟩,⟨Z2347,Z6919,Z2347,Z2347⟩,⟨Z3583,Z7787,Z3583,Z3583⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5481 u27 27) u91 91),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u63 Z1568 63),Z6440,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2655,Z7239,Z2655,Z2655⟩,Z4461⟩,⟨⟨(R u76 Z797 76),Z5712,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u36 Z1844 36) u52 52) u164 164),Z6664,(R (R (R u36 Z1844 36) u52 52) u164 164),(R (R (R u36 Z1844 36) u52 52) u164 164)⟩,⟨Z2917,Z7455,Z2917,Z2917⟩,Z5054⟩,⟨⟨Z1003,Z5866,Z1003,Z1003⟩,⟨(R u36 Z2049 36),Z6801,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7586 u52 52),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,(R (R Z5220 u27 27) u91 91)⟩⟩,⟨⟨⟨Z269,Z5400,Z269,Z269⟩,⟨(R (R Z1231 u72 72) u87 87),Z6272,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u63 Z2413 63),(R Z6969 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3757,(R Z7810 u52 52),Z3757,Z3757⟩⟩,⟨⟨Z605,Z5513,Z605,Z605⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6492,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7279,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4655⟩,⟨⟨(R u65 Z853 65),Z5748,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 Z1909 103),Z6708,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u121 Z2950 121),(R Z7477 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z5089 u27 27) u91 91)⟩,⟨⟨Z1046,Z5988,Z1046,Z1046⟩,⟨(R Z2131 u107 107),Z6824,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,Z7620,Z3375,Z3375⟩,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5317 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6040,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2253 36),Z6858,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3469,Z7677,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1409 28),(R Z6342 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2501 u128 128),(R Z7020 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z4235,(R Z7835 u52 52),Z4235,Z4235⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5581,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u50 Z1720 50),Z6584,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u126 Z2812 126),(R Z7368 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4955 u27 27) u91 91)⟩,⟨⟨(R Z915 u114 114),Z5786,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1963,Z6758,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7533,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5363,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),Z6086,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6875,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3519,Z7769,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5465 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z6400,Z1484,Z1484⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z7193,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,(R (R Z4361 u27 27) u91 91)⟩,⟨⟨(R u7 Z722 7),Z5625,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u103 Z1803 103),Z6634,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7406,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z5010⟩,⟨⟨Z973,Z5820,Z973,Z973⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6781,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u126 Z3197 126),Z7554,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z5201⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5383 u107 107),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1200,Z6224,Z1200,Z1200⟩,⟨(R u126 Z2384 126),Z6934,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,Z7791,Z3610,Z3610⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R Z5486 u27 27) u91 91),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6452,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2660,Z7245,Z2660,Z2660⟩,Z4539⟩,⟨⟨Z811,(R Z5717 u107 107),Z811,Z811⟩,⟨Z1888,Z6678,Z1888,Z1888⟩,⟨(R Z2926 u128 128),(R Z7459 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z5065⟩,⟨⟨Z1012,Z5962,Z1012,Z1012⟩,⟨(R u103 Z2059 103),Z6807,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z3319,Z7601,Z3319,Z3319⟩,Z5239⟩⟩,⟨⟨⟨Z292,Z5410,Z292,Z292⟩,⟨(R u57 Z1242 57),Z6292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6978,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3854,(R Z7815 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z620,Z5534,Z620,Z620⟩,⟨(R u1 Z1663 1),Z6506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,(R Z7288 u52 52),Z2731,Z2731⟩,Z4711⟩,⟨⟨(R u50 Z873 50),(R Z5756 u107 107),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1925,Z6715,Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z7482,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z5094 u27 27) u91 91)⟩,⟨⟨Z1054,Z6000,Z1054,Z1054⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6831,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7625 u52 52),Z3384,Z3384⟩,(R Z5280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5322 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z6048,Z1105,Z1105⟩,⟨Z2280,Z6862,Z2280,Z2280⟩,⟨Z3473,Z7705,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5439 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z6358,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R Z2506 u128 128),Z7026,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z4271,(R Z7846 u52 52),Z4271,Z4271⟩⟩,⟨⟨(R u74 Z685 74),Z5604,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u50 Z1729 50),Z6600,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2825,Z7379,Z2825,Z2825⟩,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R Z941 u27 27),(R Z5794 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1969,(R Z6762 u52 52),Z1969,Z1969⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7537 u52 52),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,Z5168⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5368,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z6172,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2328,(R Z6879 u52 52),Z2328,Z2328⟩,⟨Z3525,(R Z7774 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z5470 u27 27) u91 91),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1495 u94 94),Z6418,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7209,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4407⟩,⟨⟨Z772,Z5634,Z772,Z772⟩,⟨(R u36 Z1822 36),Z6644,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7418,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z5027 u107 107)⟩,⟨⟨(R u28 Z981 28),Z5832,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6788,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u126 Z3207 126),(R Z7562 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z5211 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5388 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1205,Z6240,Z1205,Z1205⟩,⟨(R u126 Z2391 126),Z6943,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,(R Z7796 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5492 u27 27) u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1606,Z6468,Z1606,Z1606⟩,⟨Z2664,Z7261,Z2664,Z2664⟩,Z4573⟩,⟨⟨(R u1 Z828 1),Z5728,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1897 u39 39),Z6686,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z2939 57),(R Z7466 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z5073 u27 27) u91 91)⟩,⟨⟨(R Z1020 u92 92),Z5972,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,⟨Z3328,Z7607,Z3328,Z3328⟩,Z5263⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5418 u27 27) u91 91),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),Z6304,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2463,Z7001,Z2463,Z2463⟩,⟨Z4067,(R Z7821 u52 52),Z4067,Z4067⟩⟩,⟨⟨Z632,Z5549,Z632,Z632⟩,⟨(R u65 Z1689 65),Z6516,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7301,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4919⟩,⟨⟨(R u50 Z884 50),Z5761,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6724,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z7488 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z5099 u27 27) u91 91)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6008,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2194,Z6835,Z2194,Z2194⟩,⟨Z3390,Z7637,Z3390,Z3390⟩,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5336,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z6066,Z1115,Z1115⟩,⟨(R (R Z2289 u100 100) u107 107),Z6866,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3495,Z7713,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5455 u27 27) u91 91) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,Z6374,Z1458,Z1458⟩,⟨(R u57 Z2518 57),(R Z7036 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4303,(R Z7852 u52 52),Z4303,Z4303⟩⟩,⟨⟨(R Z702 u94 94),Z5610,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1760 u100 100),Z6610,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2834 63),(R Z7386 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4968⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z5800 u107 107),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1974,Z6771,Z1974,Z1974⟩,⟨(R Z3118 u128 128),(R Z7544 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z5184⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5373 u107 107),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1148 7),Z6200,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,Z6910,Z2342,Z2342⟩,⟨Z3548,Z7779,Z3548,Z3548⟩⟩,⟨⟨(R u76 (R u74 Z480 74) 76),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u76 (R u74 Z480 74) 76),(R u76 (R u74 Z480 74) 76)⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,⟨Z2645,Z7222,Z2645,Z2645⟩,Z4439⟩,⟨⟨(R Z781 u12 12),Z5647,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1829 36),Z6652,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2910,Z7440,Z2910,Z2910⟩,Z5047⟩,⟨⟨Z997,Z5847,Z997,Z997⟩,⟨(R u36 Z2042 36),Z6795,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3230 63),Z7580,(R u63 Z3230 63),(R u63 Z3230 63)⟩,(R (R Z5215 u27 27) u91 91)⟩⟩,⟨⟨⟨Z247,Z5394,Z247,Z247⟩,⟨Z1221,Z6260,Z1221,Z1221⟩,⟨Z2401,Z6956,Z2401,Z2401⟩,⟨Z3665,(R Z7801 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z5503 u27 27) u91 91),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R u28 Z1623 28),Z6476,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2701,Z7273,Z2701,Z2701⟩,Z4623⟩,⟨⟨(R u65 Z845 65),Z5735,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R Z6694 u52 52),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z7472 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z5079 u107 107)⟩,⟨⟨Z1025,Z5980,Z1025,Z1025⟩,⟨(R u121 Z2115 121),Z6817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,Z7614,Z3355,Z3355⟩,Z5269⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5423 u27 27) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1282 u91 91),Z6318,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7007 u52 52),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4087 u107 107),Z7826,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5561,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R Z6528 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2766,Z7326,Z2766,Z2766⟩,Z4935⟩,⟨⟨Z895,Z5770,Z895,Z895⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6729 u52 52),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z7498,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5123⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6016,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2210 u171 171),Z6850,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3427,Z7661,Z3427,Z3427⟩,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5313 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,Z6026,Z1088,Z1088⟩,⟨(R u36 Z2247 36),Z6855,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3445,Z7674,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5429 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6332,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2491,Z7017,Z2491,Z2491⟩,⟨(R (R Z4131 u27 27) u91 91),Z7831,(R (R Z4131 u27 27) u91 91),(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5570,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1706,Z6576,Z1706,Z1706⟩,⟨(R u126 Z2800 126),Z7362,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4948⟩,⟨⟨(R Z912 u114 114),Z5781,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1959,Z6751,Z1959,Z1959⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7516,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z5149⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5348,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),Z6080,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6871,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7728 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5461 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6386,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z5621 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6626,Z1765,Z1765⟩,⟨(R u103 Z2854 103),Z7403,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4987⟩,⟨⟨Z970,(R Z5814 u107 107),Z970,Z970⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z6777 u52 52),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7549,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z5197⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5379,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1195,Z6214,Z1195,Z1195⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3585,Z7788,Z3585,Z3585⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5483 u27 27) u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1569 63),(R Z6442 u52 52),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2656,Z7241,Z2656,Z2656⟩,Z4515⟩,⟨⟨Z800,Z5713,Z800,Z800⟩,⟨Z1871,(R Z6666 u52 52),Z1871,Z1871⟩,⟨Z2920,Z7456,Z2920,Z2920⟩,(R (R Z5058 u27 27) u91 91)⟩,⟨⟨Z1006,Z5869,Z1006,Z1006⟩,⟨Z2050,Z6803,Z2050,Z2050⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7597,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,Z5222⟩⟩,⟨⟨⟨Z270,Z5401,Z270,Z270⟩,⟨(R (R Z1232 u72 72) u87 87),Z6276,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u63 Z2420 63),Z6974,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3823,Z7812,Z3823,Z3823⟩⟩,⟨⟨Z606,Z5516,Z606,Z606⟩,⟨(R (R Z1656 u94 94) u128 128),Z6498,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7283,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4659⟩,⟨⟨(R u65 Z854 65),Z5750,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R Z6710 u52 52),Z1914,Z1914⟩,⟨(R u121 Z2951 121),Z7479,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z5091 u27 27) u91 91)⟩,⟨⟨Z1047,Z5994,Z1047,Z1047⟩,⟨Z2136,Z6825,Z2136,Z2136⟩,⟨Z3378,(R Z7621 u52 52),Z3378,Z3378⟩,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6042,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2254,Z6859,Z2254,Z2254⟩,⟨Z3470,(R Z7683 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5435 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1412 28),Z6348,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2503 u128 128),Z7022,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z4239,Z7843,Z4239,Z4239⟩⟩,⟨⟨(R u74 Z679 74),Z5582,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u36 Z1723 36),Z6592,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2813 126),Z7371,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4956 u27 27) u91 91)⟩,⟨⟨(R Z916 u114 114),(R Z5791 u107 107),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1965,Z6759,Z1965,Z1965⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7534,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z5160 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5364 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z6092,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6876 u52 52),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3521,Z7770,Z3521,Z3521⟩⟩,⟨⟨(R u76 (R u74 Z467 74) 76),(R (R Z5466 u27 27) u91 91),(R u76 (R u74 Z467 74) 76),(R u76 (R u74 Z467 74) 76)⟩,⟨Z1485,Z6404,Z1485,Z1485⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z7196,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨(R u7 Z723 7),Z5627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6636,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2878,Z7415,Z2878,Z2878⟩,Z5017⟩,⟨⟨(R u28 Z975 28),Z5821,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6785,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u126 Z3198 126),Z7558,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z5204⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5385 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1201,(R Z6226 u52 52),Z1201,Z1201⟩,⟨(R u126 Z2386 126),Z6939,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7792 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R (R Z5489 u27 27) u91 91),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6460,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2661,Z7257,Z2661,Z2661⟩,(R Z4555 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5718 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u39 39),Z6680,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2928 u128 128),Z7461,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z5068⟩,⟨⟨Z1015,Z5964,Z1015,Z1015⟩,⟨(R u103 Z2064 103),Z6810,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z3321,(R Z7603 u52 52),Z3321,Z3321⟩,Z5245⟩⟩,⟨⟨⟨Z293,Z5412,Z293,Z293⟩,⟨(R u57 Z1244 57),Z6294,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,(R Z6980 u52 52),Z2454,Z2454⟩,⟨Z3866,Z7816,Z3866,Z3866⟩⟩,⟨⟨Z623,Z5538,Z623,Z623⟩,⟨(R u1 Z1672 1),Z6508,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7292 u52 52),Z2735,Z2735⟩,Z4905⟩,⟨⟨(R u50 Z877 50),(R Z5757 u107 107),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1928,Z6716,Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7483,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z5095 u27 27) u91 91)⟩,⟨⟨Z1056,Z6002,Z1056,Z1056⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6832,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7628 u52 52),Z3385,Z3385⟩,(R Z5281 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5323 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z6052,Z1108,Z1108⟩,⟨(R u76 Z2281 76),Z6863,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3475,Z7707,Z3475,Z3475⟩⟩,⟨⟨Z387,(R (R Z5440 u27 27) u91 91),Z387,Z387⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z6366,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2507,Z7027,Z2507,Z2507⟩,⟨(R Z4279 u107 107),Z7847,(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩,⟨⟨(R u74 Z689 74),Z5606,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1730,Z6602,Z1730,Z1730⟩,⟨Z2826,(R Z7381 u52 52),Z2826,Z2826⟩,(R (R Z4962 u27 27) u91 91)⟩,⟨⟨(R Z942 u27 27),(R Z5797 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1971,Z6763,Z1971,Z1971⟩,⟨Z3071,Z7539,Z3071,Z3071⟩,Z5174⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5369,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1143 7),Z6178,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2330,Z6880,Z2330,Z2330⟩,⟨Z3545,Z7775,Z3545,Z3545⟩⟩,⟨⟨(R u76 (R u74 Z477 74) 76),(R (R Z5471 u27 27) u91 91),(R u76 (R u74 Z477 74) 76),(R u76 (R u74 Z477 74) 76)⟩,⟨(R Z1496 u94 94),Z6422,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7210,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4427⟩,⟨⟨Z774,Z5636,Z774,Z774⟩,⟨(R u36 Z1823 36),(R Z6646 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7421 u52 52),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z5032⟩,⟨⟨Z982,Z5833,Z982,Z982⟩,⟨(R u103 Z2024 103),(R Z6791 u52 52),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7564 u52 52),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z5212 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5390,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,Z6244,Z1206,Z1206⟩,⟨(R u126 Z2393 126),Z6947,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,Z7798,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5499 u27 27) u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1611 28),Z6470,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2665,Z7262,Z2665,Z2665⟩,(R Z4595 u107 107)⟩,⟨⟨(R u1 Z830 1),Z5730,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u103 Z1898 103),Z6688,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u57 Z2940 57),Z7468,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z5075⟩,⟨⟨(R Z1021 u92 92),Z5974,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2086 57),Z6814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩,Z5264⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5420 u27 27) u91 91),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1271 121),Z6306,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,⟨Z4071,Z7823,Z4071,Z4071⟩⟩,⟨⟨Z635,(R Z5552 u107 107),Z635,Z635⟩,⟨(R u65 Z1692 65),Z6518,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7302,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4922 u27 27) u91 91)⟩,⟨⟨Z885,Z5764,Z885,Z885⟩,⟨(R (R Z1946 u46 46) u166 166),Z6725,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u121 Z2959 121),Z7490,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z5100 u27 27) u91 91)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6010,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2196,(R Z6837 u52 52),Z2196,Z2196⟩,⟨Z3422,Z7639,Z3422,Z3422⟩,Z5293⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5343 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,Z6068,Z1118,Z1118⟩,⟨Z2295,(R Z6867 u52 52),Z2295,Z2295⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5456 u27 27) u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1459,Z6376,Z1459,Z1459⟩,⟨(R u121 Z2544 121),Z7173,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4315 u27 27) u91 91)⟩,⟨⟨(R u7 Z707 7),Z5613,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6614,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2836 63),Z7388,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4971⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5807 u107 107),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1975,Z6772,Z1975,Z1975⟩,⟨(R (R Z3119 u92 92) u128 128),Z7545,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z5187⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5374,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1149 7),Z6206,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2344,Z6911,Z2344,Z2344⟩,⟨Z3550,(R Z7780 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u76 (R u74 Z481 74) 76),(R (R (R Z5477 u27 27) u91 91) u107 107),(R u76 (R u74 Z481 74) 76),(R u76 (R u74 Z481 74) 76)⟩,⟨(R u63 Z1557 63),Z6430,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2646,Z7223,Z2646,Z2646⟩,Z4455⟩,⟨⟨(R Z783 u12 12),Z5648,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1831 36),Z6654,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2911,Z7441,Z2911,Z2911⟩,Z5049⟩,⟨⟨Z999,Z5848,Z999,Z999⟩,⟨(R u36 Z2043 36),Z6798,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3231 63),Z7581,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z5217 u27 27) u91 91)⟩⟩,⟨⟨⟨Z261,Z5395,Z261,Z261⟩,⟨Z1223,Z6266,Z1223,Z1223⟩,⟨Z2402,Z6963,Z2402,Z2402⟩,⟨Z3668,(R Z7806 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5504 u27 27) u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6478,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2710,Z7274,Z2710,Z2710⟩,Z4631⟩,⟨⟨(R u65 Z847 65),Z5736,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z6698,Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z7473,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z5084⟩,⟨⟨Z1032,Z5982,Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z7616 u52 52),Z3357,Z3357⟩,Z5270⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5424 u27 27) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,Z6324,Z1288,Z1288⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7011,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4095,Z7827,Z4095,Z4095⟩⟩,⟨⟨(R Z650 u69 69),Z5562,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),Z6530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2767,Z7327,Z2767,Z2767⟩,(R (R Z4937 u27 27) u91 91)⟩,⟨⟨Z901,Z5771,Z901,Z901⟩,⟨Z1952,Z6730,Z1952,Z1952⟩,⟨(R u121 Z2963 121),(R Z7499 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5138⟩,⟨⟨Z1076,Z6018,Z1076,Z1076⟩,⟨Z2242,Z6851,Z2242,Z2242⟩,⟨Z3428,(R Z7665 u52 52),Z3428,Z3428⟩,Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5314 u27 27) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1097 u30 30) u150 150),Z6028,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨Z2248,Z6856,Z2248,Z2248⟩,⟨Z3446,Z7675,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5432 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1405 28),Z6334,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2495,Z7018,Z2495,Z2495⟩,⟨(R (R Z4195 u27 27) u91 91),(R Z7832 u52 52),(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5577,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,⟨(R u126 Z2806 126),Z7364,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4950⟩,⟨⟨(R Z913 u114 114),Z5783,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1961,Z6756,Z1961,Z1961⟩,⟨Z3018,Z7518,Z3018,Z3018⟩,Z5152⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5349,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),Z6082,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6872 u52 52),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3506,Z7729,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5462 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6392,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z7189,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4355 u27 27) u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z5622 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),Z6628,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u103 Z2857 103),Z7404,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4989⟩,⟨⟨Z971,Z5818,Z971,Z971⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6779,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7550 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z5198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,Z6216,Z1197,Z1197⟩,⟨(R u126 Z2380 126),Z6924,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,(R Z7789 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5484 u27 27) u91 91),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1574 u27 27),(R Z6444 u52 52),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2658,Z7242,Z2658,Z2658⟩,Z4523⟩,⟨⟨(R u76 Z803 76),Z5714,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1876,Z6672,Z1876,Z1876⟩,⟨Z2923,Z7457,Z2923,Z2923⟩,Z5063⟩,⟨⟨Z1008,Z5954,Z1008,Z1008⟩,⟨(R Z2054 u39 39),(R Z6804 u52 52),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3317,Z7598,Z3317,Z3317⟩,Z5224⟩⟩,⟨⟨⟨Z290,Z5408,Z290,Z290⟩,⟨(R (R Z1233 u72 72) u87 87),Z6284,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R Z2423 u39 39),Z6976,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3824,(R Z7813 u52 52),Z3824,Z3824⟩⟩,⟨⟨Z609,Z5517,Z609,Z609⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6500,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7285 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4695⟩,⟨⟨(R u65 Z856 65),(R Z5753 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u69 69),(R Z6712 u52 52),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2952 121),Z7480,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z5092 u27 27) u91 91)⟩,⟨⟨Z1048,Z5996,Z1048,Z1048⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6827 u52 52),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3380,Z7622,Z3380,Z3380⟩,(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5319 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6044,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2256 36),Z6860,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3471,Z7698,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5436 u27 27) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z6352,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R Z2504 u128 128),Z7023,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z4243,(R Z7844 u52 52),Z4243,Z4243⟩⟩,⟨⟨Z680,Z5598,Z680,Z680⟩,⟨(R u50 (R u36 Z1724 36) 50),(R Z6594 u52 52),(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R u126 Z2818 126),(R Z7375 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4957 u27 27) u91 91) u107 107)⟩,⟨⟨(R Z938 u27 27),(R Z5792 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1966,Z6760,Z1966,Z1966⟩,⟨(R u57 Z3032 57),Z7535,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z5161 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5365,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1137 7),(R Z6094 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2325,Z6877,Z2325,Z2325⟩,⟨Z3522,Z7771,Z3522,Z3522⟩⟩,⟨⟨(R u76 (R u74 Z469 74) 76),(R (R Z5468 u27 27) u91 91),(R u76 (R u74 Z469 74) 76),(R u76 (R u74 Z469 74) 76)⟩,⟨Z1487,Z6408,Z1487,Z1487⟩,⟨Z2613,Z7199,Z2613,Z2613⟩,Z4393⟩,⟨⟨(R u7 Z725 7),Z5628,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1819 36),Z6638,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2888,Z7416,Z2888,Z2888⟩,Z5019⟩,⟨⟨Z976,Z5828,Z976,Z976⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6786,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 Z3204 126),(R Z7559 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z5206⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5386 u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1203,Z6232,Z1203,Z1203⟩,⟨(R u126 Z2388 126),Z6940,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z7793,Z3613,Z3613⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R Z5490 u27 27) u91 91),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6462,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2662,Z7258,Z2662,Z2662⟩,Z4559⟩,⟨⟨(R u1 Z817 1),(R Z5721 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u39 39),(R Z6682 u52 52),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2929 u128 128),Z7463,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z5069⟩,⟨⟨(R Z1017 u92 92),Z5968,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2070,Z6811,Z2070,Z2070⟩,⟨Z3322,Z7605,Z3322,Z3322⟩,Z5258⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5413,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1245 57),Z6296,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2459,Z6987,Z2459,Z2459⟩,⟨Z3868,(R Z7817 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z625,Z5546,Z625,Z625⟩,⟨(R u1 Z1677 1),Z6512,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2738,Z7294,Z2738,Z2738⟩,(R (R Z4906 u27 27) u91 91)⟩,⟨⟨(R u50 Z879 50),(R Z5758 u107 107),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7484 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z5097 u27 27) u91 91)⟩,⟨⟨Z1058,Z6004,Z1058,Z1058⟩,⟨(R u74 Z2180 74),Z6833,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3386,(R Z7630 u52 52),Z3386,Z3386⟩,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5324 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z6056,Z1109,Z1109⟩,⟨(R u76 Z2284 76),Z6864,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3488,Z7708,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5441 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6368,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7029 u52 52),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z4295,(R Z7848 u52 52),Z4295,Z4295⟩⟩,⟨⟨Z693,(R Z5608 u107 107),Z693,Z693⟩,⟨Z1743,Z6604,Z1743,Z1743⟩,⟨(R u63 Z2827 63),Z7383,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4964 u27 27) u91 91)⟩,⟨⟨(R Z943 u27 27),(R Z5798 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1972,Z6764,Z1972,Z1972⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7541,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,Z5176⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z6188,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,(R Z6881 u52 52),Z2334,Z2334⟩,⟨Z3546,Z7777,Z3546,Z3546⟩⟩,⟨⟨(R u76 (R u74 Z478 74) 76),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u76 (R u74 Z478 74) 76),(R u76 (R u74 Z478 74) 76)⟩,⟨(R Z1497 u94 94),Z6424,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2640,Z7215,Z2640,Z2640⟩,Z4431⟩,⟨⟨(R Z779 u12 12),Z5643,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1825 36),(R Z6648 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7428,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,Z5038⟩,⟨⟨(R u28 Z984 28),Z5843,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z6792,Z2030,Z2030⟩,⟨(R u63 Z3228 63),Z7572,(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R (R (R Z5213 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5392,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,Z6248,Z1207,Z1207⟩,⟨(R u126 Z2394 126),Z6953,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,Z7799,Z3661,Z3661⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R (R Z5500 u27 27) u91 91),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u28 Z1612 28),Z6472,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2697,Z7265,Z2697,Z2697⟩,(R Z4603 u107 107)⟩,⟨⟨(R u65 Z840 65),Z5733,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1899 103),Z6690,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u57 Z2941 57),Z7469,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z5077⟩,⟨⟨(R Z1022 u92 92),Z5976,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2089 57),Z6815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7610 u52 52),Z3352,Z3352⟩,Z5266⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5421 u27 27) u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1279 121),Z6308,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7004,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4079,Z7824,Z4079,Z4079⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5557 u107 107),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z6524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7314,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4927⟩,⟨⟨Z891,Z5765,Z891,Z891⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6726,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),Z7493,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5107⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6012,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,⟨Z3424,Z7652,Z3424,Z3424⟩,Z5294⟩⟩⟩,⟨⟨⟨⟨Z35,Z5344,Z35,Z35⟩,⟨Z1121,Z6070,Z1121,Z1121⟩,⟨Z2306,Z6868,Z2306,Z2306⟩,⟨Z3500,Z7715,Z3500,Z3500⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5457 u27 27) u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1461,Z6380,Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z7175,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨(R u7 Z710 7),Z5615,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6618,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2840 63),(R Z7390 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4980⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z5808 u107 107),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1976,Z6773,Z1976,Z1976⟩,⟨(R (R Z3120 u92 92) u128 128),Z7546,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z5188⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z6208,Z1182,Z1182⟩,⟨Z2345,(R Z6915 u52 52),Z2345,Z2345⟩,⟨Z3581,Z7781,Z3581,Z3581⟩⟩,⟨⟨(R u76 (R u74 Z482 74) 76),(R (R (R Z5478 u27 27) u91 91) u107 107),(R u76 (R u74 Z482 74) 76),(R u76 (R u74 Z482 74) 76)⟩,⟨(R u63 Z1562 63),Z6432,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2647,Z7226,Z2647,Z2647⟩,Z4457⟩,⟨⟨(R Z784 u12 12),Z5650,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1833 36),Z6656,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2914,Z7453,Z2914,Z2914⟩,Z5051⟩,⟨⟨Z1000,Z5850,Z1000,Z1000⟩,⟨Z2044,Z6799,Z2044,Z2044⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7582,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,(R (R Z5218 u27 27) u91 91)⟩⟩,⟨⟨⟨Z267,Z5398,Z267,Z267⟩,⟨Z1226,Z6268,Z1226,Z1226⟩,⟨(R u63 Z2404 63),Z6965,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3696,Z7808,Z3696,Z3696⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5506 u27 27) u91 91),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1640,Z6484,Z1640,Z1640⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7276 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4635⟩,⟨⟨(R u65 Z849 65),Z5743,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,(R Z6702 u52 52),Z1905,Z1905⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7474,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z5086⟩,⟨⟨Z1038,Z5984,Z1038,Z1038⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩,Z5272⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5426 u27 27) u91 91),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u28 Z1290 28),Z6326,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2481,Z7012,Z2481,Z2481⟩,⟨Z4107,(R Z7828 u52 52),Z4107,Z4107⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5563,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z6532,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2769,Z7337,Z2769,Z2769⟩,Z4941⟩,⟨⟨Z902,Z5772,Z902,Z902⟩,⟨Z1954,Z6748,Z1954,Z1954⟩,⟨(R u121 Z2964 121),Z7506,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z5143⟩,⟨⟨Z1077,Z6020,Z1077,Z1077⟩,⟨Z2243,Z6852,Z2243,Z2243⟩,⟨Z3430,(R Z7671 u52 52),Z3430,Z3430⟩,Z5305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30381 ok30381)
