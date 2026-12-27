import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s16869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839883811356736) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7453376403172240179226) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107619411) (lf 3391835)) (node (node (lf 614411) (lf 1008922871206690900) (lf 614411) (lf 614411)) (lf 12819243183) (lf 123709957996704) (lf 954857684640038923)) (node (node (lf 10403111059) (lf 127553281941524) (lf 10403111059) (lf 10403111059)) (lf 104466155389082) (lf 132506990543024) (lf 128649974808587)) (node (node (lf 87971467575444) (lf 134705745363024) (lf 87971467575444) (lf 87971467575444)) (lf 120410416455883) (lf 3326221) (lf 918828890037256236))) (node (node (node (lf 1204363) (lf 1053947873035321408) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 7674755355251759988778) (lf 97318121824421) (lf 97318121824421)) (lf 52232641372183) (lf 3391851)) (node (node (lf 112710479093893) (lf 1053962167626055770) (lf 112710479093893) (lf 112710479093893)) (lf 132503030800529) (lf 61029808365639) (lf 1035927976698888203)) (node (node (lf 954848892909928580) (lf 1103472079396962336) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362592305) (lf 2023635) (lf 864776896133988380)) (node (node (lf 12819095707) (lf 6124985642184786214924) (lf 12819095707) (lf 12819095707)) (lf 42336231399437) (lf 3244321) (lf 112162400469046))) (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (lf 129204361732267) (lf 122610245066955) (lf 3539315)) (node (node (lf 1302673) (lf 1103478674856214536) (lf 1302673) (lf 1302673)) (lf 837769598262853778) (lf 13355992209000575549482) (lf 14227767307)) (node (node (lf 14563844233) (lf 134705745002532) (lf 14563844233) (lf 14563844233)) (lf 15235326147) (lf 16577781943) (lf 819747499211669544)) (node (node (lf 15100813469) (lf 7453223273088327909388) (lf 15100813469) (lf 15100813469)) (lf 6376005711) (lf 3473723) (lf 1008906378532274230))) (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 14967070927) (lf 3383707)) (node (node (lf 10805715085) (lf 1103475376589717516) (lf 10805715085) (lf 10805715085)) (lf 991287) (lf 62129856929871) (lf 116557292945492)) (node (node (lf 8043492070650799079562) (lf 1103490773510832196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 116561924366468) (lf 3260675) (lf 7084369473998944649260)) (node (node (lf 12013854883) (lf 1044946173620207628) (lf 12013854883) (lf 12013854883)) (lf 12396716473473078771728) (lf 3457357) (lf 119859250413626)))) (node (node (node (node (lf 286731) (lf 954868680830386240) (lf 286731) (lf 286731)) (node (lf 127005875314855) (lf 7453232291282698944544) (lf 127005875314855) (lf 127005875314855)) (lf 14698569875) (lf 3318163)) (node (node (lf 1663115) (lf 981901275053113428) (lf 1663115) (lf 1663115)) (lf 1450033) (lf 6913040483) (lf 1035922479140667403)) (node (node (lf 1220629) (lf 1103478675795738646) (lf 1220629) (lf 1220629)) (lf 106115691405495) (lf 974931) (lf 126451891093515)) (node (node (lf 1302559) (lf 127557845344344) (lf 1302559) (lf 1302559)) (lf 129207314784459) (lf 3260687) (lf 94566053871660))) (node (node (node (lf 1597587) (lf 13690912844) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1044943978355015748) (lf 128104447402121) (lf 128104447402121)) (lf 66526426882133) (lf 3539307)) (node (node (lf 7526974222789667537028) (lf 128650914381924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8855301943827497287824) (lf 1108013067185963206) (lf 100064887242806)) (node (node (lf 10256777044238822162438) (lf 1103503965234642976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 106115691323553) (lf 1728691) (lf 10469687324)) (node (node (lf 14966841503) (lf 6051225687487578062860) (lf 14966841503) (lf 14966841503)) (lf 1495237412451287052) (lf 3162411) (lf 123157516910646))) (node (node (node (lf 13221568645) (lf 819286) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 122060489244874) (lf 3424633)) (node (node (lf 1695903) (lf 1103496267042521096) (lf 1695903) (lf 1695903)) (lf 4228309015) (lf 129758144512170) (lf 15033524320)) (node (node (lf 118757323341960) (lf 134705745018918) (lf 118757323341960) (lf 118757323341960)) (lf 14161633475) (lf 1007675) (lf 8265006128515753967656)) (node (node (lf 12953329809) (lf 7305676342096147333132) (lf 12953329809) (lf 12953329809)) (lf 7449731147) (lf 3408193) (lf 981884781036519478))) (node (node (node (lf 9740061023700435124228) (lf 16107044964) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1062946280693907620) (lf 53332690018385) (lf 954848888546885643)) (node (node (lf 11879456905) (lf 909804098797781004) (lf 11879456905) (lf 11879456905)) (lf 991297) (lf 13503516619794991923246) (lf 1035944469373550603)) (node (node (lf 18143888236565) (lf 134705745264708) (lf 18143888236565) (lf 18143888236565)) (lf 12027736550504384708614) (lf 3514795) (lf 819749696892747820)) (node (node (lf 1351717) (lf 7453250299084138692628) (lf 1351717) (lf 1351717)) (lf 132506252353741) (lf 3211601) (lf 131953878499386)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090413120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7674611236765148987428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1531270608053633044) (lf 3490145)) (node (node (lf 42334217805837) (lf 123153356161110) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849705) (lf 15504007331) (lf 12214919222)) (node (node (lf 5704491029) (lf 134705744887830) (lf 5704491029) (lf 5704491029)) (lf 12953575583) (lf 811091) (lf 774704904525938716)) (node (node (lf 2080595991) (lf 6051162634893771505672) (lf 2080595991) (lf 2080595991)) (lf 8043708269824413548682) (lf 3277079) (lf 105565330604086))) (node (node (node (lf 872488965) (lf 131955086458956) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 1044957172494745668) (lf 128104984289417) (lf 128104984289417)) (lf 15101272277) (lf 3408241)) (node (node (lf 139275) (lf 1103458883646619656) (lf 139275) (lf 139275)) (lf 3959873587) (lf 1108012517094375590) (lf 102263910498362)) (node (node (lf 819742003734659206) (lf 1103478676735262756) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953452704) (lf 8121147495) (lf 126454307012636)) (node (node (lf 10625756950164884652048) (lf 7453178237092054122508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 130305886822541) (lf 3457325) (lf 12214796342))) (node (node (node (lf 11074183301) (lf 983126) (lf 11074183301) (lf 11074183301)) (lf 8633913990596238000266) (lf 1826911) (lf 3219847)) (node (node (lf 1140957193) (lf 127552476635144) (lf 1140957193) (lf 1140957193)) (lf 105015642742935) (lf 16175177963) (lf 15704612970)) (node (node (lf 50031738724379) (lf 909820591472197674) (lf 50031738724379) (lf 50031738724379)) (lf 55531042021381) (lf 16577716415) (lf 123156577386536)) (node (node (lf 8265006124671624773776) (lf 8191120057635816423436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14027448519) (lf 3211591) (lf 1008906380142968886))) (node (node (node (lf 1188972292932182022) (lf 15436021862) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 3288719399) (lf 1585320401457315872) (lf 774711497837576203)) (node (node (lf 14027202705) (lf 127552745070604) (lf 14027202705) (lf 14027202705)) (lf 11585104751532957909034) (lf 202317723713584) (lf 126450683002891)) (node (node (lf 1279039888305635348) (lf 127556637384774) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1035941177349128326) (lf 3227913) (lf 864785694508711980)) (node (node (lf 6778363941) (lf 6272631660065350516762) (lf 6778363941) (lf 6778363941)) (lf 1080987069898670284) (lf 3391829) (lf 12885606464)))) (node (node (node (node (lf 1335429) (lf 981890279936835648) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 7453277330577507614758) (lf 26940786663433) (lf 26940786663433)) (lf 1098997070629994644) (lf 3424613)) (node (node (lf 86321394720901) (lf 8634085152666482901082) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607917) (lf 195719848542244) (lf 100064886964278)) (node (node (lf 10537312389) (lf 1103472078994309146) (lf 10537312389) (lf 10537312389)) (lf 12819292335) (lf 2007267) (lf 8633895967397272535068)) (node (node (lf 10805829783) (lf 7453223270889304653832) (lf 10805829783) (lf 10805829783)) (lf 8634058124478159274122) (lf 3195163) (lf 8265006136212335362102))) (node (node (node (lf 1409392645) (lf 123159530176596) (lf 1409392645) (lf 1409392645)) (lf 1400875) (lf 12765696389844703002698) (lf 3391859)) (node (node (lf 647179) (lf 1103469878763061256) (lf 647179) (lf 647179)) (lf 12282388643) (lf 16108036264) (lf 981890277923356683)) (node (node (lf 10805764233) (lf 1103492970386636836) (lf 10805764233) (lf 10805764233)) (lf 5033746499) (lf 7986798647) (lf 85769960734748)) (node (node (lf 15100813471) (lf 6125057699778824273932) (lf 15100813471) (lf 15100813471)) (lf 1062963875027648652) (lf 3424565) (lf 8486457137089800208438))) (node (node (node (lf 188423) (lf 14630715482) (lf 188423) (lf 188423)) (lf 1351106279510458404) (lf 123710025195727) (lf 3441021)) (node (node (lf 5435957257) (lf 1103469879031496716) (lf 5435957257) (lf 5435957257)) (lf 1107986125593821334) (lf 16175177901) (lf 1138808)) (node (node (lf 120409073885339) (lf 1103500667773452336) (lf 120409073885339) (lf 120409073885339)) (lf 954875284410613892) (lf 1818814) (lf 954855485751328808)) (node (node (lf 2886000675) (lf 7453340366678639755276) (lf 2886000675) (lf 2886000675)) (lf 14966972615) (lf 3342663) (lf 105565599039546))) (node (node (node (lf 1138699) (lf 981896877006602316) (lf 1138699) (lf 1138699)) (lf 7449468967) (lf 123710025113761) (lf 837764092583575563)) (node (node (lf 1812127763) (lf 1103473178103300116) (lf 1812127763) (lf 1812127763)) (lf 105015911211163) (lf 132507057660081) (lf 1053962166686400523)) (node (node (lf 88521223397525) (lf 1103503968053215306) (lf 88521223397525) (lf 88521223397525)) (lf 58829979623499) (lf 3178765) (lf 11543543852)) (node (node (lf 92370051022980) (lf 7231889373497756303386) (lf 92370051022980) (lf 92370051022980)) (lf 1080987069898653840) (lf 3539285) (lf 126456722931776))))) (node (node (node (node (node (lf 155653) (lf 918839885153534016) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 909811794506760218) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14698586323) (lf 3440987)) (node (node (lf 1155211) (lf 116554944135252) (lf 1155211) (lf 1155211)) (lf 11745452199) (lf 1013431976446263456) (lf 981879282806915083)) (node (node (lf 12013756563) (lf 1103469879702585366) (lf 12013756563) (lf 12013756563)) (lf 102816283967642) (lf 132506722107568) (lf 131948912345099)) (node (node (lf 87971467575436) (lf 127557308473424) (lf 87971467575436) (lf 87971467575436)) (lf 129206509478091) (lf 3162383) (lf 1008900880974135340))) (node (node (node (lf 1335435) (lf 105561170149440) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 8191264189316566958122) (lf 92919941079177) (lf 92919941079177)) (lf 103367511432038939215151126) (lf 3441003)) (node (node (lf 112711552835717) (lf 123153356193888) (lf 112711552835717) (lf 112711552835717)) (lf 132504104607889) (lf 65428391780423) (lf 1053942377691824182)) (node (node (lf 1237015) (lf 1103489671583268896) (lf 1237015) (lf 1237015)) (lf 35738356162593) (lf 2023603) (lf 8633941003393546321948)) (node (node (lf 14966579355) (lf 6272559594774731063308) (lf 14966579355) (lf 14966579355)) (lf 44535388872717) (lf 3277089) (lf 116560447045686))) (node (node (node (lf 9463472261) (lf 14228062292) (lf 9463472261) (lf 9463472261)) (lf 102815948431523) (lf 122610245066907) (lf 3252619)) (node (node (lf 1433745) (lf 1103489669972656136) (lf 1433745) (lf 1433745)) (lf 303125) (lf 13355992207350703931434) (lf 14228217940)) (node (node (lf 14563942537) (lf 127554355683364) (lf 14563942537) (lf 14563942537)) (lf 13624729795) (lf 206716307161176) (lf 105564391079976)) (node (node (lf 106113677893777) (lf 738667312084975628) (lf 106113677893777) (lf 106113677893777)) (lf 7449747535) (lf 3506491) (lf 100062269718582))) (node (node (node (lf 1368199) (lf 15033368672) (lf 1368199) (lf 1368199)) (lf 95119232770189) (lf 14967070879) (lf 100064886702087)) (node (node (lf 11879456909) (lf 1103489670241091596) (lf 11879456909) (lf 11879456909)) (lf 8120705079) (lf 62129856929839) (lf 981901273039798283)) (node (node (lf 8043618172539944263818) (lf 1103492972534120516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1630279) (lf 3318163) (lf 100067101294636)) (node (node (lf 15235080355) (lf 909804097925365772) (lf 15235080355) (lf 15235080355)) (lf 123709085573325) (lf 3490125) (lf 12483067962)))) (node (node (node (node (lf 548875) (lf 8634031095177303195712) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 7453250305681208459296) (lf 127005875298467) (lf 127005875298467)) (lf 48933972254741) (lf 3342687)) (node (node (lf 1155085) (lf 1008922872817385556) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 7181475939) (lf 1053936877918584843)) (node (node (lf 46731190509587) (lf 1103489670912180246) (lf 46731190509587) (lf 46731190509587)) (lf 12953575611) (lf 974899) (lf 6346436651858344083484)) (node (node (lf 2214846491) (lf 134704670818392) (lf 2214846491) (lf 2214846491)) (lf 120410416439491) (lf 3293455) (lf 1035922480349102124))) (node (node (node (lf 1597603) (lf 119860458373196) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 1044946177378304068) (lf 97318121808009) (lf 97318121808009)) (lf 66526963769431) (lf 3162479)) (node (node (lf 7527046280383705464964) (lf 1053968764695822438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1466419) (lf 1108013067185963174) (lf 102261292744715)) (node (node (lf 10671546515) (lf 134705744969760) (lf 10671546515) (lf 10671546515)) (lf 12953567408) (lf 1108019663920054450) (lf 119857237147676)) (node (node (lf 1318945) (lf 6125012663782550487052) (lf 1318945) (lf 1318945)) (lf 114912724082829) (lf 3195179) (lf 12214632502))) (node (node (node (lf 10000375941) (lf 15435874390) (lf 10000375941) (lf 10000375941)) (lf 6862972516324592599178) (lf 122060489244826) (lf 3449251)) (node (node (lf 1695919) (lf 1103500665089097736) (lf 1695919) (lf 1695919)) (lf 3691307031) (lf 129758144315562) (lf 819211)) (node (node (lf 118757994446984) (lf 127554489901094) (lf 118757994446984) (lf 118757994446984)) (lf 15235375299) (lf 3113082) (lf 864783495485456424)) (node (node (lf 15100813457) (lf 7453250294686092181516) (lf 15100813457) (lf 15100813457)) (lf 7449731143) (lf 3522881) (lf 981884782378696758))) (node (node (node (lf 1188959098322862084) (lf 983140) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1062946280693907596) (lf 53332689952801) (lf 85770967367708)) (node (node (lf 14026940553) (lf 1103496267310956556) (lf 14026940553) (lf 14026940553)) (lf 991273) (lf 1974385) (lf 1053958868151468043)) (node (node (lf 18143888236557) (lf 134703328641092) (lf 18143888236557) (lf 18143888236557)) (lf 12027736550504854511622) (lf 3383707) (lf 819749698234925100)) (node (node (lf 3020234789) (lf 6272586621870053474326) (lf 3020234789) (lf 3020234789)) (lf 123709085556881) (lf 3244369) (lf 12483231802)))) (node (node (node (node (lf 1106053) (lf 105559827857472) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8191120070829955956772) (lf 1384489) (lf 1384489)) (lf 1098997070630109380) (lf 3514795)) (node (node (lf 80999653353768227677749252) (lf 128649974808662) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132504104607919) (lf 15772442819) (lf 12214951990)) (node (node (lf 5704425477) (lf 127553416159254) (lf 5704425477) (lf 5704425477)) (lf 12819325111) (lf 811059) (lf 774704905868115996)) (node (node (lf 4228112407) (lf 6272523563778688778248) (lf 4228112407) (lf 4228112407)) (lf 8634004080183119200394) (lf 3293463) (lf 7822284278442500816950))) (node (node (node (lf 1409359877) (lf 13691191372) (lf 1409359877) (lf 1409359877)) (node (lf 792726454291169416) (lf 127556503060548) (lf 792726454291169416) (lf 792726454291169416)) (lf 15034163412) (lf 3457393)) (node (node (lf 647185) (lf 1103463281693196296) (lf 647185) (lf 647185)) (lf 3959840803) (lf 132506789404841) (lf 12886007872)) (node (node (lf 10805764245) (lf 1103486373316771876) (lf 10805764245) (lf 10805764245)) (lf 1597507) (lf 8121147479) (lf 10469965852)) (node (node (lf 10805829789) (lf 693631315811188748) (lf 10805829789) (lf 10805829789)) (lf 1062963875027697860) (lf 3506477) (lf 918834386253217846))) (node (node (node (lf 13221666949) (lf 14630551642) (lf 13221666949) (lf 13221666949)) (lf 8633913991695749628042) (lf 53332690034775) (lf 3375485)) (node (node (lf 2214731789) (lf 134699302109192) (lf 2214731789) (lf 2214731789)) (lf 855784546461073558) (lf 15906726093) (lf 16107044875)) (node (node (lf 85231410240267290920763402) (lf 1103500667370799146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 117111747289283) (lf 2015454) (lf 11275108392)) (node (node (lf 1335331) (lf 1044928581433901068) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 3227975) (lf 1053942375477182518))) (node (node (node (lf 11342520453) (lf 15704457322) (lf 11342520453) (lf 11342520453)) (lf 3154468903) (lf 1585320401457250336) (lf 92365687947275)) (node (node (lf 1204243) (lf 134699570544652) (lf 1204243) (lf 1204243)) (lf 11585104751532957909018) (lf 202317723467824) (lf 9060679766)) (node (node (lf 1279039888305635340) (lf 134703462858822) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1663051) (lf 3260681) (lf 116559775957036)) (node (node (lf 95119098552483) (lf 7453223280784909303834) (lf 95119098552483) (lf 95119098552483)) (lf 1008921229322190992) (lf 3424597) (lf 119859653066816)))) (node (node (node (node (lf 1597573) (lf 1008911876358930496) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 7453340380972290916390) (lf 2751782921) (lf 2751782921)) (lf 52232775721031) (lf 3457381)) (node (node (lf 95118293082253) (lf 1008926171352268890) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 1603336999258325028) (lf 981884783653765174)) (node (node (lf 14295474325) (lf 765696607303057434) (lf 14295474325) (lf 14295474325)) (lf 12819292319) (lf 2007251) (lf 102265050841116)) (node (node (lf 12819112095) (lf 7453232278088559411208) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 3391773) (lf 864791190724673590))) (node (node (node (lf 2483134469) (lf 14227898452) (lf 2483134469) (lf 2483134469)) (lf 32438613270563) (lf 12765696389844703002650) (lf 3424627)) (node (node (lf 385055) (lf 1103472077786349576) (lf 385055) (lf 385055)) (lf 12282388627) (lf 1925227) (lf 105559827677195)) (node (node (lf 14563942551) (lf 1103496268921569316) (lf 14563942551) (lf 14563942551)) (lf 13356277955) (lf 7986667575) (lf 85769960849436)) (node (node (lf 123708011454623) (lf 6272631652368769122316) (lf 123708011454623) (lf 123708011454623)) (lf 1695823) (lf 3522869) (lf 8634031089679745056822))) (node (node (node (lf 319495) (lf 15033204832) (lf 319495) (lf 319495)) (lf 1351106279510458380) (lf 15101321435) (lf 3473789)) (node (node (lf 5436088337) (lf 1103472078054785036) (lf 5436088337) (lf 5436088337)) (lf 1107989974220062870) (lf 15906480301) (lf 112156897542155)) (node (node (lf 120409073901723) (lf 1103500668712976446) (lf 120409073901723) (lf 120409073901723)) (lf 112163408068740) (lf 16510599358) (lf 954855488033030184)) (node (node (lf 11208532131) (lf 7969876222341210996748) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 3195211) (lf 112162668904506))) (node (node (node (lf 106507) (lf 1035940071327170636) (lf 106507) (lf 106507)) (lf 7449600047) (lf 123709622460577) (lf 864785690750451723)) (node (node (lf 10134659219) (lf 1103489670777962516) (lf 10134659219) (lf 10134659219)) (lf 102816351084699) (lf 132506789224625) (lf 123152013983755)) (node (node (lf 88521223397517) (lf 134705745313866) (lf 88521223397517) (lf 88521223397517)) (lf 58829979607107) (lf 3195149) (lf 126455380754476)) (node (node (lf 94569074278532) (lf 7305676349792728727578) (lf 94569074278532) (lf 94569074278532)) (lf 1728595) (lf 3490135) (lf 128655746220096))))) (node (node (node (node (node (lf 286725) (lf 954868679890862144) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 6272631663363885400096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14295916739) (lf 3473755)) (node (node (lf 1269899) (lf 116556286312532) (lf 1269899) (lf 1269899)) (lf 12819226795) (lf 123709555343520) (lf 1008900880973791243)) (node (node (lf 14161240211) (lf 1103472078725873686) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 1007735) (lf 1053968763756265483)) (node (node (lf 86321998758028) (lf 1103503968992739416) (lf 86321998758028) (lf 86321998758028)) (lf 120410282221763) (lf 3211535) (lf 94566053756972))) (node (node (node (lf 1597579) (lf 1053947873974894656) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 1044942878440718398) (lf 128104447402149) (lf 128104447402149)) (lf 1777753) (lf 3457387)) (node (node (lf 112711552966797) (lf 1053965466160939104) (lf 112711552966797) (lf 112711552966797)) (lf 7084346957107568115856) (lf 61029808136231) (lf 1080963975456096310)) (node (node (lf 10256632915856606773254) (lf 1103496268653133856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4362477601) (lf 1859795) (lf 112160655638556)) (node (node (lf 12819095703) (lf 5682272791614206427148) (lf 12819095703) (lf 12819095703)) (lf 1495239061920104516) (lf 3162407) (lf 12214517814))) (node (node (node (lf 10000343173) (lf 14630469718) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 122610245001371) (lf 3375481)) (node (node (lf 1695889) (lf 1103490769484300296) (lf 1695889) (lf 1695889)) (lf 169328146415636) (lf 130307900137643) (lf 14630871130)) (node (node (lf 87970997764232) (lf 134701181157412) (lf 87970997764232) (lf 87970997764232)) (lf 14161600707) (lf 1007723) (lf 7822284270745919422504)) (node (node (lf 123705863938193) (lf 6272640659568023879692) (lf 123705863938193) (lf 123705863938193)) (lf 5302214727) (lf 3522875) (lf 1053942375477067830))) (node (node (node (lf 1630343) (lf 15435874404) (lf 1630343) (lf 1630343)) (lf 97318390243469) (lf 1008928926708908190) (lf 774704900767711243)) (node (node (lf 14026940557) (lf 1103490769752735756) (lf 14026940557) (lf 14026940557)) (lf 8120623145) (lf 13503521126143666798638) (lf 1008922871206674443)) (node (node (lf 8043618172539877081226) (lf 1103496271069052996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12027664488512300269574) (lf 3416479) (lf 7822239236948668891180)) (node (node (lf 12013887651) (lf 7453223277486374420500) (lf 12013887651) (lf 12013887651)) (lf 132505178595533) (lf 3539277) (lf 126456320278586)))) (node (node (node (node (lf 286739) (lf 954868682172563520) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 7453232293481722200100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1531272257522516036) (lf 3408225)) (node (node (lf 24740957921293) (lf 1035944470581657684) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849709) (lf 7181492323) (lf 94566053412875)) (node (node (lf 5704425491) (lf 1103490770423824406) (lf 5704425491) (lf 5704425491)) (lf 12953575607) (lf 1007715) (lf 756690505076899868)) (node (node (lf 2214846487) (lf 16443572334) (lf 2214846487) (lf 2214846487)) (lf 129207314800843) (lf 3162391) (lf 1053936878858616876))) (node (node (node (lf 7158066364012550996100) (lf 13691027532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 7969930296323065118788) (lf 128104984289445) (lf 128104984289445)) (lf 66526963769429) (lf 3285391)) (node (node (lf 7527046286980976582794) (lf 134703731400778) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 450611) (lf 1044962122311188646) (lf 1035930175722176523)) (node (node (lf 12282159251) (lf 1103473179177041956) (lf 12282159251) (lf 12282159251)) (lf 12953567392) (lf 2007253) (lf 123155772080156)) (node (node (lf 53330676293661) (lf 6272586616372495335436) (lf 53330676293661) (lf 53330676293661)) (lf 112713566560397) (lf 3375405) (lf 126456051843126))) (node (node (node (lf 11074117765) (lf 15704342614) (lf 11074117765) (lf 11074117765)) (lf 8633859947400709554314) (lf 122060489179290) (lf 3506553)) (node (node (lf 7600842271574581133446) (lf 1103503963624030216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 34638307581975) (lf 1062978719843958954) (lf 1138788)) (node (node (lf 118757994430600) (lf 134701315375142) (lf 118757994430600) (lf 118757994430600)) (lf 1613893) (lf 2007277) (lf 116559507521576)) (node (node (lf 15101075617) (lf 7674611223571009454092) (lf 15101075617) (lf 15101075617)) (lf 7449862223) (lf 3547567) (lf 1008906378800791606))) (node (node (node (lf 9740061023700435124228) (lf 128658296356966) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1062944631225090188) (lf 53332287299617) (lf 85771235803164)) (node (node (lf 11879587985) (lf 1103503963892465676) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 62129856716849) (lf 116556286296075)) (node (node (lf 15944730714125) (lf 1103500669249847366) (lf 15944730714125) (lf 15944730714125)) (lf 113263053914246) (lf 3178761) (lf 7822284272944942678060)) (node (node (lf 55528357437477) (lf 1044942875756363798) (lf 55528357437477) (lf 55528357437477)) (lf 132505178579089) (lf 3342673) (lf 112163071557696)))) (node (node (node (node (lf 1138821) (lf 105561170034752) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 7453277329477995986980) (lf 26940786663461) (lf 26940786663461)) (lf 1098997070630109332) (lf 3375461)) (node (node (lf 81000833945388945089052676) (lf 8053882966) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106114751766697) (lf 15772442787) (lf 918834388870463542)) (node (node (lf 10537312403) (lf 134700241633302) (lf 10537312403) (lf 10537312403)) (lf 12819325103) (lf 13651140118577370775602) (lf 100066027552796)) (node (node (lf 6375596055) (lf 7453115184498247565320) (lf 6375596055) (lf 6375596055)) (lf 8634058124478226456714) (lf 3326231) (lf 864791189785149494))) (node (node (node (lf 2483101701) (lf 14227783764) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 1794139) (lf 3482023)) (node (node (lf 253963) (lf 1103464381204840456) (lf 253963) (lf 253963)) (lf 3959840787) (lf 16108036326) (lf 12885426187)) (node (node (lf 10134659209) (lf 1103489671851704356) (lf 10134659209) (lf 10134659209)) (lf 4765294659) (lf 8121147447) (lf 918820093944234012)) (node (node (lf 106113677910173) (lf 6272613637970259607564) (lf 106113677910173) (lf 106113677910173)) (lf 1062963875027697804) (lf 3522861) (lf 918834387595395126))) (node (node (node (lf 13221798021) (lf 126458467762266) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 53332690001951) (lf 3391869)) (node (node (lf 5435957261) (lf 1103463281961631756) (lf 5435957261) (lf 5435957261)) (lf 1107989974220161190) (lf 15906726061) (lf 983047)) (node (node (lf 85232590831888008332066826) (lf 134705745051690) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 117111747289221) (lf 2015422) (lf 128654135607336)) (node (node (lf 2617548835) (lf 765688909849247756) (lf 2617548835) (lf 2617548835)) (lf 13893198023) (lf 3260743) (lf 100063612010550))) (node (node (node (lf 11342585993) (lf 16107110512) (lf 11342585993) (lf 11342585993)) (lf 7449468971) (lf 1585320401054597152) (lf 819749693805658123)) (node (node (lf 1543675923) (lf 1103469879568367636) (lf 1543675923) (lf 1543675923)) (lf 11585104751532957843482) (lf 132507057856721) (lf 119853479051275)) (node (node (lf 1279038238836817932) (lf 1103496271471706186) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 50033081294923) (lf 3293449) (lf 11543429164)) (node (node (lf 95119098552453) (lf 7453232287984164061210) (lf 95119098552453) (lf 95119098552453)) (lf 1080978823360118928) (lf 3473749) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 8634085138372831739968) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1044942876830105638) (lf 26940786647049) (lf 26940786647049)) (lf 52232775720983) (lf 3506533)) (node (node (lf 112710479126669) (lf 1053962166686482522) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 195719848296484) (lf 1008906381418037302)) (node (node (lf 14295408773) (lf 1103489671180615706) (lf 14295408773) (lf 14295408773)) (lf 7084410014100092207262) (lf 2007219) (lf 105563585773596)) (node (node (lf 14966595743) (lf 7453250292487068925960) (lf 14966595743) (lf 14966595743)) (lf 44535388921925) (lf 3490077) (lf 8633941017687197483062))) (node (node (node (lf 4630618117) (lf 126458065109076) (lf 4630618117) (lf 4630618117)) (lf 58827831877675) (lf 12765696389844702937114) (lf 3473779)) (node (node (lf 647199) (lf 1103473177297993736) (lf 647199) (lf 647199)) (lf 12550824099) (lf 61030076604459) (lf 1035933474257109003)) (node (node (lf 14563860617) (lf 1103500666968145956) (lf 14563860617) (lf 14563860617)) (lf 13624713411) (lf 2023655) (lf 7084369471799921393704)) (node (node (lf 10805813393) (lf 6493992581253686394892) (lf 10805813393) (lf 10805813393)) (lf 5436465227) (lf 3359035) (lf 954863184614424630))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 1351104630041640972) (lf 15101321423) (lf 3506557)) (node (node (lf 5436219409) (lf 738667312957390860) (lf 5436219409) (lf 5436219409)) (lf 532535) (lf 1080994218401956012) (lf 1035940071326973963)) (node (node (lf 120409073868947) (lf 127556100513854) (lf 120409073868947) (lf 120409073868947)) (lf 116561454579844) (lf 3187075) (lf 92367030501416)) (node (node (lf 11476967587) (lf 7453376395475658784780) (lf 11476967587) (lf 11476967587)) (lf 62128917192781) (lf 3375437) (lf 116560715481146))) (node (node (node (lf 221195) (lf 1035940072535146572) (lf 221195) (lf 221195)) (lf 11879702699) (lf 123709958062288) (lf 11543085067)) (node (node (lf 10403094675) (lf 1103496267847827476) (lf 10403094675) (lf 10403094675)) (lf 104466155454634) (lf 132506990739664) (lf 1035951066443415563)) (node (node (lf 86322065875085) (lf 134703731294282) (lf 86322065875085) (lf 86322065875085)) (lf 99740291179273090748661770) (lf 3244301) (lf 128654404042796)) (node (node (lf 94569275629700) (lf 7453250302382673575962) (lf 94569275629700) (lf 94569275629700)) (lf 5839167571) (lf 3277145) (lf 131954281152576))))) (node (node (node (node (node (lf 548869) (lf 8265096213702441074752) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 7453223284083444187168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14295916691) (lf 3490139)) (node (node (lf 1400971) (lf 981901273710936148) (lf 1400971) (lf 1400971)) (lf 12819226791) (lf 1859683) (lf 94564711235595)) (node (node (lf 7748434236364146507923) (lf 1103473178237517846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356244535) (lf 974947) (lf 1080990361923141643)) (node (node (lf 87971467526284) (lf 134705745428568) (lf 87971467526284) (lf 87971467526284)) (lf 129206375243971) (lf 3244303) (lf 981879284820557868))) (node (node (node (lf 1335443) (lf 116561923440716) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 1044953873557159998) (lf 97318121824393) (lf 97318121824393)) (lf 53332287348821) (lf 3506539)) (node (node (lf 6346382602072256233604) (lf 126451891093604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8855234388183685070992) (lf 128108608413863) (lf 100064618807350)) (node (node (lf 10256777031044682629126) (lf 1103500666699710496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1441187619047604256) (lf 1859763) (lf 116558702215196)) (node (node (lf 14966579351) (lf 6272568601973985820684) (lf 14966579351) (lf 14966579351)) (lf 1495239061920104460) (lf 3309863) (lf 119858981978166))) (node (node (node (lf 11074084997) (lf 15033172054) (lf 11074084997) (lf 11074084997)) (lf 129205167055019) (lf 120410684874907) (lf 3408249)) (node (node (lf 1302667) (lf 1103492968507588616) (lf 1302667) (lf 1302667)) (lf 1499191) (lf 129758144512202) (lf 15033171979)) (node (node (lf 118757994446996) (lf 1103500667102363686) (lf 118757994446996) (lf 118757994446996)) (lf 15235342531) (lf 1007707) (lf 864783493203755048)) (node (node (lf 123708011454621) (lf 7453232280287582666764) (lf 123708011454621) (lf 123708011454621)) (lf 6375989323) (lf 3350935) (lf 100063611895862))) (node (node (node (lf 1122313) (lf 15704342628) (lf 1122313) (lf 1122313)) (lf 130304007577741) (lf 1843297) (lf 819740903416971292)) (node (node (lf 10805715081) (lf 1103492968776024076) (lf 10805715081) (lf 10805715081)) (lf 532521) (lf 13503521126143398363182) (lf 116554944118795)) (node (node (lf 1286173) (lf 1103500669115629636) (lf 1286173) (lf 1286173)) (lf 12027736546106338197510) (lf 3482023) (lf 8264961094718503436332)) (node (node (lf 15235113123) (lf 7453232284685629177876) (lf 15235113123) (lf 15235113123)) (lf 132506252353743) (lf 3178833) (lf 128655343566906)))) (node (node (node (node (lf 548899) (lf 981890277923536960) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 7453250307880231714852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1531272257522515988) (lf 3440993)) (node (node (lf 24740957888517) (lf 1053958869091172436) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783081) (lf 15772475619) (lf 837769595577647158)) (node (node (lf 46731190509573) (lf 1103496267982045206) (lf 46731190509573) (lf 46731190509573)) (lf 12953575599) (lf 1007699) (lf 756690506016423964)) (node (node (lf 4228128799) (lf 15570264174) (lf 4228128799) (lf 4228128799)) (lf 129207314768067) (lf 3227927) (lf 102266795671606))) (node (node (node (lf 1089541) (lf 126457528238156) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 1044949475913236548) (lf 128104447385737) (lf 128104447385737)) (lf 1549304248956297302) (lf 3309935)) (node (node (lf 7527046286980775231620) (lf 134704670924888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 483379) (lf 1108013067185733798) (lf 1053944574500093963)) (node (node (lf 12282224791) (lf 1103475378200330276) (lf 12282224791) (lf 12282224791)) (lf 106115624206496) (lf 2023543) (lf 10469802012)) (node (node (lf 10625612834976808796176) (lf 7305604284502109274124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 114912724033677) (lf 3440941) (lf 128655075131446))) (node (node (node (lf 13221601413) (lf 16107044950) (lf 13221601413) (lf 13221601413)) (lf 8633913991695816810634) (lf 120410617757850) (lf 3187075)) (node (node (lf 1187857) (lf 134705744773128) (lf 1187857) (lf 1187857)) (lf 105015642841255) (lf 129207784521898) (lf 15704342539)) (node (node (lf 1269787) (lf 1103489672254357546) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 1999084) (lf 119858042454056)) (node (node (lf 123708011454609) (lf 7969759128750899150860) (lf 123708011454609) (lf 123708011454609)) (lf 14027448523) (lf 3162439) (lf 8634085132875273601078))) (node (node (node (lf 1188972292462395396) (lf 131956831289446) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1062946280693858444) (lf 1585320401457315920) (lf 85771236081692)) (node (node (lf 14027071633) (lf 134705744805900) (lf 14027071633) (lf 14027071633)) (lf 32439015923739) (lf 202317723713616) (lf 116557561659476)) (node (node (lf 18143888187405) (lf 134705745281094) (lf 18143888187405) (lf 18143888187405)) (lf 126457663250566) (lf 3211529) (lf 8265006130714777223212)) (node (node (lf 6778331173) (lf 1044953870872805398) (lf 6778331173) (lf 6778331173)) (lf 132506252353681) (lf 3375445) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 981890278594658368) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 7453340379872779288612) (lf 22542605918217) (lf 22542605918217)) (lf 1098995421161226388) (lf 3391845)) (node (node (lf 81000834017446539126980612) (lf 128650914381910) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 132503030833321) (lf 195719848542276) (lf 954863185889493046)) (node (node (lf 14295408787) (lf 1103469879971020826) (lf 14295408787) (lf 14295408787)) (lf 12819325087) (lf 2023669) (lf 819740899860201500)) (node (node (lf 10805829787) (lf 6272586614173472079880) (lf 10805829787) (lf 10805829787)) (lf 8634058123378647646346) (lf 3162395) (lf 8043645207327418089526))) (node (node (node (lf 4630585349) (lf 119860995244116) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 52232909840411) (lf 3359091)) (node (node (lf 385035) (lf 1103466580228128776) (lf 385035) (lf 385035)) (lf 12550856883) (lf 15638249640) (lf 12886040640)) (node (node (lf 14563860629) (lf 1103490771363348516) (lf 14563860629) (lf 14563860629)) (lf 5033730115) (lf 7986798679) (lf 1008892084881113116)) (node (node (lf 123705863954589) (lf 7453205258689818394636) (lf 123705863954589) (lf 123705863954589)) (lf 1062962225558880396) (lf 3375413) (lf 954863182332723254))) (node (node (node (lf 73735) (lf 128657491050586) (lf 73735) (lf 73735)) (lf 24741897609229) (lf 12913153249393488019486) (lf 3416479)) (node (node (lf 2214731785) (lf 1103466580496564236) (lf 2214731785) (lf 2214731785)) (lf 1107989974220161174) (lf 16175177933) (lf 1106040)) (node (node (lf 102814874558611) (lf 134701583810602) (lf 102814874558611) (lf 102814874558611)) (lf 116561924366530) (lf 16510599358) (lf 11275272232)) (node (node (lf 2885984291) (lf 7453277316283856453644) (lf 2885984291) (lf 2885984291)) (lf 14966972619) (lf 3293511) (lf 1053942376416755766))) (node (node (node (lf 756683911430455428) (lf 1008918473160179788) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243495) (lf 123710025179297) (lf 819749699509993516)) (node (node (lf 1812111379) (lf 1103472078591655956) (lf 1812111379) (lf 1812111379)) (lf 11585104749883086422042) (lf 132507057856689) (lf 1035947767908483083)) (node (node (lf 1279039888305586188) (lf 1103500669518282826) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 50032947060803) (lf 3326217) (lf 123156845821996)) (node (node (lf 94569275629730) (lf 6494019610548032061466) (lf 94569275629730) (lf 94569275629730)) (lf 1080987069898670224) (lf 3490133) (lf 12885721152)))) (node (node (node (node (lf 1335431) (lf 1008911877701107776) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 1044942877098541098) (lf 2751766537) (lf 2751766537)) (lf 48934106488855) (lf 3359083)) (node (node (lf 95118293049477) (lf 119854821310554) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607913) (lf 1892455) (lf 100064887078966)) (node (node (lf 117108525670533) (lf 909811795379175450) (lf 117108525670533) (lf 117108525670533)) (lf 1581121) (lf 2023651) (lf 7527136358968959959068)) (node (node (lf 10671579287) (lf 7453277314084833198088) (lf 10671579287) (lf 10671579287)) (lf 44535388921869) (lf 3522845) (lf 864791192066850870))) (node (node (node (lf 2483200005) (lf 128657088397396) (lf 2483200005) (lf 2483200005)) (lf 90068884478223274941366282) (lf 12765696388194831515674) (lf 3506547)) (node (node (lf 81605370723245044590002182) (lf 1103475376321282056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550824083) (lf 13355992209000575549514) (lf 1053947873035026443)) (node (node (lf 14563942549) (lf 1103503965503078436) (lf 14563942549) (lf 14563942549)) (lf 14161584323) (lf 2023607) (lf 100066832859176)) (node (node (lf 12953329821) (lf 7305649320498383061004) (lf 12953329821) (lf 12953329821)) (lf 5436465223) (lf 3440955) (lf 981884780365398070))) (node (node (node (lf 1122439) (lf 128657893703776) (lf 1122439) (lf 1122439)) (lf 97318390292645) (lf 15101321375) (lf 3539325)) (node (node (lf 9731940489) (lf 1103473177566429196) (lf 9731940489) (lf 9731940489)) (lf 450601) (lf 62129856929895) (lf 1053954470104891403)) (node (node (lf 6862900449933387776138) (lf 134702925987902) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 954875284410613892) (lf 3195139) (lf 1008898683561574440)) (node (node (lf 11476983971) (lf 7674755338759085572108) (lf 11476983971) (lf 11476983971)) (lf 12396716465226540220432) (lf 3440973) (lf 12482953274))) (node (node (node (lf 352267) (lf 1053954471044661324) (lf 352267) (lf 352267)) (lf 11879702695) (lf 123709958062240) (lf 918828887084204043)) (node (node (lf 14161191059) (lf 1103500665894404116) (lf 14161191059) (lf 14161191059)) (lf 104466155454618) (lf 132506990739632) (lf 126450683117579)) (node (node (lf 88521223348365) (lf 1103500669920936016) (lf 88521223348365) (lf 88521223348365)) (lf 113813212455107) (lf 3260685) (lf 11543707692)) (node (node (lf 88858040197222780681601030) (lf 1044942876024799258) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 3359067) (lf 12885884992))))))
set_option maxRecDepth 524288 in
private def p16869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a418e4ab7850206a455b4ab189ae153a51cc0fb0261198602a83588cbf00cc034465d8ad60bc219dc3d90675196e1ec836e8caf0f641b64651855e0bc22e5c46d036100462c8801089eb13d42a7433b86760db22c9c02b06b5163e05f85928aff0e6c1ef45798ae201a218fc5cb0a950bb62ff837c835f037c03b415381f2062c2be85790afe163c2cb85a3152a054c0d782c705da0c7c18e464f81ca0ebc055464b86760d7231dc341067e14aa31ac0ef07e50b6e2f1864085a70b4c29182da8c5f2a8c1b341fd80b607f22aec0d30ab901b602e806c801b0f04006420780ba081a316c07b156118ae51c87fe824b063409245e780be2ae22d3c3bf0b4d130e03d85e680d3015c034406f80ae01ba035c05700d513062a284c2897f1514260443d8a8a12fa21cc54708790df62a3843882a701f40a9409780f6025a11fc07f047d055603e815486d301741b4436780ba0d9a049c07b01250dae040837c86cb01741b2420580ba0daa101c05b0405080602d8200824f016c102405980b2049a094c0590251025603d80948c4b0f741d242f18a920bc221fc547087d10ee2a3843a85ef152417b42f58a920bd2179c54905e51866325863a8c27192c30c459b8cae166a05fc64f017d1736327862a8b9717342e545c58b9a17122ddc5cd0b7516d62e685b48b3f17342cf46118c261842303c6130c0d17ee30985fa8bef184c2fb45e38c26178a2cec6130b39187e31a86248bc318d42f0461b8c6a186a2b0c6610ac1182e330861e8b8f171c30545ed8b8e17b2304c6090c5d17f631685fc8b4718b42d1455f8ca2157a2a5c65f0a95190632e854a8c7f196c2a545158c82145231ec63f0a2918de31e85148ac318dc28a40118ac200422afc55f0021168606b80570b412a7607c805915392ab62a38aac94e3021c5384a73810e29ca52bc06514ad0e460448390815f020c05740ab810602aa106c06304190e4e0448392872f02241cb421180c60842107c063041d094e04382528497021c125424d810e0932127c087049d292e0438a4a84a3021c12844158a5a1052098c061026102a604180a8814f020c05340ad810602b220cc52d0831104e2968412882f14b420b4a41810a29020b0c08502c1057e042815e86df01941b7436d80ca0db251dc063147516862d080689583124c01645b18c6a16c21b8c06506e1165e3278596824b03d4092407780be01da530c04714c12afe1578a4c957b06640664abb825a041a55cc4b300ed2ade0788ab587a60332559c5cf0ad901c602b80708bb719442ed4a99810e09f4066439581120e5231cc29b0199001e02b806b000e0d921ccc0890731160e02b858280070b3400145e78062025a2d3c05706cd164e2f383de8b07001c035457585de293205fc583017d07f60fe820083ff195c31c8514801b11ac1f0400380ae000c30485a703fe00340028a988007015c2ba8593000517662e385d88b0b161405f45a18b4206ba558c05701a2024c0358aaf8ae215f2556c40108a610ea2c0c5ed0b8e1602152c0e304ca0a92555c1bf03012aa60e68484954f06ac19645698ad217da300c6570c01192632586488be3195c2f84aa1838e0cba549c1bf030d16f60708a928ad715ac2de45a98c9e16a2321c1a90199081e0ec84a5040d16862d085718c8615c254fc6610b7915ee328857a949b14542a58a4d0c6d2a5e24c8a658a2a2a5c30a465994ca12622d5c6590a95169632885aa8ac7016c550455d831605ac05f80950b06193c2bc406d8b4a169c2ae85630ada175c03645878b0e02fa036ca9f00d92a9605f83670b0e174e32185d29547169c30485d695430764100458980b21622001c0690006049252fc04714bd16262c480be8b1f190c2c745898b1216440924a9f800e0d9a549c08302fe2a4a2c6c64f0b192a760c881249537193c2d245998ca216622e7c64f0b9d058e042816295330494034858d0c9e15b254bc6610c6d298e0448a62952b016409246218ac6169a2c5c6570c4107f62d380bf0ac6162a0fbc1f7003207f20b2c08502020592549c04b014d18ce27885678ace18ca52cc04914b12a460428164951f0f6423e4a8d839a0cc22dbc5b70b7907860f081e30a5515a62b4864c951714b42a74a89813a0ee2543c5310a8505c60a8817094ff150c2b286468ad715ac329c6530a951956541846e88e7152c2398a7f0ca92a162388a838c1a15962b286550a952a062f9840e94ff195c3064a7d837a046c0c045b78cc216da31dc63b0a2929ee1f685008be7192c2f945c38c0e184c2e14a798bde17fe33085fe8c8b17fc33086448b73192c2dc4a7785460a4c0664a758a32153a539c285049529c6141824c94df134c1c483b28c1f150c23783f98c92192c30743f187e203141fc4a6d87fa1032535c01700520d62534c30b05fd296e1a18a5a8b2318b42c84a67893a29962a586190c961962531c3d70731298602f80e9045601da52fc05f045e01da52ec53d0969296e04483d50721296602f80eb00ed295e1e8836c94ab146c2a74a538a8e0de4528c439149f152c2ff8a4d8cc2194a525c1df0495292632386178cae185a523c54b0b6218d432d4a4589b6153a521c54706f210fa520c10502c128fe2028407005928f62a482b1060e0bc251dc1df0506084251cc7f108561fd251bc7a508561ea251ac28b04b1) (ReplayFast.packedGroup 6 0x9cc2b1455d89b2153a0fec21503f912be03e855c800709dc00144ad895e147c256487b8712131a36ec4db014a0ee234cc53d0d311a9626b84d10725003e007800515651a8e1cd835e8d3f122424b469d83562a1234dc33515a11a660328063095d1a5e29b808e85a7018c030830d05a51a560fc826c800f15cc2ea800683fb09c40fe406d80da0802347c1d50cef09e410045798af217aa337c48f0951170e29f85548887110c54841e183c208320e7c1cf07d61202285c183030e03f454842f1891e142c2848ad309920dcc11c837d0b860bc2333c63f0c3e10f2302c61f0c09185e3238617092d198e245848d10f5195629e85528c4b122c24b45858a7e0c342ab43b787120eda2b5c48b15ee10f21e3c2db0c490dee26f848d08790ad626d80a504d50ace2a2848b0cb10046008868e847711e41f941758a7a1552092c52f0db9043e088866e8023004436c410b88a2154a047c489149902361ee865480f3293c5564011968e19dc34c8b5f05c2199c34e869f00222d8434d40118d2e198c2a4808300f2021c042815107fe152c329859f0bfe182c56b843b011a1a540488377135a26940ba81730476043c0858011024902361e381510cc6020c03c8087010a2d8c35280250d4608f41bd89ad13d615ac046808f032a144c15a82b3097e157c27185848d3f15242a585bb055e10c40e6814702121a7c0f882c4951b0a7c5464b6b839a0cb2012c0890106009400a84d316d52dd61a7849696bf2d7c170869c96e717dc20646998d320b8404180850cce2dbe0df81828d3315245b782e10d2e194c5ac85ff0d360544556869896e311942ac4b6f96de14d43494b6f885a152453f4b6d891e133a265c4d1099519de170867696c7135c5b14b6b86ba0eda5b4c083010e0a645a84b5f810602145af4b67821206125b2c54b0b3e05d25b1c08901060fa41da4b618112021422d844c96bf071c0c14b5d86f20df25adc3ff081d2d66044808516a52d5e245823d06f213025aac5bb0bf12d4e201844e94eb11442ab456b8a9215ac17b44cd89aa29d42664b5189b209aa5a7c63f0c36125a319c6330c7d2d3624584988cbb152432e44cb8112021c2654b4b860a155a5a4c6470a852abe018806b155e130a5a3c021018e04c25a2c1bf065915a62b4840e95032a042d54b0d961a1032358c5430c8e185c2b2850d09311a3e34782e10d612d0e14181df041d09fe13f81db0442083a5a0c04f0155197611e865c967f07940f3852a967b14ac0f383029677076c112820e967311a422b40ed81da066c0664b3781da067406642a784fa093415384d1098d2cce0cd8b32966b122c24d4b3385020c72272c4bd09c92cc604382850199040e0818a90965f01540164b2d81960314107801900ed2cae0cf810102612ca60d082f9050a0c72539c2f914e52c9e13380e301552c9618482b705f92c8e052818696430fd42404b13839a2c4a58fc04500ed2c76244849896370ff4213840e952f122454b459b8b36183258cc54b0b8a0bd258bc40308252c56268854e9627121423f8331156e0cb257bc4970c26188a1b0caf707510d5e1ab801b06c113ce31f856709e52c4607280aa961f013c1acc3ad067a0d62586c5f70c812c2e2f083a69613100c20a45f18be2185c24b851108192c1e2018416960b01ec03f86f6960702940ac8184960318fc30f84c095ff182c2d64afd848a0c0a57dc51d0a9d2be61c4844895ef182c2ee4af582b2112a579c29f0661047e08f841695e3182c32946bd88061122313c6270d7a151c5274639851a18e2577c55315db145c2a741c58a2e154a0dbc1c5036e033256ec1ab090122b608d84148def0a2c12d46bd8d7a189e31386f68e1304440ba46fd8bca1bc62da825c8d4314842a946278d42189c37e86e988b6154a35ec07d010210fc20086f08d5b0a6419846278c4e1af417487088c4f189c356854900fa01fc32982af153e0bda313c62715ba1bdc35080810616153c2ab852d0a3a1ba43848a690de210b42228533115a29fa56ec5470c4e01f40408a4f15ae2a2c374470786161552382c5e10c091bfe14c85008dbb0c142aa4689855e0bda313c6270e0e2b74268860b0e0a151432946278c4e1a2457386dd09a61c1456d86fe95cf020403d8ae68d131bfc2f285b500f601fc56d870509aa1a24574c1f104b92b6e040807f15b5189e040807b0c4e187c2f18ae909a61c142a2863e95d719243114295852a0caa574c6dd15cf0f741d34ae58aa20bfa571c07d00f62b860d68172954f114c55686010c1a2a9c23846a18e1214fc17086a095bf0f4c1f780cc95bb020403f84d10dfe1c1456dc48b09812b6626a854e95af0ffc21f458780b6175c2e986210b0e00241004ad5810603840664399872a0e6419e83b8958703bc5614ab386ce2acc0344ab5833a03bc55a409382de024a569c48f098d2b4601b8367156601aa4f1c9e3094a2772501c4db076d03a62218a40809303a40248a028b430c8c0c785a0859b064c1668a9481ab03f40cb817902bd00f606a803d0746025a0b1c15f02c60414224423789ee08da560c49515810d1e29f8552868b0d1c1a2852a959f0f441b84acd8c32180c1be4a03846201da4f4c2c313d1280650184a514012b2e1ec8370959301840d280cc958f134c2664ac589a2132a55ec06115792b0e23c81d09573)) (q (ReplayFast.packedGroup 6 0x5cc11d80af02fa105c289839b015e07ec19142db8a260e6c0b98b41015a02ac00c801b009a0b6c1cb839301960f3c12683228a1f056421cc44b0a520c0a191c51300fa01fc191834b13e2284c508817b0902281423586fb069e1b921a5c6cb03e216ca0f5c1ef03d61a1a191c07d010201ec03f83a913f217742f28159153e16d4287807d00fe1a2216dc01b00962c1c1cb423b81860314126802b0725085636780e900f601fc2a2834b042a08ec0f4854b0de20b6a11dc07f0102283c03d89cb0a2605cc1cd823b015e012c4f4423b810201fc03e89fd00f6272c0be89e8842b0d2c074843902e6020403d8a710476030c126824f003200ac0ee80e709ee038c4f040e7818a01f4040807b0b7a26944d889c113ae0be410a83230cd2039c11a84b30c4e0dc44f145bd818a144c1cd807d0102037c057821d13ea27cc2de8669046a12cc3138371140108760be82f9043908ee28980e902e629c41a584390736020403d8671134a19ec11d81f70ce6278233dc07b010213dc4f0423b80f602044e0807d1362068c4d289d7042a19a4339823500be140c1e98b3104760c8e040807b13b2275c4db832f06461b9c33d467380f6020425986270cb6278a338ca710a260e6c03e8081015a02ac00c8043009a012c126828504fa08744fa89f30b7a1a04334421d82ce020403d807f02f608742de86810ce619c43348afe8d031514040807f046a19d625986658cca189a334c67303e219c22dec5bd1332086450a45bd842a085c4cf421d941a286c4f38a191412266c10e85a0869703a428981730a8a0e6c058800b000202e403e808100f601fc1eb8393072a00ac00d834b068611140fd85bd135a27c44fd80ab164e037c4fb8997043a01a42b685cf06ce19962468b008b7b01f403d8a7104a20934061828501560bfc4d989af1356148c2d7c4a50962189a21cc51302e60e6c26e42db8cfa05ce26c86d281d31bb40b98513010201ec03f84d505b6151c07486830dea10e40f8834f04ba19941d440e982e60b6c35c84d501d21b6c289839b010201ec03f84450b7a254447485af015a1abc07080e305f20cba21cc4d500f601fc34186f50dc607c437e84388ccb16d42f245bd8db6144c0ac845b0d5e2b9c36345b3869e1a0216dc2db0b5f144c0b9807b01020ea421c8b790d8110e6040807b0a260e9c1ed83a9069a2b9c36384d500fa01fc21884850832104c0ce85bd08061c444d884c5135903a635a86ed09aa03a42a585b5160a19f2074c5130d6a10e437684d50b5e1b1c040807b0a8e1ae42d983a9069a068c074845b0e0605841a780fd082e1b8a2d9c5e50b6a2c1434645af95ce17942cf85b515c62c1433244398872135437644398d6a1b6c28984390d162c142d985b10bc61be4573867488731ad436d84510a2601f4040807b0b5e2c1433486bb0c7e194c2f085ff15ce0ea421c86c7069a0d3c341868108622c5a35dc5470a921ae434181590a1d16be228851300fa02042d785ad0b6616d430985ff0bc6152c21c8ae70a1a1b1c22d86830dea07c424c46b980fa020403f891f098a246a35ac6db08a2144c03e80810d7e135435d85ad0b6617fc2f1843915ce1ae433ac45b0d8d05ce0b986748d5f17942f085b50d5d19d6289808100f61c0433a83a9074e0f6c23e84310d6919d637684d50bca16d435d8b050cea154a35dc07b00fe19ec57486ba8e031bb426a851300f601fc3638ae70bca16d438085528ddb1b6c36746a182b21a8422546b596f21bb435a4b79869e1b2a376c2e90dd91be637c85470c7d1c0633a825b04ba0a2c373c1f10d7505ce36d851302e61b1c57385e10bca16d433c86af8dd61b9c26a86ae8dd7152431f46e78c7e152428746ab8a460bf233cc30b0ab1143e03d807f0d562ba433c417382e6073423f41738db610c40b9850f0d9519a638086868a1f1094289808100f60d3c1d485df0bc217cc206850f0c7d05ce289807d010201ec03f86eb09aa1a0437381f104ba16cc2ce85e3074e0f6c24081ab038e05cc334470189aa1c02346c45b0d0519d629f868d05c219d25bbc1c709012c2e0ac8af695e30c2c0ac8adb8aaa291e2918a688e072ddc37d46db8a26020403f86db15b60dec26086270a22195422885450c7e294c2f086f515ce116c37d46db8a8a2bc233fcb0b0c7d144e33f807b00fe1b6c26d84d709a61a1c38187010a8a291c12d828b0d762bc42a2807d010201fc1bd84c10c4e144c329853d153e155417b830b0d55291e2a28a4696ef116c37a462995b607c4378862895ff097457f8ada8dbf0adc16a467f96ee1b7c26a84d30cfd1b7e5bb86df09b62de434546df8dbe2de62a28af115b52dde03d807f03e209742d785b50c261264286854a96bf0c342e14b47804e005c0fc45a180661682036c0e50159003e007806c966b0144090488d869e2cd243ec83b02221cba221c88d069e21f2082c10508852bde201844a95a310b43584a7183be29c2388c17914811c3e1a3831c870f134c2498387098d1c2e38581eb03de1c42385c70b03e21c3a559cab3100e10a440f4ab3884e10ac4064a83809e029a4f5c2ad149919de2528676938f0ffc20641fd83aa07f223aca8308e9269603d8081138d157e0ca842100b1000e0c9800280270194009801f03f224da04ac16f0129076603f81d90abd025606980948ac7) (ReplayFast.packedGroup 6 0xb84406463189de18c22f2c71905ba1c8a2efc34f0122177a1d4c7b305ba2002140c67f0501095e1a786410b5604142f186130752095c44645df82220ea42ef85e50be6167c208870907f6053c225467f83e20aca33ec48b0a8a2d3a33dc5410dbd19de316880c8ceb0b743e8467385d61d22314c2e90c5119c61ed847c8cd30ba438f4667879e1402204c40902ba112a332c429109919361fe823a8c8b0d3c536434386860f541c9428382b20a0a318c2dd05d21ef2316c2dd0f7918a6173875e8c4f0b743e545e78d56155a2eec401149916f62a2848b0ccd0fde1e783f68b670f3c23e45af85c621aa2d0c11715750fe623883f90a85162e0ef88a8823f0d5408f40d581aa11fa0efc2e903bd161e17087968af30ba440b451387fa186227bc1b3019913d60de818289df0c4c29f855a898717dc30e4469949e2b5a1bdc53d0961040616b819f0202058210ac21506f5111e2448b4e8837162c31884ee8827123410e440d885620d21f2c3ff15ae29e4206438b80aa0d721b1c6450a850d861f28500863f0c7c193434b8c32188c26042db8c9a150a141ca5508950a06174880884770444540423790460b743ea40e985d203a211ac2dd0fad08ce44582e9100d08be174881a84570b843e7421d8a8a2c0210cc1ad08e908565758a86840f10b439941eb885a21aa0efc2e10f35076614c832a8363077c1418252835f223c17087ba82f310b4213885082e7065c0e840e581ca11a42368928820b15142458b0081db04445b240e985c21e72073c2e910410396493846b130902e60d38130816f153434a400781b2001a05ac3c11671016e02d81d881630a0407640938072024a006c0db001902be13a8206813300c431640958072025203ec19d158501a606884c2809b068c0824045808606ba007c2831495002e26c84d109ae002c00780c5015a02ac287801b072d003e26c84d109ae002c1ca83930a1e006c057400b8476037c05540018002134407486d2800303a4369804d00fa01ec0408001136201fc4e5821509b2002c06580e5049d002e10a804d0002003c03d80810a9a002c27a89e0801f136403e807b010226c403f89cb005629cc2ac400b80f602044ef800b13ba136403f89cb008a27040fb81dd001e093413e8502808b01ec04084d903622784007c4b306e1002e03d807f0102272c26c8a71134a02c400580b9016a02dc1b1800f138207dc0ee821303f6011c4f189950b0e169a007c363134a1364040807b0362278c31384b3095900060748513073605cc00084dc80130e541c98403067a105a000c0e902e60134289839b00f601fc00080c504760262000c0e9042a05cc0268513073602c40058009000202e403d807f001e011407381eb01960f3c1ea89d5139205e44dd821d132601a42b685cf15360d9c33b849f13a62cec4e2417980f601fc4e6807d135a274416189a302f226d4240846b0d0a07c437d41eb809a01fc03d8513073608540748173001e011404cc3930056006c0f5404580fa01ec538804501960f54126824f0056079c1cb8159089626ac4d989af0a4216ba022c395072600ac1a48af504a1003e36785450a26020403d800f008a0f6c33f4045809a03a410a817301ce01ec03f89d10a260e6c4e6821900360e4c1ea89c90132264c023804513760b0c4d14219809a01ec03f89cd01d208540b980e700fa26b44e885130736086406483d5139202644c9821d13760b0c4d180fd02820584090844707160d6c209421d83ee08bc1158502813302c4000809900d1086603d807f072600ac0f5c1fb13761b2c0f8867c81cf01ec03f821303d607dc4dd40998162002c05c807b00fe15b42bb85cf0bda0d940068421083626d44d3813b139d003e07481730d9e144c1cd854d010201ec03f8a7101be003c1ed84f5079e0e9c1c985dd0686026206fc019003609340658392801f03a40b98a710d9e144c1cd800f01ce032c1c9834301bd039e538851307360934015839307aa037e06f8545010201fc27b84ad0cc9037e2a2808100fe140c2f38664801f03a40b985130736003c01580df0726032c127400f81d205cc538804d0d9e144c1cd80b1017202dc03d824d03f6032c13e83930a060d0c07381b1137e270c4c889b9137a129410c800e836307ac33440e78a8a020403f867481bf03a410a817314e2013403e807b03ba037c4d480e585f2156206fc1eb0cd208dc1194099895a182c313848d0981013607482150a260e6c16d817309ba06c407280e10902037c07180c30d9e05cc289839b010201ec03f804d0132039c5118a21141611ac34286290df5039e06186cf14e20934127802b03ba039a026c0b10002020403f80af003201341268a23141e26745108a0b03d615e400641b18d9e05cc289839b09ba144c2a6839b0156013402180ad02ce15140588001016a01f4040807b00fe087451189fd141e26740bd81eb141601a42b985a3036211ac33f421d873602ac025804d008600640568a71049a0944142827d06c207ac334821d09ea08d210ec39b015a02ac021804d00960d845a085030696105c294821d05fd0d860b3807d010227cc50a899913ca283450b817b04321684503434b810201ec03f81eb0cd212cc313848d06960d84260432382b2113216dc0e9042a144c1cd82db018a03941ca83930056006c19e83490896))) (q (q (ReplayFast.packedGroup 6 0x2762a384350b560274156871886070bfc2a3830304720c5c24582b303e21dac3a58784862f1e3434087d685ff0bfc534830b05fa06fc18b42ff8c6202142f3811982b20bfc29684031616154408c431785f20cb2042c0850c5a0c5c33d82e106121f3218bc62d010a19ec391814f02b20c5c35383090cf51a9e216830b05c21f2455387c2862f021433d872302b20c5c0a788870c82181c55688828cf718b404282e905c218c43cd462d810a228c45482378a8a08dc391814f02b2227c5278aad112908de454854511461904303862d113e08dc33b8761112918b60ac8677046d161e5328b1c8a2714d41b1446985d2161a11ac4690ee108ce32a84ff156e13f203cc6bf0142122c03c88a0814316ac32087450c0e2ab43e540858e02021411980a105d2229444882350c621f4211ac3fd0916151429d89ea8143207c3b7881d0f022042042c6ab05d21aac31680850142109c16e86310f8d028631886bf0c8217dc2f383ff081e042416e86bf0f8e0274229814f0cf62a12042c6ab02b219dc11a862d02b219dc2a2848b0b56184c04281f10f0a144c3b5408582b219dc355862d111a0b743da86a90d4e021429480a1089d1aae316876d0c621e0c355425787fa095a3c1c1f115a219fc29a879c8edb18b440a882515660ff42a2848b161a19042d5834f0c0e1d14401879f056e19dc042814f155a2062316c76d05d218b2042c159010918b6442888f0a8a18b40a7815900f22222316c6770c591db640688050eda202c3c0cab30a6607c43b4c54314922d3204ec7d70f8e02743e54705869e20c21c2c70507490bb61768614814305641c280a0855b0ab43a2843987f610e2340c1f1055a1a023a2c2ad0a761862289c2ad0a76144a25fc14f030111d6213864487030f7423a424d891612fa050c0a10da5046659e824c814304640508184862f151c2a2889c813b2ab43038744810b0e04042824d06060bfc00f8285062e02721c0c46107021132232c3d708c91d9e302843c8ecb07c458e4761829e2ab23afc15916a51d2e15684010e9314ec526449d869e271c261849c84af0d3c12b47458a8a19023a0c0c907e518ce14586328dff293c37f473d8bfe10ea39dc3dd0ff91cd61828b448e470c2c56d471f87ae0e4a38cc2dd10291c4e0df8af28e230b743ff470985d21e42381c4510ca91c061858b448dff0ffc21d40ab8302061407080aa8dfb0ffc5214309964a29c429f83088df7151c2a288988df314d429887b88deb0b843d146f1857a0bf235dc6f10d760b7416f874a8de30ba417582e10e791b9e17482eb0e8910363738179081a210a373c8390dce218a376c1bf03022cac0a346e78852211a042c08500460932372c0ef15111b8e08d8a7d16820612180c2ff0602021c36946df810a021c18046db8f0e2ab43c246d3857a0afc01646cf810a020c0c246cb8a461c1a363ca470d411b06185832c8d7f151c2a288a08d771d04173879e8d5f14cc29a87c08d430c2c2ab46958ca617fc521430986121b7a341c3091689182630482e105d21e6221fc14f087d027604e80cc8d0316ac31f85b90b620b1412e808b16cd19ee0d581808cef0adc18982fe8ceb08e415b831305f907f62a381fc8c630adc189853f0c6119a6215884c8cc710041be458b83e2162a318c68305f9189e2a08491892214aa304c675103d179e31388188bcb179453f424d86060bfc142824c8bcb18ac1718a368bbf046c20b459d8a5a2ac22c5c5ab087316e430982c50872126a2bcc431162515760488ae088d30b743b54439869a042420b43a9880601540288416801719e400540ed89b21bfa005c00b09de1a04318800b80161954277867901da0ea421c88ab0fae228424485390a8e0ffc4f544398cf203b427780e8875313bc2c540ed8cf20a0407642578c4a05de5b9861c81db002c0bb80ed072a0e5c065802b087209342a9852f0a460dcc23e8303084a053c2a28257075110e62a985170ab905de0bb828189ae2bba0bbc00b06e60e541cb80cb0aa600ac2ac85230a5e0c2c57784d9049a0c0c0a7854507520a0412b842d08521e0c0bb887685031514234828084af151433f85650c8e150c3c0825707cb0d3c1f243a98c82181c56b8579113d0e9e30485d6850321e40bb8786841b12a425884b3041903b61e780ec84af1e1c33f889e843b070424041fd87fe2c320d7c2e10ecd0416104867a81db0fa41ca400b95de136400584ef0ab20c2c0d7867705021d94171876c80172bbc26b84d906e613bc2ac830b0d42002c2f280e910fe22a42ef878c80172bbc35085590616002c07684d706e6041439d81770e69041626b8373020a19a40bbc54504ad041627781de81db195426c837301da1c4c3c5850f0472104a076c4ef09b2037e17486aa8017059c57784ef0caa135c005800109b20dcc07680df0cc6087411c85e7061619fc1d440ed89de03b408282390bce0c2c34a86ae81db1da4170878881bf0244088854508120dcc31f864101da16c42f0859d029e0e9c0bb844b0872062c06d8349047229c406f83930826096c12e8121077607f44d046b982b60c5c22586b58a42155a357c7710d570b843b0469585ba0ba43b5468d87b611d227ac29f0655027604e84f48d170b843e94689853e1402343c3e909011a1653b833085430a8414880cc8d0729c436f46818f26) (ReplayFast.packedGroup 6 0x25402d81fb11de098c4aa407582d2001403a8073007e1dc4296835d0666084c25a8a5f045208c424f82c3126224b449b827106d2175c310812705c21c42111c223045b0b0c4a042259292145c28e891105b20b2c3c287c6807f089401f8968844b001403a8a5f058600fc49a4201908605e617487ee808320e4088872c80730b0c49d4005842605a4002803900de15cc2fe802f02f21e14217403f881600ba01cc039058622ea01cc169119e12d428c85170a5a0894017840b1186015432584b0805f14b43c28884800b084c296802f000a00cc01c8041007e233c46188b1117612d43258b0f044a08b424f88c5118e22f446083c504e20814551820082d31e0454681688cd714b411bc84302221cca0b4c1690397145c2aa4169884a072c3c082370f060c64189878708b611740b481c10cd61c8406682e9021d05a608481471592059404186cf02d219b23c3c4250f061c3a11bc2370f0b14b4174867a8f0706e40d4847e846f1e0421281090f06051c08482370e711e0e0e087398a5a22140888738839710943c083ef03951e06296840c8ee314b432547378a9a0f4c27e46ef89ee03340d18180821f042429686cf021e1bba0e5c1cb09091b86296873702222202335c52d0dc2044433547218a5a201408887208d8f0abc11e82f6833b06740cb86c6859f123c264424d851209320f0c4b103c20b3c29541e1850e0782195c30b0655041618981048be317c45a445938032164a3b7c3d715a51afe29e84aa8b43100c15b815d0b41183e29984530c1d0bb61ff848b069e125c1bc82ec875710045ae432d891e1afa147c3ab00962c42077c47d01de11fa0b4c169122e05bc46b416982da05a446c40b9817203ae186832c81730cc424280eb08fe069c1e980610172008400b80cd051e01da05cc0b908fd1db601a806a8ed72cfc125434186820d6a3b4c339078a0d9a3aec5350eb714cc3d246d7802e1b5a3a5c029002e134c1ad474985620bca0afc1a302bd1b5e014835a8b97036c2e5422781e2089c03b426989b209a2333c389089d16ce22d844a88b311642d984488cb30ef41ef46438d62141c28286588b330f5c1c844998cce131a1f6c3ed0c850936245861b0c3e093424c441b883610f207bc03301ee05a406b81550b3201aa02cc195083a0162127c3c506720d920f3c24f0496079c263447388a60f7423942d385a61b5a359c48b0b150b4e17482e105a61aca348c29703f50b4e16986908e8f0c1453a4745829e1bb23a0c5230a4205645728af48e7b057c225471982a22ab237dc1ab0d811bb615782f28ad315a42a1424d849a07a411c82688db7136414c84fe8d9715c40354007877e001a35fc4d109910ede0528a0281a7134c1db409381a6024a357c03700d51aae345832e8d5308cc0ba441588621052353c28b064d1a762a485648d2b1554345c311061e0332341c45b090111c60d684708d03132400784b08a83150410484aa8b3316642b740ff81fe0612180c02d02ae0c0213ec27d0a0119ee3f784290fe11996044866484fb09f426440c181821d02128c1dd04a119ce0d08a908ccb0cf4016405981ea0162327c349072118c617487428c5b1d7417388148c530ba4175874685770ae415d4609809e193a15dc2bb00590fce1e983f28367061c0c281b31521179e2f3880c8c0b1ffc3f7842d0fe9120e0e084828bcf0b9c3ad44f7837a13da285c6290ce6207a234c09b030506de0db80cd0136142a1f5c2e9101d0dfe1bf83b487330c4c2e1437f87320dfc53143098cca20fa181c8370852211211ac42504690aae17087a0846f2cac0c0423583821212117c53314fd08ae1a7883283bf122c3a441c78e7a194a0d7c45116ed04661a7882a81d311742ac40e788ba154a06fc1c70d8102861f583e3019902163028a4280f301e404288a305c21f34184822e810b01e406f88a9010a10ac449408580f2037c4548085056e1a2a042c07901be224c03c80df11520214074889d0142039a074c1af0231037e06f86cb01d1037e0748683010a03a408c80df00f2077c215822a83bf077c050822b85c21f0a0efc2e10f9103a631880df00f2077a06fc23700f301e4291870701be01e415b860881bf01e4294808501be109445640df80f2037c11582b70a461c1c074422b81be01e415b87d70a4608d435f822b06161a84228869d065908ae16e8824835f14a40ac81ae81bf01e42918707010a08ac245854500f20adc15585290b16037a11ac0790a52056404281af95ea113c230811b035d08ae042848b0a8a01e415b82ab046a2bc4115876b0f0a1e1c29d84010c32180c36d814f02362aaa11ac079056e08d4115c0850916151403c82ab0a52162a0d7c417030a0eb4004407980f206bc18188a5061208aa0d7c46900f202141818309035e07c43578769084a046c376446980f2021408c889b0df6224420085e70fa214ec23445e786120c0a234c48b13d50c5e2a28694860701e43188608813b0d4c20b4079860601e404e842b05c218c43e2409d8606027403c831705c2028418487c4862f0b8417486310f390c0e03c87010cfe18c406f42ff897e2ab2050ca6906160282156c1ed0ed102860a78aa6813b1c04318808500f2046423440798e0218c417f808500f2053c18140798a8e10d403c809d03e21e1420080a080f314442458079112d)) (q (ReplayFast.packedGroup 6 0x2be21a84451232062c296806b01ee15b42b988f70b2e168c025812102ce172c0aa893d01f204dc482402184aa0a64146829700ce01bc01b834d09b213ac1dc802111d6236c12f80b700d615dc2f6800d007a23b2049c39d0cb100f628c88f309920f0c38f83df073a239a010c01704aa00dc01e8021127500f601b852d00d602642b7816702de15ec59a803d11f901be01b8921124a0a9446c8021804200f2033c4fb0a32145c26c8067095612a403183d10072031c354406789f6019c13f894080cf00d427d8297051a0a644a082a504be02dc56789690d7626344a4895512de0b1c19a83cb015e129431740358a5a00d41ab40398536136431c8a99010600541364035852e136412a839b075e084c12f8aaf11b50086365857c802f005c1468027052e145c28e803901f60a6435d82d9041e127c16380fd01262d1c26c84eb004202e400e852d120a246449d8937153a0efc34d8595126a17b42bf8a6a80430a5c14c8093168e13ec4a0801d843e18c41114017852e145c28e803901f60a6435d82d7058e045407e8093168e00a400b801d00420a6c26c80d901ae03440338903122e248454e8035043e16442b9806e80cf14b4058819b027e07441f3847d11d60d741eb83b3015100e604980670a3a146c01c812b020e065c0a240b9894e13f201cc297053204b414b8b470126052400e80210c72075c01c8029002e13ac05c893b077614b41ae89350d5e15dc2f683e108ce10ca05cc51d0a36041c14c829701e62d1c0498149051a0074010863903ae00e40148017004e14b426c835d09fa0eec14484b7022602e42b6876c817312dc24f83bb0a2e16342e680b9042e02ec1ec85528177127c28c851709d608341638a950176139a111c86b03de1d5a10bc49f12d6253434d84a712e502e654d858d042e0b3405c868f0ac60b1c4af8b2912ad044e24f89151216044c35784a70ada241c54d82170d1d00e606c803911f9075e29683e7086505260498067052e0a640a4417b8a5a0f9c2064149825a05220b9c46d0a15024e14b8017053601dc049415f8a2e14740af40e592fe0394285412d825a1aea049c093119204a627d88ce8127005c014852d06ba024c14c829b052e095446788c311a60f0c35d812d116a0b1c07984b7093e075c462833506ce17442ea857b0b2200f454e81290abe22c445b841f119a05ec0b984771195075e09685170a3a129c16c40939172036c14c82970d760b1c14d80f3051a13ac04980fb01fa045445a88b703222a542ca85ed0446233408a81d701f6036c00e80210a2e14741ef83bb019a06a416b86ba83af00a400b852d07360d7c05488c3074622c2049c8b901b60a5c5a388bb05320a6c00b8029003a0084296828d09b213ac11288d30786024c2f483df07360d7c461839d0746231c45883d70dde02a2049c8d3116600a400e80210a32147428d82550b4a15ec04988b104c2132445f827503ae08fc25e88c707ae298c06684450256041a112c8b907b61204466846b0a15088e1e08029002e14b400683df073602a41af88d90746248a110c58107bd084e296826d016e0e2a0fdcb4304fe09b205bc02b003602da0fbc2c70d75075609e815f85b21aea093c27509c9008e1fe8429081d005600a80230d2207e2087c3790ece0df207ac083010e2d42075c53d0cdd037629e8490812b113c0af8448805f10ac017400790a20ba4161800503f60014161885105c2001c32187c2800f001c075403f890210ca003c03f021e025428c854d112a1ce437982c30566225c003827d093213da003c03f03aa205416e87c7000e025400280dc800f00fc00282c3130e050c09d800705ba19ac0df87fe81bb12e425a80f5027625fc4ac80dd024d00fe174803f102600140a6c2c30c8503d628b851d05b212e410484b4807f0254002854d007e25fc4ac80f50a020532008cb690021053625c84b501ba00fc002852d029a049e24f82130a2e14741638209128e0b64138812702722a6c465856d0cbd03d60fb803f8a5a073421940079302250448888cf01ea04a406c85910ae6001c357803f12dd080e16e87b083ef00144c34095851206ac00282c3012a080c39c81d50382205416e87c703ee0c1410388af063d081e296843284070ba404a82c3000a14b40a681f7065207ee321881283ef145c28e82d705aa04ec110893c812b02540b4811103aa0bac0df870c83ab06fc39c41698c5218b20a6c2e105d21edc3ca8111037e1c5a089c113121a242c06c869a80eb12c425b400580ea00bc0028095029a06fc285842d0c590536002809500ea1b8421687388227243c27d8908821b24ec27d89308173075410b820280eb00bc0e081cd0e720ba4390402f884a04240a6810900ea00ba04ac52d0eb20bac442402f884a051c296802f0172103203ac005084a04242058045030e04342428a59124625a420584250212153402280750972061c086848514b213ec49a809511c504362968111040e010204ac16f04de1c2a03ac04703f207740fb854d008a2984135407381da01e202dca65092d00fe4b480550ee100160028425021214b402d803f0299016e002805b06622984118822c80b714b401fc1cd08190016296800500e600fc1ab877106ba0e6c0158333067a01d44b7897b049e1744111857b1292089409c802f058624ac089810d1282) (ReplayFast.packedGroup 6 0xa5c14d80770036011428b851d09b20b640fd8a570171007e14b829b163d004e14b829903ee06ac0188035028a0a5c0058035006222d401088c90026005c14684d9003e02e40fd820f006e00ac1dd8370803f145c28e803105320a5c00580350d760b5c45a80211192004c00b84d9118a0efc01b81fb0416007c02881f8803f004c14b800b006a13640fd88b10042232406d8031116a007c03181ab051a095445d826d007600cc0d4803907ae1dbc46381b1073e0be404b88b702d6054a01bc18d01b614b4130804b02fa22fc45b807f01f2162413a88d2806b0a5c14c86bb052e004c00e801f0062008403181ab0a2e147414d828d09b20b5c03b80190086083c1368033035200e43b78313036100ce296803e803b011c00e403180260a5c14c86bb05a2072a010c013004200be27d800b005e006c52b402f844e233a010c4fb0026002c28c8517052e0a6c14684a9041e006403b88ce803f06ac14b829b003e00bc01080150f0213ec4c3402f835612140098063052e0a6401787810d760b440d58485003e0a5c14c84eb0d76256c4bf80e5025e063c06d803907760f6439b83d712da01244c5897700ba259c13d8081073a163a017c01f052e0a6c0d58021963e051a00fc1ab003e052a00ec1db03f1004e0d5801305320a5c00588bd003a251c28b851d0d760b6409a801511f20016002850a803b145c28e81d4802706ac28c8517052e0a640098061003a1aec0978039003e081c1f384810e6e0f6403a401f80c20a6414b800b0d7604bc01c81ab119600540bd817311910076009806103560a5c14c8135027a005400e88ff0d76142c097846d007205ec47e401d8356004c26c8299052e04f400a806102461aec285812f007200140b485170a5a0074373853307fa154c22884230bf60b6a00ec5190a2e14b42a9898b07a61cdc1eb83d900920ecc4b6837b12ce129422188a6800b14b4002802f084e179a00ac061090a11fc1f381a70071004e14b829902bd00360bf804a8017002c14b82990039002e01880d9052e0084019825f016e0054006828d09b213ac005801f006a238c35785770bda0f7c1dd83c1077e23b40098b36806b1364010803304be0a5c05b80310016007c06c852d09d601540fc81db11be23cc1e1864b07be23942f584a50ba615c42c185a6803f14b41cd86610736036402b84eb11c60e7435788e70ada15dc2f685cf11c201fc28c84c911e600f41a183c304ea23b447283e1017e0cd422a8364801700c41ed8297004200cc12f80b7002e1464296851b09b2095400f83b9006a0e7c1d189630132059c264800a806b0364557401f81b214b402a801e80630a5c010803304be13641098033002a00840068297051a00c401a88eb11e60f341e588ed00262ad201ac03101660a6414b8017001a00cc010825f016e095401a8aaf01320e6c0b3803700ca01f4033897d079a25e2033c3c9074225aa032c965074225d2018c02100ca09540688aaf004200c4032c8eb09f623ba018c39b052e0084019825f016e005c12a84eb006a00dc03283a1129e25ac018806b0ada1734093406592ea13ec4bd40378a5a146c0058167013100d612f851909b21322005c3930e3e0e5c064800b0e7900ce010800d00ae0a6c146829909b2095413688db010e01ec068803100d62abc04c856d02ce00cc49d803500fa251449a893f07420f3449c83cf157a24140ca80bf04f609e4499892d0336018c59840338042236c0688255155e0e8c49a802111b60344296825509d60d5c1cd894500d20f0c1104021806e0084019826504c214b426c84eb00ca027c052864b00cd019601b80210066099413084d909d60194051804f00cf24d44978519099225141a183c312720cdc0334065806e019401083db00660994130892f00fe003402b852d05360a3426c84eb01520e6c325894507660f0c13a83d50b1e062456a404b8096048201bc02104ca24dc1df803304c224bc275894500de01c449c84bd0672020c1cd803707bd020e296835680e3013c296835880df0994130892f128a008449b83bf0066020c006828d09d624d419a8067127201bc031892d094a1a6a037c1c507ae2cda033c39d012612f401bc5e90bb60daa010c26505120082019c26505120364010c10d1281003614b828d0532003406b80d112420a9446c400d8042019c2968297051a0a6412a800d12762594152825f00aa23ac05b801f8d462aba006c02100ce005c2968255006e01bc006892311c602640b3816f166a23ea006c29704be02dc29684d904aa01541af839b076a003455788d8801b0a5c02a81f903b6074c00f852d04be02dc1af839b002e09542758071166a2abc47088df11aa09cc019806b0ada15dc2d485ed047e00341ef80af097623b405e88d714c610d407b40718a5a0a5c05b835f073609540b381830132237c05785eb0ae2086c03840af89d600341ef88ed0776068c01c406f8a5a248449a88db0132059c0b788f700a7014c0904037804214b41328935009e0d640108265126a013c00b852d09d624e401b806b006623dc09080a506ad00de1de852d0aee17b41ef839b06ad00860338297051a0a6412a84eb006e01bc0108265127601ac2b885770bd602bc0498938815f099449d8261002e136427585ed001a24fc1eb80af01620e6c1ef83c3128902c628c84c90729)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4025812100a62cd409f81411226034c47880191286062c09a88d101a208444ae821f0006252a02ec45b0dd2148457c80fc807304bc0bf800108b619540b584ef003e141401984b5120221f403182c30d6100ce2688aed0dd1007e1918283098a143a000c17f0806000420b834d161210945ac852d025e05ac02e80cf02b62b6400f812b031e00cc1a9833d0072020435e844f01de1cc4228814f0ff220bc238859b0ab900ce169835b0cce0574019403982d605fc296840316b2000420b805d02b604ac067841506a60cf401c8132831f1de4077877a82570b4c29e848f0a560af415f86d30cca04ac17d844e803f0b4c0bf812f0ffe056c02e840316b214b40b582dd0f62062c29f82b70b42007c295415b80ba05fc0008403082e05ac1aa83a9009e01440ad883310d61dfc0f888dd01221ccc0ac86e282b705fc2018001082e05ac1a68b09084a04bc17487f705d60b8407787430f2204143fc4133905a0fc425a886907ba260a077c50d0c2e2a1a067c00102fe100c20a812f0fea0ba4431405d825e063a016c2d3158100060bf8403025e063c077844f05a605fc5ac812f031e04cc0b584030a5a03bc000852b05f6133a000c2d302fe03bc35e846116b204cc08e816b02b6057429685230a7e14f42a88a3906de0bf42638b15048e092451d800114ba0334016898f129625744898971019e0ccc13d8193094a0172077c2d302fe2d6408e816b071e03bc369824903160bf20c7c5450ff606361748872831705ac189812f03161e4417087fe831705ac189812f02cd06261c6808682ff151c42c8547025e05ee17487f2825f05ac2a2854702f605fc22d845d025e215a0bfc16b0a8e05fc42c87070a7e0b843d3417f82f605ac230817f025f0b4c18586df0e0e0cac3608523166e091c097417f82f611440b585450a0a217c43986690df60fe20bec4d109fd05ee33c816b82d615242e1817a82d715240b587d9061a05ee3c7854905c21faa0b9c2e10f1d05be170878f02db0c345a2416b8a920ba43f540ff8486029407f833f0692280a07fc2d3060200b417c80fe82d3151c528416785d2018a0b2cb1500f10116052804482c7070c234415f89aa2bec57e415585c21c5201fc53d007e195432b84b082a7118457b414b853a0724198414990ce19743bc400b80160fca024c1110091051e174871c828b0b843d5412d825a1dfa0a1c44107ae193a02ec05d07962a92009ca95083e004a087c48d09be043a09ec547088d04ee21480b0826f04dc3fe413987de140209bc2e910e904d606180cb164104ce249849501dd04be18582fc825b10b43bb412b89260e3c2674129876a2a0c1d9412788a219c41d2412396aa2d6a024c42d0092015208ac4b3017d044e0f981f5005904361708708820f0c1c3a441018dae105a07ec459013103ee3fb80f785d221aa079c2e90fe100ee22983dd007503be08b811d0059020e247808281cb134424c40bf817e05d2034c2d100d1036e24786be81b30a6413440d789a22b4a063c19f02c902fe34c8232817b118c35c40bb8572189a021c445008502e6027833d075a0d6a04fc4890852027a05bc34f085a17c2059c46f06fa0f6c1b983b2816314c453f409f813e29b2057c431115902a629f8677056e0c4c08040a382a2071a04fc4c3092d026e19e86a4813303bc1fa847c812f0d5c1ae804f0769024e231844d0892068435a4087819a1184226844902c6148429286a109de156c59484ce810b11842a9408395a6133c26a800e81030564055407f855e0b1203ec379010a10f203dc30d0aa901de2a482b103fd00c601885250ccd01d6382884080e3122429b851480df14f4073406b850e2ae2034c1a5050e0c72033c4d91515019607e816080c7080c3ff401f8926007c0f1802c80c3134c43d405f8a7a12da02bc389158901562168a7e80a31354122826c809314242828a80808f14cc29a87bf0a5e155418683ea808b136c13740438346119201fc48f096900f626c84db07e900ee1bc8385075500e62688341098d00de15781f10d8e08f4574816d058900d62148644806700b424a824900630e24563402f805a28fc04e402189a6136c03c401f8a4e147c16a401d89a62b4a00bc5530a3e131a00ac4a506cd004e2ca85d90409003631d8b2e8017135c27f40078136061a002c299052e002c00286bb002622e428b851d000e232c00682d900c2066401c817b002a146428b852d096e103454784b0802b002c00288ce801b001400581290026002c00288b9052e005c26c800d01720052006c52d03f609fc00688bb058622ca00ac0050016001c00988b9052e0a6446588c5002a1e1442840158a5a107c20688b5038204cc459866b08521b9a003c00500160a6414b801311721aec28b851d09b204fc09d88b305b20074003801f002a231200fc0b9096e13f200ac8b50a5a005200ec47b040d0056210843308ee2332002c29705321aec00f8013052e0a64017801d0272005447a8005124d0076017802105320a5c00f805f002e146428b851d05360a3426c814705b20b5c00e819b00720114596826d095213ec01881d1030a0be454884610e1d00c622e847c805f0a5c00f80130a2e14740a1813d05b2007449082c311e9008614b85170a3a13640228021027a0b640fd802f017100860098021027200543c089268043) (ReplayFast.packedGroup 6 0x13045ab8b1d04721dcc0f480d880d321cc24583ff069e0004312807d0c2a14bc29f8561006b0ac43d84015802a01745af87a30562210c41e84890df2000403b86370c8e186c58e8a8700d200d42064069896e1d3436d81ed0ee500d616981cd0996134414f868902720f9c355401596be00041a783ff002a21c43d88489056202f200acb5f09a20ffc1a7800100d21eb4158853500b602dc243885d098e0dcc4258035085217d42f783e50bc217fc0a883a50cc600543984069869e00042448531013e016c15887a48097214c41d886b07fe012c433837900d2219432a8b5f007e11443d5851306f901a61ff886b091a14c45af803f0f5601dc5a4402b80560832025c86b16be1eac29a883b0002012c02a885a80972d7c3d5886b00960b943a9404b85a61344366829f0d1204e41f3868b0ab211e419740138002004c429883710b216ac2f980b08027012c0098075040100a61ff834f000200a41bc848b05da189422886150c36154c2ff860b0a5e1bf426082ef0c6d00a6000844710d9004e100800f00960d5c1a783ff0112127c29e848f0caa035c0ba832d015611442cc837314b603740d4828509660df4014837b03c22a4418e860300d225ac4858961123a0b1c2f983cb01f2064400989c681130224025401785a6134427e817d0996005c2638ab70a3e1552044c34f000216ac0fe86130d3e034a025c019001e000441d886b07fe012c4338379062e294c228865510ca14c424685750825012e43583ff09a200fc02588650caa035c0ba845106e60c141be82f106c500fe01f886a810700042b286470a8600fe214884880331f8c3f587e10fba0d3c06d81fc801f0004007882b10661f6c413882d07fe0ba43f68089105e14f4019853500f61e82007c00f0002006441b883f10760de401f883d0a7a194c2ff855308a2198c41a403f9082137c2de4019801e006401f834f0106216442b86250c3a17dc058c0351089020e007801900ea00fa03ec10b05d901d61ff834f000218fc586861b069e18941848872807f214c43383ff0e06294a00cc03f00ea0d3c00c867d10d901d6429886710d621a443283ff06f2137c10a848d021e01f420d842503d611440a883db10b6120c397403f8fce1f8c3f087e90fca0de41a784df0ad5003e007803f091e14f42a98555035201343398103005214ac2cc854d098d016638186fe807f00fc4198827105e14c4019403f807e016441d8843107a14c441b8001055e023c02ec4011069016600784b506ae0174063834f13da0d3c000805910aa21c41ff80d080b30d3c0a7869f00b201d442c40598c3a17dc30a85ff07fe2b5c4e3843b08220dd420e819500b216542e38457016a119c1f88a2e80d7012c435403f8fc61f743f0834f0161003e00785290a4a148428d806b0156037404184b1068a00fa06dc7dd019f10a43ef40ab81d6036c52d808280d7003c1fd800100d620cc3ed882d011220ba035c00f019e02ac41d8843107a14c41fd800100d5037629081430aa502ae00783fb01560d3c06e40d181a22c3206ec001088e2c34069c87101a310a442540cf8fc603443ee40bd8a72016a044c53100d70abc047405d80020172025c001009500561ed81ae801f003c52d80151066209c01985310a6a20bc3d0848f06f603ac10484b8806700040194015801e296c00a80eb09720b4c2478a5b06f6082429e80890caa0f5c2aa80bd00d500560078a5b002a214c040c83710b2215408c8075813e211200ac053002a12d41ab800107fe02043f4887510de21a403a8531091227fc50f82ef00b502061ff8373000202ac1a783c70032217432081fd02d2178c2128126802b131400a805390860ba43f7803996be1bd200ac3ff096a0d5c01c84b500021f8c43588650a9e14c44c6896f09422afa007c00f16da000406784cd16da0d5c0008081000212d40558053002902f60a5868a80a712ec00083ff069e287c02989ff14560dd406882ef099e28cc243849304ea016c5658a29094602f43b440d1869e1fac3f2809f0fbd00660008446801f00640ba8001001e033e4198827105e14c4019ca7f085220a2007c019006605d4000808102ea0d5c00084b50156003c00ac83d0ee618fc30d8764801f003c25d834f144a28ac0298a1d06ea0ddc13b8a330cb628a42528015017b0e9c27440b1827a1f92055c001107601764358865009704ec424403389aa00ca01cc34f12d2153a019c1cb0a9d006600c8285060a08e400080390066092c0f280ab0096214c41b805d10a902ae06e854d15a5012e142824b092a0d5c00084b5098e15343b5852f0a7e1544029800300961e8c3ee883b107a20d415884890bb9012e000834f0096219420580b080bb0d3c2234039800220ac3ed8151163100ce26a803315b1006614283570072153426a876b049614bc29f853d14ba154400c805d0e561c9c3978725069e014a02ec0ab02120174155883280bb000402e808190a620dc42a8119088d01761ab805300061bd4025c3ff069e012a029ca31145610dc4ff404b909221ac21485688073153c019c519098d007e2968b1480031514000812f0ff615140c64003908608ac4354001800600042068003000210cc4578b150002000c219801f0a7a062c2aa401f896a2622001c00102fe05ac22d84090caa13bc05e801f006612d402e84250072)) (q (ReplayFast.packedGroup 6 0xb0c540401580de01dc421805d081a000453f85350029017603b884300de003c000845b00ba161421287a30a6a29fa03bc35700ee0fc403d883310ea000c43183dd08661034516407b80ee004c206800114fe16ac28385330c262dd44144077801e01bc02e842508b6161400980751066000c0008b0d0b5614443098b7480eb00042d58a7f0c2601d202ec45b00b901d6283853516ea1e82037c04b040101ae19284f280bb1ba404c852108b1012e009804b00ba00042d585f305d201a6419886308ea214202ec7ed0ffe181401587f48097003c009804b08b6000417487ed069e111c32a87f88097003c22d80010006111c023c65510e1004e07b87f7002620ea022c45b039a1a1a015c34f016e141c2848177092d006e3f5801980320b845af878e801f006c0078046804b153c28b82e100f61e8a00acb5f0f45003e00d800f002a0094206842507d22aa2012c01b001e005426b8001004a1b1442c85ab0c922a1c42a80bf09662d7c3a782e50f4d0096025801b008a0174015801b00ba012c1ff805905c2009202ccb5f02a9009600085650146191c2288a87004900ae435877f046e07c4015404b8036012c42c82e102da1e9a025c00f002a006c025806910c60ffc26b80010aca19040fe860d0c0e0d3402c80b280d30ffc02584d7000219042d581fd0c0e1844324834d150e0b8403480b308a219542c287ac80d32d7c3d4404b96c6012a02ec0010fc21fac0b7871b07fe08ea025c2d309ae153c28b83e901ce2ddc22f8a770a010116007801500360b4c5b4829909ae076435681c906c21a2a00dc01b0401009632a85530a7e1eb200dc025001e005400c804500360004025812d055e01740f8854b0b760b142058a6680bb07ac42d404b87fe135c000804b0ffe1fd40fe86530b5619041a685ff0c92184454380b30e061fe2025c3ff09ae0004174886303fa194c3208167069a17fc308853f021602ca022c01b001e0094206804a800b291428b8005008a0ad40ee805d04a6017e142855480bb0b4c522800501ea0ad428c851709ae155407282410a020fb42a9404b87fe000402e81fd0ca62a041a685ff0212012c11b405d87fe000417481fd0ca62a041a685ff0212044438e804b814a0edc0c28373087d006e00c8015001e012c02f801b00d2009200dc3e909ae0174212847d090a0dfc07081290036029a034c3e9046a00041ff83e909ae2c341a683b306e605a4228821c8037006c531405f85a62d8c1f484d7070e13f4280806908be11741b682a1096e017c247868080d312042ac85530a7e2cca025c00f0096005202ec02507fe01740a8811116b617bc2fc85ff0b3e10ec0b8845115b901760a3873280970fa426b8a45000a1402015c12300fd005600a802b008f00e4421402b802a003c023804b005621641ff82af00ba1dfc0f8806b00d21552035c0010a5e14f454b887080d32d7c3d881f100020c14034854b0b7617140df807f0dda042425f40698e6608dc0a8807f0b6e1d2202ec8590002291428b854b0b8a017437f87470dd901760a781510e6602945b7405b891619740928a4c80b3114c428402b802a2d7c170875b000200aa025c7eb009614cc3ef404b8002033c53f4047802a004e43580830a6a004a019c2e1002500561008015004b05ec42c4015801e005400c80fb0736000401986d510ea1ffc439867d056618fc2b2854b06a207a42d885c90b8a011c3d8802509b6170c3bf83050c660a2c11e86a705ea138427184af04b5009643a8873056607a43ff80010a96171402387b10cfa0d3431f867f0efe012c43983ff004a137c438840d05a61b64000806f0caa170c228845f0632028c0db8732809700041ff8a810212012c11b81c11645011e1588307147a041c32e823902a21dfc399803f89b6029413640338032005407d83ff00020ba43fd848b0b560abc30c80298a661fc2012c567049a13c200cc7eb05d21f6200ac01510b2011c000830314fd00561ff800f002a00a42698001006614fc2a585c5007e0064438848f15a613241b9823902d211442ad83050ca100661ff82e9004a181400083ff0031009616983870a7e134c01285c30aa60c6418d8451014205a41b98097076500fe000802907fe00fc157808f0a6e2142025c1e903e208dc3bf86dd076e011407883f6807f12241ff80010a622afa019c3ff09a6000401985650a96191c2e2803f00961ffc29a867b0a85012e51e823905c60b3c438403f8f5a2b4c1b9870302d100ce1ff8001091200cc1588539149900ce00087b10a6200ae53f84290f4900a600087e10fd60ffc06d8019829a2a0200ac8530fc61fdc2d787ab00d6219401f82d309a62b4c1c18373091e132429f83ff000201640b48a8103fa053c0a8845102120d34397855b06362cc4372818080272d7c3d5400f801e209c41980330a6620a2007c00f0032004c02580150a7a19540ba8b5f061e00a40158857106e216408c87a709160ac429a800100b60ff4422402b8caa11445af8001005620fc42187a306f2122c158853500ba2b32015c06905a605d4187831116be195429e807d0da21ebc29a80b710be01bc56f830914ee03b4281849d0efa12cc0f687548053134424780d70ede296c0158390802b012c040804b002a00a441f8843107a14c45af87a30562017424583790002186431b86230c36) (ReplayFast.packedGroup 6 0x18ac3ff87f10a66150c32386010012029458181850ec21fca004c7ed00121cec30787f2801b000c00a800702361b3c0068021014a2c0c5918185037a055c0138425115a10642028355005e03fc378803f04d60c5402382a8804f2c8c0d5800105d2218c42c885108a62a12006c003002a001c08d86cf0a5a00240138425115a10642908529080e10141a6859306b60034027805105d220cc431885910a200ec43940278006001c00082e91066218c42c885108a60232004c1590ebe054c0af8008800f046c29681c10a9e10c423f8485000e117401e401d87121d7a00ac0150d6e0ba436c401581f6000c08d80430a7e009c000803907f6100c2038015084a18ac20c82e9069a014c015802314cd0056000805f005601743f5886310a22164011877f055e114c00a867f02d221c44398373003900e608d8417069a22b4212852d0002017c08f809d007214ac2438b4e80530ba4014854280bf000402e87ff10ea20cc43183dd00d60e0202ec00105d2015611787f080a7000c202840702360d6c02781b28087009c00080630eba1792015c0a50365009e00b8002804b14942a0402383e21dfa00bc0af023610c40e0847f009a0602001c0530006008c02a8017061605d4012800b89ea12dc021830b09ea1b7c00582a3053200ac2aa85590a46147c23083d705fa29a40b08027054d002e19781c90ab2002c2814043833a1b02012c0030046015418586df06561b041518293037603a40124017861605d406f805d05320a7c03c84b70aaa005c2ac8523008629a202ec30b00ba1d042aa405d86160cbc0da870716e2156428f83d301ca01ca02bc0e90055015602a840d0006008c380800100ae21441fe82371501015e02a84330006008c185855516be148c52e8a69144e2cac4f782c900ba1eaa02ac00300460c2c5b5404b88b619e2011c02300061ffc007c399001d01261698694808f0b4c089400d85a60032017c2d3005d0116169868a80830b4c332403985a60aea01ac2d30af100ae1698a76804b0b4c066402380060e640b3401b85ba0e643d8401389da156c1828326801f0b843c8400583e20b7451a86750f61000e00280130006210c26b82e9004a1fba002c00f0026000c00280390056011400d8001006a008c428886310e61ccc1fe848b055e044458d85f50bde17e42d88a9f0ac216ec01b853b0efe1ec418681d88047008c02a800100921ca2011c001108e217c1fe853309160abc020863d0bee008a01ac00f0026000c0158045081a01b4002c00f0006004c01584d70a9e016c0028045003610342198035008e21cc3bf823d03e2254c128893c808f00042d58649150e011c02a884d0cfe1dd201ac2af0e6a0522015c00f0026000c015804b09ae0004206803510a20ff4540866b0a9d011e364884710be1ddc42e8533055a02fc2598750806b017c01a403985a6135c265838900ae011c01c8093048218e453d80868097135c22d83e90caa1a1c0dc855909fa14043878291096d00ae007801b0006004c002802b007203ec02587ff0efe21cc11e82af0dd607c432e85b106420962025c04b00bf03cc02ac0010a660152025c2e90fe900e626b838900ae01840f3851f00bd00ae22d82808007004c0078003040200ac16986c308b600e2015c843000220d4206822e800701a4001804b081a00aa036c00110920ff443e8a80805701b4015883310a2095c439402b800216ac03a8649061a05d4015406d800221ac117884880d30b4c0258013001e116c5b0803980fa0fbc1f38076800700e402583570026003c26884cb16be011c034840d086601bc03d806d00ea20cc001877f0e6602444ed406d80da02b4071850080f70b4c26580ed018218d4342406f96be0514435406985a6132c22d855900fa0fbc3454039801e004c025805b0072006c206806f02da000403a885110e601a43d883fd091617dc158853b0c7901be43582eb0e261d4a02dc2d309a2132c58a85170a3202142aa8553098e1a2c22282a3038606040b18183051e140201cc2d308b62d845bb80390a9e13e41f783e70d162a82015ca87105e00ac42e404785a6032c06280c9031100e622d81c4806b0004423864d0e59005624485370b0d004e00d800f0002004c00a8039108601bc023845108b6218c2068851150a0ff42b281ab15022c34306834d08de0f6c537887300f61dfc5af803500b501ee0848a45164619aa023c5850f620ac4421800110a20ff429d808f008d01be43a884300021ffc03788630aca16ac2a5860d0be616d403d8451081a2144542846f08e22c6c53681ab07b61ccc084834d030e29bc591808b10e61dfc11e86f680f7210c43180310f62103403d877f10a214fc0008653153e16ac2f985650b922c6c0848b4b0d4e01fc0d6873280ff1a9c0d58745030101ee4288001108616ac2f98b1b14da04241a6823716461b740d5868c806300043298a9f0562041c51e814f0472112c018885107f6077c439406f80de14bc374406f8ffe00042d58653153e01bc3d8853f0dd101be00082b1020e28f40a782390b6600c41fd88730916186201cc01300de01ec206805d007101ee0378013081a0174100406f801e005422d8b6100de01ec03ec1cd0d0501ee16981cf07c601de345855880df05e4007806f08521ba429f867b05c61e92037c01300bb00043218a7f0a12))) (q (q (ReplayFast.packedGroup 5 0x4428800705ce1d5c007887109121a5c1fd858a801f046c32a84b3004a082420b833b09590026174800f0011004e033852d02c9002600182e90fee0024315805c80131f641578001002e10c43f8871d002614cc3f98151080200243fc848900e218642e280070c060bcc29f87470875002632a8451014500160018009002a000431f861b0ca62a7c002801d0e662d7c3d886d900422c7416f88710eae14f40a587070aaa01243f583050e92154c0a8846110b1008636c802303de1d5c14a814b060a0c2c02287eb0e92053c0a8815310b1007617080030012001402c82eb16be00043298a9f0e7e1a4c0008035029600742aa852f146e29fa00ec693060a0c2c022878f0dda053c0a881530f4d00564358033001300243ff800f0029002607d8005002a0024001800705d200041738757020a21c4223834d162e02a200ac0150fb21ffc00e869d0c8e18ac014401d802a1f64002871d0012000c00080130fe21fcc20081510146194c2288a9f000e1bb429f8b4a802b00140048003000203ec17487eb0e66005443186410c0e001c00e88590e32214200ec52d0002100c5848b17022e04741a68095088e010405d8870802b1fac000801310a2216420081510146194c2288a9f020e0d1c3d8401388062c242d9845b01a9002600484250002004a004c009084a001400180150862001c1748863035a0004542845109dd00561748732801310940008009002701543ff4009800600240028425000203ec00a82e90fd621d44318851035a0e0454282190aca20cc22884530b922164201803115f21af43d8887306e614fc00985bc802b0004399822f0e5100262188002800f04340314005800e001436081bf0009001e0028003000e046c004400d88be1562004c52d0a9e00342908403080e06fc0048180801b105c1d88a92800f0014001852d0a9e001c26e811b037e061c00685210a3e105c2c980b91682030c12584ce801b06fc0c0800d0806101c004400d837e061c367852d0a9e105c2c9874b009e00b4593852b065e0c3416040078006046c00340098ce601342ab4007800a000c296854f037e061c1338330800b000c00080070012001443a884f10c210ac1174005800600540068007001201e400e811b000a1ffc3f8862b0fea1fcc29984530a860fe432381ab0c020bfa002c007002a000407d82e90efe152c2da8004801b04dc00380030012000400687ff0fe218ac117400d800e000c004811b0002003421288ad16121064202835b009e061c0d582e91066218c428847310b10036003800300be002608d81c10862061c24286090831001e09b8003002a001c08d800d0fea) (ReplayFast.packedGroup 3 0x34009800a801b167418586df00961c8c0068057154229040b0806502010036185800c801300245af80068013005c0048007000a000c0008011003200540b986530c7e16ac54f85b10b720b8400087a70ec6100c15780370b160bac3d784890e7e134408a87ac8033001400380170012000c170806700021e3c3d387150ec6016c20182af0d661eba00bc00716be006400a8009000a000c170852d00021d8c58a859d0ca61ebc3d0860b16ad00560028067000500260198007800e002400d87fe800f0024435800500061fac00080670efe001c39986530a962a7c2da85bb006e003e00f8872800f1dfc3f582af0ffe)) (q (ReplayFast.packedGroup 2 0x600480150efe1fac4358007000a000c2968a8b0b3a2c544198873004600045af87b0800308f40058651060a05d4438800105620bdc0a78539001a21642018153089e026c2ef400d847a122c5ab83790c4610e41a5400b891616fc2e086130b62187c24d8ae907421302004c00700120014001830b02ea) (q (ReplayFast.packedGroup 1 0x13d416f8756800300240008733002a1dfc3f5886b000a000c2ce88330046003c1578091091608f412e800b0b5a0bdc305814f02a2130442c837316a5) (ReplayFast.packedGroup 0 0x28007001200041858b5f0f62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16869 : (runProg 6 (evenMask 217) (s16869,get4 s16869 0) p16869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h46 h52 h54 h64 h76 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5602 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z7377,Z940,Z940⟩,(R u57 Z2095 57),Z3735⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5754 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1163 71),(R (R Z2504 u110 110) u128 128),Z4215⟩,⟨⟨(R u65 Z424 65),(R Z6163 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2928 u119 119) u128 128),(R Z4679 u114 114)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6682 u52 52),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1899,Z3380,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5639 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,Z7673,Z997,Z997⟩,Z2207,Z3803⟩,⟨⟨Z291,(R Z5833 u124 124),Z291,Z291⟩,Z1227,Z2625,Z4351⟩,⟨⟨(R Z491 u90 90),Z6294,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u28 Z1611 28),(R u121 Z2956 121),(R Z4982 u107 107)⟩,⟨⟨(R u71 Z745 71),Z6888,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1931,Z3471,(R (R Z5443 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5669 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1053,Z2332,Z3841⟩,⟨⟨(R u71 Z320 71),Z5986,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1282 u90 90),(R Z2741 u54 54),(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R u76 Z587 76),(R Z6394 u52 52),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u65 Z1695 65),(R u121 Z3059 121),(R Z5100 u124 124)⟩,⟨⟨(R u76 Z797 76),Z6953,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u7 Z1986 7),Z3594,(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5690 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u127 Z2441 127),Z3881⟩,⟨⟨(R u71 Z362 71),Z6054,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 (R u26 Z1398 26) 28),Z2828,(R Z4554 u107 107)⟩,⟨⟨Z647,Z6602,Z647,Z647⟩,(R (R Z1764 u100 100) u114 114),Z3323,Z5209⟩,⟨⟨(R u65 Z851 65),(R Z7025 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2055 u36 36),Z3675,(R (R Z5524 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5611 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z952,Z7417,Z952,Z952⟩,(R u121 Z2128 121),Z3756⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5766 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1182,(R u57 Z2509 57),Z4235⟩,⟨⟨Z440,Z6190,Z440,Z440⟩,Z1580,(R u57 Z2940 57),(R Z4703 u124 124)⟩,⟨⟨Z705,(R Z6695 u52 52),Z705,Z705⟩,Z1905,Z3386,(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5654 u36 36) u100 100) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R Z7801 u52 52),Z1006,Z1006⟩,Z2245,Z3809⟩,⟨⟨Z295,(R (R Z5858 u114 114) u124 124),Z295,Z295⟩,Z1233,(R Z2660 u119 119),(R Z4364 u124 124)⟩,⟨⟨(R Z517 u12 12),Z6338,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1640,(R u121 Z2963 121),(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨⟨(R u71 Z751 71),Z6918,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1949 u46 46) u54 54),Z3517,(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5674 u36 36) u100 100) u107 107) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,(R (R Z2342 u110 110) u125 125),Z3860⟩,⟨⟨(R u71 Z331 71),Z6010,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1347 28),(R (R Z2767 u119 119) u125 125),(R (R Z4488 u36 36) u100 100)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z6442 u52 52),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u65 Z1703 65),(R u62 (R u57 Z3131 57) 62),Z5120⟩,⟨⟨(R u76 Z801 76),Z6975,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u7 Z1993 7),Z3615,(R Z5482 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5695 u36 36) u100 100) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1124 u94 94),Z2459,Z4083⟩,⟨⟨(R u71 Z366 71),Z6079,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 (R u26 Z1407 26) 28),(R Z2851 u63 63),Z4571⟩,⟨⟨Z653,(R Z6622 u52 52),Z653,Z653⟩,(R Z1789 u36 36),Z3337,(R Z5216 u114 114)⟩,⟨⟨Z864,Z7112,Z864,Z864⟩,Z2070,Z3690,(R (R Z5529 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5618 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z7507,Z969,Z969⟩,(R (R Z2161 u46 46) u58 58),Z3762⟩,⟨⟨Z267,(R (R Z5800 u107 107) u124 124),Z267,Z267⟩,Z1215,(R u121 Z2548 121),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R u26 Z459 26),(R Z6226 u52 52),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u127 Z1589 127),(R u57 Z2945 57),(R Z4931 u114 114)⟩,⟨⟨(R u7 Z716 7),Z6717,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1919,Z3427,(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5660 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1015,(R Z7815 u52 52),Z1015,Z1015⟩,(R u76 Z2281 76),Z3827⟩,⟨⟨(R u7 Z302 7),Z5954,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u57 Z1248 57),(R Z2665 u119 119),(R Z4416 u124 124)⟩,⟨⟨(R Z545 u107 107),Z6358,(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z3020 57),(R (R Z4997 u36 36) u100 100)⟩,⟨⟨(R Z780 u12 12),Z6926,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1969,Z3531,(R (R (R Z5452 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5678 u36 36) u100 100) u107 107) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1074,Z2401,Z3868⟩,⟨⟨(R u7 Z335 7),(R Z6023 u52 52),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1384,(R u126 Z2800 126),(R (R Z4500 u36 36) u100 100)⟩,⟨⟨Z609,Z6471,Z609,Z609⟩,Z1732,(R u127 Z3256 127),(R (R Z5131 u36 36) u100 100)⟩,⟨⟨Z808,Z6979,Z808,Z808⟩,(R u71 Z2010 71),Z3644,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z5700 u36 36) u100 100) u124 124),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R u7 Z1135 7),(R (R Z2477 u46 46) u64 64),Z4123⟩,⟨⟨(R u71 Z370 71),(R Z6095 u52 52),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1469 u30 30),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4603 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6647 u52 52),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1817 u107 107),Z3353,(R Z5245 u124 124)⟩,⟨⟨(R u26 Z882 26),Z7308,(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z2077 u100 100),Z3708,(R (R (R Z5589 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5630 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z7582,Z976,Z976⟩,(R Z2188 u110 110),Z3778⟩,⟨⟨Z284,Z5819,Z284,Z284⟩,Z1223,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4336 u107 107)⟩,⟨⟨(R u76 Z477 76),Z6238,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u127 Z1597 127),(R u121 Z2951 121),Z4962⟩,⟨⟨(R u71 Z736 71),Z6800,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1923,Z3443,Z5436⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5665 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1023,(R Z2316 u46 46),Z3835⟩,⟨⟨(R u7 Z310 7),Z5970,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u121 Z1276 121),(R (R (R Z2718 u100 100) u114 114) u124 124),Z4439⟩,⟨⟨(R u76 Z577 76),Z6378,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u1 Z1672 1),(R u57 Z3033 57),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u76 Z791 76),Z6946,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z1976 u110 110),Z3566,Z5468⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5685 u36 36) u100 100) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1098 u30 30) u54 54),Z2429,Z3876⟩,⟨⟨(R u7 Z341 7),Z6042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1391 u92 92),(R u126 Z2813 126),(R (R (R Z4508 u36 36) u100 100) u124 124)⟩,⟨⟨Z635,Z6518,Z635,Z635⟩,(R Z1760 u100 100),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z5148 u107 107)⟩,⟨⟨(R u1 Z823 1),Z7003,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2021 71),Z3651,(R (R Z5509 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5730 u124 124),Z194,Z194⟩,(R u7 Z1148 7),Z2489,Z4199⟩,⟨⟨(R u1 Z398 1),Z6118,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1487,Z2920,Z4635⟩,⟨⟨Z679,Z6662,Z679,Z679⟩,Z1879,Z3372,(R (R (R Z5252 u36 36) u100 100) u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7335,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R Z2082 u100 100),Z3715,(R (R Z5593 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5606 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z7387 u119 119),Z941,Z941⟩,(R u121 Z2115 121),Z3737⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5755 u107 107) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1167 71),(R Z2505 u128 128),Z4223⟩,⟨⟨(R u65 Z430 65),Z6174,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1498 u94 94) u125 125),(R (R Z2929 u119 119) u128 128),(R Z4683 u114 114)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6683 u52 52),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1900,Z3382,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5641 u114 114) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z7675,Z999,Z999⟩,Z2212,Z3805⟩,⟨⟨Z292,(R (R Z5841 u114 114) u124 124),Z292,Z292⟩,Z1228,Z2630,Z4356⟩,⟨⟨Z493,Z6318,Z493,Z493⟩,Z1614,(R u121 Z2957 121),Z4987⟩,⟨⟨(R u71 Z746 71),Z6889,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1937,Z3472,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1054,Z2334,Z3854⟩,⟨⟨(R u71 Z321 71),Z5998,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 (R u26 Z1302 26) 28),(R Z2744 u54 54),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u76 Z590 76),(R Z6395 u52 52),(R u76 Z590 76),(R u76 Z590 76)⟩,(R u65 Z1698 65),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5115 u36 36) u100 100)⟩,⟨⟨Z798,(R Z6958 u119 119),Z798,Z798⟩,(R u7 Z1987 7),Z3595,(R (R Z5475 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1108,(R u127 Z2443 127),Z3914⟩,⟨⟨(R u71 Z363 71),Z6070,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1401 28),Z2829,Z4559⟩,⟨⟨Z649,Z6606,Z649,Z649⟩,Z1765,Z3326,(R (R Z5210 u36 36) u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z7026 u119 119),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2058,Z3677,(R (R (R Z5526 u36 36) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z7428,Z958,Z958⟩,Z2151,Z3757⟩,⟨⟨Z247,(R Z5772 u124 124),Z247,Z247⟩,Z1197,(R u57 Z2512 57),Z4239⟩,⟨⟨Z447,Z6202,Z447,Z447⟩,(R u127 Z1583 127),(R u57 Z2941 57),Z4904⟩,⟨⟨(R u7 Z707 7),(R Z6698 u119 119),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1908,Z3388,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5655 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,(R Z7806 u52 52),Z1008,Z1008⟩,Z2248,Z3818⟩,⟨⟨Z296,(R Z5864 u124 124),Z296,Z296⟩,Z1235,(R Z2661 u119 119),(R Z4399 u114 114)⟩,⟨⟨(R u76 Z520 76),(R Z6342 u52 52),(R u76 Z520 76),(R u76 Z520 76)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R u121 Z2964 121) u125 125),(R (R Z4994 u36 36) u100 100)⟩,⟨⟨Z758,Z6919,Z758,Z758⟩,Z1954,Z3519,(R (R (R Z5448 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1070,(R (R Z2344 u110 110) u125 125),Z3861⟩,⟨⟨(R u71 Z332 71),Z6014,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1349 28),(R (R Z2769 u119 119) u125 125),(R (R (R Z4491 u36 36) u100 100) u114 114)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z6443 u52 52),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u65 Z1704 65),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z5125 u124 124)⟩,⟨⟨(R u76 Z802 76),Z6976,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u7 Z1996 7),Z3619,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1126 u94 94),Z2463,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z367 71),Z6082,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 (R u26 Z1409 26) 28),Z2878,Z4575⟩,⟨⟨Z654,(R Z6626 u119 119),Z654,Z654⟩,(R Z1790 u36 36),Z3341,(R Z5220 u124 124)⟩,⟨⟨(R u26 Z875 26),Z7176,(R u26 Z875 26),(R u26 Z875 26)⟩,Z2071,Z3691,(R (R (R Z5530 u36 36) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5619 u107 107) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z7509,Z970,Z970⟩,(R Z2183 u110 110),Z3763⟩,⟨⟨Z268,(R (R Z5803 u107 107) u114 114),Z268,Z268⟩,Z1217,(R u121 Z2550 121),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨(R u26 Z460 26),(R Z6227 u52 52),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u127 Z1592 127),(R u57 Z2946 57),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z722 7),Z6719,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1920,Z3428,Z5433⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5661 u36 36) u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1017 u92 92),(R (R Z7817 u52 52) u119 119),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3829⟩,⟨⟨(R u7 Z306 7),Z5958,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),Z2699,(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R u76 Z573 76),Z6366,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1659,(R u57 Z3021 57),(R (R (R Z5000 u36 36) u100 100) u124 124)⟩,⟨⟨(R u76 Z785 76),(R Z6931 u119 119),(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z1971 u110 110),Z3533,(R Z5458 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5681 u36 36) u100 100) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1075,Z2402,Z3873⟩,⟨⟨(R u7 Z336 7),(R Z6026 u119 119),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1388 u92 92),(R u126 Z2806 126),(R (R Z4503 u36 36) u100 100)⟩,⟨⟨Z620,Z6478,Z620,Z620⟩,Z1743,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R (R Z5132 u36 36) u100 100) u114 114)⟩,⟨⟨Z811,(R Z6980 u52 52),Z811,Z811⟩,(R u71 Z2012 71),Z3645,(R Z5495 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z5703 u36 36) u100 100) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u7 Z1141 7),(R (R Z2478 u46 46) u64 64),(R Z4167 u114 114)⟩,⟨⟨Z387,(R Z6098 u119 119),Z387,Z387⟩,(R Z1470 u30 30),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6650 u119 119),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1871,Z3355,(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z891,Z7314,Z891,Z891⟩,(R Z2078 u100 100),Z3710,(R (R Z5590 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5632 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),Z7599,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2194,Z3780⟩,⟨⟨Z287,(R Z5821 u124 124),Z287,Z287⟩,Z1224,(R (R Z2585 u54 54) u58 58),Z4340⟩,⟨⟨(R u76 Z479 76),Z6247,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u127 Z1598 127),(R u121 Z2952 121),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨(R u71 Z739 71),Z6812,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z3452,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1028,(R Z2318 u46 46),Z3837⟩,⟨⟨(R u7 Z314 7),Z5974,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1277 121),Z2719,(R Z4447 u114 114)⟩,⟨⟨(R u76 Z579 76),Z6382,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u65 Z1689 65),(R u57 Z3034 57),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z794,Z6947,Z794,Z794⟩,Z1977,Z3570,Z5469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1100 u30 30) u54 54),(R u127 Z2430 127),Z3877⟩,⟨⟨(R u7 Z343 7),Z6046,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1392 u92 92),(R u126 Z2818 126),(R Z4531 u114 114)⟩,⟨⟨Z641,Z6586,Z641,Z641⟩,(R (R Z1761 u100 100) u114 114),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z5155 u124 124)⟩,⟨⟨(R u65 Z840 65),Z7012,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2030,Z3663,(R (R Z5521 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5738 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1149 7),Z2498,Z4203⟩,⟨⟨(R u65 Z415 65),Z6138,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1490,Z2923,(R Z4651 u114 114)⟩,⟨⟨Z680,(R Z6666 u52 52),Z680,Z680⟩,Z1888,Z3373,(R (R Z5253 u36 36) u100 100)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z7336,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2083,Z3722,(R (R Z5594 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5608 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z7399,Z942,Z942⟩,(R u121 Z2117 121),Z3738⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5759 u107 107) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1169 71),(R (R Z2506 u110 110) u128 128),Z4227⟩,⟨⟨(R u65 Z431 65),Z6178,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1553,(R u57 Z2938 57),Z4695⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6690,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1902,Z3384,(R (R Z5283 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5648 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,(R Z7774 u52 52),Z1000,Z1000⟩,Z2242,Z3806⟩,⟨⟨Z293,(R Z5848 u124 124),Z293,Z293⟩,Z1229,Z2632,Z4360⟩,⟨⟨(R Z514 u12 12),Z6330,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u28 Z1623 28),(R u121 Z2961 121),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨(R u71 Z748 71),Z6901,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1945 u46 46) u54 54),Z3498,(R (R (R Z5445 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,Z2336,Z3858⟩,⟨⟨(R u71 Z322 71),Z6002,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2755,(R (R Z4484 u36 36) u100 100)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z6398 u119 119),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u65 Z1700 65),(R u62 (R u57 Z3129 57) 62),Z5117⟩,⟨⟨Z799,Z6959,Z799,Z799⟩,(R u7 Z1990 7),Z3596,(R Z5477 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1114,(R Z2449 u107 107),Z4055⟩,⟨⟨(R u71 Z364 71),Z6074,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1403 28),(R Z2849 u63 63),Z4563⟩,⟨⟨Z651,Z6610,Z651,Z651⟩,(R Z1787 u36 36),Z3331,Z5212⟩,⟨⟨(R u65 Z854 65),Z7089,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2059,Z3679,(R (R Z5527 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5615 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,Z7495,Z964,Z964⟩,(R (R Z2157 u46 46) u58 58),Z3759⟩,⟨⟨Z261,(R Z5781 u124 124),Z261,Z261⟩,Z1212,(R u57 Z2518 57),(R Z4247 u124 124)⟩,⟨⟨(R u26 Z450 26),Z6206,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u127 Z1586 127),(R u57 Z2942 57),(R Z4912 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z6710 u52 52) u119 119),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1911,Z3422,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,Z7808,Z1009,Z1009⟩,Z2254,Z3823⟩,⟨⟨Z297,Z5931,Z297,Z297⟩,(R u57 (R u26 Z1239 26) 57),(R Z2662 u119 119),Z4403⟩,⟨⟨(R u76 Z522 76),Z6350,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u126 (R u121 Z2997 121) 126),(R (R Z4995 u36 36) u100 100)⟩,⟨⟨Z774,Z6920,Z774,Z774⟩,Z1957,Z3527,(R (R Z5449 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1072,(R (R Z2345 u110 110) u125 125),Z3863⟩,⟨⟨(R u71 Z333 71),Z6018,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1358,(R Z2770 u125 125),(R (R (R Z4492 u36 36) u100 100) u114 114)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z6446 u119 119),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1712,(R u126 Z3204 126),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u76 Z803 76),Z6977,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u7 Z1997 7),Z3620,(R Z5488 u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5698 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1127 u94 94),Z2472,(R Z4088 u107 107)⟩,⟨⟨(R u71 Z368 71),Z6090,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1447,Z2888,(R Z4583 u124 124)⟩,⟨⟨Z657,Z6638,Z657,Z657⟩,(R (R Z1813 u100 100) u107 107),Z3351,Z5237⟩,⟨⟨Z877,(R Z7270 u52 52),Z877,Z877⟩,Z2072,Z3696,(R (R Z5587 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5623 u107 107) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,Z7516,Z971,Z971⟩,(R Z2185 u110 110),Z3775⟩,⟨⟨Z269,(R (R (R Z5805 u107 107) u114 114) u124 124),Z269,Z269⟩,Z1219,(R u121 Z2551 121),Z4328⟩,⟨⟨(R u76 Z467 76),(R Z6230 u119 119),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u127 Z1594 127),(R (R u57 Z2948 57) u58 58),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6725,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1921,Z3430,(R Z5434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z2295,Z3830⟩,⟨⟨(R u7 Z308 7),Z5962,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u57 Z1254 57),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4423 u36 36) u100 100)⟩,⟨⟨(R u76 Z574 76),Z6370,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u1 Z1663 1),(R u57 Z3022 57),(R Z5010 u124 124)⟩,⟨⟨Z787,Z6934,Z787,Z787⟩,(R Z1974 u110 110),Z3534,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5682 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2408,Z3874⟩,⟨⟨(R u7 Z338 7),Z6030,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1389 u92 92),(R u126 Z2807 126),(R (R (R Z4505 u36 36) u100 100) u124 124)⟩,⟨⟨Z621,(R Z6486 u52 52),Z621,Z621⟩,Z1756,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R Z5134 u36 36) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z6981 u119 119),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2016 71),Z3647,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z5705 u36 36) u100 100) u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u7 Z1145 7),(R (R Z2480 u46 46) u64 64),Z4195⟩,⟨⟨(R u1 Z389 1),Z6110,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1471 u30 30),Z2916,(R Z4627 u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6654,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1873,Z3357,(R (R (R Z5249 u36 36) u100 100) u107 107)⟩,⟨⟨Z902,Z7326,Z902,Z902⟩,(R Z2079 u100 100),Z3712,(R (R Z5591 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5634,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z7610 u52 52),Z982,Z982⟩,Z2196,Z3782⟩,⟨⟨Z288,(R Z5824 u114 114),Z288,Z288⟩,Z1225,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4344⟩,⟨⟨(R u76 Z481 76),Z6262,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1600,(R u121 Z2953 121),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R u71 Z740 71),Z6823,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1925,Z3456,Z5439⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5667 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R Z2319 u46 46),Z3839⟩,⟨⟨(R u7 Z315 7),Z5978,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1279 121),Z2735,Z4451⟩,⟨⟨(R u76 Z581 76),Z6386,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u65 Z1692 65),(R u127 (R u121 Z3055 121) 127),Z5089⟩,⟨⟨(R u76 Z795 76),Z6948,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1981 7),Z3589,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5688 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1101 u30 30) u54 54),(R u127 Z2435 127),Z3878⟩,⟨⟨(R u7 Z344 7),Z6047,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 (R u26 Z1395 26) 28),(R Z2821 u114 114),Z4535⟩,⟨⟨Z644,(R Z6595 u52 52),Z644,Z644⟩,(R (R Z1762 u100 100) u114 114),Z3318,(R (R Z5163 u107 107) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7016,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2044,Z3671,(R (R Z5522 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5745 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1158 71),(R (R Z2501 u110 110) u128 128),(R (R Z4207 u36 36) u100 100)⟩,⟨⟨(R u65 Z418 65),Z6150,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2925 u119 119) u128 128),Z4655⟩,⟨⟨Z683,(R Z6670 u119 119),Z683,Z683⟩,Z1894,Z3375,(R (R Z5254 u36 36) u100 100)⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z7337,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,(R u57 Z2086 57),Z3729,(R (R Z5595 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z7405,Z943,Z943⟩,(R u121 Z2119 121),Z3739⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5762 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1172 71),Z2507,(R Z4231 u114 114)⟩,⟨⟨Z436,Z6182,Z436,Z436⟩,Z1554,(R u57 Z2939 57),Z4699⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6694 u52 52),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1903,Z3385,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5653 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R Z7792 u52 52),Z1002,Z1002⟩,Z2243,Z3808⟩,⟨⟨Z294,(R (R Z5855 u114 114) u124 124),Z294,Z294⟩,Z1231,Z2649,(R Z4362 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6334,(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2962 121),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨(R u71 Z749 71),Z6905,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1948 u46 46) u54 54),Z3505,(R (R Z5446 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1064,Z2339,Z3859⟩,⟨⟨(R u71 Z324 71),Z6006,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1341,(R (R Z2766 u119 119) u125 125),(R (R Z4487 u36 36) u100 100)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z6434,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u65 Z1701 65),(R u62 (R u57 Z3130 57) 62),(R Z5118 u107 107)⟩,⟨⟨Z800,Z6965,Z800,Z800⟩,(R u7 Z1992 7),Z3613,(R (R Z5479 u107 107) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5694 u36 36) u100 100) u114 114),Z141,Z141⟩,Z1118,Z2454,Z4064⟩,⟨⟨(R u71 Z365 71),Z6078,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 (R u26 Z1405 26) 28),(R Z2850 u63 63),(R Z4567 u114 114)⟩,⟨⟨Z652,Z6614,Z652,Z652⟩,(R Z1788 u36 36),Z3335,Z5215⟩,⟨⟨(R u65 Z856 65),Z7101,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2064,Z3689,(R (R Z5528 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5617 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,Z7506,Z966,Z966⟩,(R (R Z2159 u46 46) u58 58),Z3760⟩,⟨⟨Z264,(R Z5784 u124 124),Z264,Z264⟩,Z1213,(R u121 Z2544 121),Z4316⟩,⟨⟨Z458,Z6214,Z458,Z458⟩,(R u127 Z1588 127),(R u57 Z2943 57),(R Z4915 u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z6711 u52 52) u119 119),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1914,Z3425,(R (R Z5419 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5658 u36 36) u100 100),Z35,Z35⟩,⟨Z1012,(R Z7810 u52 52),Z1012,Z1012⟩,(R (R Z2267 u12 12) u36 36),Z3824⟩,⟨⟨Z298,Z5939,Z298,Z298⟩,(R u57 (R u26 Z1242 26) 57),(R Z2664 u119 119),Z4407⟩,⟨⟨(R u76 Z525 76),Z6354,(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1656 u94 94) u128 128),Z3018,(R (R (R Z4996 u36 36) u100 100) u114 114)⟩,⟨⟨(R Z779 u12 12),Z6925,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1963,Z3530,(R (R Z5450 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1073,(R (R Z2346 u110 110) u125 125),Z3866⟩,⟨⟨Z334,(R Z6022 u52 52),Z334,Z334⟩,Z1378,(R (R Z2771 u119 119) u125 125),(R (R Z4499 u36 36) u100 100)⟩,⟨⟨Z599,Z6462,Z599,Z599⟩,Z1729,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5130 u36 36) u100 100)⟩,⟨⟨Z804,Z6978,Z804,Z804⟩,(R u71 Z2007 71),Z3642,Z5490⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5699 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R Z1128 u94 94),(R (R Z2475 u46 46) u64 64),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z6094 u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1464,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4584 u124 124)⟩,⟨⟨Z663,(R Z6646 u52 52),Z663,Z663⟩,(R (R Z1816 u100 100) u107 107),Z3352,Z5240⟩,⟨⟨(R u26 Z879 26),(R Z7288 u52 52),(R u26 Z879 26),(R u26 Z879 26)⟩,Z2076,Z3707,(R (R Z5588 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5626 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z7533,Z973,Z973⟩,(R Z2187 u110 110),Z3776⟩,⟨⟨Z270,(R (R Z5812 u107 107) u124 124),Z270,Z270⟩,Z1221,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4332⟩,⟨⟨(R u76 Z470 76),Z6234,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u127 Z1595 127),(R u121 Z2949 121),(R Z4957 u107 107)⟩,⟨⟨(R u71 Z733 71),Z6767,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1922,Z3441,Z5435⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5664 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1020 u92 92),Z2310,Z3833⟩,⟨⟨(R u7 Z309 7),Z5966,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u121 Z1274 121),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨(R u76 Z576 76),Z6374,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u1 Z1666 1),(R u57 Z3032 57),(R Z5022 u107 107)⟩,⟨⟨Z788,Z6940,Z788,Z788⟩,(R Z1975 u110 110),Z3563,(R Z5464 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5683 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1082,(R Z2426 u63 63),Z3875⟩,⟨⟨(R u7 Z339 7),Z6038,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1390 u92 92),(R u126 Z2812 126),(R (R (R Z4506 u36 36) u100 100) u124 124)⟩,⟨⟨Z631,(R Z6490 u119 119),Z631,Z631⟩,(R (R Z1759 u100 100) u114 114),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R (R Z5136 u36 36) u100 100) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6986,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2018 71),Z3649,(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5718 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1146 7),Z2487,Z4196⟩,⟨⟨(R u1 Z392 1),Z6114,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1472 u30 30),Z2917,Z4631⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6658,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1876,Z3359,(R (R Z5251 u36 36) u100 100)⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z7332,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,(R Z2081 u100 100),Z3713,(R (R (R Z5592 u36 36) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5636 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z984 28),(R Z7665 u52 52),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2198,Z3801⟩,⟨⟨Z290,(R (R Z5826 u114 114) u124 124),Z290,Z290⟩,Z1226,Z2613,(R Z4348 u114 114)⟩,⟨⟨Z484,Z6271,Z484,Z484⟩,Z1606,(R u121 Z2955 121),Z4980⟩,⟨⟨(R u71 Z742 71),Z6833,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1928,Z3458,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5668 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1046,(R Z2320 u46 46),Z3840⟩,⟨⟨(R u7 Z317 7),Z5982,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1280 121),(R Z2740 u54 54),Z4455⟩,⟨⟨(R u76 Z585 76),Z6390,(R u76 Z585 76),(R u76 Z585 76)⟩,(R u65 Z1694 65),(R u127 (R u121 Z3057 121) 127),(R (R Z5090 u36 36) u100 100)⟩,⟨⟨(R u76 Z796 76),Z6952,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u7 Z1984 7),Z3593,(R Z5473 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5689 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1103,(R u127 Z2437 127),Z3879⟩,⟨⟨(R u71 Z361 71),Z6050,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 (R u26 Z1396 26) 28),Z2826,Z4539⟩,⟨⟨Z646,(R Z6598 u119 119),Z646,Z646⟩,(R Z1763 u114 114),Z3319,(R Z5176 u124 124)⟩,⟨⟨(R u65 Z849 65),Z7022,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2053 u36 36),Z3674,(R (R (R Z5523 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5748 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1161 71),(R (R Z2503 u110 110) u128 128),Z4211⟩,⟨⟨(R u65 Z422 65),Z6154,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1496 u94 94) u125 125),(R (R Z2926 u119 119) u128 128),(R Z4675 u114 114)⟩,⟨⟨Z689,Z6674,Z689,Z689⟩,Z1898,Z3376,(R (R (R Z5256 u36 36) u100 100) u124 124)⟩,⟨⟨Z938,(R Z7375 u52 52),Z938,Z938⟩,(R u57 Z2089 57),Z3733,(R (R (R Z5596 u36 36) u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16869 ok16869)
