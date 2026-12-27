import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s24203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997876691861528) (lf 57349) (lf 57349)) (node (lf 7449468967) (lf 9371954895824997842998) (lf 7449468967) (lf 7449468967)) (lf 122610379350219) (lf 3309867)) (node (node (lf 385035) (lf 112155286732840) (lf 385035) (lf 385035)) (node (lf 136352328261814) (lf 1144040757645852744) (lf 136352328261814) (lf 136352328261814)) (lf 15504007363) (lf 3162463)) (node (node (lf 12416393365) (lf 819749695013699628) (lf 12416393365) (lf 12416393365)) (node (lf 117111747289221) (lf 1103496268921569316) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 1116976279800709144)) (node (node (lf 55528894341157) (lf 1035933474257109044) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 828753600967917590) (lf 16040845519) (lf 16040845519)) (lf 1153061708850118846) (lf 105559827677195))) (node (node (node (lf 1597603) (lf 1143997876691959832) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430828) (lf 918839883811356736) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 15101305051) (lf 3522869)) (node (node (lf 14026940557) (lf 981890277923356712) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956087) (lf 1117004865827799116) (lf 69823350956087) (lf 69823350956087)) (lf 15504007367) (lf 3457383)) (node (node (lf 12684796045) (lf 918828887084433452) (lf 12684796045) (lf 12684796045)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (lf 1108019663920054450) (lf 94562832187399)) (node (node (lf 88859811120685952352403462) (lf 1144026463994478644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745107) (lf 828753601907441700) (lf 1745107) (lf 1745107)) (lf 3260675) (lf 981896878281670732))) (node (node (node (lf 188423) (lf 1143997876692123672) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 9150593972437638709312) (lf 12282388643) (lf 12282388643)) (lf 12913288357932668928030) (lf 3522881)) (node (node (lf 46732801122323) (lf 112156897542184) (lf 46732801122323) (lf 46732801122323)) (node (lf 1144019320927797406) (lf 1144030862041186388) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15168258218) (lf 3539321)) (node (node (lf 10671579287) (lf 954857685714108460) (lf 10671579287) (lf 10671579287)) (node (lf 59928820162635) (lf 7010456379322219577356) (lf 59928820162635) (lf 59928820162635)) (lf 17114783975) (lf 105562444922932)) (node (node (lf 11611234467) (lf 136347495727156) (lf 11611234467) (lf 11611234467)) (node (lf 12544308438262509764628) (lf 999900283486847014) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326223) (lf 1144030862041055243))) (node (node (node (lf 1663115) (lf 9150620972045170425880) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 1035944469373550664) (lf 105015777091735) (lf 105015777091735)) (lf 9371954918371161129118) (lf 3178833)) (node (node (lf 10671562903) (lf 1144037459110920232) (lf 10671562903) (lf 10671562903)) (node (lf 13624713411) (lf 1144037459110953056) (lf 13624713411) (lf 13624713411)) (lf 17114718439) (lf 136348770959367)) (node (node (lf 11208532131) (lf 9371981911925203976236) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 8781415867995595816972) (lf 6376005711) (lf 6376005711)) (lf 2105565) (lf 136348770959412)) (node (node (lf 97318390292621) (lf 100062269603894) (lf 97318390292621) (lf 97318390292621)) (lf 2040021) (lf 3244321) (lf 139646433263627)))) (node (node (node (node (lf 286739) (lf 774702705502683160) (lf 286739) (lf 286739)) (node (lf 12819243183) (lf 9150620988537844842550) (lf 12819243183) (lf 12819243183)) (lf 120410684874907) (lf 3440941)) (node (node (lf 1302673) (lf 6711312424) (lf 1302673) (lf 1302673)) (node (lf 136352328261784) (lf 954875277900152908) (lf 136352328261784) (lf 136352328261784)) (lf 59930162520133) (lf 3318163)) (node (node (lf 6107127827) (lf 819749696892747820) (lf 6107127827) (lf 6107127827)) (node (lf 116561454579844) (lf 134702926594110) (lf 116561454579844) (lf 116561454579844)) (lf 679987) (lf 105557411561483)) (node (node (lf 94569074278532) (lf 119852807815220) (lf 94569074278532) (lf 94569074278532)) (node (lf 1513254010252525640) (lf 765696601867157530) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 17249067257) (lf 112155286896647))) (node (node (node (lf 4630618117) (lf 9150404799263056248856) (lf 4630618117) (lf 4630618117)) (node (lf 12953460911) (lf 8043735284817523802176) (lf 12953460911) (lf 12953460911)) (lf 15101305045) (lf 3522871)) (node (node (lf 1543675923) (lf 1116998268757737512) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 9372062994310682837068) (lf 106115691372719) (lf 106115691372719)) (lf 15503777959) (lf 3482023)) (node (node (lf 120958896783500) (lf 94564711465004) (lf 120958896783500) (lf 120958896783500)) (node (lf 12175202411205714526218) (lf 7305577262904345001996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 958517) (lf 981879286095626284)) (node (node (lf 126456052433063) (lf 1035944469373550644) (lf 126456052433063) (lf 126456052433063)) (node (lf 1794259) (lf 882806693040783396) (lf 1794259) (lf 1794259)) (lf 3514795) (lf 1035940071326973963))) (node (node (node (lf 10201727108) (lf 9150503878454858579992) (lf 10201727108) (lf 10201727108)) (node (lf 1387172460461703188) (lf 1144019866924908608) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 123710025195679) (lf 3211591)) (node (node (lf 10268876947) (lf 116554944118824) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028256) (lf 1008926170010091610) (lf 175926223028256) (lf 175926223028256)) (lf 1957999) (lf 3391869)) (node (node (lf 14966841503) (lf 8265123224305089069100) (lf 14966841503) (lf 14966841503)) (node (lf 100344827939109294114947140) (lf 7674539165976971395084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577781943) (lf 112159514787892)) (node (node (lf 26941055131685) (lf 1144050653250650164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728711) (lf 882809992917844030) (lf 1728711) (lf 1728711)) (lf 3211543) (lf 119856096378970))) (node (node (node (lf 1207006482449645572) (lf 864785690750451752) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642742935) (lf 119853479051336) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457348688) (lf 3342673)) (node (node (lf 819742003801809042) (lf 1144050653250650152) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 15235342531) (lf 1117019159478976612) (lf 15235342531) (lf 15235342531)) (lf 2105583) (lf 83566373568519)) (node (node (lf 11476983971) (lf 954863182198259764) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 936849886958714892) (lf 6375989319) (lf 6375989319)) (lf 1810621) (lf 954863182198259723)) (node (node (lf 846773498580123788) (lf 7822338321638029361206) (lf 846773498580123788) (lf 846773498580123788)) (lf 2039961) (lf 3211559) (lf 1144050653250650123)))) (node (node (node (node (lf 1204357) (lf 83567715975192) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 981890277923422272) (lf 16040452267) (lf 16040452267)) (lf 990912328639266970) (lf 3211569)) (node (node (lf 1433739) (lf 954863182198259752) (lf 1433739) (lf 1433739)) (node (lf 172627486654490) (lf 981896875664425036) (lf 172627486654490) (lf 172627486654490)) (lf 13134604257418382426148) (lf 3490145)) (node (node (lf 14698111123) (lf 7527136367765052981292) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 134705074077790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007251) (lf 126450682626059)) (node (node (lf 94569074278532) (lf 136347495497780) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206735) (lf 7674611231267590848538) (lf 15101206735) (lf 15101206735)) (lf 2105593) (lf 9328951368))) (node (node (node (lf 1351813) (lf 864774698050256920) (lf 1351813) (lf 1351813)) (node (lf 12953460881) (lf 9150539929242110165056) (lf 12953460881) (lf 12953460881)) (lf 1810645) (lf 3473723)) (node (node (lf 3422773267) (lf 123151745351720) (lf 3422773267) (lf 3422773267)) (node (lf 140200686117023) (lf 9150566961834990714964) (lf 140200686117023) (lf 140200686117023)) (lf 2031846) (lf 3506547)) (node (node (lf 2214846487) (lf 7822338316140471222316) (lf 2214846487) (lf 2214846487)) (node (lf 13758980291) (lf 8781316788803793485836) (lf 13758980291) (lf 13758980291)) (lf 8121147495) (lf 94567328940076)) (node (node (lf 162730472685604) (lf 119853479051316) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698569875) (lf 1071957877390688292) (lf 14698569875) (lf 14698569875)) (lf 3195149) (lf 981901273039798283))) (node (node (node (lf 1138699) (lf 9150539907251877609496) (lf 1138699) (lf 1138699)) (node (lf 34638307581975) (lf 981896874993221704) (lf 34638307581975) (lf 34638307581975)) (lf 140202833862863) (lf 3342663)) (node (node (lf 14295408773) (lf 1008926169741606952) (lf 14295408773) (lf 14295408773)) (node (lf 1153027620231151800) (lf 1035947767908565082) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1648386740299874350) (lf 3506557)) (node (node (lf 53330676293657) (lf 9371927868729675431980) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713566560397) (lf 909804095509102604) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161204) (lf 119852807651339)) (node (node (lf 59926403964965) (lf 8265006136212335362102) (lf 59926403964965) (lf 59926403964965)) (node (lf 1826967) (lf 936856486981271620) (lf 1826967) (lf 1826967)) (lf 3408153) (lf 1144034160575987723))) (node (node (node (lf 13758505101) (lf 981879282806915112) (lf 13758505101) (lf 13758505101)) (node (lf 9076626847213796245654) (lf 123152013983816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025212113) (lf 3473749)) (node (node (lf 153933305790484) (lf 918828887084269612) (lf 153933305790484) (lf 153933305790484)) (node (lf 46734143692867) (lf 1103492968776024076) (lf 46734143692867) (lf 46734143692867)) (lf 17248936113) (lf 83567715745803)) (node (node (lf 15235113123) (lf 1116992771199516724) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 8191264172823892541452) (lf 14027448519) (lf 14027448519)) (lf 1720444884563640414) (lf 100062269456395)) (node (node (lf 3288719403) (lf 9150503894947532996662) (lf 3288719403) (lf 3288719403)) (lf 136354475966616) (lf 3326247) (lf 83567715876888)))) (node (node (node (node (lf 1335435) (lf 1008889885857579032) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 1144019866924679232) (lf 1450033) (lf 1450033)) (lf 6241869901) (lf 3391797)) (node (node (lf 1695919) (lf 1144014369366392872) (lf 1695919) (lf 1695919)) (node (lf 1548461) (lf 8486511192379956658252) (lf 1548461) (lf 1548461)) (lf 1892455) (lf 3424613)) (node (node (lf 12684845205) (lf 864785693166534700) (lf 12684845205) (lf 12684845205)) (node (lf 126457663250626) (lf 666609712812425228) (lf 126457663250626) (lf 126457663250626)) (lf 2023603) (lf 94561490010123)) (node (node (lf 30239724216359) (lf 1008918473160097844) (lf 30239724216359) (lf 30239724216359)) (node (lf 1008921229322190992) (lf 101166075904032) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105537) (lf 139646433034251))) (node (node (node (lf 13221601413) (lf 981868287690866712) (lf 13221601413) (lf 13221601413)) (node (lf 434227) (lf 8486484164185122619456) (lf 434227) (lf 434227)) (lf 69825498701915) (lf 3375425)) (node (node (lf 12013756563) (lf 139646433034280) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287656622) (lf 9150593983432754987092) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15235375275) (lf 3424633)) (node (node (lf 4228112411) (lf 9150503889449974857772) (lf 4228112411) (lf 4228112411)) (node (lf 14698504387) (lf 693631310576697356) (lf 14698504387) (lf 14698504387)) (lf 7986798647) (lf 1144008871808172043)) (node (node (lf 3154485291) (lf 123152013983796) (lf 3154485291) (lf 3154485291)) (node (lf 12544308438262509879364) (lf 882806693175001126) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3211535) (lf 116554944118795))) (node (node (node (lf 614411) (lf 9150566928849641881624) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 1144026463994478664) (lf 105015777091763) (lf 105015777091763)) (lf 14967070879) (lf 3195211)) (node (node (lf 10256524826167014998022) (lf 1144034160575987752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 9371981937213971415130) (lf 5033730115) (lf 5033730115)) (lf 1958063) (lf 3408255)) (node (node (lf 2885984291) (lf 9371954890327439704108) (lf 2885984291) (lf 2885984291)) (node (lf 990904631520952460) (lf 828755799320117260) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039993) (lf 6711312395)) (node (node (lf 11068532859376786292748) (lf 918834384642572342) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14161600663) (lf 3277083) (lf 1144037459110920203))) (node (node (node (lf 112711552835717) (lf 1144008871808172072) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 126450683117640) (lf 136902151184567) (lf 136902151184567)) (lf 1153045214564942032) (lf 3391835)) (node (node (lf 12416393367) (lf 94564711301164) (lf 12416393367) (lf 12416393367)) (node (lf 55531042054213) (lf 1103478676735262756) (lf 55531042054213) (lf 55531042054213)) (lf 1712305) (lf 83569594793991)) (node (node (lf 29140078370853) (lf 954868679756480564) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972619) (lf 882806691967041556) (lf 14966972619) (lf 14966972619)) (lf 140204310388959) (lf 918839886428602432)) (node (node (lf 3154468903) (lf 954863183272247350) (lf 3154468903) (lf 3154468903)) (lf 12765570287955625001034) (lf 3162411) (lf 1008889885857480728))))) (node (node (node (node (node (lf 155659) (lf 774702702281457688) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 1035927976699265078) (lf 7449600047) (lf 7449600047)) (lf 122610245066955) (lf 3326251)) (node (node (lf 647179) (lf 116553870114856) (lf 647179) (lf 647179)) (node (lf 1116998273120780440) (lf 1144050653250650184) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15504007331) (lf 3211615)) (node (node (lf 1515673) (lf 7527091331768779194412) (lf 1515673) (lf 1515673)) (node (lf 116561924366530) (lf 1103512761596231716) (lf 116561924366530) (lf 116561924366530)) (lf 974899) (lf 1143997876691730443)) (node (node (lf 55528357404677) (lf 1116998268757737524) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712209) (lf 882806692101259286) (lf 1712209) (lf 1712209)) (lf 1153061708849987774) (lf 1035933476740448320))) (node (node (node (lf 873787397950750852) (lf 819738699897421848) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1369129474381430824) (lf 8486421113790339317824) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 14832853205) (lf 3359031)) (node (node (lf 1450129) (lf 1008911876090232872) (lf 1450129) (lf 1450129)) (node (lf 69823350956079) (lf 1144026463994675276) (lf 69823350956079) (lf 69823350956079)) (lf 16040911047) (lf 3285391)) (node (node (lf 103364428988556) (lf 954857684640268332) (lf 103364428988556) (lf 103364428988556)) (node (lf 50033081294923) (lf 828743704692031500) (lf 50033081294923) (lf 50033081294923)) (lf 991349) (lf 94562832187403)) (node (node (lf 100067236438178) (lf 981901273039798324) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698586323) (lf 828755800930730020) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 1008918473160097799))) (node (node (node (lf 319495) (lf 7822338305145354944536) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 9371954901322555981888) (lf 12282388627) (lf 12282388627)) (lf 15101321435) (lf 3547567)) (node (node (lf 46732801155093) (lf 1144026463994478632) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 9150621005030519259220) (lf 1581121) (lf 1581121)) (lf 7315693645) (lf 3187075)) (node (node (lf 12819095707) (lf 8486457131592242069548) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 7231817308207136849932) (lf 44535388921869) (lf 44535388921869)) (lf 2089207) (lf 4832264203)) (node (node (lf 11745452195) (lf 139646433263668) (lf 11745452195) (lf 11745452195)) (node (lf 14295802005) (lf 1071957877524906022) (lf 14295802005) (lf 14295802005)) (lf 3195157) (lf 1008926169741606919))) (node (node (node (lf 1155085) (lf 9372062965723380514840) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1117009263874179144) (lf 101717107859607) (lf 101717107859607)) (lf 1843297) (lf 3211601)) (node (node (lf 12282175639) (lf 136347495727144) (lf 12282175639) (lf 12282175639)) (node (lf 14161584323) (lf 9150621011627589025888) (lf 14161584323) (lf 14161584323)) (lf 16040911055) (lf 83565568262155)) (node (node (lf 11476967587) (lf 9372062976718496792620) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 828759097855049740) (lf 7449747535) (lf 7449747535)) (lf 2105533) (lf 139646432870411)) (node (node (lf 103915460059277) (lf 1035927976699035702) (lf 103915460059277) (lf 103915460059277)) (lf 1745049) (lf 3277089) (lf 1117019159478976523)))) (node (node (node (node (lf 548883) (lf 9150359763266782461976) (lf 548883) (lf 548883)) (node (lf 16040468655) (lf 9372062982216054931510) (lf 16040468655) (lf 16040468655)) (lf 999920078253867210) (lf 3457325)) (node (node (lf 1433745) (lf 136347495333928) (lf 1433745) (lf 1433745)) (node (lf 4228276251) (lf 9150539935839179931724) (lf 4228276251) (lf 4228276251)) (lf 59930162520101) (lf 3342687)) (node (node (lf 10404368998033136959498) (lf 9150404810258172526636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 954875284410613892) (lf 134703329247300) (lf 954875284410613892) (lf 954875284410613892)) (lf 13651122103079349665842) (lf 4832165899)) (node (node (lf 11544076450) (lf 123151745351732) (lf 11544076450) (lf 11544076450)) (node (lf 1513262256791076940) (lf 828752501724708890) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 2105599) (lf 112159514787912))) (node (node (node (lf 2483200005) (lf 864774696171208728) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (lf 15101305037) (lf 3359035)) (node (node (lf 1812111379) (lf 112155286896680) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 8265123246295321624660) (lf 106115691372703) (lf 106115691372703)) (lf 131407143297191) (lf 3359091)) (node (node (lf 990895282450497676) (lf 1035922479140896812) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12175256455500754599946) (lf 7453151215494289850380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2040053) (lf 1008900880973791243)) (node (node (lf 1035927981531652258) (lf 1117009263874179124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 891813892295540772) (lf 1728707) (lf 1728707)) (lf 3547567) (lf 1117004865827602443))) (node (node (node (lf 1179780) (lf 9371864807339775852568) (lf 1179780) (lf 1179780)) (node (lf 11363716796102272647188) (lf 9150620994035402981440) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15101321423) (lf 3227975)) (node (node (lf 14295408787) (lf 1035944469373550632) (lf 14295408787) (lf 14295408787)) (node (lf 175926222913568) (lf 8486511200076538052698) (lf 175926222913568) (lf 175926222913568)) (lf 69826438291535) (lf 3416479)) (node (node (lf 999903581552459926) (lf 981879283478380588) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 100344827939107644646129676) (lf 8191048000041778364428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023607) (lf 116553870114823)) (node (node (lf 26941055131661) (lf 864791188845625398) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728663) (lf 891817192172601406) (lf 1728663) (lf 1728663)) (lf 3227927) (lf 1035947767908483083))) (node (node (node (lf 9887797121270128132100) (lf 94562832187432) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 1035947767908483144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457348640) (lf 3375445)) (node (node (lf 1253401) (lf 819749693805723692) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 1144050653250650212) (lf 14161633475) (lf 14161633475)) (lf 1958097) (lf 83566373568523)) (node (node (lf 12013854883) (lf 981884780365135924) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 7453340366678639755276) (lf 7449731143) (lf 7449731143)) (lf 140753864720572) (lf 954863185889493046)) (node (node (lf 846771849111306380) (lf 8043699250522946633782) (lf 846771849111306380) (lf 846771849111306380)) (lf 16711950549) (lf 3227943) (lf 774702701744554008)))) (node (node (node (node (lf 1335429) (lf 918817891967991832) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 1008911876090298432) (lf 12819226791) (lf 12819226791)) (lf 1810525) (lf 3244337)) (node (node (lf 1695883) (lf 981884780365135912) (lf 1695883) (lf 1695883)) (node (lf 172626681348122) (lf 8486484170782192386124) (lf 172626681348122) (lf 172626681348122)) (lf 13134604253569890156580) (lf 3514795)) (node (node (lf 120407194820755) (lf 7822284272944942678060) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736546106405347334) (lf 134706147819630) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2007219) (lf 136347495235595)) (node (node (lf 11544076420) (lf 139646433034292) (lf 11544076420) (lf 11544076420)) (node (lf 15101206733) (lf 8191120065332397817882) (lf 15101206733) (lf 15101206733)) (lf 17249018081) (lf 136347495497735))) (node (node (node (lf 1613957) (lf 9150449835259330035736) (lf 1613957) (lf 1613957)) (node (lf 864788446912544912) (lf 9371900858127027437632) (lf 864788446912544912) (lf 864788446912544912)) (lf 1810637) (lf 3506491)) (node (node (lf 10403094675) (lf 6711476264) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833775) (lf 9371927890719907987540) (lf 140200551833775) (lf 140200551833775)) (lf 16040878283) (lf 3252619)) (node (node (lf 4228128799) (lf 8043699245025388494892) (lf 4228128799) (lf 4228128799)) (node (lf 14698520779) (lf 6272568601973985820684) (lf 14698520779) (lf 14698520779)) (lf 8121147447) (lf 1035922479140667403)) (node (node (lf 162730942472230) (lf 1035947767908483124) (lf 162730942472230) (lf 162730942472230)) (node (lf 1744981) (lf 828755801064947750) (lf 1744981) (lf 1744981)) (lf 3244301) (lf 1008922871206674439))) (node (node (node (lf 106507) (lf 8265123213309972791320) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 1008918473160097864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140202833862815) (lf 3457353)) (node (node (lf 954846693886673028) (lf 119853479051304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1153027620231151792) (lf 1117012562409193562) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1958119) (lf 3539325)) (node (node (lf 1297089471455674392) (lf 1008900881242652716) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 121510062301325) (lf 828752500785184780) (lf 121510062301325) (lf 121510062301325)) (lf 206716307161204) (lf 119856096297012)) (node (node (lf 26941055082509) (lf 864791190724673590) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023623) (lf 936857586492899398) (lf 2023623) (lf 2023623)) (lf 3490073) (lf 123152013983755))) (node (node (node (lf 112711552868493) (lf 1008900880973791272) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 1035951066443415624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321425) (lf 3490133)) (node (node (lf 153933775577108) (lf 954857684640104492) (lf 153933775577108) (lf 153933775577108)) (node (lf 55530236715075) (lf 1103472078725873686) (lf 55530236715075) (lf 55530236715075)) (lf 16040730801) (lf 981868287690473479)) (node (node (lf 8338730055520019054755) (lf 1144014369366392884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 8781559983183671934988) (lf 14966989007) (lf 14966989007)) (lf 1720444884563640382) (lf 100064887078966)) (node (node (lf 3288719399) (lf 9371864823832450269238) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 3408169) (lf 918817891967893528)))) (node (node (node (node (lf 1597579) (lf 83569595023384) (lf 1597579) (lf 1597579)) (node (lf 35737416622125) (lf 7822338327135587500096) (lf 35737416622125) (lf 35737416622125)) (lf 6510321749) (lf 3424565)) (node (node (lf 927837191354318986) (lf 105557948629032) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 3457381)) (node (node (lf 14832328853) (lf 8486367059599694495788) (lf 14832328853) (lf 14832328853)) (node (lf 44535120453701) (lf 6051198665889813790732) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 94567328546860)) (node (node (lf 56628540153895) (lf 112156897542196) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 101166210138144) (lf 1728595) (lf 1728595)) (lf 17248821441) (lf 954875276826345483))) (node (node (node (lf 11074183301) (lf 83569595187224) (lf 11074183301) (lf 11074183301)) (node (lf 450611) (lf 9150566950839874437184) (lf 450611) (lf 450611)) (lf 69825498701903) (lf 3408193)) (node (node (lf 14161240211) (lf 954875276826345512) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656606) (lf 9371954912317672259668) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15973761226) (lf 3449251)) (node (node (lf 6375596059) (lf 9371864818334892130348) (lf 6375596059) (lf 6375596059)) (node (lf 8043708269824413548682) (lf 6125012663782550487052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114800375) (lf 1144008872681259052)) (node (node (lf 3020251171) (lf 1035951066443415604) (lf 3020251171) (lf 3020251171)) (node (lf 12544308438262509879316) (lf 891813892429758502) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3244303) (lf 1035944469373550603))) (node (node (node (lf 1155211) (lf 9150593950447406153752) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 981901273039798344) (lf 101717107957927) (lf 101717107957927)) (lf 140202699612367) (lf 3391821)) (node (node (lf 10256632915856606773254) (lf 123152013983784) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 9372063002007264231514) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 3441023)) (node (node (lf 2886000675) (lf 1116987273641754668) (lf 2886000675) (lf 2886000675)) (node (lf 990906280989720716) (lf 7010528436916257636364) (lf 990906280989720716) (lf 990906280989720716)) (lf 893021) (lf 9328951348)) (node (node (lf 11068532857727317475340) (lf 954863182198407222) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14966907031) (lf 3293467) (lf 126450683117579))) (node (node (node (lf 13758734477) (lf 100059182432296) (lf 13758734477) (lf 13758734477)) (node (lf 136901614297241) (lf 136347495727176) (lf 136901614297241) (lf 136901614297241)) (lf 1859683) (lf 3440987)) (node (node (lf 1253527) (lf 1116987273641361452) (lf 1253527) (lf 1253527)) (node (lf 55531042086981) (lf 134702523777060) (lf 55531042086981) (lf 55531042086981)) (lf 17248690353) (lf 83569594793995)) (node (node (lf 55528357437477) (lf 981890277923356724) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 891813891221798932) (lf 16040714443) (lf 16040714443)) (lf 140204310388927) (lf 981890277923356683)) (node (node (lf 4228243499) (lf 9371900852629469298742) (lf 4228243499) (lf 4228243499)) (lf 12765570287955625000986) (lf 3195179) (lf 83569594925080))))) (node (node (node (node (node (lf 286731) (lf 774702703623634968) (lf 286731) (lf 286731)) (node (lf 11879702699) (lf 1116992771199893558) (lf 11879702699) (lf 11879702699)) (lf 122610245066907) (lf 3375405)) (node (node (lf 9961593105864873558022) (lf 119852807651368) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 136351858475160) (lf 8043735291414593568844) (lf 136351858475160) (lf 136351858475160)) (lf 1859779) (lf 3244383)) (node (node (lf 1269787) (lf 7822239236948668891180) (lf 1269787) (lf 1269787)) (node (lf 954875284410613892) (lf 134702523793446) (lf 954875284410613892) (lf 954875284410613892)) (lf 811091) (lf 94560953106443)) (node (node (lf 55528894275589) (lf 112155286896692) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750395977) (lf 891813891356016662) (lf 53331750395977) (lf 53331750395977)) (lf 1153061708313116862) (lf 1116998268757737483))) (node (node (node (lf 1409392645) (lf 8043600154838469885976) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783085) (lf 9150503900445091135552) (lf 106114751783085) (lf 106114751783085)) (lf 14832853197) (lf 3408183)) (node (node (lf 1712273) (lf 105559827677224) (lf 1712273) (lf 1712273)) (node (lf 4228309039) (lf 9150621000632472748108) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 3309935)) (node (node (lf 120956615032972) (lf 981879282807144492) (lf 120956615032972) (lf 120956615032972)) (node (lf 50032947060803) (lf 7010429357724455305228) (lf 50032947060803) (lf 50032947060803)) (lf 958565) (lf 954857688331354156)) (node (node (lf 126455515504802) (lf 1008922871206674484) (lf 126455515504802) (lf 126455515504802)) (node (lf 14295916739) (lf 828759099465662500) (lf 14295916739) (lf 14295916739)) (lf 3350935) (lf 1008918473160097803))) (node (node (node (lf 581639) (lf 8043699234030272217112) (lf 581639) (lf 581639)) (node (lf 100067571941522) (lf 1035933474257403968) (lf 100067571941522) (lf 100067571941522)) (lf 123710025195727) (lf 3178821)) (node (node (lf 46732801122309) (lf 981901273039798312) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356162593) (lf 9371981933915436531796) (lf 35738356162593) (lf 35738356162593)) (lf 7315693613) (lf 3219847)) (node (node (lf 14966579355) (lf 9150539918246993887276) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 7305604284502109274124) (lf 42336231399437) (lf 42336231399437)) (lf 17114783927) (lf 112155286732807)) (node (node (lf 783720904639398026) (lf 1117019159478976564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 828759099868315690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227925) (lf 1008926169741606923))) (node (node (node (lf 42334217674757) (lf 94561490010152) (lf 42334217674757) (lf 42334217674757)) (node (lf 105015642841255) (lf 1144030862041055304) (lf 105015642841255) (lf 105015642841255)) (lf 53332690051105) (lf 3244369)) (node (node (lf 12282159251) (lf 139646433263656) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 9371981940512506298464) (lf 15235326147) (lf 15235326147)) (lf 16040911023) (lf 83572212170776)) (node (node (lf 12013838499) (lf 100060390408244) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 882806691430170636) (lf 5302214727) (lf 5302214727)) (lf 2007261) (lf 139647305891892)) (node (node (lf 103915728511117) (lf 1116992771199664182) (lf 103915728511117) (lf 103915728511117)) (lf 2040033) (lf 3326241) (lf 1117019160754192486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738698689445912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 918839882200711232) (lf 11745452199) (lf 11745452199)) (lf 999920078253867162) (lf 3522861)) (node (node (lf 1695889) (lf 139646432870440) (lf 1695889) (lf 1695889)) (node (lf 172627486720042) (lf 9371900864724097204300) (lf 172627486720042) (lf 172627486720042)) (lf 59930162274341) (lf 3408225)) (node (node (lf 10671579283) (lf 9371765739143089799212) (lf 10671579283) (lf 10671579283)) (node (lf 116561924366468) (lf 134703463465030) (lf 116561924366468) (lf 116561924366468)) (lf 2023669) (lf 123151745089547)) (node (node (lf 94569074278532) (lf 6711476276) (lf 94569074278532) (lf 94569074278532)) (node (lf 1513262256791076936) (lf 828753601236353050) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17249067233) (lf 116553870278663))) (node (node (node (lf 1155205) (lf 8043645190834743672856) (lf 1155205) (lf 1155205)) (node (lf 12953460909) (lf 954868680830386240) (lf 12953460909) (lf 12953460909)) (lf 1843421) (lf 3391803)) (node (node (lf 1812127763) (lf 116553870278696) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117047) (lf 981901273710936148) (lf 140200686117047) (lf 140200686117047)) (lf 9076870067985174806694) (lf 3391859)) (node (node (lf 120958896734348) (lf 1116987273641525292) (lf 120958896734348) (lf 120958896734348)) (node (lf 120410416455883) (lf 7674512144379207122956) (lf 120410416455883) (lf 120410416455883)) (lf 2007253) (lf 1008900883859898412)) (node (node (lf 26940786663461) (lf 1144030862041055284) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728659) (lf 909828290805055524) (lf 1728659) (lf 1728659)) (lf 3383707) (lf 1117004867103031372))) (node (node (node (lf 1245316) (lf 8043735262827291246616) (lf 1245316) (lf 1245316)) (node (lf 1387172460461588500) (lf 9372062987713613070400) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 17114603743) (lf 3260743)) (node (node (lf 10268876933) (lf 1117009263874179112) (lf 10268876933) (lf 10268876933)) (node (lf 106115691389105) (lf 9150593986731289870426) (lf 106115691389105) (lf 106115691389105)) (lf 69826438291503) (lf 3441021)) (node (node (lf 35736342749209) (lf 8486484153190006341676) (lf 35736342749209) (lf 35736342749209)) (node (lf 121510062301387) (lf 8781343810401557757964) (lf 121510062301387) (lf 121510062301387)) (lf 2039929) (lf 116553870114827)) (node (node (lf 59926672416811) (lf 7527136373262611120182) (lf 59926672416811) (lf 59926672416811)) (node (lf 1827015) (lf 936853188446388286) (lf 1827015) (lf 1827015)) (lf 3277079) (lf 1117012562409111563))) (node (node (node (lf 1207006484530044938) (lf 918828887084204072) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 9076653869361651925158) (lf 1117012562409111624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600452128) (lf 3391829)) (node (node (lf 18143619768341) (lf 864785690750517292) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 9372063008604333998182) (lf 15235375299) (lf 15235375299)) (lf 1958065) (lf 83572212269080)) (node (node (lf 15235080355) (lf 1008906378532012084) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 7453376395475658784780) (lf 7449862223) (lf 7449862223)) (lf 2089087) (lf 981884783653765174)) (node (node (lf 846773498580074636) (lf 8265060179407863906358) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101239449) (lf 3260711) (lf 83566373699608)))) (node (node (node (node (lf 1597573) (lf 954846689523826712) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 105559827742784) (lf 16040452263) (lf 16040452263)) (lf 6510321755) (lf 3309873)) (node (node (lf 1433759) (lf 1008906378532012072) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 9150566957436944203852) (lf 12953559213) (lf 12953559213)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 981871590588432522) (lf 8043645201829859950636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106338197510) (lf 5534689831825006821388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023651) (lf 136348770959400)) (node (node (lf 1368103) (lf 954875276826345524) (lf 1368103) (lf 1368103)) (node (lf 14027432081) (lf 909828290133966874) (lf 14027432081) (lf 14027432081)) (lf 17249018049) (lf 136347495497739))) (node (node (node (lf 10000375941) (lf 918817891968155672) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 8265123235300205346880) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3522875)) (node (node (lf 10403111059) (lf 126450682888232) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 1008922871475208276) (lf 140200551833759) (lf 140200551833759)) (lf 16040878251) (lf 3375481)) (node (node (lf 6375612447) (lf 8265060173910305767468) (lf 6375612447) (lf 6375612447)) (node (lf 13893198019) (lf 828744804203675660) (lf 13893198019) (lf 13893198019)) (lf 8523800679) (lf 1116987273641295883)) (node (node (lf 162730942472228) (lf 1117012562409111604) (lf 162730942472228) (lf 162730942472228)) (node (lf 46734814781461) (lf 828759099599880230) (lf 46734814781461) (lf 46734814781461)) (lf 3326221) (lf 1008922871206674443))) (node (node (node (lf 221195) (lf 981868288362102808) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 112156897542216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967070927) (lf 3490121)) (node (node (lf 1237015) (lf 1035947767908483112) (lf 1237015) (lf 1237015)) (node (lf 1153027620096901296) (lf 1144034160576069722) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 2089199) (lf 3359103)) (node (node (lf 1297089473536073758) (lf 8486511174787770613804) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 990906280989769924) (lf 828753600296828940) (lf 990906280989769924) (lf 990906280989769924)) (lf 25233924212) (lf 123154631229492)) (node (node (lf 59926672416805) (lf 9150449851752004452406) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630359) (lf 999913478834339920) (lf 1630359) (lf 1630359)) (lf 3195163) (lf 1035951066443415563))) (node (node (node (lf 11610988677) (lf 94564711235624) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 1117015860944044104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 141302345490641) (lf 3539285)) (node (node (lf 101715094462613) (lf 981879282806980652) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 16443179040) (lf 46734412161093) (lf 46734412161093)) (lf 2105553) (lf 981868287690473483)) (node (node (lf 1351717) (lf 105557948629044) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 828752501322055700) (lf 16040730831) (lf 16040730831)) (lf 1720444884563509310) (lf 1035927976698888203)) (node (node (lf 4228259887) (lf 8043735279319965663286) (lf 4228259887) (lf 4228259887)) (lf 52233044189211) (lf 3457321) (lf 954846689523728408)))) (node (node (node (node (lf 1335443) (lf 1035911484024455192) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 8043699256020504772672) (lf 35737416605737) (lf 35737416605737)) (lf 6510321741) (lf 3473717)) (node (node (lf 1187981) (lf 918839882200645672) (lf 1187981) (lf 1187981)) (node (lf 4362592311) (lf 9371954907919625748556) (lf 4362592311) (lf 4362592311)) (lf 13208400242012121219110) (lf 3506533)) (node (node (lf 12684845197) (lf 9150449846254446313516) (lf 12684845197) (lf 12684845197)) (node (lf 1477224663142154308) (lf 6124985642184786214924) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1859763) (lf 819749699509993516)) (node (node (lf 88858040197222780681601030) (lf 1035940071326974004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107603027) (lf 107764488110112) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 954875280517398604))) (node (node (node (lf 13221666949) (lf 1035911484024619032) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 1008911876358930496) (lf 417827) (lf 417827)) (lf 69825498701855) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 981896874993221672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 1035944469373681748) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15973761194) (lf 3473785)) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 6272586616372495335436) (lf 1679437) (lf 1679437)) (lf 2040055) (lf 100059182432267)) (node (node (lf 10994466657705893576714) (lf 1117015860944044084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12544308434414017740820) (lf 909828290939273254) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260687) (lf 1117009263874179083))) (node (node (node (lf 1269899) (lf 1116976278525476888) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 1008922871206674504) (lf 101717107957911) (lf 101717107957911)) (lf 17114587343) (lf 3457357)) (node (node (lf 87421443301523) (lf 1035951066443415592) (lf 87421443301523) (lf 87421443301523)) (node (lf 5570617411) (lf 1035951066443448416) (lf 5570617411) (lf 5570617411)) (lf 17114718415) (lf 3506559)) (node (node (lf 3422871587) (lf 1144008871808630828) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 7453250294686092181516) (lf 5436465227) (lf 5436465227)) (lf 208914994790492) (lf 126450682724363)) (node (node (lf 11068532859376786243596) (lf 981884780365283382) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1108007568218308758) (lf 3178785) (lf 136347495727115))) (node (node (node (lf 7527046280383705464964) (lf 105557411659816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136902151184537) (lf 139646433263688) (lf 136902151184537) (lf 136902151184537)) (lf 6913040483) (lf 3490139)) (node (node (lf 12416393365) (lf 1144008871808237612) (lf 12416393365) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 1103486373316771876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140753461969072) (lf 1035911484024225803)) (node (node (lf 55528894308389) (lf 1008911876090232884) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 936849887495585812) (lf 14966972615) (lf 14966972615)) (lf 140203773386943) (lf 1008911876090232843)) (node (node (lf 7449468971) (lf 8265123229802647207990) (lf 7449468971) (lf 7449468971)) (lf 12765570287955624935450) (lf 3244331) (lf 1035911484024356888))))) (node (node (node (node (node (lf 548875) (lf 8043555118842196099096) (lf 548875) (lf 548875)) (node (lf 11879702695) (lf 1144014369366769718) (lf 11879702695) (lf 11879702695)) (lf 122610245001371) (lf 3391789)) (node (node (lf 1187979) (lf 123151745187880) (lf 1187979) (lf 1187979)) (node (lf 1116998273120780440) (lf 8265096220299510841420) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1859747) (lf 3277151)) (node (node (lf 6107160603) (lf 8043600165833586163756) (lf 6107160603) (lf 6107160603)) (node (lf 112163408068740) (lf 134702523875376) (lf 112163408068740) (lf 112163408068740)) (lf 811059) (lf 3489988619)) (node (node (lf 88255274378863047984037892) (lf 116553870278708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396644407632502292552) (lf 936849887629803542) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1148553160883421374) (lf 1144019866924613643))) (node (node (node (lf 2483134469) (lf 819738701776470040) (lf 2483134469) (lf 2483134469)) (node (lf 11879702701) (lf 9371864829330008408128) (lf 11879702701) (lf 11879702701)) (lf 1810651) (lf 3424567)) (node (node (lf 14027202705) (lf 1035933474257109032) (lf 14027202705) (lf 14027202705)) (node (lf 8523341879) (lf 9371981929517390020684) (lf 8523341879) (lf 8523341879)) (lf 16577781959) (lf 3342703)) (node (node (lf 120958896783508) (lf 1008900880974020652) (lf 120958896783508) (lf 120958896783508)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958549) (lf 981879282806915079)) (node (node (lf 126456052375714) (lf 116554944118836) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916691) (lf 855785095276511268) (lf 14295916691) (lf 14295916691)) (lf 3449251) (lf 112159514984524))) (node (node (node (lf 10268844165) (lf 918817893578801176) (lf 10268844165) (lf 10268844165)) (node (lf 1387172460461703204) (lf 1116998268758032448) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 140202833862875) (lf 3162439)) (node (node (lf 10182981044251920580612) (lf 1008922871206674472) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028272) (lf 9372062998708729348180) (lf 175926223028272) (lf 175926223028272)) (lf 7315497005) (lf 3375485)) (node (node (lf 12819095703) (lf 9371900847131911159852) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 7453178237092054122508) (lf 44535388872717) (lf 44535388872717)) (lf 2023655) (lf 112155286732811)) (node (node (lf 1417261) (lf 1144040757645852724) (lf 1417261) (lf 1417261)) (node (lf 1827027) (lf 936849889374634032) (lf 1827027) (lf 1827027)) (lf 3162391) (lf 119853479051275))) (node (node (node (lf 1206988890263601156) (lf 819749693805658152) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015642841239) (lf 1008926169741606984) (lf 105015642841239) (lf 105015642841239)) (lf 53332689952801) (lf 3260753)) (node (node (lf 12282224791) (lf 1117019159478976552) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 9372063005305799114848) (lf 13624729795) (lf 13624729795)) (lf 17114718415) (lf 774702701744422923)) (node (node (lf 15235063971) (lf 918834384642424884) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 909828289194442764) (lf 6375989323) (lf 6375989323)) (lf 2007229) (lf 864791188308672523)) (node (node (lf 846773498580123812) (lf 1144014369366540342) (lf 846773498580123812) (lf 846773498580123812)) (lf 1843353) (lf 3227941) (lf 1144040757645852683)))) (node (node (node (node (lf 1138821) (lf 864774695634239512) (lf 1138821) (lf 1138821)) (node (lf 12819226795) (lf 954868679756546112) (lf 12819226795) (lf 12819226795)) (lf 999920078253801626) (lf 3178801)) (node (node (lf 1302667) (lf 100060390408232) (lf 1302667) (lf 1302667)) (node (lf 172627486720026) (lf 8265123241897275113548) (lf 172627486720026) (lf 172627486720026)) (lf 13134604257418382426180) (lf 3440993)) (node (node (lf 14698143899) (lf 864785691287486508) (lf 14698143899) (lf 14698143899)) (node (lf 12027628456416746422278) (lf 134704134553680) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2007267) (lf 9328951336)) (node (node (lf 11074289796) (lf 126450682888244) (lf 11074289796) (lf 11074289796)) (node (lf 14027448525) (lf 7453250302382673575962) (lf 14027448525) (lf 14027448525)) (lf 17249067201) (lf 6711476231))) (node (node (node (lf 1220741) (lf 8265006119719660945432) (lf 1220741) (lf 1220741)) (node (lf 11879686289) (lf 8486457142587358347328) (lf 11879686289) (lf 11879686289)) (lf 14832804045) (lf 3440955)) (node (node (lf 5570224147) (lf 119852807815208) (lf 5570224147) (lf 5570224147)) (node (lf 140200686117039) (lf 8486484175180238897236) (lf 140200686117039) (lf 140200686117039)) (lf 2040039) (lf 3424627)) (node (node (lf 2214846491) (lf 1144008871808401452) (lf 2214846491) (lf 2214846491)) (node (lf 13893214411) (lf 8191020978444014092300) (lf 13893214411) (lf 13893214411)) (lf 8523817079) (lf 94564711235595)) (node (node (lf 1333091880732508196) (lf 1008926169741606964) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698569923) (lf 936849888569327652) (lf 14698569923) (lf 14698569923)) (lf 3178765) (lf 1144026463994478603))) (node (node (node (lf 1245328) (lf 954846690597830680) (lf 1245328) (lf 1245328)) (node (lf 1499191) (lf 954875276826345544) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 3293511)) (node (node (lf 14295441557) (lf 1144030862041055272) (lf 14295441557) (lf 14295441557)) (node (lf 9445602264933595545776) (lf 9371954915616207143002) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1648378493358686254) (lf 3473789)) (node (node (lf 53330676293663) (lf 9150566939844758159404) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912724082829) (lf 765688905285763084) (lf 114912724082829) (lf 114912724082829)) (lf 206716307161204) (lf 116557561364532)) (node (node (lf 24741897609229) (lf 7822284278442500816950) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023647) (lf 909834889216999492) (lf 2023647) (lf 2023647)) (lf 3293463) (lf 1117012563684425818))) (node (node (node (lf 11611021453) (lf 954857684640038952) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925142) (lf 1144034160575987784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401323032608) (lf 3424597)) (node (node (lf 1261025489527685140) (lf 94562832252972) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (lf 17248936145) (lf 83567715745799)) (node (node (lf 12013887651) (lf 100062269456436) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 7674755338759085572108) (lf 14027448523) (lf 14027448523)) (lf 69826438225983) (lf 1008906381418037302)) (node (node (lf 1433647) (lf 918834386253217846) (lf 1433647) (lf 1433647)) (lf 16711950489) (lf 3309863) (lf 864774695634141208)))) (node (node (node (node (lf 1204363) (lf 981868287690702872) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 1116998268757803072) (lf 16040583343) (lf 16040583343)) (lf 6241869909) (lf 3375413)) (node (node (lf 1695903) (lf 100062269456424) (lf 1695903) (lf 1695903)) (node (lf 1581245) (lf 1008918473428697164) (lf 1581245) (lf 1581245)) (lf 13134604257418382180388) (lf 3391845)) (node (node (lf 10403094669) (lf 8265006130714777223212) (lf 10403094669) (lf 10403094669)) (node (lf 15503843527) (lf 5682263784414951669772) (lf 15503843527) (lf 15503843527)) (lf 2023635) (lf 139646432772107)) (node (node (lf 30239321546787) (lf 981896874993221684) (lf 30239321546787) (lf 30239321546787)) (node (lf 15101206673) (lf 7453340374375221149722) (lf 15101206673) (lf 15101206673)) (lf 2105569) (lf 136348770959432))) (node (node (node (lf 11074117765) (lf 954846689523990552) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 981890278594658368) (lf 3691421747) (lf 3691421747)) (lf 53332690034767) (lf 3350935)) (node (node (lf 12013723795) (lf 136347495497768) (lf 12013723795) (lf 12013723795)) (node (lf 864796144030826654) (lf 8486511196778003169364) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040681643) (lf 3408249)) (node (node (lf 2080595991) (lf 918828888695078956) (lf 2080595991) (lf 2080595991)) (node (lf 14698537163) (lf 7453160222693544607756) (lf 14698537163) (lf 14698537163)) (lf 8523800631) (lf 1116987274916986924)) (node (node (lf 1400875) (lf 1144034160575987764) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 855785095410728998) (lf 51132995510293) (lf 51132995510293)) (lf 3162383) (lf 1008922874092453972))) (node (node (node (lf 352267) (lf 8486484142194890063896) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 1117004865827602504) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 17114587355) (lf 3162443)) (node (node (lf 30238247673875) (lf 1117012562409111592) (lf 30238247673875) (lf 30238247673875)) (node (lf 4765294659) (lf 9150621008329054142554) (lf 4765294659) (lf 4765294659)) (lf 1958095) (lf 3383707)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 990906280989769868) (lf 7453232280287582666764) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105593) (lf 6711312391)) (node (node (lf 11068532859376786292772) (lf 9371810780636921724982) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14967005383) (lf 3244315) (lf 1117015860944044043))) (node (node (node (lf 13758472325) (lf 1116987273641295912) (lf 13758472325) (lf 13758472325)) (node (lf 106115288719513) (lf 1144037459110920264) (lf 106115288719513) (lf 106115288719513)) (lf 15101305041) (lf 3359067)) (node (node (lf 10268893333) (lf 1008900880973856812) (lf 10268893333) (lf 10268893333)) (node (lf 55530505183301) (lf 1103473179177041956) (lf 55530505183301) (lf 55530505183301)) (lf 2105521) (lf 1008889885857349643)) (node (node (lf 55528357404707) (lf 918839882200645684) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893198023) (lf 828753600833699860) (lf 13893198023) (lf 13893198023)) (lf 1720444884026638398) (lf 1144014369366392843)) (node (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (lf 52232909905947) (lf 3522857) (lf 981868287690604568)))) (node (node (node (node (lf 1597587) (lf 1116976278525083672) (lf 1597587) (lf 1597587)) (node (lf 1369121227842879528) (lf 8265060184905422045248) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6241820749) (lf 3506485)) (node (node (lf 11879456909) (lf 954868679756480552) (lf 11879456909) (lf 11879456909)) (node (lf 8523358271) (lf 1035940071327170636) (lf 8523358271) (lf 8523358271)) (lf 13208400238163494748198) (lf 3539301)) (node (node (lf 14832328845) (lf 9371810775139363586092) (lf 14832328845) (lf 14832328845)) (node (lf 180325276262468) (lf 6272559594774731063308) (lf 180325276262468) (lf 180325276262468)) (lf 1728691) (lf 864785690750451723)) (node (node (lf 88859811084653856798556166) (lf 1117004865827602484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704933443) (lf 114361557975072) (lf 5704933443) (lf 5704933443)) (lf 3252619) (lf 981896874993221643))) (node (node (node (lf 13221798021) (lf 1116976278525247512) (lf 13221798021) (lf 13221798021)) (node (lf 417811) (lf 8486511185782886891584) (lf 417811) (lf 417811)) (lf 12913153249393756454942) (lf 3506497)) (node (node (lf 1220629) (lf 1008918473160097832) (lf 1220629) (lf 1220629)) (node (lf 9371810785588483047582) (lf 1117009263874310228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15973564586) (lf 3506553)) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 828747003226963980) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743) (lf 105557411659787)) (node (node (lf 11745468587) (lf 1144037459110920244) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726246480931749908) (lf 936849888703545382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293455) (lf 1117009265149542484))) (node (node (node (lf 1400971) (lf 1143997876692353048) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 116554944118856) (lf 105015777091751) (lf 105015777091751)) (lf 17114587295) (lf 3490125)) (node (node (lf 100615582834835) (lf 1117015860944044072) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 1117015860944076896) (lf 13356277955) (lf 13356277955)) (lf 17114718383) (lf 3539327)) (node (node (lf 3422904355) (lf 9150620983040286703660) (lf 3422904355) (lf 3422904355)) (node (lf 5436465223) (lf 8191120057635816423436) (lf 5436465223) (lf 5436465223)) (lf 2105589) (lf 136347495333899)) (node (node (lf 103915728511147) (lf 1008906378532159542) (lf 103915728511147) (lf 103915728511147)) (lf 1843413) (lf 3211553) (lf 136348770959460))) (node (node (node (lf 253963) (lf 4832264232) (lf 253963) (lf 253963)) (node (lf 105565532897432) (lf 1117019159478976584) (lf 105565532897432) (lf 105565532897432)) (lf 1892579) (lf 3539291)) (node (node (lf 1253525) (lf 7084369473998944649260) (lf 1253525) (lf 1253525)) (node (lf 117111747289283) (lf 1103489671851704356) (lf 117111747289283) (lf 117111747289283)) (lf 974947) (lf 1116976278524854279)) (node (node (lf 29140078338053) (lf 105559827677236) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040714439) (lf 828752501456273430) (lf 16040714439) (lf 16040714439)) (lf 1153061708850118878) (lf 105559827677191)) (node (node (lf 4228243495) (lf 981884781036519478) (lf 4228243495) (lf 4228243495)) (lf 12765561280206010400794) (lf 3260715) (lf 1116976278524985368))))))
set_option maxRecDepth 524288 in
private def p24203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c1de43c18a4e0f021dfc527077d0eee29383ba848f14a4123432b80b20caa1dcc5270771125e2928496891f149424744918a4a1242351c6bb0d5d189e35d86268d331aec34c46938d961b2232dc6cb0cb5181e36586068bcf1acc2f345c58d66171232bc6c31999190e36186568c83190c32046358c8618d2310c6430c411836321860c8bef190c2fb46918d261a4233ec6930cf919ce34986728cbf1a4c32f46558d261952350c6a90d411976354865c8ca71aa4329469b8d521a6a2d0c6d70b4118de31b86a68d1718dc34546698c6e19a2344c6890d49178e35185e28b3b1b142ce455d8da61572366c6d10ab91b26364855c8d631b3c2ae46ab8d9a1572285c6b10a151686355850a801b1684006459d8b3a0032678c09d005a0122649c5291925305e02f8c168677018419d407d80b601f20e2c05f03892fa602f8be8878b14b41e24bff80622ffa677c4850045182e354860a99db0a540f3412589d215aa091c1250ad2048a675c661071533a62308ce787521042672c4d50bff162c2c245d98bfe1762607c031181d1a1e02e8145014d16f625281a482c305840c740df81be02f2042c0850b7a1a8c343843e99c70dcc27e4ce18b7a021266fc0130095029e0538cd386e6026a04fc09b013e04b22dbc08519a616da66ec6490cb31b1432c4cdb845e026a66cc09b00b604a266bc2070135300e2318c0299ab01bc0f64cd38d8619841c44cd1872a026a667c0a103d917062e0808497fb119c5fe4ccd8b6e02120c9c193033d1ab636586ad0a15332e16282229993119c1c64cc780f607aa662c5a30bad31de006808518ee1672300c6890c01330e0c5818f1983058c0f446518c6e194263dcc7b010916e62dc808497fb02141c68bfd0b6d32fe04f8232997b08b40f44cbb8bea31262918c488beb17d435e4cb9843a0b2a65bc03b006e04b265ac29f058d32ce36c862d8d9618b2658c5a30bc117fe35185fe995f19a431b85b4995b1ae431e4cab853e318a2a8c5511953157435b86cb0d9117d635485f5035d329e35485f4994b00b40964ca382020b422a9c5230aa516a62d4867299431b6433cc6cb0cf130f62d185fc8c5730f431546b98d761ae22dfc5bf0109327e291852f0aa7154c1ce84170d6e0eec336c6cb0cd9327629480ed0491326e29482390491326611c828e992f0b1c622cc450c5532561c984fc992708e41234c9182860b02647c23b054e0a3a36ac6d70daa314a62cc52304723162646c101024d322e0a1812698c714a46314c89806e04a2130c14704c203a2631c23918c5321e02185bd0bda021426581a08bf706f40428c770bf517e636185f8990b00c40264c83814a013a640c149013517ae35985ea98ff00bc02640d9808203622cfc0410b3d318e1238c33051d184636b862a843f17ec308821e8b631b142d8460f8c1e087a30acc630ae916b62d686d50ae917a602b804302b618540de85e90d8a17ea63ec12f010a01a463dc5b70d8616ba2d2c651010a16942e045bb8b760212325c6b30c9518560ad819e8c231b1430845cb80c20dbc04d45a38d66172a2cfc0850b76167c2e580da844302142df82210b4618522e3c6c30b8d31c60208c7098f31a8c2ec45d58d8a1752323c6c30c8d31de36285b898eb17740a94c73811208ca638c0ad18df02142dd859f0b960362636c5df0b871b142e145ef8b4617ba0c9c5ef010a168c2df418b8316004c0c9411580ba02d408a460f810a183c36185b698d7022404582c098d314bc627857298cf00cc5fc4c658ae6318e36a85ad0d8f1b1c2ae4bdf80ba045215dc52f17bd0ae615d80950571318604b82bc8c53162c26d85808b5716ac3144c59851e31643154c33986618aa62fc16b02da148260dc2970866306a2d4c5a90d7d31766208c4f8daa16b46274c5b8a5a15aa62cc5ad0d6a154a62bc07106b53156298854e98a714bc2ba4c23984618aa628c6b70c331b2c30c45a78d72169c31e82c6989f1ad42a74c4d84320b1a625c6910b5218fc1644c498a5e154a623c165004531162d68638988700dc0c64c418a6e15d261fc151059130f62d68639059130ee1648255187318e4311c6d70c4530de234866d0d961a3230dc61b0592169c31e4c358daa30ce36b8616986310c42b54c2f8492059e2ae81670c3530b6212856a8d5f1abc2854c2b872a13f2337c6bb0cdd30a629d85808ba716a42e94c278cfa1a4c3194c258cd619de36b867698471b5c35a4c218b4e189c12a4c1f8d76186a60ec2310452026a60dc07102512fbe2878bee98330a5c2b54c17841e071260ac42506660d52609c4690d721aec3474c118a6e0a841294c0f814601225fdc2e717f530362c78c0b852a15aa2e6c64d094f1a8c2e644a18632128425385209813157434c81678d761b320b2c16502ce1482603c38101353016215835698070d741c5446d887211b2340c6c30d013006215835a97ff028c0254bfd8d8619825fdc06106ee0cea23ac47508e215aa5fcc0a500952fde2ae82c70d921b2c31d4bf588662fce14c856a97e314445f7c29717db10cc2b54beb87f2157433b86d70d8d2fa60b481c497cf148c2a8849117cb1adc34bc6cb0d2d2f8e215856a97c310541fd4bdf8aa215cc35a8bdd8dae1b522aac5230aa92f6e2918bd98a66154a5ebc23b053a0a320d5c169041a06aa2a7c5230a9d) (q (ReplayFast.packedGroup 6 0x1d3c3ce8dc30f411d3e2918dc48e93148c3a4874f0ea6131c6aa427d84fa0a5c68e4dc5898e15726e1c39d07751db61dd839d0ed936ee030805d0846371a0c4cdc31b8a06246dd87368313016c00c805d038e06240914dc380b601746e187371b8a104c2188433084e1efc3d687cf0a4e373c6e880bf024537461ce83bf05f61f7a6e7c4c71aed37361dd8dcb8492372631086749a3b016c00b800f00ba34740914dc7874610426e2c29700b601740944dc3852e07ae02d805f03d537062c785829b7f063c0f54dbd801e00640c74dbb8ad232f602d805f197936e6030805f1a1530862998db48db7308436d4db79b6609526cec6211b3936d612a854f1b6716ac3604773898a1dca6d8c43907f536be14b82d09b5b016c02e842d025136ae02d805d024536a635186da9b4f0a5411682d49aab0e746aa86aa9b4b35dc1dc4da38ad20b526d0c4d509f9367e29185509b3b1b042a74d9b841a05a40d24d99919222ec17b88ac9b2f1b1c308828c9b2b05bc0b885209b270a646bd432b86ca0b6c18a8cdd0655364629a85728dab1b5435a4d8f86860cfc5934d8d8a4632a45ed4d8b86fe15fa6c4c03b01a5361e34886cc9b0b017c107809a9b07082415b4d7f81722f7a637c04118dd337e01f802298bb16342bf415983e205640e481bc8fc702640468cdf03490dde1bb8d7e8fb7050c10782b68fab307c31e47cb854e31723ddc43300f604b23bac20905811d7623e84908e671a4436e47118b2a15aa37ec4290ad50d2e261834a87df1c443e587750fc60fbc3ea8733082a1dd43f18d5707d21d7437e43ef8eea1f8c38887cb07de0fac37e87bb082e355c3aec0c30eb91cce1f087ba8e231c442138d828e230154029805705321ccc3ae8239052618c430587db0e21360e3ba87e31b0314ac6be4d7f85ce0c62186c07b03d9092e125850709290c0e1818015061935f62c8856a9af7028403e47db898a1f6a6bcc2370c42091a6bbc6730d991f9e21c841508d51ea635b8c488eeb1ea435b877518921f9a6bac66d0d2e123c6b9c505077135c620f834b85f60d2a6b7c3a3078935b614f82909ad7152c1ee4d698a9609ba6b3c237054209523d4c62d0f5135961998d209ac718bc60f8c9a9ac3165c2b54d5f886a10326aec4250666102a6adc43907f9356633986bf0a9d355e02a80591a620e7433d8d558cde0eea6a9c5090525354610782bc9a9f1adc2a74d4d8b3215aa3bac58b0ee9351606883c49a7b0e0c2344d39877602fc0964cdb875210323d4c05500ae34e23bac7a90faa11343ba4227844e336a3bac4d50eea19fc31a8585053634f23bac7a90faa11343ba851709aa15fa69fc39308f11dd63d487d5089a34fc028805500b235143dd8d310f9610343ba810f1a961612698c4171a611dd63d487d5089a34fc028840d021e352c3ba857e9a97137c26e809b072e11e26a4c4df0135351e65682c89a8b1ea41ef87d48eeb14ec3f1875d0a8a1dd402a829b0d5d34fe02a8059082610842148d448f5334fc2ad87a91a8e18cc33e805500b210c42138d449a8f150c02a805709aa160414d82909a8b1f2c69887ba95e30a6c16447a99a7e156c2a1805500b2014c02b87db098613143d4873309aa0a6403d857f0b0215ac578843505360ccc14887cb0c6619f41fe4d3f80aa014c02b8d3f0826106c3dd852d0ad60a643ae873304720a4c318860b0e23076c0bc87109a7f34fc02a80570eba350e36382390c220a4a6a0c4570b0534fe294875c9a7b015402b82909a7713542c04d398eba34de11c82929a6b19ec35c854e9a670dcc1cb809a9a630e741ff4c91841e324266cc43318360a5c66c4d2f884a1042696c03b031d34ae2e385ae9a5311fc25d4d27885a04b25b6cb7309362db2692c4550752102a67dc06719f6054a691c0a30066012a690c3a90842110c2054d1f80520d1c035421f8392087a677c48719dd34760698d1b886204a268cc6a30cf60fe268bc39d07f134561e183089a2716641684d1186c2195a687c5430b1a11342c144f189e215aa686c4e70afd342e26a84be9a1302641cc4d078b1e1602682c149056d179e217856a89f713ec2b540a784120524053418782b206f42f381869a0711fc2604d0185ae0c3a67fc4d7013533f614c81ea99f716c42ef4cf985c60c2267bc41f0ab9301e10b8c0699eb08e41464cf3992630cc1464ccd868e01a2665c2470c3218ec163400d81b2129c006437186e20e62664c2df060933160108306996332c406c4c758cae31d2643c0d9198a042a268c68909a131c627a856a98b305940c846d785ae0c42369c5430afd1b4609b80ad01b11b3e60484948d97168c06c421f83e2056410f81bc8d93157432082c885c70b9417185208d8b16342a1844d0afd17f631186168bcf179c2fe46c3805e012235dc6cd0d2211a22f6c5ed094e036a139c54b04e909ae135851904e51ace09d8c708327010c0c946af8a663162354c201190d1a9e1b08cc88d4b07d466545e983f217a20c4c03b0311124e2928492892b149424a419d80860672035c05300d506f602b81bc821701540854311808a0c42033c05300cd0ca602c8328861f01141874315808a0c52189c0450625068602181a0833f010c0cf40db8082036a193c059064d01a6029806880db014c036424b8a52092a124c52904910936294824c877b) (ReplayFast.packedGroup 6 0x314664d8c5118913a9e2a084ac9d4b30d42b94e758a9e1adc30c866d1ce93a8e28483ba9d4337cc2aa4e9f8d6e15526ffcdff0d6d3a761ce871a9a6b0e7438d852f1a693a6e1d685209d3314ec6eb4c25873a34c461283b89d2f35d435b40e581ca0eb405e4e95802a063a749c59708f13a46286856a9d1f08ac0f647118a561c42746cd371866324a64bcc9719e93a2e01f835a9c1338245ed4e898cea18846e24e879a8e2f6a742c6b918913a0e291852713553a061168e4a9cff05d41264e7d8a7a14826e4c3c11b92093273dc53b0b0539e60b1818e9cef32cc2b94e75877639ce28482489ce314bc2a84ca9995215524b9c52f0a6625ca737c5471b291f2e29b87ca8cbf0bdc32f4c0780b6301a035c02700d51dae212876a97b314b45ec4d5b882a356a236c41508d9096e0b5825a9bf310cc6fc4da78b32369a736c2a11881355e20b8d569cd7126c1f74e638b1e398a202c1450809340e2c58d028c6f00b431b4c298b1230a25f4c20d17d139a602a80571a6d399e1c08211013539960c081da8e0f05ec3834e63855a3732730c17b098a1d7272fc207035117ce0bd84c503621d7434b85f29cbb0074008818e9a0f150c683425b84b6069a72dc381029215f42304e5988ae336a72bc58d0b05395617d82f91155394e56182fb1549101605d8404980f02746034e5181f633c2727c3a30819393624180228ae314bc2b84e4b8b3213f2724c4a306fd102605d840917bd02d605a82609c8f121419884ba9c8b10b414c8d609c870a5c720c58f05a138fe16b835f1a3e16cc325830e9c7b00cc0244e3b8146013a71cc4c3091d346e298847d1a36153a71bc47d1c0d067e24d819e9c6b10cc0964e3382661b52718c4310789313e20b839d077115c662785708327055c0c94e2f8b4e1552716c5110a1a0f72715c13118dd38a621983589c4f162c2bf4cb182a604c40548cb09c4b1a4431f4e238262036605480d880cf074c0334e218862386a70fc42506ad38762b2812c8d9702a436545d7804a01a22e2c5c50bad386e1d083c49c3310cc1e2406b83a601aa70bc6bd0aa938562e08669071506760ab819c9c2716a42aa4e118c420932707c51f0a320f72706cdc7092d1b5636a8c48832706b40c94e0b882e370a6cecd9d1935382635b86191b89381e2a785a10d693816326864b094e16ec00180d89c07101c5ef4c7d80aa31f2700c47d091d37fe30c824c9bfb14bc2b84dfb866612ea6fcc07b06b516962d283149bef155435a8bdd1beb0a7c629432785b60c9a6f9c6b71be318641234def82fa324a13ec27d0aa937b60c084c5092d37ae2cc8c189bd3106c235472d898a1cb26f3c4150c29379606183c0999708dc6654de39b8e091a2f6c5ed034137861508c41058e377e32086de8f770a643dd4ddd884e15aa6dfcdc9193530ee2b38dbe832707cc0c94139826e04e461d4ddb884e04b20cfc201033d3766019804c86ff0dfc18c4dd78b1634326e9c2e1067537362a28580880b10145ef42ed87560bb42904dc1884a0cb46924c87826e02b40768c868c6f02740254603837a180c31b84ce9b7705446d6cd470aa9361e082828e9a371adc34b848e9a07136c605c5410afd2f661d08bad8a9614823d3c4c30f4d0ef62cd8c0a84970be412583bd0a0a142424a8dc70491092e33886750d3618841254b8b8a02140c6e647cf885a11e23dfc545055a37023d6c3a908160ddc1ee47a785ee123a3d0c505076a12523b5c33306b1197e23e84c3091e0d2432f869c8e37105421c83f88dc30a6403d81e8864713140bd821d03b90b3e15082c88377018402f8d02831b14a46aa4189997a0192084c6ab183e091a032c71b059e06240c687150f5a36ec3e787370dc2018402d8051001e017c00c805d0fbe1d840c8818117162d4c5d68ba3020e042403281b903760c8a38ac42f0ed506360c6806100b61c543a446298a8218a238ac06100be13ac25f418d8e360b3c0c4818c8617074c5ac418d8e2a1eb43df87370036003c00c87df0616063417d817b17511cb60bd8496859f0a5c0c485950122023c030805f097e36e427682c1059d1c966c3846a8e371c6c392872c8edf10ac3d3472d98ee1dbc3b6872c8a17142c3cec67307711dce02d8017001e0174069812a8e4b1c6c392876d88621dae14b8dd68e4b1cb4392474988660d5a396c23b0a46024c048808f00b6017414b8129024633642098427017e1d2412486210aba131c3ce47258a46016c02e8773052e1c943b5841b0d9a19cc0948123084e02fc3b64725852e016c02e8d1a8e3b13242b9471b8e3a1c6c39687248e9f10843d0472d8a660a5c63b8dd30e591c6e38e84310a46016c02e8297025602fc5ec871b04fb1adc30c8c9a831309f40c4874f197a36b26ebc52d1a9937566ce82489b5b1c74299829718ee36b439687251ba7106c2a786b70cda016c02e81290246109c05f8dc30e51374602d800f00be00646df4dcf80b6017c0f44dc78d36187265ec2951979371611b82489b5b016c02e84310256033c1424c77852e36b2192cc1f19250c8e191832518ed1d3e13e874f03110aee29182a7057535560b38c929a3b1adc30c8c928f4f018402d839306ad1e86030805d088e103a3cec4c50f4d1d3e14b80930122023c02d805d050a048c0948cd9017e033c20984270e92326c30f86210ce6))) (q (ReplayFast.packedGroup 6 0x17f676f85fd1acd40be087840c9b6f14bc6db8c48a05b152480f852093ab0a7c4ea502b82f23a32814c52f18921adc30c829f1d56324c0e485a6a04f05e46494fad853e28c2567cfad159d4096045808905793a6e2a58e9aa047130426c81c4a03f090480f502187523fea80fc243004540761b98398a03708540d250198a020ee280bc151083a405a4eac2a713a9405e1c2846ea02b0a7c2ba8cb30521404e20d841d15190c7e1c2831ea0230a7c6dd500f886a15c2806c07b0e9139de14f8e770521350e2948d42a01714d45045009853e31a2803c29f0519401601e80d2a0070a9c4e75001884e043c2084fff81ce35aa7feca3b087229027fdc427081530ce649829f18653fe668e8c48986b30d475a4ff7833630427fac2391d413fce68e854e9fe301bc0944fef876210327b3c54f18923d9a7f6c29d19953fae1508c689fd310b41de4fe79c1a091a7f2c859083221227f1c28904d53f864af818113890afe10482be9fbf0a841634fdd995e0e2a7edc42d1b013f664ca82f7130d3f5e7eb841708322a2a7ebcab1083e2a527eac4351d253f4e17c872c9fa30bdc3964fcf8ab22e0a7e6c4510b09352e2c6842d1a9615fa7e5c4350b593f262cc82d29f8f105c4fe4f4d8b32307416a41098a4a0422726cf4d092112062408e4c9ce314947384fa9898a3ea27e2c6690bc9154629285509c2f385c2484e71898a39c27e1c41b11893d3e29784c503023d3a7d4c52503021aac34c8c1f049a091c05f85071f520f127e0c32107f13efe11b85370d453ef610c81d69b63181c31d4ca1883610e46d88ca118813eee21c88589953106c2928ca89f73162c2c14551830215427dbc58b0b01385e34d8e169f6b11742bf4fb38b163732703c5331c0d3ec617d82f914a52b3e5678aba9f5f01dc71a4eb7846e3ada779c1811de53cae0be8f2a9e33060478c4fad88361054559468f8d321a3a779cef311f93eae0c08ea3843a075a337c0c30d5630bc3378ea29c23106c0618e109f530bbc24a4fa788363c527d2ce6d186b30d476f4fa3883610545564fa18836105452d4f9f883610544d14f9d82f61fb27cdc2f9189d3e6661f8f978faa092224ec19b093903d607a8126821306040844f958cf609ca578c15115e13e4e0bc88b29f2306041254f8f85f226127c6c15110113e2e48a817b11413e2606183c09f0f025c1cc4d078422341a1d5c3ab1d953e162918e709f070eac290472582a21c9261bc2f5070a30dc627467b8cf619bc6274f81807204aa6e5c0c31b96382a7bfc4271b013df62198d809ef7107420d89949ef31a4c36c85769eef0e0c21a84689eeb04140934f738186382a555c4350b052a3e5478aaa9ee30bd41c283b9069219743384d598a6635627b7c4351a0535666ac8c4e9edb0bd46274c139826153a5f0c0c3107d09ce1ce8be081c7038c1394aab9556107420a8a8495572a1c20c8aaa9ed714046d245518aba188412385030aa136c61ce8db09ed308dc2998252959b106c20b8acc9ecf14c44e34f65843a0b1a7b1c41b082e28d2612c41718493d8620a8ab09ebf0de41bd8ee69ebb107420a89969eb70e847654c2f8a5230ba7acc41d082a2112636c0c718da054a75cc39b0a123ae27abc179048d39fe05f8e7e9d733ae41e24f55820a0ffa7a9c1791dbd3d462998ed29dcf16247734f4f98922f9e5f386b70a0e37c27a6c5031bc53d2e26186cc9e9314bc2618d9e9bff37fc2aa4f479b8e1d727a2c4c51a353d0e0c0894c9e83107420a8a909e7f06040be88729e7b152424185209e772b4c20a8ade9e7306040be88769e6f266420c89ae9e6b1ae462a442f885e01dc180835a9e67148c6544f318b321f3a797c38508d13cb654b841915913cae0c088709e5302fc6e24f2782f2236a792c3e310b93c8e570841d15453c8621183a31e3f00fc01d83c49e3b0a8436a4d798a5235e278dcab5127e39844634f19983e3b7a78bc9f5082a27da78ac93d082a24fa789c5290d25169e2d3854e9e231314349479d8f3a1a72787c18102fa21a262bc43318ad3c3620b841f15213c2e20b841f132d3c2606183ba9e0f0be41dc4f058d3218f2781c03f06113c061ce8da49c0f08dc7034eff85f635d277ec417083626ba547c417083e106c5474acf882e106c5674efb818639d277ccde30eb93bde29481089deb05e446443c19b960f02779c17d10f13bc629f827904d93bbe26281811ddb11f42988be69dd708dc29c85a0989b0a6c6264da58a4e3692774c1811be737cc5ed4ee78a7615fa772c383099213f2771c0a304653b860c08edf846e091a708ce110ab93b7635586991c7135e66bc855c9db708640f34e75971639d276cce3917ca31223d4cd750f513b5e1b7837b09f93b560be875c8cbf0e1432f4e738986346a1dfce73077d3b4e29485509aef35dc1e04ed1981212426f9c2371be53b3e2a385209d9b14042ba4ecb8a8614826a2c42f06023512742ce850c5d3b2614a87109d8f148c29289c09d8b0a747434ec38b1239ea760c2a11d0d38960a182bc859738941654ebf820a34da75ec01d17bd3aee08281289d7302fc1244eb78186092269ccd390aa93ad629b82a10ae53ace05f8105025534e621986b70cda34e2758c22709f93abe2c7857e9d5b151c2564c33986633d2755c29f1892308c67a4c27984e34c2754c6730d39) (q (ReplayFast.packedGroup 6 0x40c59145e9835a07242f4511f8146447602780f91645446e6b18c98a233040c6425117853201bc09651159eca1f547ab4ce38b16026c6a48ce31bad444e26284c31275444614f8a469417281c14e8a4887a70a7c15389d287930f4c1e4852091ff282c47f82a7123d282e14f829d121927564ea8a0aa21f2f6c503510d88b240ba885c43306b540be213902ea213162c861510588660d52881c5b30b46388a652d1030a5a44142b28567045e32940255107802a0c62882c0ff01a5440e008822f0095237e0be88de995f32bc1c4510185c20c22005cc6f1c0a002c1874e5f9cbe083482e435381420d4c80e5061898a0be48304f91818613147c850ff88c2023c04d50fd8206320a87dc9fb053a28ca87cc87d1e1e229287bce6110fd43d664d898aa1e7130c49042cb82a20b2c2354ecf81463556081804e83230c24010819099fb004c010830899d30e847674c2397b6308c5eb40938a46355202dc05b00be33f2047c093011e018402e8ce89f2f08e47cb50f18c960b6a877c091011e019415b50ed8042007c12250eb8ab6431a874c4570da5439e298881c987730ec4d550e5865e12ea61dc2fb133d006600c805f001e016c61d80649be31a5c6f8850709252c062618be682bb055c0ae824695f32c0427c8af89e7f221c4dc817b11ed3c9e79f8f2712a5438e2838246a1c314b455a88c702fa269281ad0350d3d437e86687f0a1bb13146ba46458c8e1912833c50f20cd3f662968fd9134d436e22e8dd6a1b3017c03084c0a1af207c0c0885ca1ab14ac869c8610186271204fc5650ace027a868c54904e9433e23f84bca19b05f47fc449d8a721272865c47f09c212f276dc29d17ae0b1c0db8edaa19314b414c8c3099e708e46794d7583022f9a662cd751a9d068e29084ad18be068a132c0131989068e10982650345431e0be8be6a18b13847314e9b9d36008a861c54308be160a860c2a70a6642246d98c488f530bd420f84c30f5142fe1c083791a5142f61d482eaa113066c84450bb88ce055285cc52d084615aa053cee7014e30a26fec4391bf931b6054813118d942de2b481e8a16b0a9c11d828ca0bb11fc82e50b3869e00d46bd50b189a634a2857c5670aca049a43bc8e31116060443b48eb82f205ec4e044e589ca25bc0bc890889cb05f40bd88ea838713940e184bc9b2b0a5c09445bd9b2a07120b4c1690b790b961728306a15b365460b50a9802242a2147c23b051d42ae02b8055167942a600f83069fb70a647ed420d82d208340d140d3805e034a853c36d06c611a2852c0410086095a851c3331a5d428621084470819085610a81a89c9b108c72c4be797ce13fc7264be797ce153a703c5291c0d064601f8190a13f14946cf84ff1da136a66d485749daf0de419d4683887e042c2ea868289af3b5c26b84ba99030e54640509d8672102a7e4c295045a3f2284dc03f2079426622b90208bfb14dc2fe46db8a6e1b6c6205097827e0362669c0a50292334a16dc36505b60c3a84ac0ab025e042a0b8c1c502e212ea849c0a508e640721ddc3bb0c75424626a84bc9c9f108c727508f855a0a12555c29b1555423620d8e749bbf39b46ef90329b0f08ec6c3508b864212ea1ddc62d193102be05780a90775422611d8252a10f04146474eb9886230622d0c6190472168434984131d71421611d829d04a5420e0ba81b703cd019e0128066844707dc1114e2381da388a714c07b1c51301e0a48c069cf7162473d5065884241927f7c4271fdd3b1e2948ec69c6f149471b4139825e04e2359c0550d6538160208e049e231494788473388d21ccc2ba4d778a4e35da115c5250d2508961158225013541f6216907d210316342268478a0ff10643554e7b8a7615fc10b8e7aa0fb13ac362507b88a611e26a3cd470a9d352626e8d48a0f311446eb507785620abc04d4f979f2e40ca83ac43918813a3e0378e8ea0e712f45f484aca0e3016c0308358a0df017403084109d37407c74d4d698a3e35a2836c239053e186a7aec07106ad3cde7ae8f369ff7109c7fd4f01882e3c02693c2971a4d41ae0a482bc9ff73fec2088d25028a026a1d3c3a3074e2f7a834c12d025202cc6c44a4d84862f7a505ca0b14993e0e2a58f8281bf032406f4e9d934a313c4d7467b8cf63a72752c29f1d4a324a102c4d9040a13f2833c4d9097941962218cda9e173c2c4d184191329418e11c904898030e4c6005061989e2452818c1792061417e0e482c6a0bb134c25e505b8a0615d282ccc9320af072467a5055899210d42bb505381a204b2828c1b719e940de0db9036a09f0a7c818504d8ac604b25e2c29f1ec92e8e5d18ab9083a2a2a5d1c41b083e2a6a185cbc506162e8a75ecebd0389404e8098abb083e2a7281ec0612079412e20d88cea0930a7c147504797be02cc71a42899226106c48b426d8836107450d4233810e024411940e384da038c1445041886a40827f7c1111fdd2eb61d48bac99d333a4207420b81324102102c205041612f2822c2050389410e0cd8a389f0f02247c34c73812a31ca820c08d046533360148ccca07f050c5ef503d85c2008a81dc22d03d940e63168cf485d70bac19d461b8c36091a805c5751882402a81bc4c909790fde31686ad07ee0a3a741c5291d0540d63108c929acf14dc6b34a0b853a282a819c29f059140c67b287d51925) (ReplayFast.packedGroup 6 0xc3614c830c9a2b05446f44cff873a370c1fd8cd7817e3dd262fc41f1dfd31662ac8da69813149423e84c318121e9a61cc47d0f4d2ff614f8dac95e3041483243298a5a0ca2391c597085634fa0c8cf2118b100fe01f81908bf70c0c18480391809168668d82ef18aa1adc2d086b4893b04d471944759ff60cdc886809a86d71384694426188ea15ac1a981ec84af14942938a5e849b14ac29e90bd0a41088602b85fa835f00f468a40f790d623bc07b8901046e1c84391824d0c3a185c65386a10c4612bc494892b02fa11f40cd8539035e127424f825704a607d4264836b027a0a6c1108c291fee24ba126c8ef01ee3ca448040f781ee243c2578929125621ac14b8bfc81ef093449780f711de12bc4358929125605f429a8c33206e3a92126c0f7017e0fa440285890a7e23bc43584af12562bc44939079125205f423e8261049a0bbc30e869b0eba130c4908d3b21220e4c15a8c571b092bc643585890a7e24a40be8af084df14fc13c87bf1cc60ab425783d104de09ac120901a95e3093430c863b0ca234ec578890e97c70d8c2db40f78a3a146c29f852b18fe09ec07b84af17c52ff647780bf02fa093430e869b0eba130c7be892097c709bc138821300852dfe23e82fe859710d41654b319872094a597c17d164d1ab611d86ac965b115c595c3a91ab92c9e29486b10aba1a6c3108b26965313140c086970c322c9e87184908e3b11ec27f871d097905b60b6851b21452c9614f8f8518921b5436084650c8240ca36dc6db0db21b7c30c862d0c82326c8198c8720912c8e2948e109643106c769466f8a5219ba58ecc1d0b32055a58cccef09812c5e5d08ba704a22dfa58ac381042e15f458a8149162e2c6414b812d163a01747a6852d01660b0413b80d2963f0bec5774b1d962a37ac58c4b1b883a3cba58cc2170afa41aa58bcd9505792c56213842d1cb52bbe11c8fe68e1741dc8848d488dfb1bf438588c08397018c0e5830a959b26344c287e385f6261a385cd990dfa0bd445946fd9caa366236bc03919f11a9613b82d08ca31354731464f853a0a9c50c464d86de0cea01ac129006a049a309c2952171176626a85c18a863eda2cfc4c70986252a224c449205d128601081c50422391a130c17d04c20932220c5410a7612c21edc3331a150f660a48628879305f47f9435d8b2e2f8a194c5970df90c3e2948bf68603136467f42ff85f638e2174c3011c310b9614c812684c3371c249425f828a2f7a12ec59b1b5d096e17284ba844742d464781bd0bb2042a0d0cc8f054e04146af86d4833f0a847b2416d866613020b5c2ff1c6105a65668f611571055e14b82d282ab15848264103865e34a207cc4670881010e62f81a4800b001459880431652392400a9128808700145988ecf164205a41948b2d163203e458a813100820d7c08180eb1bb232145938b1b063605542dd864b04be0c4458e81ad0085055602b870b163e06b41e44103963203e458a8329165a3b3c590816906be04c4081912b0015040e7678b2102d203e458a8329165a0d7c58c8131000e44ac70240059d9e2c840028b2906522cb41118b1d224a055a002c329165a0d8c2648ecf164205a458c80f9162a04c45918155163a040c02b805900aa2c7c5958b1706ee126400281a1164a0f341278bfc820705b41948b2d06c603e458a80411d9e2c840b48b19026217043458b2308ce385419e8103033e2caa081c329165a363c0818dd882ab2bbc25487e304b605ac1748f83034d03e607c8b2d014a447207ccb190ca2167c07c8135025e2cbc58b83db165243c47018b2a81f303e488f8b2081f319442cf8aef02aa2ca459180f906ba03a4026808d07b2097400a84a082ab05545938033164603e4026415586be2c6418d82d707a22cbc2338b231632194407c8261164a0c3c162864d0bc60552111d12104450c461af831b0dad088e1af8e3b009e013412f8b210116004c32781f7034a1a2424c84ce82af2ca4111911902ae2c6a111c2230c26192c890825f86be013c6ec804d01162c9c009831b05ae069424c831084472c6411186a505862c94591825f0ab2040c1434c0b85be39225fec7db1922163c6054651802244a22f8c57b096a14822f7c13517f90f2658e84a51b35067e5fd83f3087d010e0218b191bb22c9c1e4831b165e1c2c5fe4157963a055c594819f0be217ac2f7865106d6080424d804316320c540038cd7165e449c2df4cd7963204d42dd43c9963243c4595837900c2167c1e48b210146335c2768b1d09362cc21e4c49921fa446458d81ad16462c74081804f009a022c1e450fd9632449c891816909322c648788b2b06be011487e8b1f096e2cc424d8d9b163943f602b81c90c1d3816702830e9aab07fc0d045ed863634022cfc0891aaa2c8a1aec0f9009d0ca687e8b2285b30d7416c83288793004c0d241a1827a010412880050b76167c2f580090341001600180050bd905b61e68b2e82d705ac0b68aef07912ff61b08bfc8fc712a43f18318a25b028c04d4cdf826607d432b42e385c6337a878d12b21e1449e0989126a1e301141ae80591d9e2c840b490f10b7604d40989127165d3b3e7678b2282d307bc0f881f303ee2c7c58e8169166144ae18d8b27006644a6890804c86270dac189460383fa180a893c3d1162944960d691239636446688c8b22a243)))) (q (q (ReplayFast.packedGroup 6 0x340c3df89e294e729cc86289de9a0f1dbc69947918b1610cc14b856b0a1a2fbc3c884d52122120c2bf84bb1a0e0ac41bc809b1d7a306a6acc2ad0d4934ce2c58297086615ac286839320f23cc42298c1d163a15f47254ca984c2123465e8eff0e160e546544cd1997a08b426a8cd11c9630341ca838f069a41dc89784ba99533a0426d84b0891b123452f8a631a66248c86e8986891b34cc83e848d14d229b44c4892514ce13140c08fa1012512361308d3320fa095c2464551898a42aa246ce01082e0e742c584330aa2131449688ef09aa08e473a80bf0a8617646cb857f0ace123471b8d591256240482e847f20e60acc1eb85bc891b12347504551882e15444c890ab1259154620b839d1e021b1c35586cd05de19dc35c869118aa3a9c65485509d4f262c4c78f6f1b5d380650a8929131a176414d90311165365e26a858b0ad6143428784830afe42440a4820f1d7a049a699cc8104c133466dc84d50b1614342878ca5090615fc84884d709fa05241078cd099030a642c58bf5194a373c370850f0a1a135424184d7037e13f4640857e9a330a6403d8e2902560c847aa4d15a16212c2686c4350f9d312e23f907294a310d423c478b852e10cc38846ad83023e840c6450387d220ea244c6ad0912313a130c1a30a0614ec295858b09aa120c7738ccf0d8a3b2414a822d219e3a0413083531a5a397481d45038346140c5278a0d14a2105c3c5853b0a56162c26a84831dce0a6c0a48ccf041e1b146868a531dfe0fa4113883509fa05441c18c4a9a1b162c83c8d331d611b1610781711a1a42b2281c1a304ae140c52d8a5f0832130c26a8ee7199e06dc29d84830536365c11c89868a07068c12b850305f614ec26a816109063b9c14d8ccf036e345434a86c50c2233d44c44d1585f6130c7008497116a05f44c746c58d3a19cc6274503883e2854534853b09aa120c773829b086a333c0db8d190a060a3431983e90d8a1a4441d8d1514e1346626a8ee7086a14ec241829b073a3a9c68c828d08f618cc25d867d1f813a9e11c898c999f342c8929090834712c40b0cd030c52052426d85410b1611fc858905d217e2fec686833b1b0a3a9c83981a3002a08bc0b08567199e13f268cc6a31a3218bc190828d036e342a897c5150905427662f8e9e9a1b145c17584031a1917ee2fd8c149e43162c79043af875e4274011512b8842111c28d8515081612cc62e45518aa2249a894ccef0a4131762238c5ca24f0bec5075125890a3b5a891cbf11ab9390e1568e429897312c2375121898641fa88fc1751ff144762cd9119852e0b526b7c599219133fe0618d9c854b106c21c8cfe833308ec0cc82a504a5108e2118d6ea21304147944c9d993a095282fc29d20be2f5a6c9c1271b26048a87ec505092533162618cc49dbb130c23e8edc8937126c5d54bb197562e8424dc49b176143c66fd851b1ab93e0601e8f80842312ec26082110b7942262ac8ba49b93156c6e44f3f856a4422385c70b20ee17026d9c29d211236cc62a4f279e4e3cfa7c1c29903cd3876569843915bd38162b38e1c8c8b07245a942fd856e3abc160400b868e00a418d82d70622191417e40078016001c7024b4780a601645a3440388060de41754e9b9f063a6a1d7c3b1075d43a621682e4875f0ebc0114037806e063a1cbc39709f9436e2618d42837b056c0fc81bca19f121c0e084bc9ccf017c73350bd88fa05f42494f77982a3ddc6ae45e78a5a179a85ccf85137942ae0c0818ca0d73bcc82dc88d209b05ec0be88fc9a27051c6898c72a077048c0968427207d33761938cdd05b540de81b8aa1098e256a81bc4c5098624e27a3c17d1e8e37ba817c1751925406e1998d28a01704141dd4ffb887230da7fbc535087215d2598cb3105913f9e0db82909f7f0c84858462b853a18ac7944fb7818636fa5ecd01f0046121c5ec4e1589863852555c68d0c7605445558c3e9c27384c7474c87887237da555caab08d50eee1dd82c8886f0a7411d8bdb1d0e308435b86c101da04d40548e230c5a19042d18bd7051e0b1c2f0805703e2321c715843702a53e9e1bd833a9eeb085c15e4cad859232b46244f71836e433a7b5c4c3165d3d860df84be9e7b06dc82e4dbf9b7e382a797c29f20b64122794c29d051d3a1674290628db70a7411d86db1cd907fe25c852083f707fc0fd8bb2941705d465543d387a6282a790c4d521d1362e22e8d8a9e0f04bc0a94c5f8986317a747c41b1e0d33a62968ce887130d8c1c44d3b852e3a3a193c365064d0b6619f82d88c27166430945ed86be17b2241c58b1a7511c607f86c286a711c41a941c38906070a676c22d19d93bfe2a190da9da7014c855411582820452285c5270a1538fe18d8e3e9d9f0ea47fd4c5398a6402a71bc5311c6d3a962948fbe9ccb13147324d07855e341a61bc41b186d3a5e20d8f709cab0a5481d4e4988c63e9a719c2411e79197e20e865e82c7062c0c78163216d311e01d8c4686a300e41708351060d38660a18d8484272fec83283708353084c0d44cc5883a0bec6624e158a461aac6cf869909fe1e9a708ccc303d9380e7b58d9e9baf148c6e1c41d09861a4a6d7c46907f20e0c19091049b5b3a5c2aa4d9b8a7242226ccc29b1f91116e22d8dd69b1f08b4661903a9abf0a5c2cc90b89a7f0a646c046a5852e1a92399c3830e65) (q (ReplayFast.packedGroup 6 0x43344c446a38f9610d41538c490d6a2f7435b862d14e241d4534842719b6041464c898c8aa7035c056825713ce27844ed89df1892106c35b855305363c447e489008aa7095c4f38c490d6e18b44ef86d5086a10e44ee842719b6041464c896481af0f7c05685530d660f9c41182a70476118c29187cb189231a46db84350d6e1ae41b6813f1e621c8c31683830d4620dc527898701ae130c64c907f0d051a8e62486b70cda196c31682a70a661a8c67f8ff91dd233d40ba8805036e33b2351cacd130a313c261841f13121a8c1a4482394be0f9c299883b19fe2632359c53304ae29f445c83c91325154e12b89e71b1a2782056c2570c9e208c056855313961acc5098c490f961ad421c8e0714211ace11d8bdb17fa1acc61086b701da404430c90f493970f7c05645ad8b5a185a2a9c25714fa28641ef8a7708622f6c76286b702a218b4420828f019e0414172892f1dd2264a056c8230a66095c32789cb015a154c50987cb0a9e10d421c86b7142218b42138d8719b5154e2a98d9d14b93a164c590cd1161154e11d853317b61f2c7f58bfd18421acc35b836d026a03b480880d70c5a154c34190489b3b404435940ad84ae0ae43278823139614cc6ce80ad141e25d467f83e7105502b60568e85130e0a0c5848e451dd2248a742c0eb0d6708ec5ed87cb1fd6308435b86c106da18b432090b5209232d40f886b2815b118c11d8bdb0f963fac5fe8c210d6e0db409a862d0cda412421b80ad1c161a0a6ceca15131a14cc5ed8e851be6367435b86c1020a02fc316864121d2417c4944e4d886a1b6a4e5c53304ae29f453289cb14ee2f6c20d86b71b3e18b478884c3051e24bc52c81050532276603d84330251272e4c9853319fe0f9c420482384ae279c4f089cb13b239344ef901107c6208a726c9e707be27664e589d912ca14bc1f38e4c9caf10d43914e4d93b633fc41149d993be37dc6438b25086a2774261902106662762703c2a717ba184462084351c0e0a3a6f3c4391bcd18ae6ef862b086a381e0828e4e9c03166c0ab4d978b360b526c6c965219a223a6bac41f1f0934662198d188c9f35d432789ca9aeb0a7414f89e6859708e477c425784ae0f8416546c58b1613543628482999f083c6674c2b846230aa6acc17b1dd9353e2c58d4085970b2c2c582571a8314b475c42cb859629ec2c582571a9e350426284c3125a363452b4d4194ea1e7469089911aea06322d0c47d0a62148c2d0479d8b164322165cd590596162c12b883b10221e744028d41098620d46c6c2990bcd350686387f08f3b204486e883a8b07150c6a042cb9a9e0b2c12b879d0b1643242c18a751aeb105420e8a6d07b6295a2c1c58b2192160c2ad8d750b16432470083db1b2d160e2a1890f11de249c0a884150b0624923cec2571a9e0b2c2c58a1514e226340a8841514d2395c4f085450b07115c7268e070b050b2e6a7858b04ae4324165879d1cae1314487892d1b1a249a72bca1514f629c46c6c1511d891e7616582570b164324763879d0aba1a4c31086b717b624b477089908f3b363453d42cb84ae162c8648e570b160b2c262890f120224b449384d51b9a0a6c6dd42cb8b16285453d89e114e22634494854502a22aac30c8c930f3a07541654e5784ae3b1c7d0858b219210c42a183a11f82395c7d48f3313213f064878fa912e9395e72b89269f43162c50a89e114e2151472b46c58d8a333a7b7c17d116d0ba605e82e90045161e2a084e10b0d3d5622e809a9ea310c40964bcf82f205ec4c64b65979e0d0c19f8b64979f2f3c1a38b669e030ab487790769c7338e443f4eeb82ae423c16a4eb19a42318a753c0bf0f75395e3498aaa9c7306044354e3786660daa703c10505360eea700c98b082a26226cbc98b083a26126acc3e304ad34866908990998f0a646634147828e0f726a7c3df04ad352e776898e9a43060449644538b1e114c16982310b1e3482699c2310e173bfc3854d21983a35247e645c1853617021d5c4850755341e17d8834998b40d42484ca9916608e488a892887b7135419983db1bf605c428a8b23841e120a22dc297084e162c26a8db90ad61434287845b09063abc25d9077080e08c48578ff11b2a42cc27e47db898a43ca3cec4d50b1633942bf829b0a8a3a1c4f0474f8a8a395c15a8d4a888f1d3c22383a90a8611246a542579e42095a28bc4d5088e31748958ce50a2e151484887db21411e4614b84270e211ab616381b704321b82351c3211a41123620f82fb198a13fc280879d1c71098662f8d4e84af0984246878b091a098412b8a5f095e2984295858b17ea261c49188391159095e246852b04c2162c12b8bf507ca2c8c351892514ce262426286ac8d47105c65487910472372c1f488048a7311f411c829d0a723bac35186170c7218bc6f78edf058e087c1464ca991de12bc262898f0d561a6487b4b238a762854494898d116629ce81889e38536120a41ccdef0d9b371c730448d84c2123465486cd14be248c6838a5d1f42131485589868d9b09842468ca90b16341c3668a6714d229b44928989098a06047748b2313ba356441c46cd84c2123465482570d9a29ec49689910f230604262841703191b361ce87910d9a131447786511202381c2458df28d9b105c1ce8d070d9a1aac780867d0d221ae41778c551d4e3d445398daf086a) (ReplayFast.packedGroup 6 0x333c2bf44018a6608ec6da436b8a8213841b58401181944060bd8ed0a1fb06dc6114edd85f63b72200c4011d5d2c8e59190f48d9f149436750fba2222baa87ac58b09aa43d424150f7897a12fc242833a90530a744144335866a139c25d50f59a0a15fa879c5791dae12ea874c301097941e68899078894333bc25080228673008c19c8b18842f085c10784bca17f3ca48478bd6a17706dc0b646c58b1613542a18f210d8942ce2c584d50d8b1b142bf50af93f2107c4f74acd84760a746104acb959a2b2c20b8ab68ae3429c21d8570a157130c2ae50a18986131449a4f5d88660ccc7ae8474a11f06dc082816ca0f32a8c263895ca0e7167c548506789861314488503b886a408e26490f08893112404d437f86ee0dfc683c021204530168808c04906f20dc683883a9b4b0f4c17c90029aef0a9c14f89cc8f431ac46bb8da50d361e82810c485094312848105023890a3ed2544ca890986131449847db8fb629542638928951325042638a88a00743ec14f90029da31494768437f86320dfc1bb809902e13ed681184ba8a33150c2738fb4828f146428f8149028d408619884c09a4b0cdc6924ff1956a0bd454b4fcd85ee0be4543448182920b02227c547090212b2225c44f089630727e3c47f19d13f0600f83089f73055481d82d28853134c62543bd88520ef27d5d05d09613ea625e84bf00c233ba01ec03d06111d3e29386b10d360be424785051b491136226874e9f47204c20c88169f43095c4c945a58a8a3ee216ec04505ba16927bdca1f05f628aa7bac2ef02ea43f2244c66d091134667058c4f017e3462672c2f7224d335614d8ce480b7016c1138cd50135376e6ed8fa3082e2b227b7c41f12693d56479841b11ed127624e81929a730a6403d8d389e8306dc85a4f2d82fa3b7a78bc5550d6e18648134f15802601322e0c21909da17041634f0f82ea3c3614c8eda9df33c3c87c817b11d93ba622f8f549d8b131c75cc41f05ea380a758c25714c90e5e2cb83969b670a547f84d8b8a6236ca07cc36101f12d1e2a18d8a94fb095c53e43a580aa2d1a0b5c3a502d536be20a8dae9a73106c69c468382761a0a23ac3a908e9072e10c81ca9a2304d468840f9826a03e2742c135217539362628faa815b15340564e499e823cb2421c2f905ee210a47fc3d3098a23fa570cac108362b82721c95308362502703cf1708363f1a6edcfa3156934661778d1885cb033c21882e49b3b106c46d4a138112284a45fc8bf118e107445d49a99376106c4d443758ac6079a17ec6211ea503c606a80f082970dcc1ba82fc821b217c41382a11061037608680dd02951b4e22f86d29b1f190476d4a038a6614c45014d8d9e1a2a2420c8aac9b0f28f420d8a2c88a715f422943a781120e9a50cc41d1f091dd63ba8a19152d290e7bd89a5083e26624fbca4313da107c4fb4a43883a106c4f44a339486106c5194d7b8116022404682c1163935e620c8a689ad3261420c89889a430a641944ccb8c2e188c6084ca197b61b043208feb06da3b047ef81350c1d31b629982370186375261ecdc51ace03b47604c31a0522422526c97d083a25da13aca4d04e9304e7248f15082e25225f1c07306ad137e15984df1f652376216859b1831232e46e841b11952f360a18f7495e30e541c7809a959b105420d8aae884310842b54a779ad2010a538c3a107b9286620f8ab494270a5c213810f006b00d403e8d9494230ea488649e7804207120b8c171097d279614b8f4c93bf0a5c6ed48bf8836107c45f49dd9e5622124edc2951b1d07a629683a30a4100de0f3803703d11b5e1aa86d706ad272e6528c7292cb004403a903a920314bc20a8439182506461d1819090471efc1c08e628f2b09dc721479399261f5465a4445888a0cdc20541918a5a06423bac41d08362a22351c987082e262229cc0ed18d90a0e1418599015a279414b853914ea1a8c2968c308d4729ec4c88a6308361a8c4968d210d6713140c646a3845a095c54182a70d461b8418681b702ea33ca351ca7b0c57295c2618f6f031914e614180ad04ae29ec06b862b0a720fb4142462b950626444f282a70c562bc4758462b9f92391428884490582083c8334539815a298c4c88a6d1b7e02b412b8a8314f60a0c4c8842d052e279415380bf024e04147588fc9207e324472e8cec850702b41418a7504ae2a0c50b89e514f6264429c8a630d4629b4315815107c620fa351c2a720ea10e436c8de11f4a18b40be821f17ad14e629282a708361a8c26184c514ae24b4219829900f61acc5368333216229fc29c839b1c9a3572359cebb19411a8e15385371bce1b1c30a8a6d0c2210d42a9c4272212336a141c0ad04ae2a0c53d89e5054e0ae414183df0aa50a0e26184c514ae24b41418b091c89154e0568a631322095c5418a170572279411d82a714f61e4c3ca8553083e295c1c9828316122f34722892d1a423ac46658c350c3604bc10d8be285070e4c4c88597142e279414187cf086a04047d287bb1a41154e4c8823b0a4a1b1c6bc8c2f0c22348405f8f29020a43a2244c39d091109761b6860e834330f436840d7852e10b488e825d1b4e1dd40a481431e621c8c6ca80351af502b6056876d01ae154c3598c490d6a2f7415386a31d0a41d4411842718921ad45ee82a71d0a41d441186b70c5a0ea40d04823915e))) (q (q (ReplayFast.packedGroup 6 0xb94142403b954608b42cc819702ae0a6c58c803b099231a40cc875a8077397414b822d219e063c03a803b1f712c6672e82971ba208b42cc842d1c8a32dc288850f031e276c26b8021219e070403784d916320ef419d4aa38316065a509cd4921c90796262910083c7166414a8a1883bf31a481d86d480e70ccc212808f075237046738d5d028a077c1ab807321fe0c047b041df89de3d84578416d8726165c269905d09fa32940ef835c82271dbc1c9859708560ccc50c8c1506ae00e403981e503c613f40b68b1902260c024b9c8f31f3623d2486c52f0a66284c4b94847898a437442344898a9e1adc2928d9f1e22251c486848912a128662128333185a1444287840b1a5e37ec0a284d906022bc45f1448199a20e4c74084d91f9212043914a13a1ba24324f7c4d50ca61c2a38dcdfd21161c6a4b2c3a3126f37ec6ae84c9201d233e2c58da0918743f482e489984ae2962446c47f205921be0db900690db3c8460648658a361032423cf8520b6427a421c095041e43a241bca97098e254a3f1c2f715dd1d6e4df89ad091a2682398c847109e0bd441d472f908620da396c4c5098623c2242c58d20f50cd624283348ca7166461545cf8a3612f2174c16b05d1137626e8b1c881f0a644b243af881e0eba2b8c5431d5d065e0cb854d0347116c0d144758a5a3d6a224cf2102c1111660e8e4a8333404c2228199165e230a0ccc199119e123447044458986230c0be8ff48333130c8634197832e06642cc822d19da06dc2aa81570d6e0a6c81c43bd98ee10b422284488723107c2618f12832f065c0cc89c313420e444df848d1ade26b21c8c1971386268484e83df13590cfe4d682fb083e36b2195c52d0779065e0cc832b197a08b42cc8c490d6a2f740cb899908ea265c16ecdfd1dca24020cbc199032e1664864832b18921afc34886bd0ca61adc32d86970a5e0cfc24682dd130d0cfe13089a4865733b411682950656380414d820f05561b5402d843507223cc20cbc199032e35bc4cd8c490d6e19b44d3857113720cfc4d8875b08e90cfe69a8901067e313a18fc2f5063d15c614a822d1caa365c6784197933615c44dc888912de065c50c457193360f7c444896f032e35d44d3432b885a0a542a68ced1f92369c64882fd991a0a120ccc19905fa0cac83c90dd218e21e2195c19905fa41e444689a1209a0cac4df841d213d0cae17e819907be0cac2b890dd127515c683c832b1de6437458f8946865722344d688fd13420bec396869d0ce6107c17d901904c10bf63b682fc863b3c4435b42dd898630e416e42fd98921adc0cc82fd1e9e4334301886485fb0bf44368c490d6e13140bd87e285fb14bc478826111e506660cc9079138623944ae817905fa3c8c04942fd833241e4551895d138623940bc8fd113862b0420f80928333066462486b70c3244942b882fd063a409c89c431d87be0c7217ecc490d6e18642b8831d05fa3f4419542fd85fa180a2b8c5710eda25022b8c8f9126e107c39885491df61664404913114264472195c99b143226e218ecc490d6e1864893831d1f0a409c4cd841f134d0c7662486b70c320bf62639027133506663b6819885bb107458d838505ee10e41a4832b0639066643781990c0644ec62491270d6e21945948881110e1234441419990de066485782dd1fe20bf44f985cf13410bf617d848d0e5a26fc50082fd0d3d0b764ac893b091a251a0ccc86f0eea449462486b70c3244dc62486b70c321dd40cc912b13dd066662486bf0d221ad431186bd0ca61adc336852f0eea12644a98941121224dc2b889290e5e1a4417a8b1b070a0c741dc843d03320b72437cf8f07be21b4467887911ca230c44c888d05f644bc6e38dec90db180c62486b7224e21947a7888318be2202432c86d10ca21bc20f8f12a24f2304464841f224d3e3e7c78fd18b3635027c7cf8f215e44f47e8872d1fe20bec86e89a0a27b243449d89470a660982857c9c3140e173c4ae4ff1a1ba26b27e8c69b0d7a153c86e89728fc71a5c59487e3092d3e3e1ef8c490d6e1a5c7f890af1e9e1cb43f1c7e31f1e26523f1cfd10fc542be62486b70c3227bc2638f8513de107c8578f53134d3fc662486b70c3244f47f8913ea2830bec24b513fa18e3e14479841f11e144f64848941126e107c0cb8f84a27721e447290dd111944e646d88c1083a449a4f7c99b1ea627ba89bcff11f0944be43c88e51dc222327e2cfc50d4d1dd63ba90eb14853fc62628a9f09863fc2509c2310b32284c89a8c1d0602143c8974ff19e5a23c27e6cfcd1fe144962a684b08c07180c892440f80ba01842075135852e3772845c4c9211544ce2a2848298c302646305131852e09dc16a4275822a09d2829c43120a500d6216829700690f1e1e384789b2f09dc6cb512f866e12ea720c2ad1c8144ae2638f8488eb284469d84270532349423a8225037e079a860c0a303d915a62b481ec830f07e40c345cf82f237ca210c5970841134626885ce953f130c26289028c07130c262886c832f0a9c62486b50c461adc3168c690daa0db429790c1047642d412981b7032e417430184c7153d449e2978c491b3e1adc8928f11098621b2892c875098e230288ec429221b2fec8584db590e6106c4374db183ae36c47b24587a19642b42c34ccf883a106c4984c0d89aa162c2a185d921ea) (ReplayFast.packedGroup 6 0x34560ba81969a130a9c6cd425d8492142478441fd853e0f245fe8eab21ba31a436a85a7026a07f412e4cd98a9e312466c4ce795060a7c50b4cd98a622a0266bc29f12e9333e2cc9134966b2cd41288b5498970a9c48548e991520a7c4744b1d808a01641b285ba833b07cc0d6819c81a704b409480b301a5223677c90f912fe05e448c4441a20e0132198c59502ad0046027804d01120044074426592823bd44d34245963a38e2106c20d048a00541f1804c848b09142a4847f21b242c4218852d0a9a0e847198521111a090c06883c52136065c13282e785321102132c5490a5a134c82e8be9189642b41f183d51fc5091623f90d921620cc41d0852d1a8a2232106d05d0a5a0e841228e6f01a2032c269905d041a11fc86c90b100460b9c7564245817214b423f83a108620f1485482650a8e09142904cc397ba3fda41bd0a1106d21be283886f0e39328e27c835a8e37022c04482b686231adc35a867917ba1c6a005c3110c9216c468f817b00150d361a6856a992308746d84c8d80223f0219dc2ed067513ce67890c1009d08560458d08835306a410a8c28814f13cc053495392323e344a94c77a1ae202a623c5611b4530ae5dd8369178107e60ad81f904413076531841f14ad3056295858917e9039612180e4981b0bbc6d74c0592fe054440d4c01866e05c25f1c5270a52269a0ecc29907da01ec1c981d9180a30025f0c17d11cd2d1e2928dc296470bbc3b54b1f9bf2403417783210cf52c760be817b11dd2c6e2708c4a96332c64463841711a12c6620a8fc295cf0a647bf4a77852a3902451c89f0836228a441cf27083629dc0bd888294ef36d40be8f5493bb2774795817b11e91e8629287a09107060444147a185f21e82135c53f0a5629dc1354a138fe60bec3fa47758eea1fac0be880293bf2f844c84973886203447c08e3085a32b9c20d8ac685570a5c15582d092b32b8c20e8aa4921b0be44ca48ff8a4a107c76e48e1937a106c4d548739462106c52047cf898a1f3a423c29703b101ce14c807314311f3e0c08ed08f97333c7b7893e8eeb06047ce475b865e05c227dd04b11c113d64ac841b128d0ef67b183bc891326fc20d89ac890b13ec1ab445183820402227c2b515e1110603a9052886f1dd445f442f930a107c4c342d385f20bdc50d401b801e006c18490708457162c26a8da1090615fc0a48af081eb107c51540b9817203d403d8299086613ac27c84f5219e0c348648e5d031e04b4066845081eb02e406e807b05320c342428cc281bb329427b8bf4817302e41ca804f07c602e4275803b0a9a12c423f8dfb072603d42aa86b701ba23fc11540f588822c8c7d540dd807602e405683930aaa1adc3368619121a0b4c244822b1e221b544b980dd19363e6c8308437120d02e62a680b90ede165c258847f20ba134c102820d038a1f3c009801d079a113a05cc0f5086644940dd847f20ba17ec296842f07423f1c2a3816f0b7a128410280cb0172158c09345fb8a9a0fc207ac54d01ea161e1998d1481eb00ec2c3890d0316153414080ad0572155435a8bdd0d6e19b41f1848905a608ac42388ff12e603d40be8ba689132b3c24445878b1636846398d830bb115e630c862d0331121621980771d15117619985fa88a70cc4011445185323624096444589c2161c1e68c4a877b28a420a8a2a875f14b41d183331a8a428c6ae811119de37ec2bc8210845708ac169cc1321ba085e77e8f9f134904062138fef075d03d64398867054e077c83a887081bb24fc48287cb054e10e40ef893c813f353c032809e819310cc14b8e351b2a032481f409f88660a5c2c7856b05a20b545f78bf104120ac406e80f5020200740648fb5065e027a07ac58f17de306c5098cd881af085c024403b81ae1c5401d40d78076035c66880f4820340fc6fd857d1ab903d606b858f007610cc14b856b0a9a0ef416a828505a643bc15882af01ea11147808071020238d2222c45d1b822d1c08a8e2c81eb0a5c2c782d50866306c66c80f51dd22d1c71643bd81ae0b4c1188eff1e01037615880dd00e2284c78040dd88660a5c06e8e3485a7035c2c7803b08660a5c1698e9109da160217ec1a3188d035e01d80d700f610cc6ca822d1f92324437042e58b322fba10bc0a518ad07660668fae82e701c44ef803d0ed503766ca80b3200a1dac5ef40d7807615342cc8bef01ae085c86c8d7b08660a5c16883bd050a051464640d7807616645f780d7031610cc14b8d4d05ca037416a8b1115ea2bec2228f2708ce2c3a06ec0dd007616645f790d91af6210c1608143052e10cc2a682fc81bb00ec2cc8bef05ca15340ab8e5f043201dc03190d91af6062c21982971a9a144c5f882d1050a0ef406e84a102e606dc2a68285086632340ec81050aaa1adc3168d3683b3155435b8d5d0cda181c0568973098a0762222c4f3069e12ea1dec59917de436418090e516390b9601d859917de43646bd843305ca210c16081431b290b962cc803b052e153471a82d119460a1210bc149042e0b0206bcc77007610cc14b83930e460b9406b848508a2114c22242e580f63f2458a8e8081af00ec2cd8bf117de1c8c1c984330a9a081463b82971af6035c1de8285191a051475e90e88347008474a41999936335c64c403b8a9a068c2cc854d0076065c5518e5d045a184c0ab903f1b4e)) (q (ReplayFast.packedGroup 6 0x5cc4fb853f0f2640c44f1901282e70a2404780f5117e08747f6408f811e10dc17141698512071c4418f2708360992047c1690512071c0b9808e85cb2b7420d8abc82e7163c810833302e6448c5f78bf1097613048008e66811f05a414481c70826023c2cc82e517e2408419981731bf64004180432d92da106c4b443259b3a2322171c413052e05a43888ba30b320b945f8906f1bf613642758f5c82d32a3c171878b02d10a26192828902d20b8e3438dda85130a2419683b10826334404781e281e301ec3b58111066637ec86784bf0a3614742878515037e428c07882e303d9131e4dc841b134d0ec619283b11b6a3d548758e42865b0a243e584131a7e2e8c19686b70c32290c68a8c9285130c9414482d0865b15545d1412b825606dc75f42d1886e2e8a144c325065a0b44144432d8ba60c9414484c700f60a642098dd10c1205d41868ca5065a1a1e2ad86868c13156c5f386091f3d0cb6242832d1422089a304c55517ca18222e9c3250512174c168c1690d4a2cb416846a590e60a64209816711c1174e1928289098e01ec2ad85d3077a0ccc3b590b105de346c51f4687842e431c58c45d3851232042e946098ab62c8c24b45d389ea09f44df44f58532312414f86b70d8218b432089d90ba60b1a263c4f5098e09f44dc45d3843204147f386e084fb3a9c13e44c78836320426344f5957e106c56f42939936185c30882390532331c0db8293020a2762144c28918260f6c3e54289864a0ec460987cb051213d414f85d3086a408c63445d3864a0ec46fb82888763251420d8956822304441d890a2898f0a642098d8715c2059c4d34491939e106c4e844819122106c44a426d93f6106c50040f584da03d450f4451853207b40f3807508a10c962958591064a12042098d3e8903377460943258ab60a647aa84af1b6a0c947a38e42864b255420d8942856714dc15385730db218b485a908f191d0aae4bc841b12f90aa615890c281e310cc80686870815027e03d8e54807b14a4187855d043218843dd8e7f061900d601a8a4b007a2bb44e280f1013e282414e81dd10d907662b0911683a314a42ae8635031a05d41878cf5043206dc7c1409f807a2bb42a280f1138a00d452587e503a20a6c15982b50532076404f8c8112b2063418781750432016c0468ce283bb1eec05f8c9b0c2e1864308863b0d5a33d20ecc0f1007a2bb464081d883a300f48998aec81e3239c01e8aed138a2ba47f08c930c3a182c34d895f098a00d45258e4d036e424423d8490807b271401a8a4b053e03c46498c330c3a185c30c81b70d362f7431d803d0e3a124457440f1855200d4525829f03a233d431a862d0c7603c404f8ae283a305d40e88219036e07247c1895e83a300d4525829f058e1904294803514960a7c16387930c7605d43168cf5036e07742ae81d112be331c0ec41dd836e05d40ee8cc705533f8457441dd954a256420f860881e300d45258529053e32d461f886107c62b0c20d855d007a30cc0ea895f053203c40ecc1d9154900f601a8a4b196a08640db81cd12be0a6407881e7205e2a9401a8a4b053e271429486170c42186460f86110c7633d464c8cb5020a00f44ac855d03b3130c574403d938a14a40ec907f007907660e6809f12bd059e14f807b01e218ec30c862d19363acc64c40f1996a08644ec830d020a282a04fc09f053600d4525829f1a1e2bb204fcd211586149c14c842d1c8a2714574809f03b22a9420f84c30d8e157430886210331027e6528ac321aa326c30b861119ea06dc7c186e102ea2a9472984c302cd00f68328ad6806b27140788ae3013e2b5c01e859921922b0c1ce8ae9006a28244738f2d0c3e19cc7478a7e81e300f42cc90c915d200d424089c511ce2a94729817d09862bba04fc03d013e184c561409f938a00f457487e503c62a94261841f064900f64e2809f085a166c14b895f0fca03c457482a90c3a182c01e8d2717de018c0388e6503ba06dc64590e885532ba401a8ee1141103c64af803514122ba478c8aa512be131c0788ac3083e14a43554167883e187430f869b0ce635cc24a40f187be027e4af89c50a52027c55284c712b200d450481671ea6239a04fcae301e20a5c4af803514121f942cc85e7162a2ba4262809f15da14dc1538de70c2a2b5c21a8b2a813f0a5c21985991d220b9404f84832122083c166822a81e32b8c20a841b15fe2b5a01ac59901e2271411c879515da09dc14b87e50d4a0aac16a829b055208b47a6823112be239c0bc8f5718c6185c0828677060235043ad8c0102e22b0c01a8ba315ae0c8457184391a2d03c64e28be11936187c34886730eda2b0c43080f115c6106c7b98f091bca2b5c1cd82ef15d23ddc72940f197c2326c30f85d317c62b5c2168be110c2152c22180f10f592f8e5f0876d1b7e2b0a5f0d0d30eda2b0a57fcd5f158518261ef8ac2864b2f840c6403d885a2714574803d00f6365408288e702fa3664631403d852e166c5748fe12042179c561842d0ad629fc01e82f903162bfa0eec9c51c0208642168297025a1eec031895f15d213147f081dd064a1822125c0c31b92092a05ec51b0a3a02f258ac52517c523ae6038b1490ef21dc6ba88eb1e7223ea6bdcfbb10c535d647188eb12b534de82b85a69a6b08dc1508f989a5f106c68fc0c31556097630c866d04b9) (ReplayFast.packedGroup 6 0xd3c09d8b550b6616c402985a301b22e3403e83d50155036601386d1170203ec641407d816e2ddc03e83d10157388c5c0407d9776011405b8b77004e00045e08c2b026a16e406c81ef170205042e5402d97760dbc0008b050156424c1cc8bc102722d54016807c81572eec5c6836f016e00048498399178211dc0558b55005a364a09dc0b716ee0cf41a785d716a904e62318b9b00a60da402280b716ee009c000813518ea054c0f785e10b96168c0a080d9170102ae05b8b77004a014c1b4804508c6009c055813b17363c1c67d8c750bbe071c0f785d502160fcc0dc864d13ce2eca07fd097170101f6722807c81d32f0c0fb8bb4816f0004238406d846e332c6e24027804e2e6a035cdbd05f900a66578068804f03ac0008027170203b43618b76804f03ac0138bbf000238f45dc83d5190a38ec5dd8cf117422ed45aa81d31c7d009e0758c82800309b40148bc1173604d40528bbf08ce0d8409c805300d60e1c33186610cce16c42f18e8502a601a40758001004e34445d08c0f176a086c036406b814a2efc1a38bb900d602945df808d067a0d0c6e98bbc80d70fcc5cd80a5177e00a45e0836100d60224233813501d22edc05b8b81087e1a142d18e2301fe2dda074c029178202945df80e91d0a0b1415940e980522f040528bbf02723f1205bc0b7026a099c074843f01d61a2c2f2815281ff03fc63f4029805203e61e68bba805305cc5dc809d16aa00a40528bbf068e17b432485b101f105ce0528bbf02e60d8c1af81af178505ce1e683d1170205cc5dd813901462ed45cd8131000e07dc10b8bc282e703ac6ec40f9813a01a45aa406b81f205cc5dd809d16aa0b645dc80a5177e0d1c0518bb5027207d45e183890cc616c403541f5808a02945df835f068e07d45db813905b6396c231823b84760e1a0facb9b01462ed40298139014a2efc0fa81330b6d0b6e0528bbf068e0d7c022813907e60b6c5c6840719ba2ef216dc029014a2efc1a38b9b01462ed463e81f511d62eda16cc0f902722c1401983cf07a209c467c83e1050508ee332864b0bd905ce1e680f981f202945df8bc108ce2e6a07ccbc102e62eec04e8b551736014c02280a5177e04e42f780f9014a2efc1b0813901462ed40f88bb30476199432584b705b62ef207ccbc31736011409c80a5177e0b6435386650cc20b8c34084cd01f10b8e09c864b06250b665cd8053014a2efc09c85ee851312dc5e14173978205cc1448bbd01462ed40fb81f1178612dc5d94289814a2efc1b0823b0cc6196414482b381462ed2144c1f7178602945df8c0b05b22ee20b9c17304db02745aa423b827202941c68bbe82e702945df8bc106c204e402983d51702010409f8657010a19841f98387067a0d0c5fd8bbc827305cc0528bbf0272302c2518bb906ee028c04e8bbd16ca2ed45aa806b0b5e190c16c413982e62f0c11d8bc104da2ee41ea8b81008204fc0528bbf06c6028c04e8bb516aa07dc0298c7b027109b611d8bc1014a2efc1b180a3013a2ed45aa8b9b068e01ac2338fdc84770f340b9c0a5177e2eec051809d008a0d7c18d8bb516aa2e6c5dc8053027216bc2d88217178607dc2dc8d1102e5085e0518bb5008a02945df835f173602745aa8053027216bc66f8bb70b6a19a432185b10066085c1368bc104762ef419383f31806396a11dc0a3176a2e6c04e8b5500a612dc5d981f1047616e45d08131190a03ec5c0426d81462ed404e8b55006602945df8b9b0272085c2da866906be119c1c5423b8bf2056210bc0a5177e0cf41a18bbd05c20c1a09cc03300d60d0c5de82e1027101ae03585d717422ddc07f8c84835f302c5dd419f879a2f020b9c131178205a61e88b8082730c1c0d7833d0bae2dda07ac5890a763b9c6828580811f03d40478b2d0271023e0b4808f05120ef414e8173042d04e607a816902720b8c1368ae082e740c458c4139811e05a41448173077a2b3c14e85370476067c85a8f2900ae06e409c82170302186c7d285fd186a11941b683f5008202120cfc08f077a05a4144862d0c76067c58c417382d203d40478289066642c41368a3302e642fc31786991cc213ea136c333054e0acc26490f1097e10d40db8c41196642d20b4c16901ea0a240e38e0707b605a4144826d06020a7c240903106590c060b4808f092105ce572841b158905a60b9816907610aae0c08cc482d305a42c380f483bf0a7c0ef41698a561644257816905560c9446584fb0a6a03d404788a3053e156c3ae83a90d2a3f2c6ae42ab81ea023c144855b086e0aac6c38301204d10de2ad843715c212247a38aef158a0be45404437851208743c98bc513520b9426343b182e60b8e1718ace85cb3c1473042e3811e0ef41448b19042e0b460bc904e82e705cc17182d10ab605a416580f50512071c1ed8dda85c70b8c4d480f51c6e085a171c0f50512156c171818105ca2b2c01a852b0b12324c180caef0c3a0bbc3058063985a1dac031811d21763992172c2890302324c30e860b01ea023c71b90cb077a2c640db8e4c85c703d46ed8e3705c905ce0b98b1905c6232c22b8d0285c714c42a786b70c5a1864144817316320b4404788a3192634dc14d84570b490b4607a8b2d042d05ce07a8289038e05cc1ed821682e73c5c14440f585a20a2445f80f502f2290a07aca430512023c07a88bf043a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d542988217098a130c2a788f713321adc2cc829503c619b42f38e9c842f346c4de4213a22e36cc05f81fb820a446a0fad0ed075507be17b84c302fa383479641d38c323cb20a9c17d11ad03e642e80e982fa1ffa06ccb470d6d02c606c881b01f202c41f2881e81b3054c40980e901b220720accea91871054e1f0815281f3204421980b1103e1644295856b0532200c26281590e9e03e20acc3e1011d054e40f80b1103503a640d80b1095e207a06cc81b1022205420f8c088163153405880d9104203a4328803a81d3153405880d91042200c26280e902a6001c84f40b182b202c4790882082b302c441080e910263e8c261816121ce367a058c1d3101e0a7c36a8159086a205c21c88190e4602c4261881282b3074c2a6880f053e1bac374815918921b5465684c90d6e1b0421a836d026a19048788cb5102607dc5a38c7483a700ec020882103de074c40b41ef807601044108c490d6e19b47e4829b0daa10e440888191f360cac40a41d3852a166437686131432205440981af883e3d220c8c76b0746108c08b90a282a7204c20e8fa30a2e206206cc81f035e203c62486b70d2e200c0a980d91039054e401803b18921adc788847f0a92054c4098fa3083e20540c8819682a7054c2968965102e105446e881882a7205404784170b36054c40b41af8586207c62486c10c821ad45ee852f100613144078d9f1bea40cc05884651031056640f9009101d046610584d681633e1414f852f08c6402436a854f17fa10d41b686c1026a19043918cb503ee06bc2cb8413053e1b5421a87230a5e153c35a8bdd0d6e18b434b900908c602c420f886f091e1e9c1778fd9085e35a42b58e4f0232108a058c52f0a9e1b043208cb503ee2ff409a836d0e8e1d142df86010a5e153c3608641196a1ad45ee86b70c5a0db414f886f1c2e0564803829101620fd434141af93361d5c3ac84190109067e4b1829f123905ce272887b10ce060444b4169a0d623944ae81791385001e3ba800681a733c4069415397e224da098c39d062104461d1811112ca351467740e98dda03a409881418a8a137c115413b89be3cfc578413989be162c27e844f1b9904c6098880d0dda12bc40e80e90fda06a40cd800104fe13547258c290ca60e3c83b40e989da03a44068139095e30a440e87ed0352066c00082cd04fd04e60748131903e02e440d40ff83360002074c4ed0432162c0748e631b9a207c407829b1c5d03a607f88190432151437684ed1cc630a4074881b101e0a6c15a82c70c763c44401812b9dfe089a07fc42b0726420207cc3e1102903a6231808f0f3a105440b8463011e03a437683ae81d3204c7d1841d18ba206206cce610fd9031e1ce8d18816f3fe462481750d6e02ae316806988660a6403d812b198d009e55a806914ba12bc55b8591004e24fc295808f18122fd4543407d990a13ca034c8c7156a2ae401680b9150e130c86389a4805b2ae40168a2b00d2132480484d5157501a655c802d145601a455d89a5156a01f40db90cb156e14c41e488c680fb2ae40168a2b00d22aec4d28ab50a8a1edc03e84c3150e137c7d9822b0536086464b407d9572269455a90c7118d01a655a8bfd053e1b5409a8c6918921b0432082c70f66009c1b687b503ee183c35b86191bde2692016cab9004e24fc0208abb189200b435b4041855a3f22016c9a50c321664013893f192605d48708bf5032d009e0e38027118e269411c8f570c3a1a6c2578f1b156d009e55c89a521ba2ad2012c4af0351001e404881b02f21fea000cb9b004a319c5dc8001000e2ef405b8b77004e2d541a285d70b6616c42d1806901fe2eea013c027000204d40038bbd016e2ddc0208bbb163a168c0164041804e001c5de800106ce04d402c83d501fe2e04253804119c101a60138007177a00041b3813500b201142dc40298052031a016ce51015500a62e29094804f13e427580e880030004012c025005100065e08007177a0f345dd8365008a016405b8b7700020dcc2398399067a009c27c84eb176a2f0c0fb85b90b62175c014c63716a9009e0988168800f001c013819e800f001c5aa8b9b004a01f40164027973604d40038b55016e2ddc012836f004e00041ea80ff1702172465885b108c604ec1cc400780d20d3c5df8b9b000e2f042338361067a00a4675400781f22e6c0038b8d025e01540a0813900d20d3c5df833d01b22ee4030800102a607bc04d8149176e080c14481fa82a70c6c1af80450b6d001e0a0813900d20d3c5df80d917720c6c1af8b9b00c2009c0008145013607bc1e88b810262001a0a0c069069e2efc06c8bb906360d7c5cd833d1782119c11d413980d20d3c5df8b9b004e0de409c406980d22efc5cd80d9177202dc5bb8141079a0f445dd8b8106be0c6c68085cd1c4505065cd8069177e009c09ccbc1026a119c0a980290bb901a60008b05005a084c5fd8371023a1082014c0d91772191c2e385ed17760f3407f8bc0804b2efc05b8b77004a04e45dd80291772376406c8b9b01f62ef45c083431c4634ac034402986be00a209cc0b716ee009401383cd07aa2f045c080ff015217242d885c3199a01a40638bb9067a0ecc0198cc880530d1c18d802881ff02dc5bb802707aa03fa06cc2e1016e2ddc01983511bb20f8c1828b55173603ec19e85d722062e0203ec0b716ee) (q (ReplayFast.packedGroup 6 0x24c1938801060a0cb412387f2865b024c1f2832710020c14049803d0dca1fe420a87f7182a0eba193c09307c2018a123c41d07d61fe2031c093007a023c2c987f5083e1fcc29584170fee2fd400387eb01621fec11c855b048e187430b869b0c162f74308878b00c61fbc1778325853e21bc24a4093864a024c3fa432581621fec01e855b0ffe0c942d087fc860b00f43fa808f082e0c12192c0930fea1ffc10687fa812700f41d9841f082e023c3f98d650fed00f604983e1007a1fcc3fd81fb09861d3c3fa40938ffe00f405887fb0fe6130c7c288010126001c2c590c90fea284c701403d81621fec01e87ff21ba09f43f540ab853e077201ec3250a561fec219803d098a1fac14c8d7c807b200405587ef01620a7c0c6803d000d0c9605887fb182a1fac00386b2815702c43fd878b0ffe02ac86e87ea81571e2c3ff80b119a220046248ff918a21adc0ba80bf01550c4e1078216860b111c3fb40fb9b7227ba008c0fb0021078e65e81e281bf090c06f40918122210a0a5c09702950c0620b8d1685fb050c6bf410389c6040a171c5251db90b6e28a90f285b30a5c7dc405b8532016a0a5c099029507ee16c81fb0fe10b661f4826c83f709b41f282d9113607ec45882db053e22e216dc2d9113609b429e887f0b1234bc16d42d990fe09b42958595052e0fa43f883e1115a08e46e582d8858b430c26e41fb84da07ec1f487f083f709b416d887f058a22c4061841b05c622bc21381fb08ae10d445c8c9b171616b2171cfb710fd07ee43f81fb19b50b6e1f088ac85b3377445742c587ca09b2144c0c31f2d09b616281371c7209b445588b7058a05d409b84c304ae22e4144889b0a46312435a86c10d722f743208df5196a41fc21a821908a222ba168c29f10dd0b1643f88b704da22ac5808136851309b445b819702ea21fc64986210d823fe46f9854f1172223c29890c5116909fe0b684b084db21fc45b813721ba09f443541cd89a612c20adc80510560b443f84137931a14a413682d9026e27840ad8a15052e09e416d8c93183e369c7be87db0d55056e16c88b30b2208e453e829f206224a414c8f7f14d2432452f8dcb0a0504de53e82a7026e28540e68617192605d40ad86250c5a33d40db8ced0589056e0ad8a7c839b093c31182fc82b70b8c16c413794fa0a9c29b82d904da08e4294878f04fe15cc73683e906da20ec180855d0512185c30c86230c2218ec12a825317ae412465a813702b607cc0e6822085130b641f4883b1d6e0a22180c2a70a6e08e432086210b563274819427f94fa1b6436f86190c5a19046498bd7196a05d482f827e85fb0b6453e89e105c722cc68484af14f10b6e0ba88b302f224a431b8e5485b329f453d8ff902ea0b6450a82db058b0b1449442db845a0c340cb42d994fa29ec297854f0d82190435b862d1ff205d414f8eab196a34dc13fc1b704320b62136ca7d04da285414f827f14f614bc7fc8eab0b4e05d40db821903920b667c1892884ff29f41368a15053e32a453e826d142a0a7c0ee829914aa3dfc6bc426d882609b414a8d8104da09fc53d426d94fa24a4159826c858b2f3c45942b38b32104c2958c1885130f8452f427f94fa2634297854f1ff2314435b8175017e18b4034819684db29ec7c98ff8847705d47f9409f8272099c4de826d04ce26f409c823b013e26e211dc267047604e2136c03b1371099e09c8c5903ad08be13c8a7683d319b433c80c6827309b44dd81d70eaa07a4133827f09a641740df8d03027208bc774427f84da26ec0f484af137a075c4be84f5137d099e0f4826d137626e405c826683d326e40eb826d137609fc22489bf133241740db8525098607a44b690b50c6a157479b82991efe08344de41e99332130c13689bb089226fc0f48f37095e42e20f4c26d137615240eb827f089226fc82e81b708fe25f40f48235200e18bc35c8c4915ce26f213fc99904da26ec04780271372130c17d84af1c0626f2136c499096226e423e898b0b22075c295826d004e0be414c8f7f17ea3a744cc86710d361e9a136c5912192075a115c2b5044d085e2418c4d0455075e10b89bd058a075c1f48f151f69075e10b89bd137209b44dd88f7110e398434f85f703163c9c28e848703ae0a240d88195033625b413c8ef1182e18dc15941d7858a085c4de89b904da26ec47b88871cc21a7c30684c503163c9c4be821d03ae06dc13f84be858b26e413689bb11ee221c730869f0bee3c9c162897d043a06d2162c26d110e26e44dd88f70be60a241368217137a0ddc47b818b1e4e221c4dd819b12da09e41f4849b19e212dc159c1cb16a50a264dc826d137623dc4438e610d3e17dc79381b484ff13b4844426d842e099e25789bc842f23dc1338217137609b44dc4267898a26e210bc9b9042e25b429988f7098a099c6cf4217937223dc4438f27042e1314862862912fa0a6c79e8c90842f3c9c44388f7137213142a689bf18921adc303905d047606dc751897c813f19442a689bb042e1d547b386b70cda027c26288f70b320a540f185e7135e009c7cd898a813f3bb40ba854d042e027c79342179332166411d89bb042e0bec6a0802684db3c9c776423b937a43144df89b904763e14133c20d011d08ee3aa84c5098623dc4cc85990ca20a540f189bf1316179c4d78c49004e16a47cd4217937a) (ReplayFast.packedGroup 6 0x7429081a508c21e742c481e30fa61e043ac87b907d234bc37d41a580a6016404c838106fa11fc0d283ee84ab3054230837906e61d22109c05300ae09ec5ac41a596da06945ab412995ce04a42c4807b042643240f1c08f00aa015c12a81e30f3e436c3a841e380aa01640f18d3084ab015402b879b21b61d320f1c5250cfa078c7a58746842704a42c4805500b21f1c3ac8e690c66432433e8d310f7104a614c8f7f0b22432402a8059025206863e887c11a6219fc31a8e690ec504a614c8f7f0b224324047807b032204a40d0879f0f62149c36384c30f8d068602a80591ab619fc31a81a103cf39a439f41a180aa01646ad867f0c6a015c6b6419180aa016402b877d0f8a009c6138d6c8253015402b861102521dec6b687d08253184433b805500b2015c6a983fe81ab04545fd852b0a7a383c1ee833b012e1022048c0d507ca064406a8fe90a1e1d7c094829b085a0a5c2cd8051045a135c0de8213017e0244645809a83231c4c39a87dd02f6015402b8e8d0ebd04a63af8e690c5e307c7e48735204e1c4a06ac05900aa04a40d080d50f9a06443de8d310cfe18d40e9ce690ebd064609481a101aa064409481a101aa1d7c3e6805500b2078c6ad41919a9e1fa206ac1d303ce064420a805900aa078c1fe83ff0a121404282839b1ab610d429485950a560f8429e87c10ae21efc761876905360fdc312825501aa0f7428c84e103ea0c620f3c1e705ce1e2c3a342e780b2015461282f50e85079e02c80551a62078e33f86351cd1074e1f487510dea0f843d880c3037b358c73441a182521f5c3e283e107d2099c01386f70186355a094c791025106461f0874c82531f743af805900a6015c73486310c161974732873503c6184c3d587bd011e0d2a056c117004604a42618111022e02b449382f71a3608344aa40ad825202b420e8e148253044401d80b90252240c49a85330a9e1adc35a862d0c4614cc4888c23210a3ca414e8acd037a36ec0d041298046045e05c803b011e045c0c880271f62079c4f687a517b61adc35a86c10d2e19b4311864110da0ee454e85050a1204a478e8feb1d823f7c2498c1109320db424e419183a6123405681d305f2384c28285550d6e1a5c2498175022e1b04320862d073a02e401d811103220a6476d89eb10da0b9c4f9419192663c840c841d38172079c4f48bdb0d6e27a44ca81d31175079e056808f1c29045e04780b90076044418381171436273c50784c319ca14cc1c28d1b0a9e28bc35b865b1f7e0d2208bc0b9007612344888779139a283414c85331c260b4c2a78505073a1adc50e81170d2e18b42138a111a4a289c249822702ea3d040f343078076023c05c8a1f1ef6009c2618dac85cf312436086411aee31a436a8cb505bf132421a8219219e040614c842708a232dc08041919276240c62482a10d6e1b543168435087224cc213908719b504a605c89ed05421e8c3d28a990daa31a41b684cd195a04d463a8c6d013d045e01d80b910d90446094811721ba044416f84c5013e08344e38f4505de3ccc20a8191136d04a6088811705ce0c1c18e8aa7083a04a218ec20d05bd0c1e17382df0222045c1068ae485cf3bbc088811713423d1417b8fa0822304441738197038e062a173c1110e2a0b7a088c2df05ce3d3c1838e7102721d0420a811112f50c1e7a782e70a5e13145268d9e85cf13147a78b25013d0b7e0478128822f437406884c50aaa1adc36086970c5a1904094808f083a045c10682df133a1d7482f83e312ce02c42a289e31b750b7e05c854509be36e410b411781a210540478117038e1d0452683af12f5096e219910506b601dc1b34129863a155208bc5550d6e3c446a7808e81a3437404f409d8a5a0fc202ed0170d1e30e2024cc9b013d008e14c843107c6008c1d08973009202740944023804613dc864402384b6045c14c81ed01a2032c02e81c10045096e21883a11c620a64296856b0f760b7c00a82e109d2096a16fc3a11c620b9c18341c1998207b2010c021090e070416f41eb9e3e063a0d1c29908623602093c20d096104960c781ea80c30d941b88125024e090412180610047068c0114371824e0f8c14c8370824b0d9428e84bb08620a642968124870f130c0e8436780c2114a093c0d105ce049a16fc4bd1f4e1302093c3650486090428e829907420d9c0f580231c4240f416f84c1037e10c486481d91d9e049c121825f1ffe2f7a1b8ccf1218201221b3c3650482063a1b2c3e11f8e12c21b0d099207d0d4e79f8227119d079623e81e4868f35246144039861200e40f64345845a062a018c1ed0062058a193cd490136160410484fc81eb13b4614820901e9092e17c824a85cb157436782b38c42438a0fcc47d0f9d07c675383be83633bfc29d858909aa17642bf86d3044e13f41a990b7041e43d20adc2e51ec904be09b81b102b62014262812f105602c40c082b3164d06c60ad88050162095c4208f4f107d056e05882571082056c86f883e82b704bc415829501621c44209824702fa06342618f7d106904be1618257108202c40ad832704ae21040e380b10de21bbc11c829f0f26324c6198cab0c36187430b81b703e204bc6538bdd20ba20f46c884cb0c1e07e40d84327864e02c2187c529061e06342ae821902ea18d41a1d05103cd0cb620a84391ef10c9e0be8247807a))) (q (q (ReplayFast.packedGroup 6 0x212203bc0770986217203bc0b1053e08e488a880b00fe107c03b852d10a101fe14f81d1016101de20e885b0532108202cc52719ed015e7fb803480ab07a458f868d1a7901465e28a168007014402c862d0006015402b8d6d1e520a443b1873d053644ca02cc62d1cd1014e35c855480a31adc028400380b201dc029800300aa015c040803b1892194403f408180b2015402b8e8d0eb1016600180770102014c03b80031892024404180590ec502460018053189201dc3f08059a18a0162041c17d0302000c0298c4900ee1c5c0208704810300ec02987710a66153c001407f9d1a1d8a02ccc5507dd014e03b86b7010218b402c8613010618b4303805300ae01fc73284c50e0e076a02cc62d01060164734874c80b3000c01d862d0ca2166432d91350a22143c02c8e6900061d8c49b874680b3016402984c31ae1020635b876d0101020e7348758810319e43168e6900aa01643a68d310ea101fe734871880ef014435b862d03cd0176078833309de1d22028c5550005007e6228cb4803b1494855400380060074302861103a50076001801d0e6a02443c280530fba0c8c389401d80060a6400e80910f0a014402c805303a618cc33e805d0f9a111c3f4829f003e1eac03d833301e22dac5e683a4803f000c0e9861100461ef4293841f003e1b1a02ec00300aa016469880230f790076001875f003a1cd43eb805500ae06f405f87bb0f5610746a1801f89861f7200ec00300aa015c3af8e8d02f21c4a001c09107ca000a002c0c3004d000e00f805d003a0014001805500ae01dc13d807f1ada0a7c316863b058e40cc040821d0e56054437340818e1a30fc371407780aa01640298b6701662e5202ec005003a017415c852b00aa016402980770eee0a745cb8b6b023a047c6be4077800a007402e82b900aa0164029829f172e02cc5b5405d80aa01643c3877d0ece0a9c64786330c6a19f436f8d5b188241043bd401d803a007e001871f00aa015c041401d8102007421a805500ae01dc80a401d80ae007402e801f00a602cc5af40838e7e3a340bc870880bb017400f80830167047c08e8d808107007c00e80810a6a1264002805300ae020c5ad82b90286084c2048b59016a0ddc6b54083800615bc041829f0e3d020e041829f0e11020e02a80571cee40ac39f4081800a000c03fc73900aa015c3b1902b0e2d007600f801d0972000c25b852b00fe102404082150a7a16f2040c52b1bf635fc73e407f812a07140098bf8803b12e400f8003096e164410284fd038a00740b7811918e62f7c878824c803f007c25b801f0006015402984b900fe2d2c041808080ff01fc041805500a6156459f408386de0d3c050839880ff007c25c800300aa014c03f8b490103164427e8205197d01fe00f84b9000600142c8808100aa014c23384fd040a32fc59c401f80aa015c7698b9300fe020c5c880050006007c0404083869e0dbc87b84bd084e219200fc05500ae007a040c05500a6015c3be87d90e561f4c6b686310c1639940eb407f80aa015c5c984c9000a015402b8b8900fe119c2758b9080ff015402b877d0fb239dc03bc53500bb12bc1f7401f88ce2e22002c00509aa3b9a002c097003e000c002857d00ba3b4c7af85890a56014422b84bd21ee121c219856b00ee128409083d1017901767af853b0a5601540298be9097212dc6148149215a3614201807116762d341eb8ead1cd62d12002c01f0a76000c2958005096e3b9c61484052159001600f807f0ada14ac041808100a6015c02e8407028a101408a825f1afe3b2c59980b3096600145b08b4f09a2388a02ec53b0a56014c02b8ec31dce39ec0a182b708122d6412c84b30a41007e2c480030a56007c02e80970006015402c8057171e083c26a8170812f14ec241407f8b1214ac02ec11d023e15aa00fc53b0a560164029805716ba0e9400f8ec31852101425a8210803f014c02c805716ba0e9460b801d06c1000e295805900a6015c0948ae7034a03545ae83a500063b0c773903f05fa02ec2f8400380ba04a406a83a500a6016402b8b5d00062dac8128e188007016406a80530252007c5b98ae7074a045459b81a516e2000c041807f010215bc3c3829d09a2036a00fc1e300ba2b9c09480d5074a04540d2805900a62dc45e68b6b0a7a0f8400f83dd075a2f7c7c38b5116de119c0c887d8803f016402983a5022a2cdc5b88299012e360408d8319000a2d4400f80ed17be3e1c1f48b6f08ce1bda04bc08300b2014c24c84ab1aaa2d5a02ecae7025203541d281a5012e2f7c74c805d1c520f84646405d80a6016402b8b5d01320e9404b8bdf017635fc2958e2516d6017425a8e7c80bb01640298b7116e634a42b787e107de0fa43ec87870f5e1e6402e870281ab069457381470132025c7af837b057a068419780d4828f051c09481a51da62b9c14c8f7d01a9051e29e81a515ce12dc773852b028e35440d08d7f081207fa0d0c1a51dce2b9c094805500b2014c5a58b4d168215bc1f081a0828f12dc0a381e385323df20a3c1a515ce14ac1758bfb1ba60cec06a81a51dce04a402a80531686015402983e1028e3ffc5a08da50c9d069609481a5011205142388122834b2b9c29e81290a560154029805704aa06941bc8ed708c2007c17681f504be2cf459f84b704b230a20d2c53d0a560e945ef8d7f080a) (ReplayFast.packedGroup 6 0x36fa05dc99100a229b409b84c50302063420b841514c60f7c53a4051932202ec49681370302131412b8a831926186431d818d0192023c6af8050819302ec4968137030213140c68c930c3218ec12b8a8301920146028826c8193165c213829718b6359460e40bb9322032452b829901d204dc26180bb031903a652b8c1d083a0ca453a40c984ae1e5c039cd6500e502ee0be826c816b02d40408559157d02d60408abf017612bc4fc88c901022afc05a8abc8177020455f83e901022afc05d826f037902ee427802702a223244d381b91282073c8134081a0fa020408b808f0082150c2c584d5090615fc0a4843521ea1c6c6c18099041e233c82e8d0b0706280c190854f0d6e1afc33c86911e4203a42348027060202ea040c0810a86162c26a857f086a120c15a84df0aaa1afc34886b70c3241f404780c907060dcc234805b02ea079a064c4d51b723bfc0ed4081a0fa023c799804120fa150c2c584d50afe36e426f85550d82190435f86910d6e19e434b808f010206f410b8a88810313540b88321086a0c047908041086a15b405d80d108d20e0c46785c1114224547e98a3680e3421482f8187184501be2168bf280cb08640ba8450808f0c2c040864516c501062c782a9008e2a8c22d804700de0104032406f852e306c0389046808f0a5c22d858f008e07d415780c90a1a1454748857b17ea12ec6e8864d0b960dbc112801500de058c69d40c983ea0abc0238041052e116c0a58cd100420324112809b032e0494696806f05b1011e0238fc883eb116c2c78cbd02ae334411284e7066a160416d8584808f32f4023808d1a923a02092ce5d032d03260078124808f089483b806f052e163c16a845b0a9a07d406480fd008e065c0b1812c808301046a787951cc60ab414b858f154610cc3b982c483fb3c9c0f340399e0600e20fac2970b1e3baa0f3cc93013d07861a684fc83b7162c6e6822b09f9064e75a8e6d06da0a8411b86410c4216ac16382c91dbe304409a819283a73d4c0e7c7d5197106f644f8a2d039e06f4517889f03a6244c730869f0c42409c4bc41d3837a28bc23e897903a6286c2618cc483a7074c0f18a3083a7155435b8619192625e20e7c17d12f1072e5168913098a06f45178d59113d06f64bc8a2d095e28c42aa86b70c32324c0be889e83730a6403e41b189be151404d8ce31046082a006c9ad082e02ca001c003001906a600181fc834b000c65041a3800631d20d0c00319bd021600180848327000c0c94191800638aa0b7c00318dd051e00185b6828b000c2ce412b80063382094c0030b71048600185ba823f000c2df411d80061aa2089c1130a9a07ec122817d02f6047c4c3909d04fe2612089c11d02260834090411d8226047c106811c8227095c0948993130e42744c283930256327c4c4811302870ccc683845c8257095c4c98c490d6e1a5c4c380bf0f7623bc2628497076e3cca094cff904ae29940618dfe8243095c68e8cd8823f0184477411da1ba13146a5411580c20fc2083c1e1188d03fe679809e81d3361425e90f70a1e2fd2053c2f71219028e7a189b2810f03fc04380e90466029c639820b0b1214ec051832681ff021c074810712f623d40c589dd01fe2212083c0e913ba041c08a811b898a0b2a08ac0e9022a0fa440341158ab215b40748087122a27740c580d1049624f41f58b9902a22522083c4af1366021c0748a39129a06040c588d501ff087484440f987b2340a043c087056230a42768330810f03a413780871dfe03e2043c559011a021c4f240f99e0206241a340e9982a316407440318c6e00c2079c399203a3a62074c0e909d6424c77340e98ada03a479f83e107d20f9401240e99b7204ac4674025816614ec0478589004a268c013884d13ea28a4555861901b73cb4462402581a2023c05980250ea61d3c26288f5053206c46c0402581a2009417c808f1bca092c33a817d0c423adc4494025816620942578559004a215c07f830481ab277412540d184ae02ca05ec6cd19250196032870a81772b240688948816b06a407f40b394de23640598adb0aaa1adc30c8ad51bde26da059c4af15aa23644db817d136e02cc4a88ad511b22b64649861d0d3642f417c81a3156502ce56a88d915b2398434f8621204e26da048c1510186020c2e880f28107030c12e40818616072c0e78ba480ff2bac2238ade80ef2174040807f10b601dc424841d0162130c0c64077816203e403b880b012602c4649861d0c421a6c0418333216200d4730885c8107202c42c807f10b6105405885290aba131442e407780fe216c03b88330b3202c43808295045a286466885e710b235ec4288c930c2e19dc13981050dc20c342198c891cf101fe03b88330162217403f83930102024c649861d0d36182c041827f1015020e2628e61006a417426981b71f7a392a040c85d01d202c203fc85d1092130c058809302fa1f8c097407780ee01fc7f288490162020442e407f816201fc43184d50106320440590310ffd020e14d8fb3105101fe001829f10ba02c411c807710b21bfc0ee880b18ee13146558c931866186c0c683f5020e185c0db81b9082a2f7482e8c750aee132c01a407790ba01dc431844710b602c403f8849083a020626180e9031901fe03b8b2d10c501a605f806880ef1ffc058829f04724454405807703ba)) (q (ReplayFast.packedGroup 6 0x31e4344811d0256133c022849e824b00bc2aa86b517ba1adc3168697021226c44bd89a3053e13d443782ff132d042600c8599005e049409781310aaa1adc34b8bf51ade04244d18b7f132d04c600c8130825f006414b8133025e04260178041021202ca099c019005e049414b89b3041a16644d1909d17da265a098c297154604be2198d4c824b26c400c802f008202cc14b8d4d0866042688f8196814b312435b862d0576029485a402f936a2b4c0a9802e803b130c36782b3003900be4da802f152a2b4c26181090319045e17b801a821300bc08480231fad042600d89b515a6253c0c0802f152a03f626187e2805f00642198deb005e28ec14f80fd129e07744da40fd936a00bc51d829f2062235a017c109016626d43ce80fd15a6253c6a7855b030228ec649861d0c321a6c31d875d005e00d208acea70525042600c80b3136a0344558811500ee04242c68bf5129e3e44569411587ce042604780fd816626d4640894f04722b4c262810881ef1e8400d40e785f2006a071c6c10c821adc3168cb5043e401a070d0cd10e1034e47a8111136102962648f70813b05f4125409b98921b043208cbb1fbe410a025d0730b3e1314499402fa19615040dd83130c51006600c80a50c6e012c0178e048033026c00c855f09f9026e31b809b013a03f4702409d8aca159c29680d28137026c2b2852d003613ac587809d161a302c2518b0b06ee0f341aa8b111f9a119c57a409d961e006c04e831b161502762b2852d00660c0c18482e10c6e0d5a04dc4eb0aca157c04d8b0d079a11e204dc01900362c1c58784630aca14b4022835f06362c2c181803306120cf47498af505c20e2c1ab8661180e06845844019813a143c04d801907aa13b4756401981360064071809d0a1a144c13882cd21a1026e04e84a9013603840758e2d01c615942b3852b0a5a1dcc22583f081c30064071826301c20d1457d40e18032038c04e84a51cc605d411680f68137038c04d85650a56348c116863710ee328c551409b8032065407182190a56026c13b8bff15f5026e03b82470bea155200cc0e3013a126410c850f0a56329411482310316006438584ed01ce0b3414283e71cbe3ab418b809b01c2045c43b803b02d214ac43b8c490d6e284430c866d0cf2045208bcaf915e62bf45818af706c6355208ac5650ace14b40b98f2704ca0a9446989b11ea6252a073c09d09f213b4071823100321c2c652818b0a1e14342958afb161e21dc0b48c490d6e18640738e5f0959039e0718ca5031614ac57d8877032e0f345888af50e46119c0fe40e381c632944e5852b050214b40c58afb10ee22340b98081057e05a41508b0881c7272c28685130a56039c104820701c5039e6528233041644b2070c5670a56038407382851a2503de131826907a22bec5898b09162215bc0b4409d8a5612c2028c29f0d91006e00d83e500a2027202ac43900a903be14f843917d60cb419084c91a510276077809d025e0fa400d409d813a03dc5358a611f6e263a07bc137011e027400d80f7095e263a07bc01b013a14ac2c884af1bba154414c892a81d3149c21c80e881df12bc00d40c98866059a04ec1fb013a095c4c981370192006c2958f47098616445fa8a58813b07ec00d8591019214ac5fa80ef0192027407b8974813b04dc07780c9013a03dc7b58a0c81ef316400d40ef80361644064852b03f601bc07b801b0b2203242958bf5003604dc04e8b2f09861e2452983e107d2293c09781510106030c2e8863b0d1a03bc61f8de908de04f4151843b028d03de00d81370b22032407b8985219223fc4c340f783c6006a074c39d1b5103260fd8137019223bc04e81e48193006c0fd83e10036027409b818b02fa07e449180f70ab22dd406183e9025d02760748257019224bc04e899281d3104c69f801a8193006c2c880e90192104c2958bf311dd03a609b823903f6156c76a817d1bc5032604e81fb026e03241618cd702b5032600d8591082614ac60c8974813b04dc41c81fa80a30f8400dc28300a2032412b80e9022a10cc08b801b024a04c414c809d0266050c19980f109de4032099c08f00a2155435b86790cda031c0998eb08287023c2aa86b70cda18644c48a5b14ce423469c83b503e104ce047833d00a2155435f86910d6a2f7435b86790cda031c016878d087237f43f389010daa080c8538133028d04c602885550d7e1a4435b86790cda095c4978923124e243c0988925073a10e46068c4e8263077c028409d88660a6403d8bf3194a0c340e0809d025a03340c74125886601442aa859917de2fc414b812500f608b472a913120d104964978923124e24dc0988924822f1db4030813704ae014439088ef125e243c29781a8822b014407480c90aaa1adc09b811500c224845a38926822b014407485550d7204dc291808f0d56130c44c8051130a43341364113853e0662074c13702260f9c09740c98aaa1adc09b8257038e04442628b290226264c0588f8507da261c351841f130a0e4c0a140bb87be0202028c283132201445368137019229d420a862b017624b412b8a8301920a644c8843302ce285c2cc822d22620452064c257132202ec49680c9142e339c07481dd14ad03a612b8ce7142e04dc4c880bb125a01445368419070d03264c880bb125a01445368295045a365c1958a6313be) (ReplayFast.packedGroup 6 0x9436086410d6a188c35b861919fe06f44fc8d67059e03b46e240458102281c42f8c6d158100f6219803b80323532013c019199d0096624910e803b006400e84331bd50076551801d007601040128a070aaa1adc30c80270f7602fc64d40278a6608ec0cb4025805e009401185fa804b0f8c00c801b005e312435a8bdd0d6e19b401e803b0b32009489a8a97004e3db4004403d80f600f442389da807b15341428da6805f00647f4401d803600ec02089c318921adc336801c804b006414b8599045a0b746ee8008803b006414b85991a9a35046ee8433134e00247b6899a80130074025801b005e00241f0808f004a011401e8aad13fe26c417a82371f1100f600483e100960cf4181801b05ee00f40c589dd0ab22ea201ecc590011009600483e9004a00241f0884c804b012c20f808500da009401e4085801201141f4882480db0094025801b016207bc42a404b80da012c3c5800880972a140048a91132e006c1f48845013a22f2022c0450012007400d878b009626c44cb8c390d3a195403689a307ca0c7c133404b801200743c5801b0472012c548806d155a363417a8f8907d22152025c009003a1e2c13c801b009622f426182f715de05d47958ced1caa041c764404b80120074022878b0b2a006c0be8c930c3a1a6c61c875d217a012c17c90c915090116004801d052e3df4004801b095e2b444d988d5152605f407e401d803a25ec00d88a1004a20b403681bd013a28da00ec01d008a26c2037c08f0771011600c801d0012164425789b3008a23d45f98bf52192104c4cb82e313450116004801d110a021c059829f02b500a61f1808e803b0074012c3e900110076012806f08c60074014806d008a27fa037c06f003a00241f58ac880df00bc00e8029004a01144fe401d801212bc00e806f030201b481a80850496006a042caaf1cc22312037c025003a00bc0378023008a02440428027003602744684091805227fa042c06f0046021400e8151004a05f48364085803a05440128289118901be4a5801d00120f8400d80d51279009600c80090166162429d8087003a00944a5806f219202d46978ac8804b00240598087005201b41f2802480db0f84004401d801201b400e8807053e40c4123401d838e0a64042801d0192211200ec80700460cf40048fdb10a63d64042884d008a209400e8028810b0024036c0b3010e2152031c29900d9007617d801d02fa018a036c29f061d0116047823705420114036884d010a189431d86d91ace304416382c91cda07cc21d8191015e02a47444085854214a430c862d0d263b7c6e2808502ea030404882c703aa3c344034091829e08dc31e86390c7e189c5ee86911ace304475a90a7040205ba042cdc501823b7c01586f3054214dc11b8ddf16620b2421e815d0c7a189c6b38003073e3a94245885480db0a8469a8c3f018618ec30c80db1559011615087c3004e214c75b80c30c2e18640368bdd0c763ad473682c9040204d41b68084804b0b0c0048025159202cc02280090586009442a80090166162429d8d2f02a2074c46240458012162429d808f13ea209468f89fc805300a4017c3e5001100a60148ac90012252c01183e9011e2ab404888548053234c0bc821d00521e4c05940298012234c29f8a72801300bc2918009016602043ce80450aaa1ae4014804b0d560f7c7244029805e00a400480b3008a27fc2aa86c10c82151426f8109146e1f2410b4045801200bc05980810f3a0424022891521ba25ea022c009005e02cc040879d008a0f7c0694045808a0024068802f0a62153c35b869718721b043208029016602043ce90dd0e52241c499809b89be151410b4045801202cc01780810f3a0114106894d21ba26ca022c009016600bc040879d021226c451b894b15a2155431486b70d820a6c30c862d0c82416416340298052011400480b3005e02043ce820d014637cc4d9404580320024059802f0102042412784d50f3a12641bf8029017202b485983ed0a2a0a1c84881b70356062c000849b008a18bc5eb8009016600bc040879d02123e2a022cf35005d00a600480b3005e020408485330f3a0ecc4d88a37129608e46f9829d080237540bf86af1a8e03b40548028801300bc0048045013627fc4698d8b11862b4204dc045021228da022c019005e00240568e45008a038447a4045805e0424004804512d625ec06e821d02f6029404d40dd910a011686e802e801300bc2aa86c10c821ad45ee86bd0d421adc316824f0a5e042406e811d122a1c9c5fe8cb5201237d409a81f706da011409482210baa00240af810b20910476017855501ba047409286b517ba1adc08481111e9e25ec7888df51cae3c2a092c12501ba0424017812b122a3d3c4bd412b805e049406e852f02561c9c0d488f4825700bc092820d0aaa1b0432086b517ba1af435086b70c5a093c29784c51e9e26cc5e28bfd196a40246fa84cb1dda087c09a821b0089049606e802f0aaa047635b86190212252c51b89b1204e324c11c80e281bb008c01785550d82190435a8bdd0d7a1a8435b862d0c32093c29780dd17fa32d48048df5026a08640fb836d008a06dc7c181751926049206ec019053200bc2aa86b70d2e042451b81bd1c8a28d42468a1d086601ec06e8d3918e20d6c7ba830c808b0a7c80382910a0e08fc11e810b0bb6)))) (q (q (ReplayFast.packedGroup 6 0x7a084c07f00520f6c57540fd84722fdc0c680fd0aba1844310828d0332072414c895a81af166406b40df816a291a032c023157d015e83e8aea80a3291c0148adf12b62a8481b911100a20f7c55f8e8300b22fdc31a89c120ae0632028cadf1542107c1ef8abe805340dc550841d138235d40c6401f803e0a7c56f87df00462afc0148aa100a2054442e89c10532152c02b82c70432019421383a9142202e469280db02ea011465b8cab186604140db80df0671036e1ba81bf00b501960048ffb0035015e31d86390c5a15e45ee8cf5084e06dc004905d00ad01460148aa10046023c7418abf053e2b7c81980510c7618fc33c869100ca002470e839d07f20d0423640658c5a0a643ef84271422349411389c10472186c8418cf480530a7c06d401f940a14dc14f8adf1d8e270400f84391bce41d46f08fa50db21b7c0ba81d50c5a256c14c8d8e803f270414f82c300121b6c21383a9086a103408281090052007c6318065206d04264e081050052041e523801f03ba318c0ea895a80532b7c52389c11d8e041483183bb0c6a05442ae802910b903f629486c681072afc07e8a47020e2bac5238151083640cc31d80831381041e55f85430b1634bc4e040fd852e00f455f841b206e19bc4e040e188c610c41d08023206e038407e8151148e040614b803a81fb11ac346861910ee324a070c4351aba387457585430095037642e82391b962afc2a180dd086a012a06ec52910ba1c946a78a4681b707744e040d7853202e200fc01f20c5031e08a81751926185c30f86770ce6031a034cc93193605d403440198032078206ac01917e5010e00c804281a70064242406b803201aa068c0190841032e00c836a8193006436b40c5803242ca060c0190d8902e600c8ddc816b006446e40b380323912057c019042102b600c8e9a815300641ae40a580323582051c01909e1027600c90ac812300642de408780322fd2042c019175901c600c8c70808b00640b2402b803215aa012c0190a41007621280088007000c056801b003a1534012804501720c0c0438c490d6e19b401582f90f523e6c0388008805700640018025015a00ac72280848057153400d8003008a021c62486b50c461adc30c802501720c0c00e8287010200ac05684630542024405382b917910246150852f1dbe37140c28d670a72351a043c0250006011405c80810056155435b86c10c5a190404389fb135a2a3486e8b011e1e251a043c61918be27cc4258eb713410116012802b0036000c00e804500db006472280ac808b01b404280b9153e3ae40228e9e810b02044b489fb1e9e2412036c0eb010214cc2a780b90d6e1ad436086970c5a188c320806d010a0bdc73987a7092e141c1309003058e094c2f48bd6810b14cc2a786c10c821ad45ee86b70c5a1a5c040808505f2346c24b808720be23c2043cb29032624ea042c995165224c2036c5330a9e1ad431186c10102444c036872c808b259c59489028057000c05683df0036000c00e81bd05f202b40158447008a153405c830304c2289c1f38071888e0a1c15c8d7717910116297853313ad00ae00d8003003a00240128081037a3e6c33986bf18922f6c4eb402580060f7c0564003803a000c01289d312fe008c4468df2804b000c012802b12de1e7411c81731d4100ae00e8003010a00ac14e802307c6254c743402b80060f8c299854f0d6e18b40e38003004a0114015854307a2012e26a8e26808b00640e386c4805736e400c83a11a8a150c01584752252121c065910905d100ae00c83a10056150c28e804514e20ddc108404587422cb42a1845f003214746a28431042235fc0228e1b06a2048a022c3c301ad00ae00c854307421112012c0450096021c4e1895d0a6600946f98e090d6e1ad4360802b02f218b4311864100e1021e025801d00060a840428087046e00947608e0918421ad436080ed0c4601b2043c1391d820f8c602408587be000a025c045140e2424814896e808b008c001c01d003601140758081009606f43bf89d312fe292411b80251c121adc35a80c1018a1864316866d0c460f4c7b486d518d236dc100815d086a04fc2648085189e0bc400140858012088c8788ec51441012e075808100961d5c4b789c305422f6c74386d518d21adc3608435026a0db431686411fbe07dc0d184390aa60022036ce09046e14cc85286411d823fac15086d51b6e3f7c1b681f7026a1b2c090404b809602041e980250d6e1ad436086190c5a188c3208c93193600ac0368c31140d01b616385331ed206b4038404b81020a641e980250d6e1b0430c862d0c82324c163817504320d0a022c081003a01144e1801d008a02c400e804512de007400d80450102009435a8bdd009601b47608e6d02a210d409c89a711f23b14391899a80db0074022897e80970074022897f0032007400d80450102009436086410d6a2f7435b866d1fbe3ad47608e6d043213240a88435219e040400489a7082e313c0f48e451f99011604080250d6a188c35b8619008a14bc02581c700da33fc4fc8c3d037901b601286c10c821ad43118bdd0d6e186441386f9021a20c47368edf1ed23f7c0f981ad0349012e04080450a5e009435b86190d82190435a8bdd0096209c37c810d109e20244188e6d1dbe0b1c6348e87026a075410d836d1642068a025c52f0102) (q (ReplayFast.packedGroup 6 0x401c51e404980420904209851f011e00b42aa86b70c3207f4224804080430084028829908fe02140048ce901021524012839b0aaa1adc3368619001a01b4219807b025a02fc0248e0b06222b02036c02102da0146010847f19d202142a480250736014403680758856165c1c983c680db155435b861903f9014623f80090102155435b8619001a0c440b48c931385008623f808519d21524012839b00da008404080090aaa11fc0288837062241e2010c47f010a33a42a48025037600840568075053200346c680090736155435b867921620c841ff810500fa0334091406d816611fc0428549004a11fc55190b10b2e04641754065801a01940898bc511f101960068919204e25fa020c00d0ab610747918b25144100ee01d8463001a01940208081011e23244728e75017e01fc21980b710ea40a4036407f801a010404088e500ca3fe40ba8c490472065c07188a480830194006803b00fe239402088c1083a024c7898e9e81271e743014041801a01fc4728041114a1c3c00185550d82190404d407f8862003401d854d07c6024c808806d82022292032c00d111100f659580088077000c006803b111200f4452800d0e1e155435b8619192608e4071844d11c900f601d859b005e01fc551403b801a236a016c1eb032d0036058800d00da00b4059800c805b155435b8697017605d401d8619007a00b403280a5192625da052c03d017605d42aa86b70d2e00b403280810c32029464989a0814b02ec2aa86b702ea186400681e70aaa1b043208c871bee32d480482df001100b62a685550d6e02ec0ba803d005a2d1c2aa86b70c32029205dc03b0aaa1adc3368081007a153400d80bb00123e6c0de80c1005a03146438a8c818b15546eb86b6818300ec2aa86b70cda006c05d80091f3606f4040800d007a0a6431686190d72148c2169121132a044c54640bb801a0a6405c84f7014f18dc0f640a59926265201dc01b001a0a542aa86b70cda186434b803d032e05d401d8413014e124c6b980a4814f324c05340a58d2e37c424b84c3132900f6006827d0079020e316861900d100f600680b3001a0a6401e85550d6e04e4052856d1ba202c405d808300e6002205dc4f5037902c62a68126814b00f409c800d0aaa1adc2a680a50012020c0588127135902c6640800c814b3204199807b1c3e021c14c876509de03c201ec00d052a00f2041c41503d10036098800c80ff0a5c219802a80af0c84029c40b0011003603f800d0222014c04185551d3e015c08888fd0e5a2c940eb407f8182014e006811100a601fc6dc873a80ff014c00681110a9a01fc48f8127010101fe001800d00a6155436086411d3e026c08880b080a700340888053027223b464381df0011014e2aa8e9f0c320292006c0030aaa3a7c30c80530ede0e4c226800d017601fc052c23919264334071888c80ff029403f88ec8177014c001876f089a003474f80b18c3223f46f78878801b0f7c74f805300061dbc2268b291e2213141c99021003619b422e8009001a3e6c03f81ca80a7000c2aa8e9f0176014c59480b100af18642918239192637bc071907900ae168410689608177111c2a280c480af41e402b869281633a7c48880bb00a6419c86e8391039608342d0891a8107044448b855501b22442029c0a500a60f8c10680b10196020c4768977018e2602065c9a111fa271c063c1171e89020e041801b05ee155476c86b70d6a18b45ee82d0810723c43a2899d053e31547768f4502b62ff436a8c69030605dc0a6836d099a006c071812905e608fc0a24053814a014c4bb89a1053e020c4404053867e014c0d781bc80a7031c029863c818f031c7c2841f11e501fe14f807e818f15547c286b70d6a107c34b8bdd0e9637d465a900917fa0db410d8135023e006c3448c39099d029626184c511e213142aa86b517ba10b42cb839311da23f45288df48107312436086411eca23c203fcf850daa104c7ea40658986450202bc93b083e251a028c0090aaa1ae4291907f1e663634785841721d622ea013c0ff11be027a00fc027003e037a013c057138208e4013805100ed015e013807715be007c523876d010500a6659828e804f009c004801f148e006c0148adf13822bac14b83e3157e3fec6df8aa1017e18dc71a401f938200a403282c321f62bac00f805680cb10b403282990149019601482c321f6015e085895a805300a42b680568053270411c8027001200a403b8adf1e76372c55f80e100522b7c4e0802700123cec06e4051804e00246e5806480530f8c01380090a862afc1f38adf00522a840258435186e006a014c3e7004e3cec00489c1005201440638abe80a301ec14c80cf1ea100a64ad89c1047200a4523854309060a6c08440298052150c79080fb018900a666884b101960582013c427004e291c76389c1020e0434550802915d643ec02880fd0046107c55f4029821a2a840838a11004e291c4e08ec7084e1f7c2b6844708ae396403f8105083a08e40148115185e0a6c05f85830bfe07646a4410d820e009c52389c11d8e109c086856d088e115c72c807f020a335408ac0fd0776023c0a88f24821b27040138a4715d643ec0ee895b004e291c4e0829f021708e4084d11511c5041e1d489c1004e042c81b8b2d0212428c87d8105020d042e0138a47053202e42c58aeb0166) (ReplayFast.packedGroup 6 0x31fc01d83e107420f1417783df004a007c2628061013d00961f0804b003e00ec26283a1078a0bbc1f180770a96015c6a2816b0eda01c46d58181203e009423d9035092901c6177801f0a9602dc034901f012a0544819863b004a1a5c23d848e80af012c00f84c51d8e01c403480a5083a037c35886bb0cba10d421c8057069101c600f84c500c30604577403b87c20e841e282ef07be007c030807f00ba00ec06280a7083a032a01dc3e100c201740b583a11a8a0f84030804b07be01fc03883e300ee2f6408080e500fa037401d40cb819603ba070c069083e0cf4070842d003e025c358869b0d8e18445ee8101012a0b4424740f9803e025c358869b0c2a13fc24740e98a6a11f40744055882a015207ac0e7003d03ce397873081e32e1c0768b9e81df149417240e3803e05f400680ce81c3029408b801e80370c6c00d4009881a0022068c4110011031e1998008817b0cdc00440bb821e002205cc4550011028622c80088127110c0044073884e0022018c3a9001100b62cb8c94801b00c42648027012a3b1c03480b70166027c0498009001a107414c80f1014900360348ec7004e0254059809f01260024039829f003e025c05b86930d8e185436c8611001a0b4401180c7005a1b3a049c29f012e10546f38501014100c601880b3013d00c60188009004e02547638069012e0a7c1964031816e02cc04f809300620292049c41d00e6009c04a8ec700d2025c05c407380d2025c05b85010a6e14d4049803521620a64039806100360c8406880a5010a3a5c04f40b9853e3192050c0ef0a6a00d204bc0b9012a02dc0258069003e1314261805d014a02cc14c8031013e00240068097086601ec2ad839d1d76028205cc02700ba131400f40a187f619fc33e86350dba3cba006c4350019025e011808480df10d459580ba8097038c07a84df009613ac5fc8c291dce003c669404b80960b0c03780f509be3b8c467406f81c60fa414c806f1dfe37441a980f480df1e740718d3f0b16021c14c907d09d613e407980a1185215a47088e5d1b12103a025c04b00de038401a858b012e021c3ce801f013a23fc0de4097809601bc04a80e1006a01f400f847d098a0aaa037c65101e9012e025806f045e03d2037c04b0f3a162c043801b012e0b4c14c80b9001206f41ce8d3f0826038483e80bd130225dc0ac806e817b02f47478de507d220ba05ec6710cea1a6c3108c9302fa229c5bf889c812f012c3ce81bd0b160a6405c800912fe0fa47db8830809714ec070818b01ea137c137888d01f2025c14d84d506fe012c4bf8c930c2e184467a81b70b9e010c2ac8bb0809703d413780f9111a03ec025811b10d1012e07a826f01f241f402581fd0d9a245a025c0fb0a7603d426f826f01f2025c02584d502e20de419082b51b72223400d865f017a2444896814081f741f407a84df04de03e426a8171064236e4446801b013e21f4476865f1cc225dc34f81410bee08640da40f981ea14ec070888d13021e0c522891b098a2bbc24182ef022e0ad451181b10276315a07ac0f901ea320c46740f987d2038a07ac0f901ea038a07cc0f901c6162c2ac911881f3062469940e389620386224858b010e18a407082090a82340c82e809107ae2c6a070c62901f2136c2c584fd071e0e546c2905c81bf0e1400d40d79dee01a2024c17d009100be261801e804f00bc2cc808701be08547c3822d004e44c40ab80d70962058416040df845a16640e684fc804f008c1f840038006009a00fc003003d01de001807681bb000c0cf40d98006312a01ac0030069033e0018876819b000c47440cb80063ce2063c0031875031600190368183000c4ea40bf80063eb205dc0031ff902de00187608163000c52040ad80062a2a054c00313e1029e0018938814b000c4cf409d8006289204dc0031535025600189828127000c4b84085800626aa040c003128901fe001895680fb000c48e40798006258a038c0030e6d01b60018aa880d7000c563406980062722032c0031215017600188fa80a3000c4454049800622a2020c003119900ee0a8900a806301ec043829900b900b60ba82990172109c6928a110057089c06d400380064492010c2990151003621c803c8007000c0068021048200ac82e84d3208a0e5c1f3804e805702cc006401982da41742698597208a3252006c02b020611fc86c84d3005a003409d81da801b155435b86190c5a008401584d3203600240168031046a1ad45ee800d003208b47538249138625fc21c8df4806301a404f401980560084121824121620d9c016807909a6147c2a4803105320062018c5610ac607b4035812c805b00ac269901b00120084121824121620d9c82e82350a3e155435a8bdd0d6e18642a4803b03fa02745f49045038a3ecc04a827500620b742b08563005900c6006895d1eae270a016c243048201c47c0825a80570084120851f0aaa1b0432086b70c5a18642a4847f0076148c016802b154641742698429013a07148868fb3042a109c10286930ac6019483c402b80420a64120802b0ac2010401584f70061010665b818e80630a64053402b8aaa1af46538549007601040ca802b043206ca015c299006200aa020c2990056134c23f84ad084e4432016c021048208d428f85550d6e18b4209808f005a0124006808f20ba1e740db8f230082))) (q (q (ReplayFast.packedGroup 5 0x14fc5e98bd50796192c2f582d706d20c540ce849900860002006c0030ab2003200ccdd91906013c0268b7916fa023400a801b06322dea00bc4af0005003e1f28002801b000c3c58003001a03ac14b85951c760b52006c023060600240798c851752369c003400987d2000a002c005013d000e011800f011e000c004800d003d000e00180098012009c0674003801e023c001818c801f02d4004400d810a000c07b4009803a003c004804b001a01740348e830006023c349863b005500260078017011e000c004401780060074007808f009608e414c806301ae0c3c07180cc801f00740078085002e006404040178096003c0358085003a02fc00b400f803a003c7418021004a02941c98029082e024c391402b978a0142014c04b00d20a7c2cb8d0d01f1009602580e08043007400780030042187430b86210c321a6c5ee86110c76007c02c80b3004a0a7c65a82190052029c3919055005900a60c08324804b007c0258ded00f1008664d80c307ce01da00ec095001e000c00e801f0166018403e401d812a3a0c001808f0aba188400f80491925003e00780f50379003e02580f500d6021411c829f0032003c0404019809601ac14f800303a202cc04740178472003e88a80408013033c0c640038006031401380190006003c004802f0139003e14c805f001e005c6e78fa900e6028a004c019003a01cc00480d4803b007414c8019000600bc0188175009601b4054854b008a025c6198793036e086401b40098062002405c80a1005500260398053001202f405d802a803b0a7414c80030096006404b801f1ba2130c036807301aa00c436d843500a6002405e81050176318c113817501b50066013800300960064017806c80330064001802f015900660018019005e02cc04d4019812e08e400f84c3013a0a7c074803521620c84073867a80070074025801f0ab6025c11c800300d6039c75383c08007025c11c8019003e156c0128021006a417485881b70642031c001828d087218cc31a867d0dbe3b341fc4025803a009c00c80bf053e009405840218a6a025c00e8027003200842ba80830db10086055806e803b0064025801f098a156c040807900fe039c01090b1006a11f429a8039003a00ec285839b007a034421a81050052152c057851d0202032406e873280530364032802918a500e629a855b073a10e4627850b1f2a19ac1458cc280430c8433d80c680330084258854720ba00640e18075012100962198055010e01ec14c80c7004a034c1ac84ef1c8e00e201dc239012d009600e83568047008c0c583e1004a008c1f1804b0eda0a1c06082b9019e2e9a012c43107c6) (ReplayFast.packedGroup 3 0x31ac02d8319000205cc5d5801b1751002e6418cf11bb2048c885800b048e376400c86fd170603b45ce400b9bb238c41d3804e800300040cd8b170052094459a802500162e12014cbc900362f2a013c8f1018624c2006c00d18c1000e1358002804b3f3c00140218ab2000a00ec00307d2007200fd10b0066323467e903d0e91007600f802318fe00840aa8027003a00fc0038bae8043007c001802318fe155c0108baf004a009e0438302804b0074003402186061eec67e8c42803f008c5e8801d19e2442c079401d800603ac6788b6918fe3764642804f1c762df45e88baf01162f1c078806700220f541e885b3049e)) (q (ReplayFast.packedGroup 2 0x1c5d58ba91906006c00e400b801206e2002c00b001206e40048c83003a008c63f8019000a037c027808b009a004c71d8cf1004e0714023400b8012008c6418cf1003d000e0048dd88003000404c800d000500060088017001231fc0058c850096320c00e8cf11bb201340098015034e013c0458089011a) (ReplayFast.packedGroup 0 0x84025800f002e002400183d500021102001c009190a000c00480050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24203 : (runProg 6 (evenMask 217) (s24203,get4 s24203 0) p24203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h8 h28 h29 h30 h64 h68 h78 h80 h84 h90 h93 h100 h107 h108 h114 h116 h117 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4767 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1148 7),Z5493,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2323,Z3524⟩,⟨⟨(R u7 Z309 7),(R (R Z5077 u84 84) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5701 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2547 121),Z3750⟩,⟨⟨(R u108 Z588 108),(R Z5210 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,(R u57 Z2940 57),Z4044⟩,⟨⟨Z882,(R Z5347 u90 90),Z882,Z882⟩,⟨(R u71 Z2023 71),(R Z7217 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3259 u125 125),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4798 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5602 u114 114),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,(R u126 Z2377 126),Z3570⟩,⟨⟨(R u71 Z364 71),(R Z5119 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1560,(R Z5741 u114 114),Z1560,Z1560⟩,(R u116 Z2642 116),Z3789⟩,⟨⟨(R u78 Z695 78),(R Z5247 u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,(R (R u121 Z2964 121) u125 125),(R Z4205 u100 100)⟩,⟨⟨Z943,(R Z5372 u90 90),Z943,Z943⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3323,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4848 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z5636,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2426 u43 43),Z3619⟩,⟨⟨Z450,(R (R Z5142 u84 84) u114 114),Z450,Z450⟩,⟨(R Z1605 u93 93),(R Z5778 u114 114),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3864⟩,⟨⟨(R u71 Z742 71),(R Z5271 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1927,Z6923,Z1927,Z1927⟩,(R u121 Z3055 121),(R Z4264 u90 90)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5406 u90 90) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2162 u44 44),(R Z7594 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3390,Z4587⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4896,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,(R Z5667 u100 100),Z1373,Z1373⟩,Z2451,Z3689⟩,⟨⟨(R u107 Z526 107),(R Z5177 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u65 Z1692 65),(R Z5842 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2862 117),Z3966⟩,⟨⟨(R u65 Z840 65),Z5306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6981,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3202 126),(R Z4308 u90 90)⟩,⟨⟨Z1105,(R (R Z5448 u100 100) u114 114),Z1105,Z1105⟩,(R u108 (R u107 Z2271 107) 108),Z3471,(R Z4691 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4778 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1163 71),Z5501,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2339,Z3530⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5711 u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2566,Z3756⟩,⟨⟨(R u29 Z618 29),(R Z5216 u114 114),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6534 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2947 57),(R Z4139 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5355 u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7295 u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u126 Z3291 126),(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1217 120),Z5609,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u126 Z2386 126),Z3579⟩,⟨⟨(R u1 Z389 1),(R Z5125 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,Z5752,Z1584,Z1584⟩,(R u116 Z2649 116),Z3830⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5252 u100 100) u114 114),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1894 u53 53),Z6894,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z2972 57) 62),Z4224⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5377 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7523 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3337,Z4535⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4857,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5642 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2431,Z3644⟩,⟨⟨(R u78 Z467 78),(R (R Z5151 u84 84) u114 114),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5817 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2825,Z3874⟩,⟨⟨(R u71 Z751 71),Z5285,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1945,Z6927,Z1945,Z1945⟩,(R u121 Z3059 121),(R Z4272 u90 90)⟩,⟨⟨Z1077,(R Z5417 u90 90),Z1077,Z1077⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7733 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3424,(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z5060 u84 84),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1384,(R (R Z5681 u100 100) u114 114),Z1384,Z1384⟩,(R (R Z2475 u44 44) u64 64),Z3696⟩,⟨⟨(R Z540 u67 67),(R Z5192 u84 84),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u65 Z1701 65),(R Z5855 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2909 116) 120),(R Z3985 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5317 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R Z6996 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3209 126),Z4331⟩,⟨⟨(R Z1126 u118 118),Z5454,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u108 (R u107 Z2278 107) 108),Z3500,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4787 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R Z5590 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2346 u125 125),Z3546⟩,⟨⟨(R u71 Z325 71),(R Z5092 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5726 u114 114),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2582 u52 52),Z3762⟩,⟨⟨(R u78 Z632 78),Z5236,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1788,(R Z6558 u28 28),Z1788,Z1788⟩,(R u121 Z2952 121),(R Z4171 u84 84)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5361 u90 90) u100 100),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u120 Z2064 120),Z7338,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 (R u120 Z3301 120) 126),(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4832 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u120 Z1228 120),Z5615,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u126 (R u78 Z2393 78) 126),Z3594⟩,⟨⟨(R u1 Z404 1),(R (R Z5131 u84 84) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1589,Z5766,Z1589,Z1589⟩,(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),Z3840⟩,⟨⟨(R u7 Z710 7),Z5258,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u117 Z1903 117),Z6900,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3020 57),(R Z4232 u114 114)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5391 u90 90) u114 114),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),(R Z7530 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373,Z4559⟩⟩,⟨⟨⟨Z194,Z4866,Z194,Z194⟩,⟨Z1358,(R Z5655 u100 100),Z1358,Z1358⟩,Z2435,Z3651⟩,⟨⟨(R u78 Z484 78),(R Z5165 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1655 u80 80),(R Z5823 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2849 u53 53) u56 56),Z3878⟩,⟨⟨Z777,Z5291,Z777,Z777⟩,⟨Z1957,(R Z6940 u80 80),Z1957,Z1957⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4283 u90 90)⟩,⟨⟨Z1083,Z5436,Z1083,Z1083⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7743 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3433,Z4647⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5065 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1391,(R (R Z5687 u100 100) u114 114),Z1391,Z1391⟩,Z2482,Z3712⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z5197 u90 90),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1714,Z6078,Z1714,Z1714⟩,(R u120 Z2913 120),(R Z4003 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5325 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z7024,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3232 u61 61) u64 64),(R Z4347 u114 114)⟩,⟨⟨(R u7 Z1132 7),Z5462,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R Z2294 u100 100) 108),Z3506,(R (R Z4756 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4792 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,(R Z5597 u100 100),Z1182,Z1182⟩,(R u62 Z2356 62),Z3564⟩,⟨⟨(R u71 Z332 71),(R Z5101 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5733,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2613,Z3778⟩,⟨⟨(R u78 Z684 78),(R Z5241 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z6886 u80 80),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u121 Z2957 121),(R Z4191 u90 90)⟩,⟨⟨Z922,(R Z5366 u90 90),Z922,Z922⟩,⟨(R Z2078 u100 100),(R (R Z7401 u28 28) u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4841 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5627,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2404,Z3614⟩,⟨⟨(R u65 Z430 65),(R (R Z5137 u84 84) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1601 u93 93),Z5772,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u117 Z2764 117),Z3860⟩,⟨⟨(R u7 Z719 7),Z5266,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1914 117),(R Z6917 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3033 57),Z4251⟩,⟨⟨(R u29 Z1025 29),(R (R Z5397 u90 90) u114 114),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R Z2157 u44 44),(R Z7589 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3384,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,(R Z5662 u100 100),Z1368,Z1368⟩,(R u107 Z2440 107),Z3663⟩,⟨⟨(R Z515 u43 43),(R Z5171 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),Z5831,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R u117 Z2855 117) 120),Z3882⟩,⟨⟨(R u1 Z817 1),Z5297,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1975 u118 118),(R Z6972 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R Z1100 u30 30),(R Z5443 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u107 Z2230 107),Z3446,Z4671⟩⟩,⟨⟨⟨Z292,(R Z5072 u84 84),Z292,Z292⟩,⟨Z1427,(R (R Z5693 u100 100) u114 114),Z1427,Z1427⟩,(R Z2504 u80 80),Z3735⟩,⟨⟨(R u68 Z580 68),(R (R Z5202 u90 90) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1726,Z6358,Z1726,Z1726⟩,(R u120 (R u116 Z2923 116) 120),(R Z4025 u114 114)⟩,⟨⟨Z875,(R Z5342 u90 90),Z875,Z875⟩,⟨(R u71 Z2018 71),(R Z7129 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3254,Z4428⟩,⟨⟨(R u7 Z1141 7),(R Z5467 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2316 u61 61),Z3517,(R Z4761 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),(R Z5494 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2332,Z3525⟩,⟨⟨(R u7 Z310 7),(R (R Z5078 u84 84) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1443 u90 90),(R Z5707 u100 100),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u121 Z2548 121),Z3752⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z5211,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6398,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2941 57),Z4047⟩,⟨⟨Z883,(R Z5350 u90 90),Z883,Z883⟩,⟨Z2030,(R Z7249 u28 28),Z2030,Z2030⟩,(R Z3260 u125 125),Z4452⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4801 u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1207 u8 8) u56 56),Z5603,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,(R u126 Z2380 126),Z3572⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5120 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1562,(R Z5742 u114 114),Z1562,Z1562⟩,(R u116 Z2645 116),Z3823⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5248 u100 100),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1873,(R Z6891 u28 28),Z1873,Z1873⟩,(R u62 (R u57 Z2966 57) 62),(R Z4207 u100 100)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5374 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2115 121),(R Z7502 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,Z4525⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z5637,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2428 107),Z3620⟩,⟨⟨Z456,(R Z5147 u84 84),Z456,Z456⟩,⟨Z1606,Z5781,Z1606,Z1606⟩,(R u62 Z2789 62),Z3866⟩,⟨⟨(R u71 Z745 71),Z5272,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,Z6924,Z1928,Z1928⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5407 u90 90) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u108 Z2177 108),(R Z7596 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3413,Z4621⟩⟩,⟨⟨⟨Z247,Z4903,Z247,Z247⟩,⟨Z1375,(R Z5670 u100 100),Z1375,Z1375⟩,Z2454,Z3690⟩,⟨⟨(R u107 Z529 107),(R (R Z5181 u84 84) u114 114),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1694 65),Z5845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2863 117),(R Z3979 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5312,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R Z6982 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3203 126),(R Z4311 u90 90)⟩,⟨⟨Z1110,(R Z5449 u100 100),Z1110,Z1110⟩,(R u108 (R u107 Z2272 107) 108),Z3472,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1165 71),Z5508,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2342 u125 125),Z3531⟩,⟨⟨(R u71 Z321 71),(R (R Z5086 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1459 29),Z5715,(R u29 Z1459 29),(R u29 Z1459 29)⟩,Z2567,Z3757⟩,⟨⟨(R Z621 u14 14),Z5220,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1763 u114 114),(R Z6538 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5356 u90 90) u100 100),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z7310 u28 28),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R u126 (R u120 Z3292 120) 126),(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4826 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1222,Z5610,Z1222,Z1222⟩,(R u126 Z2388 126),Z3589⟩,⟨⟨(R u1 Z392 1),(R (R Z5127 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,Z5761,Z1585,Z1585⟩,Z2658,Z3833⟩,⟨⟨(R u78 Z703 78),(R Z5253 u100 100),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1897 u53 53),Z6895,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 (R u121 Z2992 121) 126),Z4227⟩,⟨⟨(R Z969 u67 67),(R Z5380 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7524 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3339,Z4547⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z4858,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R Z1312 u28 28),Z5645,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u107 Z2432 107),Z3645⟩,⟨⟨(R u78 Z473 78),(R Z5152 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5818,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2842,Z3875⟩,⟨⟨(R Z754 u80 80),(R Z5286 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1949,Z6929,Z1949,Z1949⟩,(R u121 (R u107 Z3060 107) 121),(R Z4273 u90 90)⟩,⟨⟨Z1079,(R Z5431 u100 100),Z1079,Z1079⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7734 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3425,Z4631⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5061 u84 84) u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1388,(R Z5682 u100 100),Z1388,Z1388⟩,(R (R Z2477 u44 44) u64 64),Z3707⟩,⟨⟨Z546,(R Z5193 u90 90),Z546,Z546⟩,⟨(R u65 Z1703 65),(R Z5862 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2910 116) 120),(R Z3987 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5319 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z7003,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4332⟩,⟨⟨(R Z1127 u118 118),Z5456,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u108 Z2280 108),Z3501,(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4788 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R Z5591 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2348,Z3547⟩,⟨⟨(R u71 Z326 71),(R Z5094 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5727,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R Z2584 u52 52),Z3763⟩,⟨⟨Z638,Z5237,Z638,Z638⟩,⟨(R Z1790 u43 43),(R Z6566 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2953 121),(R Z4183 u84 84)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5362 u90 90) u100 100),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u120 Z2070 120),Z7340,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3302 126),(R Z4505 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4836,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1229 u84 84),Z5616,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 (R u78 Z2394 78) 126),Z3595⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1597,Z5767,Z1597,Z1597⟩,(R u117 Z2757 117),Z3854⟩,⟨⟨(R u7 Z713 7),Z5260,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u117 Z1905 117),Z6905,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3022 57),Z4235⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5392 u90 90),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z2136,(R Z7568 u28 28),Z2136,Z2136⟩,Z3375,Z4561⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5656 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2437,Z3656⟩,⟨⟨(R Z490 u90 90),(R (R Z5166 u84 84) u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1656 u80 80),(R Z5826 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u120 (R u117 Z2852 117) 120),Z3879⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5292 u114 114),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1965,(R Z6949 u28 28),Z1965,Z1965⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4284 u90 90)⟩,⟨⟨Z1088,(R Z5437 u114 114),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7749 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3437,(R Z4651 u114 114)⟩⟩,⟨⟨⟨Z289,(R Z5066 u84 84),Z289,Z289⟩,⟨Z1392,(R Z5688 u100 100),Z1392,Z1392⟩,(R u108 Z2485 108),Z3713⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5198 u90 90),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1715,Z6178,Z1715,Z1715⟩,(R u120 Z2914 120),Z4017⟩,⟨⟨Z859,(R Z5326 u90 90),Z859,Z859⟩,⟨(R u71 Z2012 71),Z7026,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3233 u61 61) u64 64),(R Z4348 u114 114)⟩,⟨⟨(R u7 Z1135 7),Z5463,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,Z3509,(R Z4757 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4793 u90 90) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,Z5598,Z1184,Z1184⟩,(R u62 Z2360 62),Z3566⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5115 u84 84) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,Z2632,Z3780⟩,⟨⟨(R u78 Z685 78),Z5242,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1819,Z6887,Z1819,Z1819⟩,(R u121 Z2961 121),(R Z4192 u90 90)⟩,⟨⟨Z926,(R (R Z5367 u90 90) u114 114),Z926,Z926⟩,⟨Z2083,(R (R Z7413 u28 28) u80 80),Z2083,Z2083⟩,(R u126 Z3306 126),Z4515⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4843 u100 100) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5630,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2409,Z3615⟩,⟨⟨(R u65 Z431 65),(R Z5138 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1602 u93 93),Z5773,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3861⟩,⟨⟨(R u7 Z720 7),Z5267,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1919,Z6919,Z1919,Z1919⟩,(R u121 Z3045 121),Z4252⟩,⟨⟨(R u29 Z1028 29),(R Z5398 u90 90),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R Z2159 u44 44),(R Z7590 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3385,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4887,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,(R Z5664 u100 100),Z1369,Z1369⟩,Z2441,Z3672⟩,⟨⟨(R Z519 u43 43),(R (R Z5172 u84 84) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2856 120),Z3883⟩,⟨⟨(R u1 Z823 1),(R Z5301 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1976 u118 118),Z6973,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u62 Z3191 62),(R (R Z4292 u90 90) u114 114)⟩,⟨⟨(R Z1101 u30 30),(R Z5444 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u107 Z2233 107),Z3447,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z5073 u84 84) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1430,(R (R Z5696 u100 100) u114 114),Z1430,Z1430⟩,Z2507,Z3737⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z5206 u90 90),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1729,(R Z6362 u28 28),Z1729,Z1729⟩,(R u120 Z2924 120),(R Z4027 u114 114)⟩,⟨⟨Z877,(R Z5344 u90 90),Z877,Z877⟩,⟨(R u71 Z2019 71),(R Z7130 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3255,Z4439⟩,⟨⟨(R u7 Z1143 7),Z5472,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2318 u61 61),Z3519,(R (R Z4762 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4772 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1158 71),(R Z5497 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2334,Z3527⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5080 u84 84) u90 90),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5709,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u121 (R u117 Z2550 117) 121),Z3753⟩,⟨⟨Z599,Z5212,Z599,Z599⟩,⟨(R Z1760 u100 100),(R Z6410 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2945 57),(R Z4123 u84 84)⟩,⟨⟨Z884,(R (R Z5352 u90 90) u100 100),Z884,Z884⟩,⟨Z2041,(R Z7250 u28 28),Z2041,Z2041⟩,(R Z3261 u125 125),Z4463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,Z5606,Z1210,Z1210⟩,(R u126 Z2382 126),Z3574⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5121 u84 84) u114 114),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u29 Z1564 29),Z5745,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u116 Z2646 116),Z3824⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5250 u100 100),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1876,Z6892,Z1876,Z1876⟩,(R u62 (R u57 Z2970 57) 62),Z4216⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5375 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),(R Z7512 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328,Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4851,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5638 u114 114),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2429,Z3632⟩,⟨⟨Z460,(R Z5149 u84 84),Z460,Z460⟩,⟨Z1614,Z5782,Z1614,Z1614⟩,(R u62 Z2790 62),Z3868⟩,⟨⟨(R u71 Z746 71),Z5275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z6925,Z1931,Z1931⟩,(R u121 Z3057 121),(R Z4269 u90 90)⟩,⟨⟨(R Z1070 u93 93),(R Z5410 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2187,(R Z7633 u28 28),Z2187,Z2187⟩,Z3415,Z4623⟩⟩,⟨⟨⟨Z266,(R (R Z5057 u84 84) u90 90),Z266,Z266⟩,⟨Z1378,(R Z5671 u100 100),Z1378,Z1378⟩,Z2458,Z3691⟩,⟨⟨(R u107 Z535 107),(R (R Z5182 u84 84) u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1695 65),Z5846,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2864 117),(R Z3980 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5315 u90 90) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),(R Z6993 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3205 126),(R Z4312 u90 90)⟩,⟨⟨Z1116,(R Z5452 u100 100),Z1116,Z1116⟩,(R u108 (R u107 Z2274 107) 108),Z3475,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4784 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R Z5587 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2344 u125 125),Z3534⟩,⟨⟨(R u71 Z322 71),(R (R Z5087 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5716,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2579,Z3759⟩,⟨⟨(R u78 Z626 78),Z5221,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6542 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2949 121),(R Z4163 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5357 u90 90) u100 100) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z7322 u28 28),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R u126 Z3293 126),(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4830,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u120 Z1223 120),(R Z5611 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u126 (R u78 Z2390 78) 126),Z3591⟩,⟨⟨(R u1 Z398 1),(R (R Z5128 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1586,(R Z5762 u114 114),Z1586,Z1586⟩,Z2665,Z3835⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5256 u100 100),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1899,Z6896,Z1899,Z1899⟩,(R u126 (R u121 Z2997 121) 126),Z4228⟩,⟨⟨Z971,(R Z5381 u90 90),Z971,Z971⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7525 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3341,Z4548⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),Z4860,(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5652,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u107 Z2433 107),Z3647⟩,⟨⟨(R u78 Z477 78),(R Z5155 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1637,Z5821,Z1637,Z1637⟩,Z2843,Z3876⟩,⟨⟨Z764,Z5287,Z764,Z764⟩,⟨Z1952,Z6931,Z1952,Z1952⟩,Z3071,(R Z4275 u90 90)⟩,⟨⟨Z1080,Z5432,Z1080,Z1080⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7736 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3427,Z4643⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R Z5062 u84 84),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1389,(R Z5685 u100 100),Z1389,Z1389⟩,(R Z2478 u64 64),Z3708⟩,⟨⟨Z547,(R Z5195 u90 90),Z547,Z547⟩,⟨(R u65 Z1704 65),Z5868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u116 Z2911 116) 120),(R Z3988 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5320 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z7016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211,Z4340⟩,⟨⟨(R Z1128 u118 118),Z5457,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u108 Z2281 108),Z3503,(R (R Z4752 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4789 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R (R Z5592 u100 100) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2351 62),Z3550⟩,⟨⟨(R u71 Z330 71),(R Z5095 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),Z5730,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2585,Z3775⟩,⟨⟨(R Z651 u93 93),Z5239,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1791 u43 43),Z6884,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2955 121),(R Z4184 u84 84)⟩,⟨⟨Z917,(R Z5363 u90 90),Z917,Z917⟩,⟨(R u120 Z2072 120),(R Z7356 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3303 126),(R Z4507 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4838 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,Z5625,Z1235,Z1235⟩,Z2401,Z3596⟩,⟨⟨(R u65 Z424 65),(R (R Z5133 u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R Z5768 u114 114),Z1598,Z1598⟩,(R u117 Z2758 117),Z3858⟩,⟨⟨(R u7 Z714 7),Z5261,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u117 Z1909 117),(R Z6907 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3029 57),Z4247⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5395 u90 90),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z2145,(R Z7578 u28 28),Z2145,Z2145⟩,Z3380,Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4877 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5657 u100 100) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u107 Z2438 107),Z3658⟩,⟨⟨Z493,(R Z5167 u84 84),Z493,Z493⟩,⟨(R Z1658 u80 80),(R Z5827 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u120 (R u117 Z2853 117) 120),Z3880⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z5293,(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨(R Z1971 u118 118),(R Z6961 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4288 u90 90)⟩,⟨⟨Z1089,Z5441,Z1089,Z1089⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7760 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3443,Z4655⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5067 u84 84) u114 114),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1393,(R Z5691 u100 100),Z1393,Z1393⟩,Z2488,Z3715⟩,⟨⟨Z575,(R Z5200 u90 90),Z575,Z575⟩,⟨Z1723,(R (R Z6310 u28 28) u80 80),Z1723,Z1723⟩,(R u120 (R u116 Z2921 116) 120),Z4019⟩,⟨⟨Z864,(R (R Z5340 u90 90) u100 100),Z864,Z864⟩,⟨(R u71 Z2013 71),(R Z7085 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3234 u61 61) u64 64),Z4351⟩,⟨⟨(R u7 Z1137 7),Z5465,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2299,Z3512,(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4794 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z5600,Z1193,Z1193⟩,(R u62 Z2362 62),Z3568⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5116 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u29 Z1554 29),Z5737,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2635 u52 52),Z3782⟩,⟨⟨(R u78 Z686 78),Z5245,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6888,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z2962 121),Z4196⟩,⟨⟨Z938,(R Z5368 u90 90),Z938,Z938⟩,⟨(R u57 Z2089 57),(R (R Z7445 u28 28) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,Z4516⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4844 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5632 u114 114),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,Z2411,Z3616⟩,⟨⟨Z436,(R Z5140 u84 84),Z436,Z436⟩,⟨(R Z1603 u93 93),(R Z5774 u114 114),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3862⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,(R u121 (R u107 Z3047 107) 121),(R Z4255 u90 90)⟩,⟨⟨(R Z1046 u53 53),(R Z5401 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2160 u44 44),(R Z7591 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3386,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4892 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1370,(R Z5665 u100 100),Z1370,Z1370⟩,(R u107 Z2444 107),Z3675⟩,⟨⟨Z520,(R Z5173 u84 84),Z520,Z520⟩,⟨(R u1 Z1674 1),(R Z5838 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u120 Z2859 120),Z3885⟩,⟨⟨(R u1 Z825 1),(R Z5302 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),Z6976,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4295 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z5446 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u107 Z2241 107),Z3469,(R Z4687 u114 114)⟩⟩,⟨⟨⟨Z296,(R (R Z5075 u84 84) u90 90),Z296,Z296⟩,⟨Z1439,(R (R Z5697 u100 100) u114 114),Z1439,Z1439⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨(R u68 Z586 68),(R Z5207 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1735,Z6366,Z1735,Z1735⟩,(R u120 (R Z2928 u118 118) 120),Z4031⟩,⟨⟨Z879,(R Z5345 u90 90),Z879,Z879⟩,⟨(R u71 Z2021 71),(R Z7132 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3257,Z4443⟩,⟨⟨(R u7 Z1145 7),Z5481,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2319 u61 61),Z3521,(R Z4763 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1161 71),(R Z5498 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2336,Z3528⟩,⟨⟨(R u71 Z318 71),(R (R Z5081 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1445 u84 84),Z5710,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u121 (R u117 Z2551 117) 121),Z3754⟩,⟨⟨(R u29 Z615 29),Z5214,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6494 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2946 57),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z887,(R (R Z5353 u90 90) u100 100),Z887,Z887⟩,⟨(R Z2052 u8 8),(R Z7252 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R Z3263 u125 125),Z4467⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4807 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1212 120),Z5607,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u126 (R u78 Z2384 78) 126),Z3575⟩,⟨⟨(R u71 Z370 71),(R Z5122 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1566 29),Z5746,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2647 116),Z3825⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5251 u100 100),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,(R u62 (R u57 Z2971 57) 62),Z4221⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5376 u90 90) u114 114),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),(R Z7522 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333,(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4853 u114 114),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5641 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2430,Z3642⟩,⟨⟨(R Z462 u14 14),(R Z5150 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5788,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 Z2792 62),Z3873⟩,⟨⟨(R u71 Z748 71),Z5276,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z6926,Z1937,Z1937⟩,(R u121 (R u107 Z3058 107) 121),(R Z4271 u90 90)⟩,⟨⟨Z1076,(R Z5411 u90 90),Z1076,Z1076⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7692 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3422,(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z5058 u84 84),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1379,(R Z5680 u100 100),Z1379,Z1379⟩,Z2463,Z3692⟩,⟨⟨(R u107 Z538 107),(R Z5185 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1698 65),Z5852,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2865 117),Z3983⟩,⟨⟨(R u65 Z847 65),(R Z5316 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z6995 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3206 126),Z4319⟩,⟨⟨(R Z1124 u118 118),(R Z5453 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u108 (R u107 Z2275 107) 108),Z3491,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4786 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),(R Z5588 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2345 u125 125),Z3545⟩,⟨⟨(R u71 Z324 71),(R (R Z5090 u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5725,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R Z2581 u52 52),Z3760⟩,⟨⟨(R u78 Z629 78),(R Z5235 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1787 u43 43),(R Z6550 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2951 121),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5358 u90 90) u100 100),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u120 Z2059 120),Z7337,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 Z3294 126),(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4831,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u120 Z1224 120),Z5612,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u126 Z2391 126),Z3593⟩,⟨⟨(R u1 Z402 1),(R (R Z5130 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1588,Z5763,Z1588,Z1588⟩,(R u120 (R u116 Z2697 116) 120),Z3837⟩,⟨⟨(R u7 Z707 7),(R Z5257 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u117 Z1900 117),Z6898,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3019 57),(R Z4231 u114 114)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5390 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z7526 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372,Z4551⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z4862 u114 114),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨Z1341,(R Z5653 u100 100),Z1341,Z1341⟩,(R u107 Z2434 107),Z3649⟩,⟨⟨(R u78 Z479 78),(R Z5156 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1654,Z5822,Z1654,Z1654⟩,(R (R Z2848 u53 53) u56 56),Z3877⟩,⟨⟨Z768,Z5290,Z768,Z768⟩,⟨Z1954,(R Z6934 u80 80),Z1954,Z1954⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4276 u90 90)⟩,⟨⟨Z1082,Z5433,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7742 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3428,Z4644⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5063 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1390,(R Z5686 u100 100),Z1390,Z1390⟩,(R (R Z2480 u44 44) u64 64),Z3710⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5196 u90 90) u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,(R u120 Z2912 120),(R Z4001 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5321 u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),Z7022,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231,Z4344⟩,⟨⟨Z1129,(R Z5458 u114 114),Z1129,Z1129⟩,(R u108 Z2287 108),Z3505,(R Z4755 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4791 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),(R Z5596 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2354 62),Z3563⟩,⟨⟨(R u71 Z331 71),(R (R Z5096 u84 84) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5732 u114 114),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2586 u52 52),Z3776⟩,⟨⟨(R u78 Z683 78),Z5240,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u107 Z1808 107),Z6885,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2956 121),(R Z4187 u84 84)⟩,⟨⟨Z919,(R Z5365 u90 90),Z919,Z919⟩,⟨(R u120 Z2076 120),Z7364,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4839 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R Z5626 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2403,Z3613⟩,⟨⟨(R u65 Z427 65),(R (R Z5136 u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1600 u93 93),Z5769,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u117 Z2761 117),Z3859⟩,⟨⟨(R u7 Z716 7),(R Z5262 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1911 117),Z6911,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3031 57),Z4248⟩,⟨⟨Z1023,(R Z5396 u90 90),Z1023,Z1023⟩,⟨Z2154,(R Z7588 u28 28),Z2154,Z2154⟩,Z3382,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5661 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u107 Z2439 107),Z3661⟩,⟨⟨Z496,(R Z5170 u84 84),Z496,Z496⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u117 Z2854 117) 120),Z3881⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1974 u118 118),Z6965,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u116 (R u108 Z3114 108) 116),(R (R Z4289 u90 90) u114 114)⟩,⟨⟨(R Z1098 u30 30),Z5442,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u107 Z2226 107),Z3445,Z4667⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5071 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1426,(R Z5692 u100 100),Z1426,Z1426⟩,(R u108 Z2491 108),Z3733⟩,⟨⟨(R u108 Z576 108),(R Z5201 u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1724,Z6350,Z1724,Z1724⟩,(R u120 (R u116 Z2922 116) 120),Z4023⟩,⟨⟨Z871,(R Z5341 u90 90),Z871,Z871⟩,⟨(R u71 Z2016 71),(R Z7097 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3235 u61 61) u64 64),Z4367⟩,⟨⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2308,Z3515,(R Z4760 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4797 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5601,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,(R u62 Z2365 62),Z3569⟩,⟨⟨(R u71 Z363 71),(R Z5117 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1557 29),(R Z5738 u114 114),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2637 u52 52),Z3783⟩,⟨⟨(R u78 Z687 78),Z5246,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z6889,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R u121 Z2963 121),Z4203⟩,⟨⟨Z940,(R Z5371 u90 90),Z940,Z940⟩,⟨(R u57 Z2091 57),(R (R Z7448 u28 28) u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3322,Z4523⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4847 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5633,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,(R Z2423 u43 43),Z3618⟩,⟨⟨Z440,(R Z5141 u84 84),Z440,Z440⟩,⟨Z1604,(R Z5777 u114 114),Z1604,Z1604⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3863⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R Z6922 u28 28),Z1925,Z1925⟩,(R u121 Z3048 121),(R Z4263 u90 90)⟩,⟨⟨(R u117 Z1053 117),(R Z5402 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2161,(R Z7592 u28 28),Z2161,Z2161⟩,Z3388,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4893 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,(R (R Z5666 u100 100) u114 114),Z1372,Z1372⟩,(R u107 Z2446 107),Z3677⟩,⟨⟨Z522,(R Z5176 u84 84),Z522,Z522⟩,⟨(R u65 Z1689 65),(R Z5841 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2860 120),Z3886⟩,⟨⟨(R u1 Z828 1),Z5305,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1984 7),Z6979,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3200 126),(R Z4307 u90 90)⟩,⟨⟨Z1104,(R Z5447 u100 100),Z1104,Z1104⟩,(R u108 (R u107 Z2269 107) 108),Z3470,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5700 u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u121 (R u117 Z2544 117) 121),Z3741⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z5209,(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1743,Z6370,Z1743,Z1743⟩,(R u57 Z2939 57),Z4041⟩,⟨⟨Z881,(R (R Z5346 u90 90) u114 114),Z881,Z881⟩,⟨(R u71 Z2022 71),(R Z7205 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3258 u125 125),(R Z4445 u114 114)⟩,⟨⟨(R u7 Z1146 7),(R Z5482 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2320 u61 61),Z3522,(R Z4766 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24203 ok24203)
