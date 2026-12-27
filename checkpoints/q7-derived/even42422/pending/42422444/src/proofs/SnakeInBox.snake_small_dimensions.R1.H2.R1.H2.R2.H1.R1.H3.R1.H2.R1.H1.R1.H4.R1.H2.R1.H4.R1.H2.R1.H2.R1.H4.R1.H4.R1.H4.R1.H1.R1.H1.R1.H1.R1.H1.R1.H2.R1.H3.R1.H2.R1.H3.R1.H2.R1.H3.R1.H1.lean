import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s38298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 900805692213231644) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 1116998268757917760) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568224772871192612) (lf 6494001593950499291158) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 9740205152083120300038) (lf 3187075) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 125355869642884) (lf 864785690750451752) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 893005) (lf 855780696961450016) (lf 893005) (lf 893005))) (node (node (lf 10805715085) (lf 136348502523944) (lf 10805715085) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 8412535047308448284716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794701) (lf 999903580008464392) (lf 794701) (lf 794701)) (node (lf 1153058410315186392) (lf 891813892429758502) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 828750302433935496) (lf 109960491614280) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505339063) (lf 1116992771199696950) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244826) (lf 104465953816588) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375389) (lf 127558248497246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 9150359765465805717532) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 1117002666804346952) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 56631493189671) (lf 127555698081814) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000833945388945089052676) (lf 9060024331) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 1026920777309929512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 7969660047360073564168) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 7305793446681575456800) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 837769590141796363) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8043681230626878980140) (lf 12819226795) (lf 12819226795)) (node (lf 14497235092) (lf 6051198665889813790732) (lf 14497235092) (lf 14497235092)) (node (lf 17249018049) (lf 127555698245674) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 119852807847947) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 864793388137316410) (lf 12953526455) (lf 12953526455)) (node (lf 6376087583) (lf 8781650055176219508748) (lf 6376087583) (lf 6376087583)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 864776895462899740) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 123151745466444) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 6272613645666841002010) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 85767007469579) (lf 385035) (lf 385035)) (node (lf 12550774955) (lf 1116998268757737512) (lf 12550774955) (lf 12550774955)) (node (lf 981897982089117834) (lf 1044923083607244808) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 900822184887795723) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 8265123224305089069100) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 855766401967898636) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 127556100948016) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 125353386082390) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 1035930175722324026) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018337) (lf 855780696156143636) (lf 53332690018337) (lf 53332690018337)) (lf 3506477))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 6778298403) (lf 1035913683047907356) (lf 6778298403) (lf 6778298403)) (node (lf 56630687899719) (lf 1117012562409111638) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 127555698114586) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 105562176487464) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 126450683002920) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 7231916385199915925512) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 999903581887512612) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860629) (lf 105562445103168) (lf 14563860629) (lf 14563860629)) (node (lf 12282388627) (lf 864791189114060854) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 6493992581253686394892) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 1026943867054456843) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 900825483691229248) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 8781541973183208931348) (lf 6913040483) (lf 6913040483)) (lf 3440955)))) (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 1008892084880736284) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 9150566950839874437184) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 6494019608349008805910) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 981879282806915112) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 6051162634893771505672) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 1044931881311010848) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 837764092583575563) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8043618180232095678508) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1044942874816839688) (lf 6107619411) (lf 6107619411)) (node (lf 1153058409375531192) (lf 127555698212902) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 972878685320429704) (lf 1008916276754251848) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869901) (lf 127555697999884) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 972885284402954308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 8264961085922410414108) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 1035937872303800392) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 999903580947988502) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 981886979388424232) (lf 26940786647049) (lf 26940786647049)) (node (lf 972888033719779464) (lf 6493929528659879837704) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 909361) (lf 7969885240535582031904) (lf 909361) (lf 909361))) (node (node (lf 14161240211) (lf 100064618446902) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 9150485875051465343020) (lf 16040583343) (lf 16040583343)) (node (lf 48934106587207) (lf 828743704692031500) (lf 48934106587207) (lf 48934106587207)) (node (lf 3187075) (lf 104465954111536) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 123154631229516) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 828747003763834900) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 8191327255104513048646) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 9150449837458353291292) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 1008926169741606988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 6493992588950267789338) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 1008916274136809512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996941) (lf 7305649318299359805448) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 855780697229885476) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 981886979388424203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105564995961004) (lf 8412724198492798189612) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691900407449987498056) (lf 6272586616372495335436) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326217) (lf 1044943977012838448) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 126453166162006) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 855786745484361882) (lf 1026922976333447226) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288929) (lf 104465953882132) (lf 6510288929) (lf 6510288929)) (lf 3309873))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 6778331173) (lf 1035913683047989276) (lf 6778331173) (lf 6778331173)) (node (lf 98531217821735768159698950) (lf 1035953265466703958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906463915) (lf 6493992592248802672672) (lf 15906463915) (lf 15906463915))) (node (node (lf 1187857) (lf 9060319272) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 1035947767908483112) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 8191147077034557440008) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 8191327236412815376420) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416376969) (lf 1008911878707740736) (lf 12416376969) (lf 12416376969)) (node (lf 169328146415636) (lf 8412580088802280210486) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909905995) (lf 1044926382410612748) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326229) (lf 909835988728627270) (lf 3326229) (lf 3326229))) (node (node (lf 846764701413179532) (lf 1117015860944044043) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864796144299327646) (lf 8412616123096857378880) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876195) (lf 6125039690877872898070) (lf 1876195) (lf 1876195)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 6862963500321660567580) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288670369) (lf 8486529200181396406336) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 7453277321781414592534) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 88859811120685952419553286) (lf 1116987273641295912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460469257547055112) (lf 7305541231908302716936) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1957999) (lf 909828290536620064) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 94563100622859) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 864785692227010604) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 1044943974328483848) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 8191246172719034187814) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 1026930675532202056) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 9150566945342316298294) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241755165) (lf 7969876222341210996748) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 999917877283504216) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 837755297698627612) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 9150566955237920948296) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 7969885235038023893014) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 774704907479523466) (lf 774704900767711243) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90067113590792198824411146) (lf 1116994970222805032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874296242312) (lf 5903651732698609958920) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974931) (lf 7969903254934091546656) (lf 974931) (lf 974931))) (node (node (lf 1243008891726479364) (lf 1008906381149601846) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3288719401) (lf 1026915279751970860) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470487) (lf 7453151215494289850380) (lf 52232641470487) (lf 52232641470487)) (node (lf 3285391) (lf 972878686393663536) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 126450682920971) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 172627285327898) (lf 8265042167208377647162) (lf 172627285327898) (lf 172627285327898)) (node (lf 123160269373598) (lf 855771900062990356) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 8781650087062056714310) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 8265042150715703230492) (lf 12013854883) (lf 12013854883)) (node (lf 13490495683) (lf 1026943867054456908) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266164902) (lf 855777398023864346) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433745) (lf 1035913685262712860) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 119852807847976) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755149) (lf 828753600028393480) (lf 6241755149) (lf 6241755149)) (node (lf 8121147447) (lf 7969786163542802956324) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1116994971229945914) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105564995944592) (lf 9150611975841031946284) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843417) (lf 7453178237092054122508) (lf 1843417) (lf 1843417)) (node (lf 3260685) (lf 1044957171152568368) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 1008926169741606923) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953559213) (lf 8412697184591615311930) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 127555698065428) (lf 141302345490593) (lf 141302345490593)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 8486484144393913319452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927851487757353094) (lf 8486511200076538052698) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15235375275) (lf 1044925284241145888) (lf 15235375275) (lf 15235375275))) (node (node (lf 139277) (lf 119852807553035) (lf 139277) (lf 139277)) (node (lf 97318390243469) (lf 1117015860944044072) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 882806691161735176) (lf 14966972615) (lf 14966972615)) (node (lf 141303956300009) (lf 855780697364103206) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416458901) (lf 1035933476472012864) (lf 12416458901) (lf 12416458901)) (node (lf 20669825044) (lf 8265042165009354391606) (lf 20669825044) (lf 20669825044)) (node (lf 12765570287955624935450) (lf 1044928581433901068) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 1117018059967332363) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 981890277923455040) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 7305631311597431685142) (lf 15504007363) (lf 15504007363)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 8043555121041219354652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7121298999747529801888) (lf 981894675969966152) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062975421309026468) (lf 104465953898518) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 819750800901554310) (lf 100060658843688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906183) (lf 5903624711100845686792) (lf 128107668906183) (lf 128107668906183)) (node (lf 909359) (lf 882809991307231264) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8486367059599694495788) (lf 11879702695) (lf 11879702695)) (node (lf 14564352149) (lf 1044957168468213768) (lf 14564352149) (lf 14564352149)) (node (lf 25636552814) (lf 104465954062378) (lf 25636552814) (lf 25636552814))) (node (node (lf 85232590957989897410068490) (lf 1117002666804314123) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 8781541968785162420236) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 7969885260326791331908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 8412553052910864777244) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 1044953870872805398) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385041) (lf 864776899422322716) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 981890277923356712) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 6125039683181291503624) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1666396739890462770) (lf 8781623044573571514400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312389) (lf 1035927978913873974) (lf 10537312389) (lf 10537312389)) (node (lf 4362477613) (lf 1008900880974135340) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 8781316788803793485836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 891817191635730480) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 119855827861590) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 102260353368122) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 1071984269159415896) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 85767678951452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1117018059967332428) (lf 15369543813) (lf 15369543813)) (node (lf 136904835915977) (lf 104465953931290) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 1695883) (lf 1695883)) (node (lf 90673421184014633310388236) (lf 136347495530536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 647243) (lf 6494019600652427411464) (lf 647243) (lf 647243)) (node (lf 7986798679) (lf 891813892295540772) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 105562176585792) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417811) (lf 8264979114614571089974) (lf 417811) (lf 417811)) (node (lf 136904298930377) (lf 855771899526119436) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 118760007991384) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1117012563415990362) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 9150593969139103825978) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909216) (lf 7969876226739257507860) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 125355869642914) (lf 9150593952646429409308) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 9150621008329054142554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129757540335786) (lf 1044926383752790048) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288604689) (lf 125353386082344) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 7379517379178834346028) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510207049) (lf 127555697967112) (lf 6510207049) (lf 6510207049)) (node (lf 141303956185305) (lf 1044931881713664038) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458889) (lf 109956263641095) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091763) (lf 981884780365316150) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 7305703363693911605260) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 1071967774337515594) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 1117019160754192486) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 981890277923536960) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 6272631657866327261206) (lf 1876069) (lf 1876069)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 85767007567900) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8265123235300205346880) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603340847750348836) (lf 828753600967917590) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 1368103) (lf 900814488306286632) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 5460866824533992112136) (lf 5973286983) (lf 5973286983)) (node (lf 892973) (lf 7231916398394055458848) (lf 892973) (lf 892973))) (node (node (lf 11879456909) (lf 136347495235595) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 8486322023603420708908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794697) (lf 7305793433487435923464) (lf 794697) (lf 794697)) (node (lf 1153058410315186360) (lf 909828290939273254) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 972865490509791368) (lf 981894678989979720) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107859607) (lf 1008906378532274230) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 882806691430170636) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391773) (lf 1071978769453793374) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 7379517370382741323804) (lf 12953329823) (lf 12953329823)) (node (lf 9445602263833815416992) (lf 981894675970048072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 1071957876451164182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 105562176487435) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 1035927976698888232) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 8191020976244990836744) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407076245678) (lf 7969876233336327274528) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 864791193073483830) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 118761350267028) (lf 6124985642184786214924) (lf 118761350267028) (lf 118761350267028)) (node (lf 17248821441) (lf 909831589742592042) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073885339) (lf 119856096297036) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 8043645209526441345082) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054863) (lf 1071984264059142156) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 1044953873959813188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 8043645193033766928412) (lf 6644097059) (lf 6644097059)) (node (lf 42336097181763) (lf 125351037157452) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941351) (lf 828750302701420570) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 85770967367708) (lf 385055) (lf 385055)) (node (lf 11745452195) (lf 109956263641128) (lf 11745452195) (lf 11745452195)) (node (lf 5167996997) (lf 6272631650169745866760) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 7969741127546529169444) (lf 1859763) (lf 1859763))) (node (node (lf 47830836371475) (lf 102259682131979) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783085) (lf 8412697176895033917484) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 7231799293808627335180) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521685) (lf 125351037157387) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 1116994970222952506) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338081) (lf 7231916391796985692180) (lf 6510338081) (lf 6510338081)) (lf 3522861))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020234789) (lf 1116978477548535836) (lf 3020234789) (lf 3020234789)) (node (lf 98530627489893313900199942) (lf 1026943867054456918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080077512) (lf 999903581216423962) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695903) (lf 105557411561483) (lf 1695903) (lf 1695903)) (node (lf 103915728511147) (lf 136347495612456) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 7305703361494888349704) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7969885242734605287460) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764233) (lf 981890280943468608) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 864791189785149494) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189259) (lf 7453223273088327909388) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178773) (lf 972885284000301124) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413228692) (lf 1035951068658057312) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015911309471) (lf 900825484362317888) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 1044953870738587668) (lf 6778806339) (lf 6778806339)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 14966841503) (lf 1026906483658653724) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 8412724209487914467392) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132933) (lf 855780696290361366) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 88858040197222780681601030) (lf 1008900880973791272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 6272523563778688778248) (lf 4899512329) (lf 4899512329)) (node (lf 1941733) (lf 104465953980448) (lf 1941733) (lf 1941733))) (node (node (lf 792721505079361672) (lf 864785690750451723) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719403) (lf 8264979109117012951084) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 7453376393276635529224) (lf 5839151123) (lf 5839151123)) (node (lf 893021) (lf 1071957877524906022) (lf 893021) (lf 893021))) (node (node (lf 972878685320413320) (lf 1008916277022687304) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 100617327796375) (lf 8265123229802647207990) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 891817189219811340) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 972886383914582086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 8412535038512355262492) (lf 15100813469) (lf 15100813469)) (node (lf 5033746499) (lf 1117002666804428872) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1071961174986047510) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6346382602072256233604) (lf 85770966990876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1333091880732508196) (lf 1008908577555300392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1044945627757707400) (lf 828744803935240200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 892977) (lf 8191246169420499304480) (lf 892977) (lf 892977))) (node (node (lf 7748434236364146507923) (lf 100060658843659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 94563771973676) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 855765302456254476) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 882806693846089776) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 125353386082380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 900822185156345914) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 855768601528057876) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 1044953874094030918) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 900805692481929244) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1026940568519524428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7969732114849716273178) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187979) (lf 1026906483658555399) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 1026930672914726952) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 7969732104954111623176) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 7231916400593078714404) (lf 991351) (lf 991351))) (node (node (lf 10256777031044682629126) (lf 1008908580172857402) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318457409680) (lf 8486511174787770613804) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549304248956297288) (lf 828747003226963980) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178765) (lf 8781541988576371720240) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 136348502523990) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953559227) (lf 1035930175722405946) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517664) (lf 882806691967041556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375413))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 3020201989) (lf 1116978477548617756) (lf 3020201989) (lf 3020201989)) (node (lf 113812943986883) (lf 1117018059967332438) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040878283) (lf 7305649331493499338784) (lf 16040878283) (lf 16040878283))) (node (node (lf 1140957193) (lf 9328754728) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 1117012562409111592) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 1044931879700398088) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 1044957170347261988) (lf 25233924214) (lf 25233924214))) (node (node (lf 14563860617) (lf 1008911876090232843) (lf 14563860617) (lf 14563860617)) (node (lf 20669939748) (lf 900819986133090358) (lf 20669939748) (lf 20669939748)) (node (lf 52232909840411) (lf 828755799320117260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 972886383511928902) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 8486403099391829803072) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 6493974572352735019030) (lf 15369789635) (lf 15369789635)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 10625756950164884652048) (lf 7084324429206577840156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197695665) (lf 9150611986836148224064) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062977070778040516) (lf 7969786155846221561878) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 837769590141796392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 7969624018563054534664) (lf 119310502125765) (lf 119310502125765)) (node (lf 909415) (lf 972878685319921696) (lf 909415) (lf 909415))) (node (node (lf 3422724115) (lf 94563771711499) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 8043645201829859950636) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8191327221019652587528) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 8191327237512327004198) (lf 1941693) (lf 1941693))) (node (node (lf 50031738707987) (lf 1035937874518523976) (lf 50031738707987) (lf 50031738707987)) (node (lf 135801968320663) (lf 8412724203990356328502) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 8781532961585907662860) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 127557845893208) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 837755298369716252) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 8412724213885960978504) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 1044943975268007958) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774704907278172292) (lf 819740903148535836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 10994466657705893576714) (lf 900825483422728232) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 6493947543058389352456) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 8191264183819008819232) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 1008906378532012043) (lf 10537312403) (lf 10537312403)) (node (lf 4362477615) (lf 1035922479140929580) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 7969660049559096819724) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 999900284157935664) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 136348502523980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 8412616119798322495546) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 7231844334202947633172) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 1071984267951456326) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 8412616103305648078876) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 1035951066443415628) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 7969759136447480545306) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 1035913683047514123) (lf 1695889) (lf 1695889)) (node (lf 59926403964965) (lf 123151745384488) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315496973) (lf 7305658325498614562824) (lf 7315496973) (lf 7315496973)) (node (lf 974951) (lf 8191147092427720228900) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 1116994970222805003) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 8191048000041778364428) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 8781650074967428808752) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 1008926172627337306) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559197) (lf 9150566947541339553850) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441441) (lf 891817189756682260) (lf 141302345441441) (lf 141302345441441)) (lf 3522869))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 9150566931048665137180) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857723248842) (lf 6494001599448057430048) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214731785) (lf 123154362794024) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577765) (lf 1035953265466703912) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 891813890416492552) (lf 16040714439) (lf 16040714439)) (node (lf 141303956299993) (lf 7231916401692590342182) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12416360585) (lf 1035933474257109003) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 8412616117599299239990) (lf 1499191) (lf 1499191)) (node (lf 12765561280206010400794) (lf 828759097855049740) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 21475369008) (lf 1008911876090331200) (lf 21475369008) (lf 21475369008)) (node (lf 15504007331) (lf 8191075027137100775446) (lf 15504007331) (lf 15504007331)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516209168) (lf 8264916049926136627228) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595545776) (lf 1008916274136842312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062977070777794724) (lf 891813891356016662) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 1035923583015338118) (lf 100061329932328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 828743704423596040) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927759) (lf 891817190561988640) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 9150449846254446313516) (lf 12819243183) (lf 12819243183)) (node (lf 14161584277) (lf 5534689831825006821388) (lf 14161584277) (lf 14161584277)) (node (lf 25636552798) (lf 909828291207708714) (lf 25636552798) (lf 25636552798))) (node (node (lf 102815008792731) (lf 1117002668079775816) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 1044946173620207628) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 8191246189211708604484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 8486340029205837201436) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 9150611991234194735176) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8781623039076013375510) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 864776894657298443) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 1008911876090232872) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 6493974564656153624584) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 1044957170078826528) (lf 2023651) (lf 2023651))) (node (node (lf 1286293) (lf 1116992772206690358) (lf 1286293) (lf 1286293)) (node (lf 4362477609) (lf 1026915279752052780) (lf 4362477609) (lf 4362477609)) (node (lf 1777753) (lf 6051207673089068548108) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 909831590145245232) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521691) (lf 119852807929867) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911276699) (lf 981886979388571706) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338141) (lf 7305649324896429572116) (lf 6510338141) (lf 6510338141)) (node (lf 3391789) (lf 1071984269562069086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 981870486714155036) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1117019159478976588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 891813891624452122) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302663) (lf 94560953106443) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 119852807929896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 647239) (lf 7305676339897124077576) (lf 647239) (lf 647239)) (node (lf 7986798647) (lf 972878685588357156) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 105558217064459) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 8412553067204515938358) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 7305631306099873546252) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 122058542874718) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 1117012562409111563) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 8486529196882861523002) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668512) (lf 8781532965983954173972) (lf 140752589668512) (lf 140752589668512)) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3473785) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 9150611967044938924060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 130857051963562) (lf 828755800662294560) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 270353) (lf 125353654517800) (lf 270353) (lf 270353)) (node (lf 130303739076749) (lf 819749695282135084) (lf 130303739076749) (lf 130303739076749)) (node (lf 647241) (lf 1071957875511640072) (lf 647241) (lf 647241)) (node (lf 141303956185273) (lf 8781442903887011250214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942537) (lf 109960223096904) (lf 14563942537) (lf 14563942537)) (node (lf 101717107957927) (lf 1008906378532192310) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 7969786150348663422988) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 999917876880851032) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 774704900767809564) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 1008911876090413120) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603340847750594628) (lf 6493992586751244533782) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 85767678656540) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 8412697187890150195264) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474425541) (lf 7305658333195195957270) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 13490069641) (lf 3375485) (lf 13490069641) (lf 13490069641)) (node (lf 30239321546787) (lf 94563100622888) (lf 30239321546787) (lf 30239321546787)) (node (lf 4899528713) (lf 5682227753418909384712) (lf 4899528713) (lf 4899528713)) (node (lf 7315693645) (lf 7305703374689027883040) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715081) (lf 819749699241558060) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 7379535393577343860780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644405983100600336) (lf 7969876220142187741192) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1153058410315055288) (lf 972878685722574886) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972878685320429716) (lf 981894675969933323) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802102669479) (lf 1026920777310191670) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410617757850) (lf 891813890684928012) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440925) (lf 130857454469230) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 15100813471) (lf 819740899189112860) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1008916274136924232) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 891817189890899990) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95117487743109) (lf 9060401163) (lf 95117487743109) (lf 95117487743109)) (node (lf 22542605918217) (lf 900822184887795752) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 6051207670890045292552) (lf 128107668906121) (lf 128107668906121)) (node (lf 909421) (lf 8191237162221244547104) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 864791188308672523) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 14094467220) (lf 6272559594774731063308) (lf 14094467220) (lf 14094467220)) (node (lf 141303889002688) (lf 999903582290165802) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120407194820755) (lf 123154362794060) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622839) (lf 8265006138411358617658) (lf 16711622839) (lf 16711622839)) (node (lf 6376054815) (lf 6493929535256949604372) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 1044957172494745668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 8265006121918684200988) (lf 3422904355) (lf 3422904355)) (node (lf 55530505150531) (lf 126450683002956) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 855771900465643546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 85767678558219) (lf 647199) (lf 647199)) (node (lf 12550791339) (lf 109956934729768) (lf 12550791339) (lf 12550791339)) (node (lf 6241755211) (lf 6493992579054663139336) (lf 6241755211) (lf 6241755211)) (node (lf 1728691) (lf 1044926384021225508) (lf 1728691) (lf 1728691))) (node (node (lf 47832446984211) (lf 102263641784378) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766673) (lf 8486484153190006341676) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549291054346977352) (lf 7453160222693544607756) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260681) (lf 7969876242132420296752) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521677) (lf 126452897726550) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844155546) (lf 981886979388653626) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321753) (lf 7305703368091958116372) (lf 6510321753) (lf 6510321753)) (lf 3178801))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 981870486714236956) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1035951066443415638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960227) (lf 8781650062872800903194) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695919) (lf 109960223064104) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 1008926169741606952) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7453277314084833198088) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 8191246171619522560036) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12416458903) (lf 981890277923356683) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 8043645207327418089526) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189211) (lf 828753600296828940) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 127556503666756) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228684) (lf 1035951066443415563) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084410014100092207262) (lf 8043681241621995257920) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913024035) (lf 6272586621870053474326) (lf 6913024035) (lf 6913024035)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3490121) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1035913683047612444) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 8486511185782886891584) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307766132901) (lf 7231916392896497319958) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 88859811084653856798556166) (lf 1026915279751708712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 6493884492663606050824) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941677) (lf 882806692772347936) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 900814492534374444) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 7379562415175108132908) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 7969885227341442498568) (lf 1794259) (lf 1794259)) (node (lf 25502253148) (lf 127556100866086) (lf 25502253148) (lf 25502253148))) (node (node (lf 1269787) (lf 1026930675263766600) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 909831587729326092) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 999907981678854214) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 9150404801462079504412) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 8265123239698251857992) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 7453367393773962166294) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 702640716170477700) (lf 85764591550475) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1333091880732491784) (lf 1026922976333217832) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8560262138234951729288) (lf 7305586267904576503816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 202317522370608) (lf 1044943975939096608) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1220629) (lf 100064618528822) (lf 1220629) (lf 1220629)) (node (lf 26941189365801) (lf 981879282807177260) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 891813893100847152) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 125351037075467) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 172627285393450) (lf 900822185827434554) (lf 172627285393450) (lf 172627285393450)) (node (lf 123160269373646) (lf 7305604288900155785236) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522857) (lf 8781623065464292442182) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 1035947767908483148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 828753601236353050) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187975) (lf 1026906486007955484) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1035937872303685672) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241755205) (lf 1044925282630533128) (lf 6241755205) (lf 6241755205)) (node (lf 8121147495) (lf 7305703376888051138596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044238822162438) (lf 1026922976333217803) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272265) (lf 855768600991186956) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 8191327243009885143088) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 136347495612427) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685107373) (lf 1116994970223034426) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490649) (lf 891813891221798932) (lf 141302345490649) (lf 141302345490649)) (lf 3391797))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 6778363941) (lf 8265123215508996046876) (lf 6778363941) (lf 6778363941)) (node (lf 127007083520195) (lf 1117019159478976598) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878251) (lf 7453223284083444187168) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731789) (lf 9060401192) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 1026943867054456872) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8781442887394336833544) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 828755801064947750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14564139159) (lf 1026926274868150279) (lf 14564139159) (lf 14564139159)) (node (lf 20669939732) (lf 900819986804178998) (lf 20669939732) (lf 20669939732)) (node (lf 12765570287955625001034) (lf 7305676342096147333132) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1035953265466703883) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 9150485886046581620800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 828750302432985110) (lf 15369789603) (lf 15369789603)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 10625756967207516225564) (lf 7379472334386467536924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695649) (lf 9150620994035402981440) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062977070778040484) (lf 1044931880639922198) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 100617059360931) (lf 864791188308672552) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595147973) (lf 5534689829625983565832) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927727) (lf 999900283084193824) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 981879282806915083) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1044953869933281288) (lf 14698569875) (lf 14698569875)) (node (lf 17181802684) (lf 1044957170481479718) (lf 17181802684) (lf 17181802684))) (node (node (lf 85231410240267290920763402) (lf 1035937872303685643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 8486511180285328752694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 7969885229540465754124) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 1071975471321563224) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 8043618171436002656284) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 8486511190180933402696) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 8781541974282720559126) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 139275) (lf 819740897712504843) (lf 139275) (lf 139275)) (node (lf 10994520702001000833034) (lf 105558217064488) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 99739700883462732043010058) (lf 7305604282303086018568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 8191327234213792120864) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 1026920779659116598) (lf 1220755) (lf 1220755)) (node (lf 35737416605737) (lf 1116987273641558060) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907479) (lf 8191020978444014092300) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 127555698294832) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 136347495530507) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 8486403096093294919738) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269275294) (lf 7305631310497920057364) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 8191327257303536304202) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 8486403079600620503068) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 1117015860944044108) (lf 15369576645) (lf 15369576645)) (node (lf 136904835916005) (lf 8191120065332397817882) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302667) (lf 1116978477548142599) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 125351037075496) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 7969741112153366380552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974935) (lf 1044931881579446308) (lf 974935) (lf 974935))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 12282159251) (lf 12282159251)) (node (lf 450611) (lf 7379535399074901999670) (lf 450611) (lf 450611)) (node (lf 1777865) (lf 6493974566855176880140) (lf 1777865) (lf 1777865)) (node (lf 3326221) (lf 108864403341382) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 1026940568519524363) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 8412724206189379584058) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 999903580813770772) (lf 140752589668568) (lf 140752589668568)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 8486529214475047567450) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857723248810) (lf 828753601639006240) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288473609) (lf 123151745089547) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511117) (lf 1117018059967332392) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 972878683709308936) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299961) (lf 7305703377987562766374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14563844233) (lf 1116998269764829248) (lf 14563844233) (lf 14563844233)) (node (lf 1396180759362289702) (lf 8486403093894271664182) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12765570287405265141786) (lf 855780695619272716) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 999910180299456586) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1117019160485757030) (lf 6375596059) (lf 6375596059)) (node (lf 21475368992) (lf 1026926274868248640) (lf 21475368992) (lf 21475368992)) (node (lf 1859779) (lf 1044923084546768918) (lf 1859779) (lf 1859779)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 10805829789) (lf 8412490002516081475612) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545760) (lf 1026930672914759752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 972878684648833046) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981061849222) (lf 981884780365135912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 7231790284410349322248) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 972881983854805024) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 1035922479140667403) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 900814488574951468) (lf 16040468655) (lf 16040468655)) (node (lf 14564237461) (lf 5682263784414951669772) (lf 14564237461) (lf 14564237461)) (node (lf 25636487262) (lf 972878685991010346) (lf 25636487262) (lf 25636487262))) (node (node (lf 120407194837147) (lf 9060401228) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 9150620988537844842550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 1044953870201716748) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 1044943978355015748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 9150620998433449492552) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1071984264730230806) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 90119) (lf 900805696441352220) (lf 90119) (lf 90119)) (node (lf 102815948431523) (lf 1026926274868150312) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698537163) (lf 7305631303900850290696) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 1071984265401319456) (lf 2023635) (lf 2023635))) (node (node (lf 1220741) (lf 864793387331960843) (lf 1220741) (lf 1220741)) (node (lf 3288670225) (lf 1035922479141011500) (lf 3288670225) (lf 3288670225)) (node (lf 53332287348809) (lf 6272568601973985820684) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 972881984928546864) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 123154362794070) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1008908577555447866) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051105) (lf 828753600833699860) (lf 53332690051105) (lf 53332690051105)) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 2751766563) (lf 1008892084881031196) (lf 2751766563) (lf 2751766563)) (node (lf 1630279) (lf 1026940568519524438) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 909828290133966874) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433735) (lf 100064618266664) (lf 1433735) (lf 1433735)) (node (lf 11068532857727317475340) (lf 123151745466408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 778319) (lf 828759097586614280) (lf 778319) (lf 778319)) (node (lf 7986667575) (lf 999900283352629284) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 105562176667712) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 16711950553) (lf 8191075021639542636556) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 15570813112) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 9150611983537613340730) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589619360) (lf 7969885233938512265236) (lf 140752589619360) (lf 140752589619360)) (lf 3359035))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125355399856260) (lf 9150620974244193681436) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 9150612004428334268512) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 7305676353091263610912) (lf 1941613) (lf 1941613))) (node (node (lf 401425) (lf 126452897726504) (lf 401425) (lf 401425)) (node (lf 6936768500368374268044) (lf 8043600165833586163756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510190665) (lf 891817188951375880) (lf 6510190665) (lf 6510190665)) (node (lf 141303956054201) (lf 104465954029606) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139169) (lf 109960223178824) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091751) (lf 1026920777310109750) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 8191147079233580695564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 127557845844056) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 819740897712603164) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 1026926274868330560) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603340847750594596) (lf 8191093041535610290198) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 981870486713860124) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 8486484164185122619456) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425509) (lf 8191102048734865047574) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540153895) (lf 94563771711528) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 5903588682303826657288) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 7969786161343779700768) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 837764093791649836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 8191237149027105013768) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 999900283486847014) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 972878684649324680) (lf 1008916274136809479) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841255) (lf 1035927976699150390) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 972878683977744396) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 891820491110137924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 8043600157037493141532) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 1026930672914841672) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 972881983183716374) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293082253) (lf 123154362793995) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 102259682132008) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258756) (lf 6124994647185017716744) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976881) (lf 8781532972581023940640) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013756563) (lf 900819990092513334) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 8486403088396713525292) (lf 16040452263) (lf 16040452263)) (node (lf 14497120404) (lf 6493920523659648335884) (lf 14497120404) (lf 14497120404)) (node (lf 3162371) (lf 8781541985277836836906) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 123151745384459) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 8412580091001303466042) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 7305586274501646270484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 8781650085962545086532) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 8412580074508629049372) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 136347495612492) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 7305631313796454940698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 981870486713761803) (lf 647215) (lf 647215)) (node (lf 12550758563) (lf 981894675969933352) (lf 12550758563) (lf 12550758563)) (node (lf 7315497035) (lf 828752500516749320) (lf 7315497035) (lf 7315497035)) (node (lf 135255098540210) (lf 828759099465662500) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447049751) (lf 102260353220619) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544912) (lf 9150566939844758159404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248486510664) (lf 8781325796003048243212) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3293449) (lf 7969885249331675054128) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 126450683002891) (lf 51129237020685) (lf 51129237020685)) (node (lf 846779546229620890) (lf 1008908577555529786) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321697) (lf 1044931880505704468) (lf 6510321697) (lf 6510321697)) (lf 3244337))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 2751766533) (lf 1026906483659030556) (lf 2751766533) (lf 2751766533)) (node (lf 98531217821735768226848774) (lf 1117015860944044118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040960203) (lf 6125057710773940551712) (lf 16040960203) (lf 16040960203))) (node (node (lf 7600842271574581133446) (lf 109960491499560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460059301) (lf 1026940568519524392) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 7969786148149640167432) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1044943976207532068) (lf 2039929) (lf 2039929))) (node (node (lf 14563942551) (lf 981890281211904064) (lf 14563942551) (lf 14563942551)) (node (lf 837769598262853778) (lf 8265006136212335362102) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 7305658327697637818380) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 1071964475802632260) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 1117015861950873696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144299327662) (lf 8265042170506912530496) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504023779) (lf 855768601662275606) (lf 15504023779) (lf 15504023779)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 1116978477548240924) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 9150593972437638709312) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 7305703369191469744150) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 88859811120682653817520134) (lf 1035922479140667432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286921) (lf 828739306377019400) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 891813892027105312) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 900814488306286603) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 864785691555921964) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 8191246156226359771144) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 7969885243834116915238) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 1026930672914726923) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 8486484158687564480566) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 999903580276899852) (lf 6510321693) (lf 6510321693)) (node (lf 3244321) (lf 127556637933638) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 7379535384781250838556) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 8412697192288196706376) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 8781532967083465801750) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 774698310208405636) (lf 85771235426332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400875) (lf 1035930175722176552) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 7969669054559328321544) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974947) (lf 8781541979780278698016) (lf 974947) (lf 974947))) (node (node (lf 1946329107) (lf 981884780365135883) (lf 1946329107) (lf 1946329107)) (node (lf 35737416622121) (lf 1008900880974053420) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 909828291610361904) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 126452897726540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 172627285393434) (lf 8043681238323460374586) (lf 172627285393434) (lf 172627285393434)) (node (lf 1008928926708908190) (lf 828750302298767380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 1044957172628963398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 8043681221830785957916) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512800755716) (lf 1117012562409111628) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 828755800259641370) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 1026906483658555403) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 1117002666804314152) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167947789) (lf 6494001586253917896712) (lf 5167947789) (lf 5167947789)) (node (lf 8121147479) (lf 7453277329477995986980) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044239291965446) (lf 1035930175722176523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105564995960976) (lf 8486529189186280128556) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 7305604284502109274124) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 8781623053369664536624) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 1008926172358901850) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107357) (lf 8265123232001670463546) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179297) (lf 972878684514615316) (lf 123710025179297) (lf 123710025179297)) (lf 3424565))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (node (lf 6778298373) (lf 8412697168098940895260) (lf 6778298373) (lf 6778298373)) (node (lf 127007486189767) (lf 8412724223781565628506) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040681643) (lf 8191093047033168429088) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473613) (lf 5771689995) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 1035951066443415592) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 104465953783816) (lf 16040714443) (lf 16040714443)) (node (lf 25233924184) (lf 828759099599880230) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805747849) (lf 1026926277217255488) (lf 10805747849) (lf 10805747849)) (node (lf 169328146415636) (lf 8043681236124437119030) (lf 169328146415636) (lf 169328146415636)) (node (lf 12765570287955625000986) (lf 7453250294686092181516) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 127556637884486) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1117018060974129252) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 105558888251456) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892579) (lf 855771900197208086) (lf 1892579) (lf 1892579)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 774704902915325980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 109956934762568) (lf 141300197630113) (lf 141300197630113)) (node (lf 1044961022799544484) (lf 8781442895090918227990) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 900819985864507432) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 5682263782215928414216) (lf 110514274869385) (lf 110514274869385)) (node (lf 909391) (lf 127555698163744) (lf 909391) (lf 909391))) (node (node (lf 1812127763) (lf 1008900883591462956) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 8412580083304722071596) (lf 11879702699) (lf 11879702699)) (node (lf 14564352197) (lf 8781623031379431981064) (lf 14564352197) (lf 14564352197)) (node (lf 210014640652382) (lf 7305703380186586021930) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590831888008332066826) (lf 1117002667811340360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 9150593966940080570422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338139) (lf 1044943974596919308) (lf 6510338139) (lf 6510338139)) (node (lf 3227941) (lf 130857454518382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 15101075617) (lf 8264979100320919928860) (lf 15101075617) (lf 15101075617)) (node (lf 14161600707) (lf 9150593976835685220424) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 8781559988681230073878) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253969) (lf 837755296490422283) (lf 253969) (lf 253969)) (node (lf 10994520702000933650442) (lf 105558888153128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 6051252706886319079432) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 679987) (lf 1044953871543894048) (lf 679987) (lf 679987))) (node (node (lf 10537312403) (lf 1026920777309929483) (lf 10537312403) (lf 10537312403)) (node (lf 3288703017) (lf 981879282807259180) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151174) (lf 1044916486805815308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 1071957878195994672) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 136348770959436) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 9150485882748046737466) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610177917086) (lf 8781370836397368541204) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309867) (lf 1044957173836922968) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 13490495621) (lf 1035953265466703948) (lf 13490495621) (lf 13490495621)) (node (lf 128108608659657) (lf 8191147086930162090010) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292772) (lf 126450682921000) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1044926382142177288) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 104465954013220) (lf 974903) (lf 974903))) (node (node (lf 12282224791) (lf 900825487919087680) (lf 12282224791) (lf 12282224791)) (node (lf 483379) (lf 837769591349788726) (lf 483379) (lf 483379)) (node (lf 2040025) (lf 828750301761896460) (lf 2040025) (lf 2040025)) (node (lf 3162383) (lf 111063426596938) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 1035947767908483083) (lf 103914654638235) (lf 103914654638235)) (node (lf 864795044787617948) (lf 8486511182484352008250) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709958062240) (lf 7305793440084505690132) (lf 123709958062240) (lf 123709958062240)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278150) (lf 9150612001129799385178) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857723052202) (lf 7305658338692754096160) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 139273) (lf 123154631229480) (lf 139273) (lf 139273)) (node (lf 130304007577741) (lf 1117019159478976552) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 999900281473581064) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775456441) (lf 7969786164642314584102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139157) (lf 1116998268757737483) (lf 14564139157) (lf 14564139157)) (node (lf 1396180759362289686) (lf 9150485880549023481910) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245066955) (lf 7231916387398939181068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 127556906319946) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 1116998268757835840) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859747) (lf 6125057705276382412822) (lf 1859747) (lf 1859747)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 8486276978811053899804) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 1035937872303718472) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365639) (lf 999900282413105174) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 1008906378532012072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906181) (lf 7305577260705321746440) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911055) (lf 999903581619077152) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 900814489246040108) (lf 11745452199) (lf 11745452199)) (node (lf 14497235140) (lf 5903624713299868942348) (lf 14497235140) (lf 14497235140)) (node (lf 17249018081) (lf 999900283755282474) (lf 17249018081) (lf 17249018081))) (node (node (lf 102814874558611) (lf 5771984907) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 7379562422871689527354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 8781623033578455236620) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 8781541999571487998020) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 7379562406379015110684) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 119852807929932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 6051252716781923729434) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 900805692213133323) (lf 253963) (lf 253963)) (node (lf 11611234467) (lf 1035933474257109032) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 7969714090555602108424) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 900822189115768890) (lf 10537312389) (lf 10537312389)) (node (lf 4362477585) (lf 1116987273641639980) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769431) (lf 6493929530858903093260) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 999903582692818992) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069845) (lf 123151745466379) (lf 51129237069845) (lf 51129237069845)) (node (lf 102816351084699) (lf 1026922976333365306) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338137) (lf 7305658332095684329492) (lf 6510338137) (lf 6510338137)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 3020202019) (lf 1026906483658948636) (lf 3020202019) (lf 3020202019)) (node (lf 47833655337027) (lf 1035947767908483158) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108541542600) (lf 972878684917268506) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695879) (lf 102258474024971) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786243596) (lf 125351037157416) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 909391) (lf 855780695350837256) (lf 909391) (lf 909391)) (node (lf 16712130791) (lf 127555698196516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 105558888153099) (lf 12416376981) (lf 12416376981)) (node (lf 12282388643) (lf 7379562420672666271798) (lf 12282388643) (lf 12282388643)) (node (lf 16711885001) (lf 8781370831999322030092) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 130854635896942) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 1026943869403299936) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372703) (lf 9150620990736868098106) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 1044943975133790228) (lf 1859683) (lf 1859683)) (lf 3391803))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 9150621011627589025888) (lf 48933166964805) (lf 48933166964805)) (node (lf 893029) (lf 828759099197227040) (lf 893029) (lf 893029))) (node (node (lf 9731940489) (lf 126450682626059) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 8264961094718503436332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630857) (lf 972881982244192264) (lf 630857) (lf 630857)) (node (lf 136904835801273) (lf 882806693175001126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139145) (lf 109956934729739) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091735) (lf 1035927976699068470) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244874) (lf 1044931879968833548) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326235) (lf 1071975470918910040) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 837755296490520604) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 1035933474257289280) (lf 106115691421857) (lf 106115691421857)) (node (lf 1603336999258325028) (lf 1044925283570057238) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p38298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc3fa83faa213442410c5145885612e2847c311211d450e4018811910620428a0c097062e039a89fc06701921d5c440873f00fe001c140513d80ce44f285ac0c9216a052a89ec07d0012118a89dc103227301cc18c80e6a26f122c282513581a603941a5513389ea16da898c03d014544be069834ea25b1d0c3d9512989b2019c2159128a257019c894c48508c91d6e064875b0e8601fa3b0c7610191449e033814aa24b1d0c40f51238eae0322140c281051942de03382a5008201ea3e3c7430f8d42368468080a1330fc41a747a380ce42dc42087a30516004c0039098a16f019c3a38773216d448616583468f6f21043db47fd90e21ff288fc2490605202e3f4880a8f371e6c064511d80b20ba488dc24904ed1d663ac80c89ff303242828ff90ead44660818346a15b091c856511780ce03ac04f807d222b1d0c3a751138b0e14242ca856ea10b01cc842510781c2441a158c08f05614446877910f85561eac43d510d866a0fea885c8970fbf22243ef51098ede1e3a3dac85d0f69441e067834ea20b04241a7510390461fa43aa51018f6e21043a950ff86320d3a87ec2370bb943ee43b87eea1f3018429250f78dd643d638688751112221a879c7d10f57219c3d550f18aa21482842c3192109211e42385caa1df1b2c37550ed912e20ce4448832a1d7195430a505b86760fca3eed05b0fb921de43c88768ebf1d7c06450e986ae0db282fd05f0fb9439e36a85990e3543961ab836aa1c7080c1f750e186b60eba845c1012115224e44a889320d9437e1ab83af0fba225443986ea8e6b03fc39a50dd848e09da850c17f214143561ab90d4a14305cc29047b18566032485087b08f5f22043d7479f90e21e7a86dc78f0e8721c43a150cd80d60a9c86650d980d2032485a8150a1af03f406450d586d641441d750d3912a1f72868c36b219f41ac37550cd807e01ea3a6c8830e993fae35c870d1fd621aa865d07b0e351cf639e88930e3543267e9884ca177023c035824121760acc863c79d218b220c3d850c380d642ea859c1ed03720324050879b8eae22043a547358126013c05547339016032439a87608e531e6c3d187290e661cfc40490b2a1831d6c06450b3a16601fa85fc427217b0324232875b100b21c440250bb84820a3285cc1170e6142de03d800502911cc639880c88edf21c43b750b58ede21c43ad47318e621d723e4c7330f9142ce0048464a117024c0ee908a8ed722043b550b180d2010407990af80f64236064908d0e7d42b6192807306fa0a62855c85d0ef942a61348c628ee3128c252851e8e631cc43b88148a12b42543cd50a783e60522852c65704f9428e440879a8ef3220c3bc480191022002850c8830eb1427e20383eaa13b1ca484dc78b042506be04a81ae8f431dc442e87a0a133052403d90978ed64256440873ea127220c3b250918e661e8a140c7a301921ccc3af427984f2008414041b3812a06ca847c241051506ce09081b28f8b0d0406487c5211b22043ab508b80ae02aa844c0cf01a20fba843c073064a4216123829890cb1ab439cc73910c9420e36587191fab3f54374508180ea10b423a507f804600dc13b507d8e3241ee449873d110b2214386507988aa147a83bc095036541d627885b69faf1b2c7eb43e9874a1c121f3c3e901c20f9a3edc0e307d51cee39d87daa0a341443ee507384a2094c36350718aa641be32c870086d3096c1b4506d8d961c6a823d0470fb941ae43a87cd91121f3239bc8770e6e1fbc1f9506986560fca833c6d908c214da832c50d0a41418e370872107461c12830d0150071417e39e87eaa0bb1b5c38d505b8e7a1fac1fa50598fd61f5644a87d4a0af03942da5055844e414e09d81e28f9f1f3c1fa87370fdd414644a87caa09f0db480bc70d202e1f3a826c53d08c23eb2825c355050e0dd2436c86d0d71412641c884b0fc920c644a8830a08f225443950458e6e1f641bb50438d7220d443c886c904b225441250418f0a40fe43c87cea07b0c84164503b8a9e1c7c380484790ee21e442350398dae0dd281bc24b04920f1a81ac4f120193fd621a8ff4a0671c7c3845031879a0f1a817c0cf01a616ba816c4f1041216ba815c3d10e2940a62418d1088e301d423850278012001400084db090614bc231814b204b201c811c85d0ee14086239862d8c5a18dc363501f81b2037c01c501d8cfe406e30190198e1a214480bc87911154056125824d0d8d404e03a84eb08e1404603a87010dbe11e2807c4f501cd40360ff85aea0171b7c3835009819a036c11c50078ab21c22802c34f2007038411c50018cc6197c36f86c69fff01bc08380869ffb01bc25180869ff70424208834e9ff3220440d4ff7863a1a8a7fac09909d613022d8c7230e2916b62d880e30b593fce38683f3110e22243f64ff187aa1c527f7c3d30e293fb62b6870d10623fae44a88849fd3093c1644fe78dd617f47f2c875109f22244274fe385ae3f8638687bf10ce22327efc6c50d7a080410183989fbb161c2b74fdb823e04a40f14fd98d96194c3488fd78dd61c647eac8731fa722544494fd18e3e0e947e7c55d0e093f3609481ac8ddb1b443764fcb8a1e144401c4fc986b60eb27e3c24f063e0a827e2c5870b2a3f0e284856c9f833f045b6854317053f0629f854116e13efe19c868305ad3ef627f850318a9) (ReplayFast.packedGroup 6 0x1d34401522588ca452403f4d75861e35d2908c4f103f248442bc822f0b5d488e022806901da487c44192218ed61d2a90fc1c1013d48762f78672a43703bc265804901454866021848108ca485e8a4807ca42b013c0565213840204840d552118af23f32907c0d30bde4622906c55b0bad482e04f91bf042548260838ffd80aa3ff2858c2a721620c4412090cd0e7e1ebc86a82b6a40f183c22d849f0a41481608d81f903a606aa880c31104824402901c0f10092133c05151b78d1646da900c053094a021a8afc5f722bd47fe01a811d023e11e431dc63b0c821b1a8fec5610b6d47ee2868584887310e421b86c6a3f34254146440f882e103c38a51f7863604242038346a3eb0dcc1f651f3847a42dc84a828aa3e304248eb51ef892a11ca8f6c4dd101d47ae038820701cd47a62058714a3cf00f424584cf00fa479688a80a0a3c741641f9509b8ed6426a8f0c5e90c25474e1f583ed079e474a8efc58710d5477618e834aa3b712940c2515580e245528ecc5e10c01475e203834ea3ab0fb48e9c35d078d474618d834e87bb0f7407351cf8416403a3cbc23f05661e5c13851cd8d46472e2f78678a393172428251c7884e118a8e2c11902b1470e01a8470a383084c05091bf8e9a1e328dec4f5231146ee2788478a01f0ca480751b989e211da8dbc5e90cf146d62f7864ea367449428251b1885a46be2788470a35b0d5c1d651ab899e02828d4c37307c9469e0de8130a34b0dac8d1c7cd23431fb41f9519f8b92084a8cec49508e1466e80a827c8f43052c3d082928033052c8118018a33316142db42fb81a2033c1f542f985f60be438a51978dfe18743304405880a1c528cac42d08e1464e01b845aa323123c040518f826246360a5876b0ec505462998150a317203c84d5037a06e09da8c4c3290d45461e4138212a30b082c2d75183885a11e28c0c02904ed44b689682b2a2ff0eac0ca517da02a09fa8bdc74300fd45e62799177885a11ca8bac1b5026145ce866803f0ec945c62138464a2df1a3417f43018fea1c3217ec3010e260bf28b6c277049a19e28b5c67f109545a619483eaa2cf0844413d12b0f1d1ae641386b8a2cb045c0f6874f0e961d443b787770f2205240ca821106e6456e1d583f107c940a604f90290e9d452e3a18080a28b183c13c51378d1a0c0a880c09f22020aca898c74f22571d9c09851278e1a448e3fa83f4886710cc21886c6a22f016417d80aea1bf07d4407509780f6425c85350bb86520fb2859c7d50f9542c607a830b00820b3411f82b30f6640a63a1807a8f2f1e5c3d9439d9032222a1cac3950d7e0e723cdc08b0f350a060358280a0431b4486f500581da42ca44ac07520411cce27087328e5301b4394489183de42c2447c0f7226d223604891449113022c88b488782124012441c1ef22b5220603a914a90f307bc893487189b644aa436c08b2261219e18890ba90bb017413b485b891e40a203fc06700fd01ee033807a80fb019c03e408180ce02020cac08d03290a2e035828a8147022c05142b3811e0aca0cbc08d032d0666046819888cb01b4232409f8116027a25bc091096d118e036846288d301b4234446780da119a147c06b051d0a4e0358292851b01ac146429180d60a420a8c06902a1052e034814a829b01a40a6414f80d2053a0a4c069029112d604884b48143022c05042b7811e0ada25cc09109710ad604782b490b321e4436485790f221623ecc8790fb11ea643c87a890a321e4428484b9112221a3ddc8890f751e0e44487828e5b21c4396482b90e220aa3cbc8710f2d1d9e4388766901f2204891472791021c9a3fbc881101d1fd63fb87f48fcf1fdc3f347d38fee1f4a3e1c7f70f851eb63fb87ac8f131fdc3c448499096212241cc84b1071209e42588269033212c40c480d909620323c3c84b0f0d214e433885a902f219c40b484390ce214a397c8950e5d210644a88568fd31fa4421482f8fd220ba411c7e910451ffe3f487fe8f3321043cc482d90ba20b23c8c85d0f211cae441872a8ff7220c3fd479591061e52386c8910e19222e447870c910f221c386486f911a1c32435c88b0e191ae643786b88e5f21ac35c40198e5e0062396c72d00311cae39580188e4f1c9c00c508f80d6423a853c11700d2429a8b0c1ed22c141c636f9070a07b025c81e516380c23ff2260c099098102ce04980b2815f024c057429980e60a62150c07305410a76039829c853701cc14d429f80e60a7a164c09705913fa604b8fe888e701d4239415980e20562056c093015902ae04980aa8163024c058408780de021a7e6c0951f9906b604a81ac835702540d541b1812a06c223ac07508e911de03a8476a02710d48094fff80a63ffa7e3c0731f8d1d963a088830eca04c28b0c08d022206dc0ca515f8bea00e28aec7d10f7f219c3df50cd81ea433286bc60f08b511e603a84788f6b07fc2db477d8b9e07fc2da44218f6a1df220cc4210e22106240ac7e910291dde4408776a13b022c07782d5008e027a3abc0f90122435c2e4909d0ead456e0878148a2b30c148abc103069d45560fd80e6a2a7091c13e5151848e09ea8a7c0cf01a616da8a6c06f00a6021a3aec4f10ca503263ae80c8a1af136486b514b893a021a3cdc79b014515a618e834e8ac715a42b18feaa293200439f473380ce02443999128a28f)) (q (ReplayFast.packedGroup 6 0x1baa9a2c1fd256d4d0e0f281e32683015c057532f8bce4cba99fc5870b2e15b299ec55120c94cee02d80b2a397026404b91caa6730cac356486390a2218a99bc6df0e071c843815335825a0dba999c7210aae1c12256c455095947e68fc807ea6633c846c482cf1e694cbe32b8612a65b026404a85829a8713242618d42a3bb4774211532b86ce1b1a994c6a30cf536be34887189b5336bc6d481b91a514c9e43a87cd21d14c9636890f6a6470db4990c7d310fe1ba298fc093012e0c0c17e868f1b554c762a6851ea637210c3e8531986aa0db298bc093012a04ec0f350d186aa434244ec89d0e194c561319313a02e4392988d1cd0ced4c3e06c80d5013202542da8582a61b21d43e690e4a6172774984c099012a47ea983c01d005e09da982c0d5005a0562315c62b0d8d4c0e2c9905c90cb2194437530190de210c2fd52ff8606397e06b80cb069d36ae00e802f04f935666ac8daa9b631b4497f4d599cbe36c40de8d58a08b411444c4dab9b56391297fc3770dd21cec43f52fd86ae413a97dc03d00fa445443652f98126025411581e4a5ef1ce443752f590fe1baa6d5cdab0382353272fc1b7037234aa6e7cdcf1cbe06f46c352f3863e093c14d52f186324ba2977c05b015d4bb612a82570d8d4bae047830b0ebd4ba6123829aa3df10b48f74fb5821210441a34fa1822e42d2759ceb30b7e17247524eb39f42170c7514eb19d663ed42e18eb09d6716fc2e48eb2a5cf040c17280aea5cb080c1de81aaa5c71b4c38c52e182124b7e0fe80e6a5bb042496dc1ff01cd4b662798476a5af0c5c1a552d5862e0b84969c24905914b467478f2d1eaa07f418d840707c94b3e6c480451ba14b3633f89c69127224c43952cb8c063f9437552c98992130c69652c786723fca962c6ad0e7221ea90bd21708c54b0e876856ea583130433d52bf807a4af626480a0a57715ac25a419583e6045c0ca52b9809a04c295bc0970642039a95ac32505314ace08781171a394ac60939076a16b01a485a52af859e090415852ad80c24aae307827ca553018401c528d8be24a1e37186c6a50b0c2c11f82cd0565496607280d3053600840435253840204840ac491d89d62472927c203077a0c841f25243877a40f2920c3eb0776474a4fbc2f706a3040c057434986a203441a449eda07e1fba4f2c3d906ba0f024ebc6930d59271e2f085fc93631a4c78548418c52210442649738aba1762469c7210e2920de08d81aa8aeb494c4fb88370aea1c7c94689b113c915d641b878712e615d4469808d01160734106928d136217744f249b18f0e0234045857511a625cc0e7812d107202442b8906513ad20de92989f70aae26c441b924e9363222c4b9c575250e234a2bac9730aea19f492089d724b2222a4b9c5750cfa4a3492089d70122022c40c8839250a147c4d884410b1213522bac57513da494c4fb867f2552279438f924113ae496438a886f0f7e25ca2bad2a913ca494c4fb871f2482275c0468091138e14242ce857510761f9c92152a98122023492089d70b0e15c4418928d106e27b433f8884906f20dc92989f70d16115432d851f25431b04309528da4a6155c4fb524182764902930c32107d9492e286851ea483494c4fb855720c948f62a790649ac713d435149958e42253e1d38704923b10d42394837932a494c4fb88370e3e4a3244ec789039d20de44e8837123923fe3478714913b227495148379ac623fc4f6851f250a20dc3df923c91ff4a9c44ec89d025a022c04788ff129e1f443e587bf21a6490448e868304c60b724a7d0e906e2253c1319260a47b1a1c91e4d63913a494c4fb808b011e26c428d8681254216342c4859113ca275c469871f254a24746b192a90f72492a954d25313ee1c7c8699243a4864a9e34587149ac7247402f8091011627b422d826d006e10bc13f858503b2358a952c3d525471a3438a523d8116023c91e52a18882022c04889b10d020e7426a529f86aa1f4c1b5529d841a176244ed06513ae148494289c710721b542ce889d0e354a3694689e4a537161c2e55253a4a64a6643a90eea52f1ad42fd5253a4a6279428089b0a4a7494c4d88833250a14842a684ff13294a1604680910a0e143494289d6a52b16742ba52938a1a1492948c68110d54a3e0d181e6a51b13f44d8528b88aa149a944c35506ed494e09d88d324a64a1e2c889b0a50b15d42ce89c6a5071f8481f90e8a5030b04818527f8b261602929d25324fb1b2c87b527b90ee1baa93cc5e90ce549de046808f247d49d6220851ea4e7068c2c045718b2e15c2938c32107d549be3fd881ca4db04fc292526b8bda17ac01c52398b1e48e2934c50d0afd499e0d192658a1a1602931c6bb0c314906046808f079a4902930c3cd1239497e36786e9045f43ec1fa4221845e0884073525d827614824b9c08b011e0f4c1ea8973123a496e19c82daa4b316244d85257879a1c5292ac54d20f1494e34089b0a4a30b0433a524f8cfe27b2926c17703c5492e16e826311fd4926442835721a60eca923c3cb0e29491616083c0a487023404783cf2483253c91fc357076548f616e826511fd48ee87a86e8a47302340459237841e073291ad113106a21dc374523386420ef4871523181260404073522f803e09da916c42d092611c28dfc211237e027a915c05b015948a602e827ca44f) (q (ReplayFast.packedGroup 6 0x328603a8ca1090a123c6ee4ca180ea01bc6508c9e88174ff49f8840b271d4ff69fe93f180ea4fc4242848f1ed54fde242848327ed4ff645493fd08264e3a9fec5930e2a05c42ec938f27fa12142418cbf80e201bc65f8caf2803170c9ffc53313794ff623d807527fa4f7c1d393cca7fb01d4038806f197a34342e48cad0a5a26f29fbc06f1a29328e1208280915322a42428ca2a7e709c42fc845aa7b31a1c136837127734c6c3014ca399464ee49ec88a927ee123c03a93f31ed54fee15291f2a7ef1c8c9fb848500ea4e3c9fcc48f1e8d4fde2428f0f054e1c7c9fa8900a7d301d4038848f1c6122a69ec93b9194601d4037802927e222a46868f0f1a22122468193c919924fcc391871f271e338c151806f00ea4e3c67189010d523f5a454d3f100de4fa401484831a2a11f426d8d052792332c9f9807300de335411e8071195e037406d80650e461c7c2e8938f197e339c0f780fb061a0a8c67f83ed06e60a2c3cf90c111521aa484153f5912643ba9f9c1710bb94fc603a806f19e6120c67a53ef8dc60ea29f6c2a327014fae0f78218a19f433c98c53e980ea01bc68984831a1d4f9606e80cd06954f662a893b8a6434c8487453b9a7b2328c28e93b9090a01bc9f293e788fa33c29f2d3d902ee328a9ecd3b9090a037c06d806f27b216d468953b9a7ce328c9f293b900ea05dc78853e799464f9403a806f02ee33ca9f2d3b901be036c03a93d91f524ede9db851ea773140c651807500de00a428e8f0f27b24ee29f1c6b306d94f66281854713ce15044de53b99a1a4f7c9e493d927c13c3e03a807327723c3a9f0c48f1dc54f7e2478faa9947140c23d807500e601bc015801b194636fc64f8c9d1bbe4f7c22d860f27b236ea9efcca327bb01d40378c9f091e15446ee4ca3890a328a9edc2a711e54f6615288f2a7af41942db4ca380de326c6518c9902fa32862418ca0994701bc038820d0306154403793a319454f56403880520464304006814aa7a7179c30a5393a726335a406c80d10f94f4646b820f12e94f3e33186610bce18629e6c0dd019a198c347834aa00b023480253cb8bc217ea9e4c60f245119463e683708c9b194435d864ca78f121c7b753c58c1e4e0a9e1c60f05e209ea723c1c12765353e6a78e47037a356a6a7c1c1036e353a9e0c8a1101d4efe3658716a77b0f3c1f553bb885612d27d0c1f31f414c9e43a8cb18f9a0daa64bc26921c9321e99386ee990b321464c8c830372325a642cc85190e06f46584c85838206dc64253b584da1a1c30153b3a26202829d5c8a521694e9e7888cf2a72301bc67c5225802e001c9125241879e4e422a3c5570a8d4026021807d08961fec3a04c9d80ea3274242848b1bad327603a806f193e11f464e4f138b0e432a788c48509163d82381c6e107461c0a760c4851a3123b603a806f1a2612147d44547a746151c039806f003600a46898f1311da0a947bd8ee91f6e0e94760827c8a8f151c476c8f30a0223a22a3c07500e601c42a3872120c60e9c9d18f070e0a3db470f86df11d9151e2a386e101ba036c039807100de0e940c48395073640241f583b92481151e03a806f003600a42a38f11095e196c32c827d27664ed413480cd01ba0d3c03a80711d9a37ec476c52f11d94e2e1aa91a49e23151c06e80cd00ea01bc00d80291e2209f49c58483091e3324151834f19c54e2e78889551312249c4c685c906aa09a41b587cd0fda486619d83fa9e2301d40378ec110b6249c14389930dbe4e22760c6552716140c9d54df78a5e37da6f4c4272431151e37380dd019a01d4039807100de006c0148de9095e196c13e834f1d82151c6538ccf0a5e4e9a2a3cec109b64ee4039807101ee3c446fb852f0a8e20b489e4f1180e601c415480411c0201f42978745105a151a760c07500e601bc6698e079d820aa477a4de9a772037c06d807500e626242e48de91e023c449dd8e769bd3037c06d807300e225f42978e031c0e37a49ddc5af02e241929dcc07500e601bc241848f19a54ede28685aea717195432d938aa76b248c143833b12e1248e19d8922a76724d414389eaa7630a8c1528ce6a75f4b3498d836aa75b109c22453ab92620a1c4f153a98e821fec22453a7867625729d2c65b04f923b64e2892d050e23b29d1c0df01b616d27ddcf151f5e188c7dd53a19eda188c7c1539f80ea01cc36f91b4a73b1a4c38b539b87e24e3a9ccd05d272f0fcc9cac7f5113d4e4e1518ceaa723068c0f1538f81ba03341a7538d854e0a94763538b924e0a1c4c9538980ea01cc9c3c5e70c9d4e1603a806f19e60a9c7965383803600a413e513d8e8a201c242913ca7030c3414047298e520a329bfc127023a078a9bec3cd07854dee213847f08c545ee282917b103d4de6011802b006200dc7e58522a6ef13cc23953758c724ba29b9c69f0bde19229b8c42f09814dbe2bc9076a6db41cc14c536b879e1c520ccc56b03314da603481f70ebd4d9e21e86c6a6cb15ec7fa536386220a4a9b0c12502b14d7e0ec8836a6bb03fc043535b88b2017430c535987aa07940f4811b20ed27961e589e4a6af01c4037823703054d56039829b005e039a9a9c875109e17ea9a5c68526954d46391902aa69f149c287845aa69b1ad41b7534b888e17ea9a4d349108617f435786b50dd641ac1b753498fa221ec1b793478d66) (ReplayFast.packedGroup 6 0x336c79692d1080e0eac1a68715076e0f3c1e68e5b015606540de8d8499b701d40398f0100ca0a9c18693c087f312442218075081601c470d80f700e63c0403283f91eda07dc26e8d671e5a336c18690cd27821cfa6b3c443002625a406e80cd23ad25a603a8f5487f3110c0098d5b0a76164c2a3850313ce359c03a8f2d041a3d54203896907f243ec3774d67892201d4221850300e64f6c7804d5b881601c4221806f025a061a221c013092201d42098d5b27f2356c221840b092200fc9f4810f1ace3c3c8668741212635b6066801b22ea02b26b3c07527be00fc23d80751e1e0a9c86687410f2a4f149f08d67091e36526b3c23d0056006c16a93f29ab705f40094cbd85aa027a221c013092201d40be8442996b0ce41fd475389163e721a6c0dd019a00ac00d834d0d1e116a221c48f09163e62209c411271d077e0ef871480271244205807500263a3c65a8e8508864f9417b8412888701d40388df1021e01cc73b803f1ab603ac22187530e9e027c16584f91cd61d9485b4753888601d40388df1021e00fc895444380ea356c0388df1021e00fc0da8d4f1d36009c06d81ab07560374066807508024b9473e912100e601d473b8241062203ac045847b00ca00ac00d82b10f661edc3a1872d0ea642dc4368e6b08863ab486b8ea0996b102c03a801300e639dc24880db004e4334186873f0f5e3a6c65a81b5197a356c6a792e5035639f41d592ae997b102c248801300ea3a3c65a81b5025a01cc73b90cd0e7e3a6c3a387c921460c3415380f508f6033400d80ab05960d041f88ead00e601d473b806f00e232f473582e91cfa060c8cb90c2997b037406d91f523e532d603a80711be2043c03991731ced004e2058491007e01d40398071196a32f46b380c303de386c7028e0f091e140c86682a71c6238cc39f87410dfe428c84981310026044c1458db10aa2279a6b3c491081603cc01f807500e601c428182130f1e1d0c3b38d67219a342c7024d6780ea01c47078d0b821e04c266dc07500e64e147804cbd992211ec2058491196a123c65e810f2736336a65ec07500e238c465e8e3299b703cc01f81ef22cd32f637f8da6996b06d420581c100ea0334039801b196a02b46b34cb5881606d40138491196a123c0db81c100ea11ec65e8d851b2e365437f8da71af2362c97290b11ad932f6066801b015932d60da8075019a006c0568d4e995b15442ee4c91881604b42d7c07100de060227dc2a51d9913e600d9180892301d4037840b19e612442d78cbd09f216e4037807500e232b40f7810f02961dbc3c780cd003603ec10981b5038202b464844f980de01d40388cad081633cc24885af197a07bc087814b0ede1e3c07d8503042606d40e08c9101f601bc03a8071195a07bc087814b204601cc66980cd00ca006c05582cb09f2336c172850309f6338c453830d019113e607d806f00ea01c465681ef021e052c3b7878f0eda43140398cd301b6009c0478311048242d415884f90756084c0d581b7196932760e080ed014116be03a806f0b5e05f468645af80de01d4038853b025a036c0138c9d1c8e32442d78cb5035a07540c145af80de01d40968c9d1c8e3244066801b015a01bc03a8071195a043c0f9814b0eda424c3bc8e47192214ec09680df036a04c40cb804d0096340c66493711a1615ac6878183019a445c06f80db03be1c542e885ae9c8f01bc03a8071195a043c7238cb503e646346ef4e47808a01bc03a8071195a043c06e80db004e06b483b81b502621d8c3b3876b0e9e052c67e80b703de0ef404f8cbd19b60b2c1678fb519c5327629d90648923102c037807500e232b42488d0d0a5a32746874ddf808a469a6e9c1310ece1dea1dbc0db004e075c1db81aa993b04b406f80db27ad326e22092928923154424849cf83824702454c6bd0a41203602280ed1c8d14d63608524892301bc03a8071195a22a4686855700de01d42058cf300e232b44548d0d02fa32f440685c30a6a04b44f3849108821494286859d139d203603a806f00e232b4454840b025a037c06d8d0f0a8e140c2d789e70a1a1b3c292844109231ba44068490915314b429e85410a8e279a205cc9b115201d4037840b27ce33ca205c8a90816327264dc48b1935102e0bb840a993f0b540514c9b80ea22a42428f61081605dc6eb4c998bce184a64ac87b0ddd22a6205851d193e326c454807100de15440be8485192a500464c4dbf900636ee40884b69b4f4f34209d38f082647a264fcc9b081622a4754850300ea01bc64f8ddf1ba613740388da700e636fc23d802b003605f46da845b27ba183c4538dbb054a22429b4c23d0515374e03980751b7e0c346e28dd308024e3a754c51d081537363498626997f1a4c9714ca18fa60dc264dc40b00ea01bc28e8c9b090a3732452c6cf0dd1102e454859300e601c4037802908164fc46508ea9280e13949fb940919ce32bc66a80fd061a11f42998d05114a4f249b48ccb212208f4151828b06e633fc65f93fd0ba932fe0b88cbea813120ca03c07500de164c0388d0d195a16fc296940513793aa69f88485091e01d49ef8f0f0b2601c40148f471c62122c26e82a7061a3e649e493e1280a05c475485c3114e2242a02c1710bad500e375906b06d94ff606e80db0e460fb26eec0f5054e0c3440790b50e7e001403d440b8816)))) (q (q (ReplayFast.packedGroup 6 0x515604e84d4a53f4a7c386545387960d741ec83c2a8a3004c493544f80b202b2a23c355288d51361079126a8974c6c1b7544986560bfa91bc7890fea083c1e69031031a48dc1fb809b06560c0aa23c25b06d5511634289a4a8870d749465441a246227a8eac1ad23a950fe1ae83e3078150f681883c1040606b280cd0190bf94c9e1aa9326a8771b7c3295439a1d20db41aa8b5aa86f063c529543581323f2c28f8521085e04dc01c54338daa1674865543181c60fb2a17c59918b950b61e888d2a857227c6d754298026265a4aac01312a94f3e9e7861aa70b1b3c9c254278642509610183eaa84719fc87a5421806641daa0fc12d06d9507638f8714a8371adc1b554198dae1c62a0bc21d01cd411e8779047235941ae874906b21dd50569ce93c9a7922262a09c3992823080409081aca81f1f3c98c53e3909621ac43a903f27c61baaa06c6550bce501aa05c5e10cfe4c0264cc65519314e76369939ca8134b3435682a30c51501e36f8648a80340fc1b853fd8f960daa253c55f094d4fe63288874a7ef16747ad53f3804609f2890d12103114fc69668bd6a7db0d1418353e986020fda9f2d23f20a243929f0c8930dd14f7e329864b0cb211c29eecfd3197d4f6e32c864aa7af1f4c98c53cd84ea18629e4c87721dd4f160fc80e6a7870e841ca53c18cfe1c329d5c317069d41068208370917b004c45e539b841e072a9c8c1f904714e3e8858718a1eb43d437753858a7e48ea8bdc0f722f5481e0309206a41703b490553778412056265ec0f91979273e07689ce9b9b1b4c6e6513d81ee44f29a4c67f26914dbe0798212a3ff13cc8ff473381ee1cca8fac67f23e9403e049900e9c0b1a347024ddf8222377a64fc047193d06660fa819892e708ac4b951ab81e246aa970c31b25c1487e022921ea52b142494a45718b0e15c28f3c0f123cd222601e88889fab01847ea4ea189b23a82719c2051c654d8e1028c8e993b011464e4ffb863a3fea999c3a726654d7610590ba910701a44414881820e2202436c0eb10d9401e38f9006a4f31a2c93c5029840a40a26b6c62f1ad94d4e027935c9fd30c7c7f452eb8c461ca2912c1a32117160436283c69c0f13d44bfc32301cd2066278922c873b19f41ce92eb0122022c33e922509aa110428088190d1a1c3c046808f12fe1774293851f03fe422c2868e071aa219a46a452eb8e1e4bac4bf85d4a5d720642809224933309b416e497f8a76489433e854d0a9e13fc4cc897f0d9e48ea40cd2250cfa0244045808f0d1a1a2c48c89e104da0b743de87b90f8240fc418881909aa11049758525025a0dc2975c08d0122141c286857313a14b4611885daa55f091c14c52258d164892937cfe105b548964d692250d1a2442912c67d011e022c1368fe105b948561ae8396a3eb09a42fe51f39342269c91e89b4a3d3147c35e8704a3af153492551c18d7a1c028dfc2650d0e271a8d3c319053d465e019801f04f94636123829ca30b19fc2fd51818bd21a2c30a5175818e119a8b9c0f50e5144ae362839aa1bb014c86e5121a38a062a394d2250e51435e27a9184a19b09049b150c38212175a3a9c4850ea542de37185e70c9142c6083834e90b742c442d8d14a16312149ef4e47807a391a431c8630d5940a6094936ea01f01bc07f900e9fd703fc90a4fd585c2183c7dac24904f53e7610288369e1f1b1c2198ea98be600e2655c6cb19553a8621484c3096939f61f783ed07960f1a73bc63326ed39ae37c87149c8f03ac8144e0783a63f3227dce07054e13ea719c4ed0af616ca21ec43d04c609a450e443d93f609b45054393813201c41c9838b20e61b1c21e80389c0b0b0417f4da78d261c6444c87d910ae0dd435a8628908317849668693108135b635d86c120e60c6414d4d6780b602aa6adc44924de1412657c6850bf5269636685e126a61baa203c3551fd5004e4d2840700261214038806f090632ba68bc74b19ef1fdc25b4cbd838232f266dc1d5015932ae7ea8716939f01144e74c93847a4fb2648c7370ddd101e20389a58aa213fc28189a4991f15ec0d648ed83de03e485a449185621edc975441386e6493a205c1c101da46fa203c013090a004c241840b025a01c40378183080e004c20584db1922104c4768491021e01bc03281490e621db40458003212635b464948ed80de037407e8c8e8923102c09680df01b607dc9eb88ec882701bc203849101b60dcc67f90bb082632ac67344138826101a655c06f0d52345a648c07300de335406e830d191f3fec673449180de100c67f44078026102c038806f003600a42488cab021e11f426d939119e2336c0fb85331ab6337420380450096323c9e18cc6880f01bc248840b00e232ac08793f10026136c66d81f70a66356c66e8cf70eda424c648806f00e232ac08780db019a04c40da85510472101c6774d5b80de01c4655807319a20c3407e93aa99b73244248806f19b64fc267bcc91092201bc00993f1081601c4655810f076e336e67b85cf0a06151c9fa89e6892312140094443885612da1fcc071030d0ede0fb834d8a66052a009c0750922110c788807508863dbc03a8443092201cc780801b005203dc009873f216e4aac76c401388861244205807100ea386c087847b0026356c07b83f90b9e3db40fb84dd12d2174c10680cd00361dac3bb814906e6) (q (ReplayFast.packedGroup 6 0x2392ad8c0e7033a16ac01c95ad8a2a1602ad5c68d0bd219e427783d50e2a56a4307827504e6507406e86a10cc256acad655af8ca22182ad6c4c108764c72ad5c099097e00e40d085150b021744ad355a987aa0c1417f80a70ad14f2601583e70d1a0f5438a941d0bd219e4139827507524f247ae55a7826e078aad1c4ef01321af428a803901ba4e2435153c989de02642f493c9097e568c35e8515007201cc03a80dd0d46195cad2cfd92851568e25f84ef013217a4ad186a10c621b1c1b3937f004e0882ad1c4ef01321a8c06e8039034216042e886e526fe1b1a9e4c4ef0bd2130401a843b06ce1b1c31886e4a1171a0487b402b87aa17a434682c10cea00ac9e481a321160f14194820b23a5567e281850118314f269e4802b0bd21a3416086750cf213bc260843b085e184c1ea87150e4a52ae37c851ea7931a342f482c10cf219d427784c1085e10ec9d14865867621929dfd3c9277d4e8e2a8851e805717a434682c10cea19e404c95a127460b042f4868d0cf219d4277959d2b3e1b141ea8099098200ac21783dd078a066c073834329560c0a1eec3db07b94e8eace83d50346422c1e293a3239d56863469350ab3f02641ea90310782066c0d183db01ce00ac260559d87aa029c1a28302ab3713c425755998d9e25f2acbd3b906d552f622094bcab2b068c2c2559385aa391aac8c6bd0a3d563e79886a91efd414e1e79052ab1b1b4c636558b81a2033c1f6558984561772ac3c31b07d9506e3e9941a8adf15bc4424b898daa1b5c5c45585a72a1c62ac1c6df0e3e156483752c38daa167428492c30e2d560636a907caaff41ec65f557d8b261cf2abbc3552aee531aabdc53b24b955de29d95770a4155e62c49577825a413aabac6c10a1e5372754c5f11d5155ce0d183c29127167444946018d0e18029f0c6cb27c1325664a85fcaae30ce42e383fa8c0309b44358851207e0dc41b5812d0d6a180429252358a7e48d2ab7c44129e155b63dd87ecaad7440c2824c9590863252248c30b092155a636a85090b3a4b0c38d556795a6162457254a384d2528aab2c18d03c5558e19d86acaac3212caafc7ed196918062208600aabb04ecaadc5570a41556622094d0a9df165ca77540184da500416e526f867249baaabd54707e555564f6836caaa7068c8fd5551a8ae098c565554f84d255361aa93aeaa972094442536d864e4db2aa4c61300c209daaa3c7390fe148d63679234aa8b0cec586554386720cdc55c5541866e1ab2a9fd093100554f619c88648adf20c42b7553b8b324e72a9cc33b151154de02d81e6aa6b0e943835533aa161612930c3c724c20f0aa98c6d3185154be19c86acaa5b0cec798524d82fa4932a95c86113ad54a6a928b1506762a2aa92c3392a49549e0f89488aa4b0cdc55d55239096225c38b55219096225c38e551f864e0a62a8ec355209d546e2f38616aa33078c0f38101015d4a1e2f39286aa2f1c343e9836b0d6648eaa8acacf04c62ca216bc33705ad369e36b8da6aa270d543688374aa230cd41f94025812a0094a84550f9d6e170c7db550daa060f0282ad05525de079aa85c4ed0b694a8628f870f254154261e183c5012e540aa83c095012e0f12a82c5bf0b923a7a74ece9d0b863e42a81c36306ca00e2a80c22703d203fc0c154ff8bda0962a7ec58d0b0e2de2a7dc6cf0da22e0aa7cc43f007153de2ab83a70e1142e603490b8a9eb195438354f38e4241c2a78c13b0aaa149aa37c13b28dd535e28386b729ad53be2cc8bf8a9db0d4c1b554eb8d7a145c38054e98caa31c2a73c5570a4d53969cb8718a42b0f6490a54e384c60daaa70c59d277d537e96290eea9bb193c32594db89e611c2a6cc5990a7e32aaa6bd41f0a4953565c5858916f5534e80a8276a80350043de54d18aae52f2a67cfbf0f7e1fc41f954cd8abe402aa65c54321e953261319456a98f1b4491d54c58fda0feaa61c721248d530613694bf8d9652fa9a4c12d269152fe8778fe710ea1ad465853f9825a14ec9fc86eea97b04ec29354bb91161e1c2e481caa737163c9cd542f8b2e50baa5cc58d0b0e312aa5bc26d04d22a2aa5ad4b50b12161c62a54b598e6163462754b382761492a58c6e30be61b1aa57c26d04d22a42a56c59d0b2e319aa4fc6c10d7a527aa55c1d90a4952a61348a8ea94f529c5f985891805529e2c3858d17e14cfe35b933ea94b31442c48c6ea94709b454454a19486161c522549f852e194aa4ec0e30359526e36183c0a933143428f9065085e017c22d5497825a4c6253bc58d14ed5256809864ca9271504631549184c62bb2a47c35d07c20f02a46d48d14c6163453c548d8b22163c62a5487a90e4c62a45c5550a41522607c8c92a90352042c6858f14bd521e0969064a90b16342c78a40a9071644504548198a2164453a547f8dc63c3aa3ec20f07e951ee286947980c201742925477866a3fcaa3ac35d0dc21b1a90ac3a1242951ce39b86eaa8e31a1c4254a8184da09a4540546f845207a2a35c7d328d551b62ce8c62a8d71acc1b551d5835a47541e254698b321c5a313c4610a821ba443d88530c4d519e2f086cd1fcd51961aa86db0e5d4c6e98d8370a8c70d74371839aa8c315f4363545f84da4c9e99386eca8bb1b34375545b80b202caa2cc2370bb1515e1aa836aa44b0f3c912536788764d9a650cca10e19) (ReplayFast.packedGroup 6 0x26726f9c9cb00ca037c06d807500e256f42da8df30a5e3aaab32c5552851598e92e88d6928b230c93989448a731634425450b821e142c29c56619ebe188c7aa565f83460f3c1e1565d896619cab2dc5552cb3004c4be53c381b601c4037802707424f0c1ec81ab045204ec0c053c380e601c49e15113831e444aa45c13b2915595630e8de899571a4465550dba1b601f2aedc0650b32165c4dc55d9802616644be55bd8b32272aa04c0db004e491c38a83d303554ffe2aa9654a48b01cc03886c30d760e6a773c7cd06ae535c3974dff99a2188c67949e7893e1492479c6931c69019603288f292630d6c1ba40659262279c03289df8d223f5a4c4c3cd248924c60098989126201d4038801b0052151c4f1865913be09f41348dff27fe3b9a4f1c5e700ea01ccade493180ca037c06e86a280cb01944f385470026262449889e30d2601d4038940913be196c71e93ff1f65502600989891262278c4dec6d30d2632fc4a5c5e10cfe225c44c889b109e215c39c9408926301d403986590c990196032965713c514d634785350c31245e92882c12935229e19b868329bd0196009898900e601d4326865713be19fc36590ef10e63f4c3ea85ef137a194c37180651262245ca6f86970d3221d43e688a701ba0334038806f0e361694b2c894b24a20d2caec965b2bb549463469250acb70a1433f82a501ee3f9c96587590d6a178c0218377028a1caab2cc93101ba036c03a806f07560d6c1f7837506ee14cc67e82a521c9245e49880dd01b601d40378337122e1a3433a82c107de252c1ad83750e360ddc153853319f9595e36686eb27ba21cab2ac4552495594e22a932eaca31914aea48418da6210265ec045197944f626d913ca9ef1c84a7b52d18e464b42807c20b201d38161e68e04993f03bc64f49738e3e25ca90fc0ed243d589e34796269fa31b847e8473180d21cc2b27c72321f94f5603493d4ac9b07bcaff52178916010c03e4879a27a12148118879002a001490b564b80a64182b24c3450686039ab23c58910d508be11786eaac8b110498e5643863a4b72a2cc55128b15556aaa83f4ac83165c82e53ed814e4fb2b1fc6751fd2194ab1ed609069558ee0aa839a804b0f3c04a809701aa035c8e98024ac7303fc05756378bd6114c3095635ac021612b19c157031158c636186bb073158be3bc8740ab1b1b2cac646438c861b1ab16c20b07d558ae371864eabd7540caf556298a1a144483b55eb9f9657ac01c56278bda09cc30a562583f241dab11cefd054a33bab10c039033e542294ec593253a0fd2b0fc087030558761ab83aeac3704ec99e55ef84c657bab0cc4530a1e1492b0bd617179e16245de56178b0e16345dd5615859a46b2b09c2af2359584604a8097078d583e38881e8a8435084164560181325802b06c5b31c66582e10583c2ab5b0684ad65609862e0c7433a55df8bd2577ab03cf291b020b5476b55df8c2a577cb02c0610c2546ae02491aaaa931b0c1259548ac07080c83b522f806648bab00c42f007157fe087814aabfb10ec26055fb8aa2149a17cc5e905f157e6a568c610b3231ca3e7c7cf06d557de67a8f31054e3c12ac6c6d52b190e7e1cb816d073d57d6192829aabe707540ec818aa5131b5c94455f18a663e82af7d51113da4392af6c19d0b0157aeae38137079e57a60cf812b02ce078aaf3c6e32bba1b1aaf2cbd90b322f32ae0c03f00f94e3634482de998f5704663938d1d7d578e13182aaabc3098c8724faf873604943634ec19d823ebaaefc5e90cf2446c30a55dd86be5772adbc07301ba56daae7c20903115706ae795c085f30be433a55dd86c200e2aedcef50a663802aeccce30a6632a2aebc01311c95756193829a9bbb01ac6ee510b8e36442c1d855d3840e0faaae8c5ad2b9a16d2ae7c2a905463342ae6c19d043a078aae5ccf91e6a57261538f08a0cf14242ce9066ab8f3f2c01c81370a4157160f481e7043a41daae1c6c5072d4e3e9c783b0ab833bbc9c68cdcab631b84ad855bf823a047c3634b898d962e22adec6550dbe193aaddc52102fa07a2ad8c361072d505e1139416ab5707f41f555a386ae0d545ac53c9a61a43ba8d2c28720710be634685e905f21854139861300c219e421791a509de02641ea94ab2b461c5439293c90bd21b7c35093890d8e00e408e937f024e079c2c081ff24614f268d2868d0bd219e417c86130c2a018413994ab085e568c27780990d460374070803903424f22ad4c33b273152ae217943589de130217cc68d2b52469434683d50c1e0be464c87250e290be62f4868d0cf213bc351827504e646942f4868d0cf213bc04c80dd01c20c7417c84bf0072068428a93c98b6a160217cc68d0bd219e4260843b0d1a0f54181860f05f252ac38a42f98e4a0be28d2c5e90d1a19e4277809907aa1c54ad4827304ea4f248d28613085e1304a1a86e30d424e24ad854358c2610bc27784c12b46026435180dd007206842c085cd2869469634685e90cf213bcad493c904ea09cc12d86910c1e56ac351932f234956e62c49432ab6f01c406d83eb0729469634683d5283a02647eb9429234a12fcad851a5898210ec94683532b724694adb55b9ab6e0cec1b58aeb15b21f4c34085890e1956de5fb84ff17d956c61ea8221007256c40d095b5814e07929acc22101ce029c9ac55b38676))) (q (ReplayFast.packedGroup 6 0x26a42c389a2ae2316242c689d2ae1f1534290570da8824172aa5d54b0a6d5c2e04980970e1e1c44182561187965842985c58926155c2634691caae0f41242b957058d7e1b0c32457038d064b1aa26c58f289955561ab9554ae030d3c98f4c8b8126007404b802f05fa322c13e56ff8d1e4d42b7ec35d2c2136b604b809506ba40c26a7cd4f1b59322e04980970d1e5bf2644cc8b2dfe32241668c8cadff0b3c1688cc4adfb0f34181532981b2035c04c809726515bee0dc821299b3036406a85b499870f2c1e24c8b9916330c16a8cd8adf30d3c17e567f8b0a59fc2bf56f7879a0b9418d83c70406039ab7ac70b2c8528de51b8bcf0b1e28d251bc58b0b0e28daa50d4a10b1e162c6015509807206a4a8456f38b1a164451b56f18bd200d4160836524a246dc81884ef03521302b77c097013246da9e6c68f08b24f32b76c2c1079a3814b75c3052dd3040c0565585ab0a0fd2b73c58f10955b9633f86acadc70ca433a56e189de46227f2cfe525995b7e0b383989963213c65886b50bfd5b762bd900cadb71a14a5f54b7821e0532147c23d054a0a3a868c6d121a15246a5b949116914b2e33f92caa15342a456e56d98d6a0daab6bc80110515b560d19452ada719fca5f5149a2924882b68c2c113c95b3e186828cad9b136c28247f990021fe2b65c0f7242d5b2633f868118855b1e368822ead8b03fc2574eb5809a3ad2b61c68d2d8317bc33a56bf84d24f22b5ed0f32bc551267e483f3055e5122adfd5bf00715aee2c28f9d0afd5ad6363865320e65ad2b5cc2bd2061464e0109192ad6b0c941c38298ac8709a4a5f560b8d1e1852a3fc4f52c854e4e27a84ed24393be6102960a9d8b5774a3f4ccd9d8a4e4c6664ec59d8a0a9c1528ed49d8b3b141548ef899af0a8c66b569380ce03d418580c8ac7300dc017802900420f3ca8647c7ad260aa43e35187821e07bc8c35461809e58e2721c05f0a3d355ea3083c68f2b1b4437545e3ad6a390c6ab444585aa03bc00b80090f3a1d343ca809f193e09c42c8867f0bc6111498056b78236047c2c056b58382355aae1c6bd2b854ad6123838d25694bae27392eaad6703ac03f56b18db624c614389309b5b36b469751b5a36a1a8a6d6cdb5037236b26abcd57036e352a721c1bd1c852c06134826316015a4e0209692ad5f010403e56ad853e0a6c1c29072ad5700c422d56a9807a027ab53c117029548a680a9228ad4b045c0cb42c38d420b0c33a56a3a29e039ab50c3d303c95a7e97682c8ad3b13b42bd9370ad3713b49b85699849e18d414d56978b4e0434b4ac56103591f1e3e38340ad270aa403d5691a9321612b47d1eb03115a362978544ad0b5a1487b568b885613842325689807a01f2b43c6830cfe2c92b42c6d10d9e2db2b41c7230aa2062c2ec81830a420e84b40c20926c159f600f967cacff08140d54d49811e02346a4427f8c1209fab3ec03508b544260f79109029159ee047830b059a1f12b3cd44b27691ffe3ff8754acef014c13e82772ceb1a3c309567387aa59c6346941caa0b1c7c2ee519f81f6467a74ed5051d3943ae2f390ea863f093c18f8298a1ff041c87f566f89d610d423c5397997e0cec9cb566d863a44bc7fb51c9890647226fec68b1bf959ae193829ea537165494d427f80c209fab34c4ed0981530634194c087bf3f2c28f422384460f7c20c566790a6226ab32c4bf0afd598e3e990e4acbb32fc86492ccacb70e841148418ac5f162c42555db8b2249f2aecc0612c015746388813b2ba156f62b58e4caaef188c7b75173861a45ca822c6d7208a4172a5dc1f90355427e0fe909e8eb7019c3ad53d18c7247ba9e1c03f022206dc07981972c5e01f29d7c1f70a5a57fa9cdc4e526f54cbe26d852f26f54886270842b08c53f1608881ed032d095e16482570ce53b962e081f126dd1026090936287ff10241ff871482a307dc0a84eb5884e11fc2244e1f993a48844414dfd8bd219d26f9c0f500fd321e367932093b309a49d7473d825a4a4a2e5c4550d1e4cba2a3c5cb0a8e1cf429d8065114a37cc43949b98bde494239ed65b0b95151e2e596650b9601942a3855f2bb11cbe84882928b97172c4dc872f0e7a4f824dcc5cb00ca004c397807500de14fc4be90651372161c2548455133a2704422c68524f9172e03280df01b616d42e588450b32151ca14807500e201bc00d8029095211544f7890104fa09a4772852f1bf9211639788448b971cbc2e58845990e272a2e5c06500e201bc2cc85470306083483289d90b0e172c4228df39fa6439a643c5470e7b4194aed472f8e7a576c2a3872f27ea272a4a2c6cb025a433a397c73d2bb6151c4a289d901be036c2da8c870a1201942c386d50a8e04b409d8df312760d5498c904f0f9619f47e988310e5e1c5c7e285df0d225972643c07500e2321c70f4df38a8e037c06d85b500ca05c41d093d11be63ad2643cf7b0a5e3db24a2c94500c91cf606f80db0b6a56f439e85470a1a16049258065128a598c2a3818d00ca04b40da858f190e14f44cb8455136627bc34294ba990f151c032812d28523dec22a8171136627bc75a868527a2413c9e183551275251629f93e08e7b151c2868065025a272c39e88c3128a55ec643473d8d9614342c0818d025a163cabb895d27361cf43c05577a78624b4abb8681133956f603285990a02) (q (ReplayFast.packedGroup 6 0xd3469a4079aeae11cc03c57b18c720a6a03ccd1b00f25ea2239d74b08e55ea668f889183fa34aa03ccc8300f203cc4488d392f72091c690804100f61cfc3b58d2b03d6080cbd492b302952246641889100825ec4690489180f203cc44890972ed334741018d2a88e75d840c297c32f7a01e407082992ed234bcbab8d1b1a5205fc699852f2ec2347c69a85c10bae2b7203cc4731a365d0403c447388e65f1c03c578d8eea202c233447381c20a6401b80792f1a11cc69b578d81c20a7cbc68d2f01c20a6401080cf00f2021c18f8d25011e07ac69c84e7062634dc23d97611a3e1294bd98d32af8f5f1c30e8d370c6a18e469c8d2f019e3ff4696837309ce109c23e84651a56201c101820b20464acc0a88d34af8f033c070829b053e008401b8373010e34dcbb08d1f094a3ff42398d331a5a34bcb989025265d01e60708079053e5f1669497c386fa34aa03cc0792f83346cbabc2071a5501e669b86351a7218e469784e719065d5c03c97bf9a6a5ef61058d2aaeaf320c06780e10532091c69082a91a4e0d3c6418d290552349c2008d2a80f334bc2998d390c3a07ac1b9814f0eea202cbda846900f2004400a873106265d5c69557bba04a053abdcc0e12f1a0a6abdbc4370a495ed6299846691230dcc18f8d250626023c0708299048e3484010829f03d6033c6948891010e5da40bf847b1a5e34cc27397b38a5e03ecb9548919906224469b84e70c7234babd8cd37190603cc070824726ea4ba4697861d0c6a34e42738de9255a34b2bd6c37305315e9e07b875a84a318e469b4143849e349404782471a42346cbd383250a6634d4105823b0c3a5eb412881431a61094614b824f04a20c94105914f0af639f2bd7c57725815eb66908d1b0a5e34cc2998d35047600bc01480e709da34c40a197abae96320a0a1c42b00da010489487331006050c39557a9af1a093c69282471a4200dc01780292e5a34bc299852f1a6a34cc27a91cf27f61df408557a7849e34941238d21006e00bc01483131a725e948e78d350a6634bc322972caf4b0c4c69c830b1a4e5e349fd57a3840e0562babd7571a495e8618f8d24af3f14bc0a48d3303de05f468f579d848e4aaa8aac10922a95e6e7e586c6af33136421484b6af2b0ca473b84f30062039abc9c3191a4e1e861939764801f003400787a0a12b425403f53fbaf2603a40838c830212347c9fd8d2301a25e64697979505355e660848d1f020e320c0f7808f00ce03a424288790a665abc69a873f101e0c4c6959797a37a34e2bcac03701a611e2bc9c4d909b634c4b378d2ea7f7023c18882a527f622441b984dd09be34a46958d351a72456e200935c8f8f0c2c16687c722b60ac2bb7c5332edd5e460fb81f11a36347c0b1977719055e3ebaa8fc72f1b18d469b5199841619bc8cc578b9a5242b46904473893a18e492c8472af13007404c80cb1a6234dc043849d071a34babc3c06f020e039abc0c0772f02062abc2cd252f070b841a4578186fe34aabbfc1651a515df626d84d909be34bc698975d9a725d1cb3752a982da34a284cc43325510e36bbc80fb041a10ac03684d901220e3469396992efa204c86081eb03de07b468d8d1d09b212e42b094112e8a06ca1c6c0fb08561364037810724124b24bae8d35213207bc0f68d2b1a3634740b580951a66473c8e48d39103e2014232862324a60e346915099a4124b24083974d01f601b426c80910b92472440d8821101e1e44184909904315d7690492c901f613642e18505103e2014bae577daefa07bcba08d1aaefb5a64036809109b203ec407881b08562014232861d2e9603ec26c8d3323924b2435484a32e2e34e4bbdc0d101a61a8ab4cc30906160c341878d251a465a6469c575b861a136c03680fd09ea13bc69a8d3101225d6c68f81f121822014bae977989065d32baed2210a6614ac68d816b1a655d6e04884db00da5d7cbae8805218207dcbad5777aebe349c07e82a9008201fc39f88012ee634e427a84ef1a6a34c491085330a56346cbbac1671a655dce3548d26aee31004694576f82b2346abb6c4df1a715da6bb480212ed6021abb4c0d32ed25dae24e8d36aed300dc238576788e2034c0434411a20a104469457658d5234e2baed2212eb614bcbae576381ee01fabb0c1791a515d7e242848319065d760bd8d32aeb7058c68d5759870634a2babc31f2eab0df46945753892e5c5a651c08f19455d461b9974f9a4a493c68e574d9a665d2e0bf8d28ae9303f418a82a7090a4baa8fcc003001e47e2ba3c6331a6d5d161e781e8ae87059468f81ed24a63472ba0c1691a514a0e941961cae7f0ed41ea903c8c5718c4315573d892a39dab9dc3d5014e07a2b9cd51113da538a41bc52124ba20da682c47d090a341273dc5c90b7e39ba6d4c5c31cf5178e2f18da8ae6f03cc1085727879a5c9a69dcd3b05a20b3469f4d3b9a760b3c6fd5735815a0bf2b99c4cf098634c2b98c1ef0a5e053ab97c10f0e614bee07592faae5b13cc23c572ba16a4f54b94c01508c55c9e818820307815c96aa48278ae47096c702530f8bde50ea2d9c5b3261e039ab90c12703555c7e5408abcae3b1a2416e55318daa54c2b8dc48508fa3422b8cc1072e2f015404343c98132025c04a83c90d8a161247dd6ef11f55c5604980952d415c4e2a6928aae231b2c83e49a9ae22) (ReplayFast.packedGroup 6 0x1a49fd87590ef2043403c83ef0cde0eac0cc503d805a009c01a801f26ba0fbc1fe9503207a0f1a9fdc8951a560dcc9bd92c11a7206341288d2f006a007c013802d00f21384698866f1cfb0fbca818e7c912b225469353d1a37a34d244ad757112a094426d8d2ea6f74fec960d77307265dcc6948d2b258201e4b2a52c184a234bc27386471a3607cc04680b9021a0dcc2398730a36700cc6958325227f5d5414c48958c8e346c04681f3111b043405c87308c8b15849604251a6f6320c44a861d0c8a0dcc3238d1b017200d4013802d04a2348c6958d29227e02dc0fb81ef03e634d468f8d1d09e2100c92792e11a4a349c12082a7051a428c39f888ca27f19141288d231a5234ac9bd8c832366225430e8373017201e49e8913f1a4e595620083eca27f4dec64191b3112a187405c80352eae0a9cbb284f308e211ec8fc913ea7a30c6c1908d271a4a5d5c1538ca284a3094444a537baed600d400f9766a367225426f909fae8e34e244ac035112a11e27d0c6a92f2d35b61de8d24912b191c68d80b9021a135c27884eb1a6a34c40fb809108e642d423986471a3601a426b84f11a6a07dc05c84eb1a620244407873f006a14b423a8d330926126c69692171905191632284f11a6a191c68d84d703ee11cc08680b909d634c404887308c8b00d4238909f20461d147d08c831ada348c3228d272eae485c69693d11a6d19160198895063219126b6cfa11906427c81187450ee6424423d80b91ada46cc69380bb11293e8684f8775104611ecbb084970936347c6968d330b923e849bd8d27112a2204bb651b39a6e12548d9549fa93e01fa6b6c2a71ada527e003828aa13f191c68d909f018a07cc68e812702522254693803508f218ecbb2509f8c8e346c0868148912b0e4c3238d1b0172043401a8027005a01e4073978701d204246418d1f03de05243989023011a000c3a28d1d00fa049c094847b112a34da322c4df1a72191414d46478c8e427c9fdcd3925930ca4695509f8c8e3ebe35483931a4d2236040847b08e12056698861d2cdd191e016802700f2191c0738d2b102a34e43548d271a520dfc200958a902b191c69b8125024618ac351464788e634ac3238d2906fe5d0a323c4d701a634ac3238d2300d6048468e808d01721d8440a888d1a721aa46939771069d223626b84f309ea13bc6978d351a6215ac4464647aeb23eba31fc63f0c8e1b1a05cc0b9061200cc14c8d2b2eaa02e27d7c033053106660cc8d308eff1214bbc8c828c8718f432140b99a460c446928d2b1f5e0ef405c83151a7201e43bf8d35207b466428a85b68eff348c1888d25062a34e43378d311a563ebc1de8d1d07560c346938079005a0c2405c97871906009c9708d1f018e043401a856b03321dec3bf8743102a12e4004842b1a5e536c23d97689f5f348c1868d2700f200b418480b91a56009c07383111a4a00cc81e834524e102e669183111a4a0c346938d2b062a34e405c8309021a01e427a8d3525920fbc84f83eb06e60d8468f83f1080219b42e18faf0722442468d52c9862a34e42778d3109e634bc21584f51a6a0c446928d2b018e04341d583bd1a3a15ac0cc877f102a12e289cc1f703e2346cbbf8d1ea17f00dc23c966f08ea34c42788d3509ae34dc24c849d092a34cc6418d2d259216fc21497c1111d37ce1af949f296135b61538df289571a4c2e1820d0b2634bc26d8d37094a34cc2eb852b0d3226fc85f4063813201e427680632f0e0e4e18d8d2a80c7026427696551a7234bc6968079190612acbae861d0c46348c9788319227235b4690806325e6469c14d8d25006600dc9fd97af0726346abaec4db08e637a2b2acd2f1a5a01e4276831d2f0e320c26d84732caa5e529bdc80b1a5a11ecbae8d2f09b6109c9bd86a908ca14ac69c861d1a6a5e568de8d2aaebb1aa4bae56978c6659ba7d0c4731a625ccc26c8504910313cc03c831d2f0e00744408d368eaf5d8468f806f00f234ac3ab8d27020e5e5469b47578a5a01ac04881f109ba17242398079061a1d5c3b08fa1216a06d43f496971a395da6079807ca17f11cc03697612412347c69681f108fa42faba5c31305654f569ea8462a56746bc69b89798046220469396992ec2347c07c84351a6202442168d2d086e00d403c973309b25d2c69985c9091214144bc881d103620444078ea103de07b469585611a3634748dc81592886580a1a6c07906120c3cbc38d2680f30d34641807908f6033c694817f1a665c5c2448d2c869b01e41a68d2f01c6123c24597b91a6501e603c84dd2f7d46ce90b8d2c9123126c809407983d6224468f8d2b040e080c1058d1b256634d42e180791a6614b4bde814a80f35eac03c808d2ed101e669b88911a3e11cc1a68d2f00f2348c07197c31a7218cc8f78d2d2f8e0c446958d25041619bc69a92172e66170c8d957c781c60d3469797c31a7218cc8f78d2d08e601e4691806b03d643043a19216af8711cc1a68d2f00f2348c03581eb01c60c548608743242e34b48cec42d233911ce07b80fb08e55f066dd881caf5347bc69b434d869a5f028e3c47d238d0d361a685332f7d0d364488d1f09b603ec43c8c832e9a5ea429784830b920d34bdec775105e15121a6c34d1a555ee69168d2caf6719bc698575781f203d4239cd1f2ec2320a1a6c1eb040e080c1058d1b2566))))) (q (q (q (ReplayFast.packedGroup 6 0x34b43a2921684a34aa414282511a4d0a160318c83001e01e40ac80b902125e02128c06301720cacbbf810a817302e46978251050a13c489c8d34850b094405c8d2f00ea0e4c1428d1b03e607dc6958d1d1a6a02548e79764850b0ac405c8d2f07260a14691830d00c6320c153800f00f205641b986470e7e428c1458291000e1874b3791831a621d7c6964647817234bc0318c8307260a1469182a72eae191c0408d2d08f64652128c2b1017234bc1c982851a460c340318c83054e5d5c1288d2d0086122c3ad91f901222052128c2b1017234bc1c982851a460c340318c83054e5d5c033842d04a243040488d310e5218748fc87a188f6404a394c0b91a5e024469884eb2f51094605c8d2f04a211c405c8d2f072613ccbb2425180c6320c1c982851a4611ec12846478086122cbb142b783de347a158c4dd1a6a34ac05c8d2f00ea137c26c8d391a6202648e740b988ba0e4c1428d23061a018c64182a72eae01e4ba480b9090a136c69c87290c3a0adc69280970646039c0388d1b0c8e228415846478f4234aa15bc2851a46018c6418393054e0c3426d9757090a1ca430e97491a72117405c82411a560ca432387a11a3647ac04a80991a3a34c421582510f66204c15b819109711e860fb93d08c8f0a14691808f09b6018c641848507260c3415397570563019c846428587261e8469b8393050a18d4bb24285850a34bc1c9832b00f25dcc14d82b126a90a1631c82848727349c3238393069d1e6618f908506091dfe24297628ebf122cb9984292ec61d5e67b873e8c8f5dc46954271854a08f4020976304e21e643a344ab8d2249e2147c28f00824252239d0730535018e0318d36871b0c3c8604063ae82346c2558d3900c634bc24e86331cee247401b89791a62594469a8d230eae5d32031c0631a4e5a64ba08d1b2ec2347c239974d0023136c0f784830a5e0e34008972a8957018cbb9438d8906191a1a6c49d0c72496423b4063aec2347cbc4834d1a72018c694434daec2347c03c88810ebe34bc1c68d3080c75d8468f9789069a4824bb08d1f093a34bc255838d1a6a018c698434da41234b4ba08d1b02fe34cc1a6852f0a5a34bc9598d34869b34cc24497611a3e172426f84732e82346c0f78c250bae4acc697838d084e4f5469884ed06991d7e277831d2f0d191e0f7852f27a9104626d847d22e102e66978d2301723484208976481730c34036847309ae034c00780790d5234e427784f51a6234d4048842b0efe02e43af880f2182424439f88051a6e118cbb7852b06e634cca4f9201190502e60f881f71a3e346cbb080b919064884405874901011046186832b09de34c427a8d350efe024423984d72eb6320c02097770eb607c468f42b1865634e42778d3109ea34d4048806d08e6135c123824f1a42349418597910ebe1edc94242859a6e42fcbd84281850213c46938479006e5754bb24281af8a469a128c2a72eae452a0ccc5e90c310546216973c817314acbba402d863244fa013d2e524865cfc3468306801f00d41288d2f0332347400784d709ca138469a81511a61003e00780b91a3d003e1288d2f2366348cbaf802d004e0a1469c800f1a6a51fc69382812ec2320c8b9861d2f290a061428d392366348c0078d35004e00b405c8d1f2ec251fc64182a71a4d02e61428d39207a11cc14086471a3602e408681ef21690a160078d35050a11cc14082511a5e191c68d80b9021a00b403c86a91a4e0ac468f81ef10f2320cbc384ed1a62024485a42b1850a1aa42088d26850b4b247d78d38850311cc1288d2f0c8e346c2978d332366348c0078d3503323474086828103de051c68f97610b9e4fec641937b1a7234c4311842b10e2201c811979f1a510a06695828106360ca4bb28d26850359543238d1b2366348c4468d2906e634ac1288d2f0a5e34cc0078d350332347403480b900f21d6486296a305020a143e28d270802493c1f28d2507560ac416583488f8b0a9c73e4281a366348c0cc8d1d0c8e346c03480b90066328c1408d25047a0ef4921924f1a424b5416583f10f8a349ab51c61d0c465e5a446c88d0c8e346c05c810d0e6259560078d3503323474013802d00f2024469884ed0af65a8a446c00f1a6a066468e807901ca22340488d312be315ec2db488d8c8e223468d53fb89ea1df29bdc4ed2db9436627681518af61302007c033001e348c69583252f5a003c6918d2b064a191c68d81f704a234bc29981991a3a04a409380b9021a00cc0a88775101611cc86c808f012200446928d3108d218741508671071e1b1a960c61d0535456ebc98298801f003c9608d2a801f0944697915b1a72188c3238d1b03ee14cc05c810d08e6003c86c52c1a582349c1c9807906e65954694515b8c8e346c0fb82511a5e14cc05c810d08e6456a960c6471a3607dc1288d2f0a6602e408697570d5234e48add0b5207b023c04897b31a49225627295f0833322540cc4e7d82fe320a44ad2c11a72191c68d81f3011a094469780b9021a11cc26d8d292be21cc469a837322b634aa0ccd2c11a72191c68d81f3011a094469780690172349cbab93fb0ec2202c0cc84ef09ea34c469a842b0a661dfc2314199912a34ac1b9937b031a00d400f8027005a01e473e86471a3601e40c692c11a72349c9bd889506e634ac694903d1a6a5d5c0f980b9011a) (q (ReplayFast.packedGroup 6 0x68c1f74dd3a37a01d4039820b065213d42db81a307de1b8c8da4db18652082c0f284f507d6068c2db487989b621e26b6c1ef042507960f296a1277934e6105832909ea473c95b80952d42474a69bc3572b2d34d631a966a9a6706ac0d882050afd34c66a18e2c9a5f026c69d8df905aa382221cc43908e102c608080b0818b1c8c92340bb8a8a20a441588010f1e118c06280bb042534b627285c10a56118cb6b85449a57138c95d4d2983ca015c0f14d2780ba01640f34d258196035411c4d23879a0b04b78802b28793486346942c9a3f046c0d64d1d823607e40d64d1b8202343602b80ac995732ac3294cbb989e1a245a34cb9a95619e22d5c5ab2bd932de65b8cb919760a947394cb985520a8c65c4cb79cd232dc1538e6690c71a0c3498863237d33de34682c1079a0c12651c84f0f9a4d342fe4c83990639c42e18eea9907320c1528e790b863c52641ccc10b8634624bcc6eb0676443a450c55f0dc21c1a44ec5910e1922361ea81e29103164494848158cfe590a3e4d5570d591f1eaa386ac8f8b2d342808b348f6f026427692da8f471c3c389841a8f3f1a0433f8c4a8ebf0f2c20e47298d7a1b141cc4647abaa19d21c7cd0509163432145c07305150d063478618828b1af4abd86bd0d7e0d040a28647071e1ca41408c4928be31bc345965309fe30b23adc6911bf90e3e32386bd0d7e0514140838f16821ca6abd88930ddd0e3e35e81452af60e3a323c6bd0d921ca432388728e5355ec374464786820d5435e86c92af61ca432393268e530d54abd93228c8f1b243ea83771fa641b40fb81b50c8d05161a086c90d7a05145e387292af61d1e98686ee8e5306d492e835b0a764f846d8932103ee191e025810f231d05160a286bd291618fe5d884ff177905161a081b50d7a0d6c92e853b0dde36c49f08875028e05142ce87cd0fbe321cb0e90e5032e012c6e94421aaf64f82209d0172991100e19f938085030f3c14043939f9243841598421032d0d0635e948b06810e3e4dc869121050e3634696c305fe1a4499c43418dc60b82171c25b23010b865b882b789fe2dea146c46d087d0a0693995951df2542a128c691096649e2127c20b0b69050e34682c10cf102e636186bb072d01e619492de80c703e41c6403b81f647b2016c05b2c01009e35184ef0cf1003e08182e525ad003600783730502348c1288d1b001a02e401390851a425e94bd0402780c6050c03c400f80c6050c05c810b0502348c00682511a3602e4695800f1a4a5e9469082470059003e69582811a46009c1288d1b00c6320c0a180b901d2003c12782851a3a425c01d80411a420b8413b4285a5ca5cec92142819a52094468d80631906050c05c80e905023484020800d1a560c34693840106223494013800f06920b8c69b828506e6425c68e81e925c90a161d486ff03050a060068d2b061a349c20083112f09009e00680631906009c691830d06220a946938d2b1a4a348469484012f05009e695800d018e009a0a1c00d017204246938d2b061634941878d39061a5e3c6914079821602e2006d77d1a560a14691800d004f5d541288d1b017203a4068806319060a6414f90871a420aa46938d37021218e468f8d2f028621e2006c2511a360a3415b828d0eb61cfc40087af04a2346c0f98d1d1a560a14691800d0c8e349c0078079070e0e3c1408d2f068234849428d25049e009a1a0c0b901a20334065800f048e0a2c69692c108210a0605c82511a3607dc69a81f31a3a0a04908863e80f302e4146875b0e7e1ebc1288d1b03e6347469582851a4600343238d2701d203440318c83001e01e41c98d2506825e2a1c9d2e5045a493a1a0c23f0f8d0a3669582851a4600341288d1b017203a40318c8300ce42bc00280410e6234841b98392801b094468d80b901d203440318c83001e01e4047808d017e000c0068d251a3a01ec12783bd25ca1cfc921876b0d1a0524b9d83ff23510a161428d2b04a2346c05c80e900c6320c03387291a4e104c1f8828d0e7e1d143a384030f221f2468f834103de5cdc10c8683101e163c046889c851b0a1405c80e900c6320c03d875b00060a32201c4031a51104e3948d27050a34ac1288d1b017203440318c8300f2104c14681f303ee347469a875b0e7e428c3af8d2f2e9234e49ae837307d6423c6b6475f84a2346c0fb8d351a561aa484f8fa08eb702e41288d1b03de347c0fb8d3501d2018c6419217010234b4baf848f1a5e2064699428d8e52349c14282511a3602e407480d300c6320c033880f218242bc6ee873f0f3e001c040828d08f6118430e84771a5d104e1288d1b017203a40318c83011e023405f8d251a3a104c3d14729850a34ac1288d1b017203a40318c830212347c0f787a31a520dcc2008647011e0234ba7464784a2346c05c81091a3e07bc07480d300c6320c033880f215e1cfc02180812322191c69642859a56094468d80b901d2034c0318c8300ce0a9c1528d271a6e348469481090802347c0f78285101e430439f8805242e1ca46968009000a1cc41438871233a34ba142c2511a3602e40848d1f03de023c046975105091ca605c80e901a6018c641921700fa34b42478647890a34cc9168d2e8727091c8ad42b181a20a62148c5cf26f50a2e1239098850b02e41288d1b01d2018c641808f001a34940a48fd52046) (ReplayFast.packedGroup 6 0xc2c86056018e1e56228a1d35522864882879d0f3055957b61608dfcab77510465f4f9da0523e74290559f8a5614b47125579aaf231643448b50aaf31a1c3428b3494f3567c1ea8a6314f20f3451e83570d0256ec52b854d2496149cabc8a72ab770f5427f8a62ab3f0f5453183cd147a110450786812b2e29ec22a84ff14ad565e1348d36ab2b1a0444255658872194a53cc3d514c6140453c4259857e17dc12c54238bc2461273bce7707e9478e8f196b0a09341242b85051a632414487047dd8fba4382907d4230cfe14ec9075557885a147aaa5c105229948063429200803b0074b5555478cae4f4aa96cedb1e620a8c782550ba36e50d46fe54f987ea43ee87d90eea99b19fc3408bbea96319fc71654ab8d424872a4fc6e70751525e4d28bd4a197221486590d30d660ebaa34cbbd0b1e28c2a2fcbd90b1e28f2a2ec0ed01453c563618f14a8b33ca43548f5ea87b19fc56a5421841e5612150cfc705420c9c6fe437986f20f9aa00c1b707e9048e09197a28a6f142429b4b398aaa404c23884f124d20394a6d85570aa214ec36186bf0d8a1174a0086730d1a19ec93c867d2d3e0d7459c94b528423ef461b5421a87a14245c49420a87b140c6154b39a87a2ce42818b1f184e517c5b64b3996722e0ca2f8c62a87b1b3c28486e910e6209429bc59d0a6d50862ca954aa8031554238901309e249a42a89421280230b2a10c55508e2404c27892690aa24fb2a00d2692b3d4fee572859915b54fb628184ff18914f7e09a813d00713b160aa8ec4a49f07b492753d58d0654ba9e1c1ed27854f4627297b4802303ec00853bd83de053a9ddc6d528d1335e1548cd6a737023cb495395846e5a0a9c0c3d327d94d5627093baa69b130cbcc51718aaa45c28e3c72328b1253e390894e91430e94450513b89b6471a161c093227509fe2f982c2849b093413f533981d65a22991c03d2d654c86295939a9f8b06dc7e242238742088a012c0310049346e0ee8d1a9a3b074c68e51e18d1647826a4c08b1a9106ce10081b2a5bf01bcb2552db89da5832964c3cf2c41189e3678626a58b1b7c9ef52c18aa2593a95dc13b2b7526663438998a5671a1ca004025803a0092954c35f29614a4621697b6a517308c2cc8c2c92ff19cc33c84f312fd4966080922a99b7040466d506180ba4182927c0ed2df5490e0f996a6a42f0b3cb54512b80b610bc22d4f99877a033c06896032842046cb9d4d0584064ada681c6bd22550e3e1c784831a090e3e1c78489091e340a1c7c38f1f3148462a7871f0ba90c96192829ea41f21bc425884310ea1bac35786b30bf6413c220812d0a454806435923b10a21abc9a551f98aaa4a2a8e0c557238255721f4c55707d147b62208caea3bb43848e9c18d24c946fe2cc90ca908f211c45251b58dbe50349c393d3064e4aba8d9c4b1230612ba8d4c0cf0b6946764058410a3231434aae518f8a1a522a8b9c20f2e1945c609e84570a45456e14b8258a297153c8315147845644fa4a5c69312964e7289fc54f2a0944e636a83f3272a1c6a891c54f0a41443e2a78fd1217f4d848e28520a1671c8c2ee509f88a2147a84ec13b0315425e2a8925ca12b162c0c7856ea11b4b143755087825a5592841c5510bad3f863fa83f29f271a9c1f9494f8dbe253a64fc68310d51e762a794988e571964a6644698caa1c0a16bc68305ad06ae362835d06be06acb1a4445934a1104a2e88751dce21ca144c0eb007a01ec39f876b1002022c03381f709ca0edc29990af002a053c1448468825f0a8c11e806b008e022c3ce84450e9a1cac84e8c9f06b21644340812f209d39ce04e85911fc20b7a431c33710c539c61e781a32a31399e2f0939d2cce373269ec6790ce634ee19186a28f63023c3d84d2f9a5e34ec69e4931825a399c57c8e711f2624c458690e90f961f5454196b1164e39cc4cac269202d24c62ab89950d921b7c5938a8321d242cc4984f939f262c7a7eac33b23413e4e7388e67025a2be4a7b86dd21d21f2c3ea835506ee3f4c1d5905d21ce0f9c2968b230aba3e4a738cb0515063f543e687ed1ce240f682d8b0c9ce339c48c08b2504d20e9c76f4e719faa1f444218e710caa39ccb4382690c0640f47045073858e096281ec441163a16342c48b231642153c925501786764e2a738c65f0bf21a2ca618e7116193f56733949715f1399e7338b0d1f5f1b8499949c7a636271a733cfd11646155c09d8a150b1e3ebc541833b1cce1a0458e4faf874a0fc454183492a593e862c78a149e2b0e641cd832508e53bae19d91469cfb182c32f484da7ba213273cc59324c939de82c83749ce7195432c8b249ce339c45928655272e2c9a738c65b0cb24e5c5a74e6790961724a6241998d160662716c2691c11112602484490ffe0282704c86f0e1a210c3e985fc9bf31a1c136884f0f9a17f6b6c85fc9b5f177c3578daf0ce937761348a869b6343d437793e110fe16f48914d39ac862a9238ec53f11490fbe0f481e1079e58a20f2c3290416079427a8ddd07de34e4194820b03ca36c41e984f50d22164c1ec9029049e1c8c8de87150dc619f490786c706f2108c19586ad10be3f4c38e4dd3827e1474a7c43ef841613d42da91bd1b621c8c194820b03ca0f4c06694090d1a4774194820b03ca374c27a85b704160ca42bc81a30c560de41f74ddd8b6e))) (q (ReplayFast.packedGroup 6 0xac41b980c71ffe0344974972b2f3a1d540f780690116137c407874b05d61aa46e242eb80a6350c12382b1010e0344974972b2f3a05cc86e82cb24063d820a7c2eb029e05cc0ba8f6a829f0bac6a19353029e36540bf8d84829f0bac0a780c700a6350c04380d125d201bc065824705625cac31786e306e603a4aa5808b0ff236d4757810f09be1cc40fb8e9b070e3aaa3fcc2eb029e01a40298d4326a6091c158808701a24ba4b95979d018e0dcc07481ef0eaa37846eb84df099e0124b6b879a8eab07bc045810f1c3e1cc426f8f9e85d7014c6a182470562021c06892e92e565e740a780c700a6350c04380d125d2091c158861d01d23ffcaa5935305d61d543fc8411100e408c698817302ea361a698c373001a220c3548d5e8ff31d546a193531b2205fc6c14755848e350c02982b12a96021c07480d125d21874063814f09b601bc065972b0c5e1b8c1b9808b08761d540ba817f0ff236cc087873103ee3a647528387870e5d048a747f989b607bc398810f1b951d5626d83731d4607bc398810f1bb205cc7b1443b88220e2c40185f90e9a4544165920285d7014c17581751e9e3a1c6bd8f4503de022c23e90bc85d70dcc13e85f905d600346aa8d771aea220a175c4db01160e2c7418dc303de5cba0a7c0531a86021c06892e9048e0ac4b95861d1ffe552c9a9814f05d610ec6f58d3f1c2605d413e8da50c1e070470691ab244e104221dc0531a86021c06892e9048e0ac4b95814f05d618749a9827d0bf2183c3548d471c5e0e2e267804908fa109c20887f908950bae6a18fff02d205acac7414f871638c40bf8e1a818f014c6a1824705620dcc7ff954b26a6031c86e82cb029e0bac3aa838ba56a05ac7c542eb85d60c3c6cc8fad1d5e488c0ba8de085d73d1c7428d7902ea5cda0a7cd431ffe031c78b8053010e0344974806f0196091c158972b0c5e437417586e301a6033caa5825b0a760e2c8a98655029e19cc21d979b2bba12fc2db85d71a620c3c79c4d31adf63ec23aace35061e383a1c5c53b1a863ffc0638f1700a6021c06892e900de032c12382b12e5618bc86e82eb0dc619cc21d979b0716389221dc24700a6350c158808701a24ba4371954b256a42b41c3843b0309053e065835d2f35031e86e80c300a6350c04380d125d2091c158972b0c3a0dccaa587551a62031c0a78eb902ea09f46db860f021e3a9c6ba8148829f350c9a98053010e091c15882cb01a24ba430e814f02e605d47bf414f86e609f4307814f2446220c6c98d75a33a1dd20a7c00d1bb65a4c20840c7818e030c1b9852f029e1dd4405848308cd34c63aa80531a86021c06892e9048e0ac4061861d06e634c429784832db934c63aa80531a86091c15882cb06e63ffcaa593531a62014c6a180870196091c03780d125d20ac4b95862f0dc638aa698c30f1aea3a0479e922302ea37023aacd431ffe1d541878d311c164ad40b58f3c9c17014c6a1808701a24ba403780cb048e0ac4b95862f0dc63ffc7058e2b9f965ad2698c755061e014c6a1808701a24ba412382b12e563c9c17582cb0c5e1b8c7ff954b0a7634c470590ad070e061421d86729a630c3c0618d431ffe552c9a992b502ba35d47408dc10b9201140e0920a8eab350c7ff87551c2e05a479b47558596031cba78755256a05a47af47559f2a014c6a1808701a24ba4065824705625cac31786e30c3a03a4aa593531a8e38ac24190ad070e5ad40c295bf087610942188e371a621d5490d8e2eae9f05ac0bf8e229f2b38ec95a8f949e4f014c6a1808701a25b0c9744f179e4e3d2c1898f169e4f0c2c1878f26ae9b14bcb6ed6dd029d4f460fb85332f764f426a8c08b0122354285cc08d217110ee04c86c7087656fa2bbc57709da57f27cfcf9f099e3662ba4cea7099e357aba3c4e708cd5d0e1e683c0adf714b42df8c6727922f1a881c4d90992141488180a2acef153429356319f9614929d2cf3d0a5e3ce285ec4272179225604688949be337c4299852d1f1537c67c6852f1f21350eb7d82471a8637c46a2824700a601bc8c6829b02aa09f406b926b2ced37c66a196fb048e37c48c695f52c6205cc9d256319a8637c48c682472bea5bec9d2817f2cee1b0429153a5ac6259da6f8cd431be142f603684e72179350e12380531a864e9412395d525e637f432e537980de05740aa93790071350e0298d42ae831b1c852c51521495cfe115888ca14b144c01c4df1adf6091c6a2c05304fa179cb3b4d43848e4292698cd431a62133c6a247558e9e1d54402882308ca141471885c91be15cf60f78148ae6f488c6e2573383fa08e2b95c247216e09f2b91ca9106722b0295ec045037a4af2b7dc053048e115413e56dd89ce5e32b6bc2cb21b95ace029827cad63005422656ab8bba07fc2ea56a98bd252ac69e56a7828613bc92856a380b209f2b50c32b2e45520e2c69482a353090418882b29c8b034c8d44def8d1a17dc15f86749bcf379c0f981ef1c89379e6f381ed1bdd5a661e682c1226d04ae28a812aad27489c9014e07812e381a86fc08d21bd5a0e10183bb2e41599e07592eaa61b4c34374565587960f026fac1f103ee37d2b28c5bf2a1d0ac61588086ab7f01bc02895beac9f30742c88a52ac9704cc0f055779f0a55dc784563582de05ec832562181b212f42c18585239e1b0433d560d811e) (q (ReplayFast.packedGroup 6 0x12b6009892706aa239400d802904b609f4a2b89e30f96264c3ea91a481b7004c4be81cb0dfe004c472833d01ba033403a807300e20d3c19d938b04d226344f185a51325019603281cb01b612b2032d38300c9037e6f88e2880cb019406f84ad80ea01bc2aa84ac81bf01940e580db8cb60ea2032c1cb293e01bc2aa807500ca1104254406581be228c06d806f00e215540c1812d11560374066834f00ca21f2455c8cd13560d5445e85af8b22413a032c0db1146037c0e58555075216bc03288d12a9e22aa032c33d041e5414032487d80e601bc65b88ab120223a447c85af0b22502c47e40db839621f445181cb02e2036c06682392e2622e446889af13d623f42c894b09173228c0e5817101b6033411c820d2e2659dc22088b90fda213c45e93cb119a26ac2c8884a917b19fc34089aa91730fd419e48a380e201bc2aa813b030608ac2a343ef8aaa0fbc92e487d875216be32c939e8b4b0a1c7008ef50a5e3bda06fc0df0752072a06fc5472b0624e446e892d0ab60374066834f1246037c06e807500e21a4c35188b887f3527c0e5c5a50396036c066807100de15541fc8189027608e22d2c33d039601cc038806f0ab60624106822b0b4a16bc681851f11860fd422a899d0fea27042c886ed8d0a1c322d7c5a500de01c40e5855b03120fe4106812d067a503c49645a58b4a1b3c03780710396156c0c4820d045e0cf22d2c1cb0b4a01c4037855507f20624096820d1396169419e85af2aaa24ec3768950909307c410948478b9e4902376c07300e2518cadd89f48b5f037406d837307da23ca0e8c54d0a8d072e19e81cb0b4a50a40e880650b5e004c03a807100de062409d853b117a25f42c7820f108e37b42998e8e83a301c403785510311072e10681cb08821694a1480131146249c4ac83f90a761544376806512fa074443e850d10924a6c4c148a38396110403980711a064e8c0e8c0db019a228a0e5c33d0b4a25741069429002625f40e583f90a76497a0e5c20d00260cf4096813b117a25ec1fa85910fda1e0c3e681d1039643a41b6809d031a24fc1a9928112192576038806f0b5e06242a8851d02760194746820f1179256609685a52852255636890ce91e701c44b48e190a5e3d62451d4b30471169603980710b4a340c92294752b6d169645188f30b4a0cf4009898d0cfe2554a0c889b0e7256cc356495580ea01cc3488693261e264a451c0dd01b60fb419e80df019a278c1a786a30026228a479c5a528a1238636f87048b4b0cf42d2865901ba036c1f680df0d4603341a7847b114522e670b8f4b0a5e3d3a451c07500e601bc7948f5f1eaa33bc77e833b06660cfc97545a581ba036c1f68f5c867b255419e80dd019a01cc037801b005216944ba88a30cb623841a7827d198d228e80385468b4b1694b2b89708b4b169419e80dd019a01cc03788e1069e572a2d2c0dd019a006c014865711c20d3c13e833d00e601bc663433d8a8e25744aa855b117223cc4ba80df01ba01d40388959067a187434986a31f5a14cc71d433d8b4616943658971067a1a446c9433d80ea01c419e8e390a663eaa19ec9710dd221ec39c8955114601d4039806f0cae25bc47096e5067a12a422092cb192633561548cd49b27164c06e80db00ea01cc03885ef0ca61b8c1f689639be2389a4acc8b911e625d436586e910e63f4c4ac48f392aa037c06e807500e2560c2ac89710d461b4c349895d1f5a38ec2998d951f7122e64aa80df01ba01d4038895d117225d4ac18d9912e21a8c295852d11e522e629d895d11721b5437588731fa625642ce8963280a4cf24acc6e700ea01cc9df939d0d2225c42f793ef0ca522e629d8d931172255406f80db0b2616dc6cc89750a1a492c22a895912de16449074d9992ba255406f80dd2b0625c435186930daa01d40388d951f6614bc71e4d958cb625bc4a588e09b2714ec038806f0456364609d81829b0708b4ada4d798d8a42946bbc2c7078d35d602f95369abb0b0494083c50d860d7410590bb24a1351e2868fcc9a8b484c90a92529a871b1c1df969e9a231b0c35f86c50c9e4db4b8243f980de0fe2191c6730cf20c8cb4f47538ea65c6c6884d3f8a0614045d54d319d8e1bfc76847f9a02649e23aac65b08aa154c950870087d31b841f44731820a05ecb8b85268c7b1af42a990788c5f17b4123861488771324436438780a2021a1a6c09527890bae6c481c11d2d0ac62e48eba829f404c90e40c780a6091c6a1808701a2034c97480c7069a46546a240c780de014c1238d430562021c06580d125d21b8c063863d0c6a351413e86112f3658dcaee40c7848e014c6a182b1010e0344974861d01d2034c0678fff2a964d4cb9580c72f3a053c31782eb070e1cc421d86a91c1910ee21d86a91a7d1cc66a3843b1c5d0e1e26d848306e6004429793d108ce201440f83870a0a1cc4ba443878a7616e41c38d5d08763aca398c6a90a0a3a0c2678d54870f14ec9db42eb9a864d4c7ff82eb1b321aa46bc42eb80a6350c04380d125d2091c158972b029e18bc17583871c6918be29d80531a86091c15880872f3a032c9bc438785d6350c7ff86a91c1e4ad479c42eb9a863ffcaa582eb1d5e1aa474242eb80a6350c9a982470562021c06892e92e565e74063837301d21d541758de102e63dc2175cd4326a6014c04380e9048e) (ReplayFast.packedGroup 6 0x70c1b64dc59fa6434c82e859323b934e61888c3b0cfe2ddc36b8d391862586c6158c37237e16346104d39862230ec33f8c2b2b7230825d8c5971e251f76b8687dd0b26474a46ec5511c0d0dd628691c70aa23e74b484311862223745d88d3921de21d43ef90e10f9a0d6c33f837524fa06fc1b64d3991ba2ec46f3906b1bae0e4c6e54bb196e640849fa818d1cf2386a46ecbb316aa1b441aa8de7280637146e98393825a4cf2188c1b5062223745d88e2706eb0d6c36890ef1fae4fd443a88730d321f7c3ea8fc921c20ddc1ba81f507252ec61e98b73204241ac0c6812d0452078a46ecbb30cfe34e22b2cbb10b1a2eaa188c1b511ba43bc43a88730fbe1f547158e130da20d6c87083ad06ee0dd418881f30727045c12093f521c219fc93e856529820e4a709d0ef10ea1f7c70994c120d658741068af9025a06344464e2ba1de21cc3ea8fd312822d545cf867f1fae1b44a5f951327ea32fcb6394730d2e549a714c597186538960c7858b1c4936be1578dae9c4f5afc54b4e25910a434c8704e1f846242ca70dd437185d384e5bb94f916bd382e34f86a101cd381e11581e903c64d4c0d981829be31a7c9b984eb24392396472921c9bdb0c0c80a96a29bd7163c87b44458bc21b342224de78cfe5a126f0c8f90a41376e2c58591183137662c48a4a9baf288c2c78b709ba728bc2c78bb09b97288c2c58b6e9b8b28bc2c58bae9b87370c2c8858f1835370e528858d1495370661d90d116e536de06890029b6b1a0433f8c1c9b6706f44444da78aa208e26d2c19b12dd366683285210a2257126bcc6a919f506be83285210a4e1444287845b1af2016c0d74d959b1200f407591009b2709b45414d799aea116a6aed4c1164534be15f867891bb2ecc61d8be911ba2dca682d15905fd335e19c908c996f1b04362956499131544ac448c391860fca4fac6cf21ed00160028d7893df0014b1849eb800a381a1a6c0050699278e00297409397001485249c5800a41824e0c00527bd26ce0029620935f0014762497f800a25fa0d5c005035526ae0028d04933b00146e947b7800a1eda4cbc0051d5100b6002802c9327001484c498d800a576203cc00500f1260e00296f692fb0014af3497b800a54224bac00524d516ce00285b287bf00141ef4971800a54324b7c0052c9125a6002947e92bb00149644959800a505a4a8c0052bd50f7600283dc927f0014ae3493b800a577249cc00526b124d60029502925b00147874929800a4d12493c0052281248e00292dc921b001495b4905800a4b82480c00524610886002822091fb00148e740e7800a039a01cc005007123e60028fca91e7083c90c48e9881a4942472d0130ca52376368835728064084a3996c7025a063419c820d111a2c9246bc2690bc20d54a3293fc91a317bcb1f48cd81c2033c1a5822291870cec56548bd8cfe492245cc3cd1ab922ce160949b0285211e33883c68eb711649ad8524816702cc99d80570a4916be059933b00b206622b6d6092231156e42390648a8f00148529665007113e61e7928e883b1b1c206c00522bd08de19c8a8284370cec3e442158d1a495a0e8c2af0eb506beb1281e881bb0ef40d7406582124eaa002c00500ca0e9c00288c30a8d033618a966680df04b4a014005800a01ba055c723046e1072037c90100de0744aeb406f80ca151c45c9357074204b44aa88dc80271a14b234005800a50a40029659000a1b3c2a3806500de22f49ca83a1025a004c867892680e7130c2b64005800a151a014c2871b4d006e3468674800b019400283a100ca1c8c00d83d12545006e06e80cd00e601bc00d8029069609dc66340058b5e001445980ab126a24ec2ad8269269102ae032807187a61c8c95340058b5e0014038893b00ca0f4439189290d02590c38a868f126901c610a88cc800b0374066807300de0d2c27c8cc700e601bc06e80cd069613e410d801b036a02ac2d780650e4616e423d807100521c549239409081a0ff41648cb71bce234403283f100e201bc6448d2f01e6442410c800521b5234603283a11209156e2ad80648437234410d455b8ab64d5a468c23700c9086e389867d01ba03341a585af00ca1c8c21182151276576c49442158742019205bc21b016e08522d7c55b00ca4d5c096813b12aa26cc46b83550d0216ba466c55b1171230e2ae88b8917b154445cc06500e201bc11b8188915755b47df487d854a380239bd03b0a9e22a20e5c11703950fe626d8462867b158426041cb8ac2065a03ac68f1fe1019643e83f900ea072c03283a513ea4e5c19e43f990fa01d419e83f906761cdc37586cf13890fe619e887d06760fe2451c55520f121f603a81cb00ca0e94480965711f9036e22a819880eb036c03286e300ea195c9c44075839601941d2833d00ea27bc47c833b28e61b3c4e04075867a01d419d8075067a09a42d2c3f30fda12b642787cd2db247d203ac1cb00ca0e9448086e300ea01cc2f78fd881b7072c03283a5002601d403988e501b609a44c684ad0dc6179cad244ad839601941d294290026239406d8661002609a44c68263121a1a3c12d833d00e601bc66b93d313260fe6366947281b70cf40e58065074a50a400988e50676036c1b587d310fe566437540db8d6651ca032c06500260fe44cb88e5124e0374066807300de036c256834f1999)))) (q (q (ReplayFast.packedGroup 6 0x162c52c52e9a5de453c2eb52e18b1a16242c88a6ca5bb088469452c9a59216442c48a18a593285c2c58b2ca4bf497c2c885891469497e5dd858b1461290692f8bf10b16290295ecbbf0b2228e290dc13b24352616385910d066a098c4c252b78b16162452e4997a51a265c4be52b5ac3a50048745297a49604b4220929728054a3e12d82dc944b3cf45128589144d28a6514858b171514d69478534a54f53f4a6a52a1812e024c97f529ba1c206fc4254c9b825a326a947c27513dd4a2e04b8093060949ce9a98cd0a4db096c868526b844e5cea92fc5910b12290a923c58d21ed49162a08b2a93534c244d44a7598de162c53a52378dce1982918d35324120c1a1bbc7251fe1051e0a38376a44f43840db96c6a3f347e4912c7111911486e11583d503d202a484b8551269d47e6115813b0aa247e40f1852724a61164a80961ea42f0abc7e4521584d2515a907c337162147762e39218a3a704fc09b8974a39f0a9c79451c98a062cba8dac50318a146962c69324a347070c65a5099a132296a8cec475086e147a709c5511c25360e1e88d82a33303c495e45378daa14da4a5c6d31295457e0759216a28303ec8a0487981e621e26e9d3091ba5037610180dc91670f344594d51811a3542091c3890245267628c899c997332e433a50af80ce42ba8acc58f246d06ae1b081aaa2a713d48cc49838126260a7f3c67f1fcd25ee32a91b4807707c401d428f854a0a3a41bd629106d0f261e4897aa2a31a34b76514189b64722884c68b2bbd0be634682f892e3541c4b850fd9eca11f47b74cb78d7a32da86ed4b92949436e11081e2a17b146c36350b38b0e163c5374fe186723f82856c54d1c3d429609d888ca13f1c3c38882fea13b068c930435185e20d4284ac5090b3a425279ccf391e4f164479350998b0e2972846ca0b0b222b5283dcb7d0b2228aa83cc6cf0da22e12830c18b02320622810c2032175401e47c90038aaa14842aa909f13813a16a178e849f974394a2b8b5a9f5b3eb42c7859116f53ee6a418ad30b1e280a7d8c05d00713eb6512858d14513eae5fa8591148d29de2c88a769f3f0f54af44f9d986a163460f4ea39d460bfa7cac1010605098637382609e9f04b48784e739ce6419279ec5910b162de279cca6f0b12297a793c58b18953c5e5ea858d177d3c4e36587189d4b18247524405a5e61012787c05900ba07a2762c5e7270e10b4a6e4eab88a63aaa75dc58d20f64eea599c6830d022cca527c133149d3ace3918fee9d5f23e4754440585360c6417f43fd87fa1012755c5e708b238d2754c9c121e1369e07184f50baa369c2ed4647a5e6191a753c45529e1055e0ab83949d4b145c3634ea3a89e0c0a74dc45912e93a6636195490c293a3606980e304711d1e377887f0fea21d43ef87472c2a0fca6e9c55520ca374c9254e8788a224fa29cc6850a7109ee01b802304f51ca61e9946e88e71ca42394e85a8da31ba12bc2570ced3a0e2a890fc9d0306040c285250aaa5c5a739c50d2d75390e360857e9c7b0f4c0f44e3b80b607a271bc50d0d8d38d647c897c9c63115c25880510a4d38be1f083e301cd17c62f985f09c5716d410285848be31b042f889c10a4138a628795569c4f0bfcb5183029c4b390c2904e1b8416039a709c22b2139381e2ce906c9bcf0d741ec941328a5376e362893b1bb3115c93643ef82760fba6ebc6891ce51d7e1ec875e9ba711444e04dcb86c258ea6e0d1a321c93576106818a9a731a04b234a4f834204aa50ac50d0a4a115c22889918bde25f248bc137007116862c3938488430f3448b426188425a1c2d08261132249f4a6088be932349f4a60898f1aba163458e498f8aa2387a4c2c1c505bd22fe50a859116391f566ed8dd9149d108621090ef10ea1684130867f10961a349a88dc288430c4413084210d1a0312210c3cb045204ecb8a924103c607a41ad819f015210849df45a196e60c4413090ef10ea1f342d095511649168687788750f9a2dcc1aa836b04b61b2ca01812d0b42294c5b98cf726a64e54619858f1b6a4c922d0c9910d1a0b04ace85a1187226e434f86a107ba039c0cd8cc28b4321cc7e9939d0b2648949688e29185d108634888e884c30c4469c8261084243bc43a87cd0cfe168451f9319264a04b42c7858b17ce4cf45f245a1a1de21fc3fa88730faa3f4c43a87cd2832417465f932529f20fcc27481f121a24c64a8981c3117e5222210cbe921de3f5c43f86910d261fd4201cc3907e626e419c8b2484c310840da8d390622263c6e090ef10e63f4c82e941909d21f54368867f197e43442d0928928e6544cb218261130a07dc201498f931e43ba6e0d4c1161a43bc4398fd31fae32fc34889b917d5263e4398fd3034600941e7905d0b2649cc362957324c207f469480048b4319fc87788731fa659043ea88750f9a1b44a5f947326324a24a7c826f067e461a210c3110b4230bc933850d0b2610822d0cd3917d2263c3688dc121de3f5c9fa947329f221cc34b86930b4252243ea95128ab7156c9334d3996e619fc69c8a2324fa16445b54d3996e60c446e592670b264efca608d3915f1372e33f8b6f24fa16245b54d398d221a4c4dc8b7486eb12fc339435ba516165c2ce8c2486230c4461d8b77176e19fc69c8a571c4a30c46e288850b1e30dc1ba8b7717da37143e5835b0fba) (q (ReplayFast.packedGroup 6 0x1b9c9e78459280232ac9b9c2af05823f245de4dcf99564dcc6e79430a6e71a0465584ff1b86531a6e7c68109fa571a170ccab26e60b842a193a30a86370c374932485c332ac6e7937326ee0b82a18c4ff16e14dde36886eb10ea1f34a64921328614dce655937326ee373aa18d4310a86370c9928af8a863286c57f8b2f0b224c929bbc6ef10ea1f349bb943128c72c8c27f8b2ea863140cae3537784c653247d69516a6e732ac90986810d0648ee2818b1ca4271a043418b2e9b9f32aca7e8fb921ea4c9454f8543152d32ae9608270987f30fc2a087d494bb164c8e346e98d021a0ca418b1c8b6f16b47bd8dcf14ba0d6a138c2710a7606649b995cf23025bbc373845508a60ea49c485b720ca0f9c37386610c3a1ba415f89c08dd33bf416592131e32562443345b784e206649b995cf23021b9c1d4819908aa114c2f493cd07ce5bbc33095a51eaa0a2475785ad1eb6120c1ad4289857e37bc8db869f098109c6373918127120ea42db850d0332114c2f49373279a09c4ae783e72dde19849ab86e9195648ec7ac850d0a3a50c4144523b87ce4824b8b80cf27565c84315945885130f9c0c09259110e3a34663877d1b023d6c77e8f5505123862655d5cf07ce00e415f92131eb21434b3f851d28c632aa909d35324120bf2655c18124264ddc93246e9a6e6066422985e9279a5bbc37480331d5d0a261448cee8dd31b9c9b98271230219849ab93890332114c2f493cd0d165bbc01c82bf1bde500431887110aa217542c98caa8b6f0664229950b0d9606649b995cf0dce576415786e910ea1f7c2db923b04e256e2aecd373057e17a49e6819908a6575eb778eaeab9f454402d8cf684e30b2c8c081990bf211ec24f84a307524e2476d8f0504e233d291bc455246e4602ae3cdc321e956e634091ad2b6b2eac2818bbc93c717a4b7789352b36278a9b9d50723024e241a486e70752195c0cc9373198e5c5cac595c6a6e7066422c84532676541c8c083490dce0ea432b85e92dde53f49b995b52b721504ae7959b1d5d573e1f39607150d56d68c095070cae1b9ca7e93732b6a3e8aae3ced71dfa0a8c79455b58dce0ea40cc85e92dde114c22c85511d5e56d4acdc3632b3556e67dc927cab6f062c0c381fb02b12896b8b8105030916de2db8a24a48b1a0c34092451639541e8c081990dce541aa2ac59128a956d61f38f58ab674bcc14a8d04ab4b18cc7fa927886eb029c0548e0b06e9566e8c0938920e55666342868715f551c636590ef21ee21d4acc94710d0a2a12accca8d0d122b52ac4d6231dad51a6b799468aaeb1a0c3408b06aae70afc65c554faa9e5c8a4bac97513c5559e06580d72e0146a604b80930196035cb7c508fa11e431e86391a8816302c42ee4cd389f6334c1518ce291cb17bc472554f8676553aaabd66f2aad0b6619b82d8aacb5c9c0d65557ae5a19da1a8c05906a155463408c5095a32b44ab3554f866e2c6aaa4c6810cfe2fd2a1ec681287954f6a9e8a730b12298aa9ec5910b16313aa9bd3570cc554ce341867f1519549e32b9356aa271a2c93c88d12ca6404aa86c6c10ce554268c081992a0f11543304ad18b0e1634568550391f243c2859c6830d022cd253ad0b314e953f634186811509502eae2940b20a95356341953c8257069409554bbab3646caa4dc329293546d627f91b4a95729f42c88c5a887f10fc01c4a5d8a0613fc52e54a5857e5002a4fcd1b0bb9497e33a86770bea130202bd15100ae33da3bfc0410efd16de7e4925e887f272c21f4157a29e16dc47e8156a9375094b16858086eb3b0c04b840d06ea00e2366c6cf0d9a31a2a4cd2c927aa2902a3fd30928fd522627a8d3ca817016ca054e73a93239caa41c543165d51fe2068e36a8df0f041f683c104060f1a8bcc91d22f219caa36c5210d7a55d2a32c0a92b89518e746877d297649949b8545183f642fa332c5f70cc950eeae79120a86f17bca5592d30cf150c60a99213275550a699485248ccb103433280971d85505e99689cb0b01504ea8c940bab8a02bc0679076a03f068c28984bf0b0919b607294308ccb1034336866501ae407a21fc4bf087d3e3668084851f19502621a846b1a795006b7582fe9f7b3ef49cf53fd8d0219fc62c53298d824ca447c53ef98fe166463653e78e3e1c129efc58f18914eee01a93baa7a3382c32653c781c634f29e2c329004d4eee25f967ea03f17d4761901f0d454ede2768676a76319a41e353abaa6616029d3c6830d0219fc59853a3a70e2daa9c6c09d27193ab62428eac9a2b4dc469e4d099a2a12242478d089f47140c27f8ad29a2b3e8c2458d14a73f30842808c36a6e72b0c56795db140133e667c8f7ca61f4c3c9b95395a0264b6493c5389863e34d46fe53878a022dc29b6d36d19a1238639088e0a707404ca6d867aa6f33d942678d88a6e73dac2428cf4a6db12147805359804e19d29abd0130c6649e225dc4bb0ce5341e683847d1a1d4d3e084963c9def3b0c7fb80270bea407a761c6750cee02642064cd58bde50ec809867a999733549d88ccb054e3b4266acef719aa3b0a771cccb090a3b8a168cebf1aca0b4477646378c6e10e2006c03f007a003267cd3c719f14d2667c848b1ec94d16635859d18ed3c4678893a6a61f123c2418cf2a5ff33e42428f6e9e233c449f352eb86760ce45424c3f987e) (ReplayFast.packedGroup 6 0x554487b4f1796920b84449c68d1c0a33dc9c080930152224c1ee96a70d8610340cf9280969309c420b8b491b4a43bc43a8f1590661f34a40927d2aa21a0452f8bbf21d204b471e8c4b2226310a71ed0650aaa140c60e405785824544ae78057003e008c9498e350d8655949404b49882e0b845a48da58cfe369271ac1432d4e13026d2d27d2c863ee25a4c6cb04e2520487b82712aa2573c02b9293285e4fd2595c6cb21152c861d0875e91270b044598cc3084213bc6d24417ab420b865a482e104e2530478b8e3d082e2a1459796bf160e514cb6a818d1655105e1388f172982105c71a8a8a882f09c471e93a7298243bc43a884f04d2328c301812d0882111c9498417163e224c5904e3d9e2e3c5471e4b2b965a48d45954f17931e530471d8a851e2b4e9cb214e3ba9821a1471d95db13f538ee3429642882f155420b4dcf8bde38da5a4c2e104e22d2478a8271274e43bc43a87cd0f761b2c4c78e3b04c6578487b8dcf1e2d3c5613882e1169243bc43a87cd0f761b2c9d390f7211a098caf092bd1b9f279415782d696932cc46e78b49166215349d38e1f1f81373e59884ff16490b8696082711b9e0b84a9994c115162a148d28a7e85c309c49608dcf21de21d43e682e12c85373e71d90ef10ea1f3478a8dcf16613c5687788750f9a1b2c5a48689248e5244a2b8b9296932d242c68f149f83576c50e4f9f866e0b7a78ad3a724f938f67dc94709c772bb456a8e358b1a51c26e7d4c916f932e60b9852685c34854acc42898ea605fc87e427184e2055e0ab950705c2179c1a091a90511237609d88dc8513179c9e684531b620a2475542e1aa0e0b8465c4db1a61214344be4cd784564ba40f44cb984e2541c37185e702ae1a2c8c096ef03323aac22c9357006609fc1af81b125520a5c6f9907328fe42f415785170d221a7c65c924524fa335c823961699af373c9648a410d96335a65cd5070bce09c40cc96ef1d560d7c14b907308b21b8c019947f02ae46049ab8df30d3e1a44954851703620abc85e868b04fe1bbc43a887b10ee1f343ef87391b6243d465c94991b9f256464492e92c1d36c68d69574997343d4b0b8cb92bc22b42655d5b3080930fe078910296c304e471d4b578d061a045874b0b8b5212f493447db93824a4a3a3c0e50fb51ba627d8cd3199116de36091d30a4916be3608f1484472794a2992f30445105e1d0813b04521ca4a30818a881f143420b43c9803e04fcae24223a8220e520d8c35f22b5055e138868b23025bbc0cc85e902ae114c22c893b036214ec1d0822324120f24a8386e31c6a42f4144934f03150f261d083c9081e58ca111c271033211540ab85e908a65bbc22c893b036214ec8c086e704460f24a8386e31c6a54dc85e80331be60a2414b90730d221ba42d7971125c230fa1e4c50d0792105e41b93aa8363066422996ef04e2116449d85e9082e541c3718e35217a00cc8ad8289058e06c42d7c3d3282506c6a838271033211542f484532dde116449d8e3512fa145c8ad82c7082e0a2401986e3217a055c2d781b10b6e0e8413844178332114cb77827108b224ec2869287246d0f261e583d913ca0b1c1e44295852a4d6220ac4bd08e1055e0cc918104e21b9c1d085e908b25bbc229893b0d1603149a884550e4619843718e3512fa38dca8982970a2e1a7c0ab85d484e309c434584150332373c58587471fe21154373872521de3e7c43a906b025a2d5c20b92a71095105e345938103321154b7791810dce08a420b866096af1a04a414747995611545ab90ef10ea38f43e6884b07a643a4953812d20ca14ec5b087471b622bfa5b0cb610a022d9a71ec87510f61f343ef873921ca43a40969055031a48fc1578dfd0d221ab41668e3c96af2d5c5ac8b550b1a532a7cfcb570a022d62585c1992dde0f3c0158b0b246138f657d84ff15f1278e49a893f11f200e428e8f9e882b1b4471e82710dd600ac6e7841513c532e665c858d0b0e2cb271ece3d0d16373c20a82710dce1c949b58fc09c7b38f46e7841529fa48ee568927ca4631164229893f007214740cf90549c7b09c46e784151c7a3f0636886eb13c721d43ef89e3155614045534e3d87a60664b7781a3203e35d449a800505012c2e2f4959a93c73f5c0e88fc8882b1b44138918103324e2422a91f90dd621d43e694c913c610545854cb99682591c5974415a3021b9c0cc84550cc217a437588750fbe116422996ef0d160f54015807524620a2465c8725082a23e449f8039055e14749bf888d0d8e06340a2923f0a0256d2585cb0b28c5278e373827123f246040cc84550cc24e24b77868b13c60f5403a92310e4a4e0420a813b082d278e36886eb10ea1f34a64887303321154373827123f2460433089e31617140491d49e383321164229814513c63714585441787aa38f444695cd03420dd47058dee882b105c20a8cc685c311541704dcfa3f209c2655c6830d022bea138c0db04e10b8632b951a84e332ac6e78fc11b9e0b841388cab0da21bac43a87df264a1a3c1e886e7279e1164a0082af05824dcc2a19430a64b1b4437588750f9a373c29d8cab0d024c94a4392e09b9f32ac6e7937729072dec2818b6aa6ef373c170827126ee1bbc43a87df0d1e0f4437393cf08b250041578503058250c67e48baaa6ef373c37788750fbe0b84347827107a2))) (q (ReplayFast.packedGroup 6 0x14823aec4f50eb9502619d83391519176e27885da9d7b3af43548e88a7e7164c91b53f1857a53fa9efd389270a4c72743ce87280106c615e81b0a79f195cb378dd32e5a49e27cdc3051d0f019418345b788aa16dc3094e818cc2589c7cd868f2c6e4e1401c813502aa08a47438e80a777154c83153b1a5e657d41e053ab8a3e114c4e051dba3b606027cdc66104ea4602683cd07090a122c7cd53898d1e17b41398618a70b1b049e688f89f2b3e547515381a70a1a94a6c51b5a02a46d29bbc5511d5e23e4229851ea6e746e4b378475086e15fa9abc59118b14cb62f49358a64b1434a3d94d2a603196c45052f78d064bdcaa0497f89d625fa74dce9b0b6d4b8630285b68eb7143434585e91c6e3f043ad893aa56f165c6174ef7ac123bda94dc65d1da949ae1a4926a99af4894b0d8cd6a52f09a457b526b8cc63b52923c89f21cd3f7e7ef96288447088c3718de69f9f1c7c7e7524587d2155c37087110e1e4cccaad85272326144436288f91326016c02a8307060a01940c544738dc211cc1ca5237ab1a1c6a20ec137083948d609f8d750a4948c663f858d18b510fe949813f026e103421f484d909a508a913c67f237d1d7e1ae83d92dbe1d7a900c35d1311475e19c952aa37f1b6434991bea1934324a1151d38d263aea8dfc5992a4546d6976940088c3311c2308c5a9dcf4b84773518598b613f461e51519c16192a773cee70eaa4f7a03ccec30cf213bc03c50f5857e3c32512ca25030d433e10295f0a1331a34a78918f2916115c360957311f10f2605483c8a10f5b0c33c869f2bf93a1e09d926a87bf3a1c1ef4cd78a9a53c409d8cd6a0e71f343ef8d68a0d30b1ca374f8fa91219ca786d5ad0a8d390e32984990c9538ee0cf95a69c0f096c9654dd388da50226e7c8f9083936966cb89c485130a2429d82e104b622fc33f86cb0dd621d442794bd0c05365e01b93f2992b56741ee428985c2096c37386ef10ea213c2fc8c51117e19fc64a86030d1a177c220813b0e5253c4293929305d2098433182891fea19e26b4d0e9210e5872538ca7112b9321e2ad81a3203e554c09f89352761314613c82e0988711042ff46239ad2188c6cb4ba19f1e188c7864b31858251ba538c2c712e1299e15783b294531a444dc4a1f9452163c50f4a5f94be161c2c58a1a94bf2d042c78a18943f161c5134a1d858226e4350946e930b0b048ac48bf80de17ee12d96d280df0b84138806f117e2fd452f85fb0d5e31422fdc5fb04e201bc17088bf17ea297c8778845257a21fc3fa88750f7611145988985211917ee170827100de22fc5fa8a5f143a2df493e90ef108a17ec5df4a1d92aa04b4621933d1896260e2ce9569036e5c3245fc98304e201bc595859114ce1b3c375887f0fea22fc2228a1d067251ca4ffc36320e5260e170827100de291c34095da8bf717ec9d348bf90e63f4c43a87df14ce28e4b0e8e0720da063473c8a6e908b21d443f87cd0fbe1fd495a47d588ae149a39ec50d2552374a357c20f29f101be0378da4871b1abc64d93e280df1b2c33f806f00ae154484c406f8cfe49f4037838d21de21fc3fa88750fbe1f34170873d2dea4ad4553473d94822e841c9c39320d50e3687788731fa621d442786cb21ea015c3468a310e7a0e348c245fb86ba33dc8a89281131238144c1801f040606b4b5385a9097a390a222d0691c0901be867806f0d0a21142c88589298211144d2835d00ae286450f86e31b9d1116a6085890b221634220844700ae286450d91d7117d01be34296431c7621142c8858913fe11140378a710bf61f5453b4a7194e21f5682382af1fae1a44b6145fb8d0a590c4ff850d0bf65c3c096906a8bf71a14b2189ff0d1a09c4739853b0dde21d4439884f1fa617ec39ecdaf208d01be2c88441088e01bc970873d20d501be1ab8c870faa1b2c0379676990f14349259293263a14ec0968c87149927fe2c889fea19f205486751a58ac23fd2867d1a515321b4450186eb10ea1f7c8da94c1219e2a1402b929b154d46d68d28a990da20b8455a86eb10ea1f7c50182712a66433c02b9227154d46964228fb90b2216244fe8a070da20e4c86746afa1ee1abc980426f84de03e48c3515b86ba38da881c543240143f69498bcea1eb530450b50b98d22239284cd0ef10ea213c84c929720c9189e3498626a13343bc93e88751bf24b22839c5f720e53f0628693ba9dcf4b8484c45f38d163b9a0d8c5f303611d562c392b68c7b18f43aa4f998daa46fa4cec1371339369e0698da6835f0f540d74a15a61228522a3d32d0a8d3c5e0f990b89dcf0394b54473182de1cc271ec67f2b2d26ce06989b29947164cb2840dd9f3203724c1c10313052d2613490d095270d541ab8a92882f0cdc6eb438d88823b9a170cf17169243bc43d873910ea1f7c17083d11c7a19fc20b850119465afc222838d15ad328e3468ff12e16213c553826928ce180c6518fc11781105e78b8e3d0cfe0b845a4841721de21ec39c88750fbe0f4487a96bf088a2bbc1c6d613071943d63468ff12e16213c55582690c06328c9f88fc1888204b41c692930a4a0afc288946511f138f61708b491e2e105c87788750f9a09c47e08bbf18a243a409682710452429471e8c43031a48d46254fc18d963f042c6908a9f832d2420b86cb04e23f042c48c6f0a1a522c8da8c329f83) (q (ReplayFast.packedGroup 6 0x2e4ae196d11f1e34f42bf91352cb6088a3d1c9e507b21b8c3d183a11bce596c0078728963f04fc47c4ac5a95e2b123d1c5ef0dc6456a1a5c70f0f460d2c1198b20958b2bd41318b50949b1a048e94a378416243250ec6df29e92606341954091cb0c7c6fe475f8e1a51ac87b43a38dc21c841d1875f20c522862cc81ae908300acae781988ff3179c32a86df29ba4abc072832708e250323d4d44121cd1c0e3498c3c882f096c170421b866e0a1cb5e94c8835f1c0c5f181af184e105c10d87210d163fba10dcc2b0436595c6144417949a2b143d48b1f04c6105c60b47a984362934a98870317c61fe43908723185630943d48dea8ff306bc613868f0e0640ac5f141af835e2f8c381c21b18524e5c56241af958a09a42fc821b185206bc420865f050e1c0c5b6479d9b2e38d210dc21b17c6228469087f88f2b09a4958421b958a1e54613867f0f3a1a4410d48a18f2a06ba3fccac5163e1e5461386870f3a1a446fc88612a811ea63408c168f2b1e743ca87a90caa30ac32386350dc6179c7ec47a98bce1ea458f868f2c4e184c3ca89811d551ea656287950dc61e7434888a7185611a45f18c172e06163481d8c248f2b1e743488b6d0f2a2c7c56294c90f963f4ca0c479596da1ea432a8c2b0f2a21d43e694470f5219541388c2a8f531a3c5b685e70f3a582c309962704b6434461586df2a3e3b123cec79d18561fe458f87a92982309a3d4c7f9163e1a2c6fe82af11421b8c4728ac50506098c19b82d72bc61ea43de48a18ff22c7c5b688a110ea1f34a648ac491431e74615879516d91fe63ce8c2b2d8626e41578bad0ff22db43ca88750fbe3f223fcc79d18561fe44dc8bad1bde228412d93c8914326047558198910f2564b2547f9835e1e761ad8c27158a09a43ce8b1f13722eb49588d2117c51e76562835b184e1ed4157879c8f6b09a416b87bd207e2144a7186b523e91e76562835b184e17bc33d8c17296216242c68c230f3a30923aec68d2d86192618f88e486b71fe4a064237ab1647420d7cc2b158a309c13086631fae1a443498c290bde1b8c32586490506404c90e868d163e0cdc1329110829f155c0a7875d29963494106850d035e41c432c870f0e22149c4508d9908ae221c8038ee7046e3a1c1248f94846f4e9c3da870d0fa652c4549912715020daa0d7c50d0eba16b4288814f2c4a155ca658d25041a143c36286c10d7a08dc0d78e8d1b6e10e4ad58d4f1dc605e41ad8e851f1a28721adce8d110e0b2c106835b04b60bf418f92c50d2233241348fa286b716b4680835b0cfe0e3c70484411a6e28da680cdb72b563b84aa58f8d1baa34046c78db31cc5353e1d2924499d3121400647b587ce0d242d68e851b4e3cfa11bc7b51dc605e4a6585570eba083411b85268f6b532c0a7875d0aae143436286bd074a0fa467487110e6236647468439261d053e3ae85572996349428686bd0f6a0e941f487070e561c3c39892450a4e33a49878151029d33a613c83490b5a0d6c7998edd28e2369a3dac7b50d824944a738ce90a1a1b0483886590e1e501c7fa921c99d31d742ab94cb041a1cc411bc3490a1a16b422082371a9e3a146748da7a812534a6a7d3a70a1a3e8c1348603203a215477594a699d333a42478f4c846f4e9c1ad823714391ed669294cb0eba155c34887b51a9e1b1483887110a4e115c47c86a120d1353e106850d06b62874664c35b1992353c56195a916d5353e1ad86852e1a2dc475d8b6c99932f845f18be70d0a3aea50ecb732e1a2fa23dac47b1dc605e428794db0eba155ca65850d0b5a216c1c786351ff6353c6d38cc908f63b8ca6585570a1e536c3ae86c50f6a0f3450e4ee38aae144439895b68f6b05e413c94910f69369e6658fa29993123c24185bf1a1d1ed6771848f090633223aec50d24221af438f822b1fa21b043da84ed1b4e1d7418f867aa9a72af419b8b16846f51c4301885510a21fd411b8be11a722f9211bd219046e0feaa65cd250aae0a2e28786bd0d8218f432a94dd0a221b1438085270e1e0a2c8754d25812e02648db80d90a1a1ed49088d25262e534438890710039531e0828ffca56b1fd43e987e7256952f61e682c123a9527683f922f293a1302756c27504e600e2006c00d00f933067568cc0a933166489c54898d8e4054093898c8c8703cc040437b864e5ab4321863506f634429b4c06d0122138486042a3861a0a8c9b4412f847a04bc15196ce95032a04b8f8263162d521e388870f0692441c4938304a9071954b05540ba0ca14842938511281551c61348d92819b3bf46778f551b0203347af50c9a1924e72a37cf4f209d519694086c302854ac619d8dc08be746dc2f992d2a3b309b48ec52ad8276489411581e89bef04ecafd4d4fa3264ab2323c63325b103be077960c852b4bcc14a864699a74394653c25b04e132962ab955d0d7a1c1a227c4cd089d21f626c84c3111d13ee1dd92b085531dac400853309ca5ca41db42a790fa0a9c15482a319a614bc65342a9999214bc65242a789f60aa41538df690fb353c2978dfb10fa32a206fd59f01bd0bce179834894270cec50945db8bb610e2907d20f150e0ce455b520f8676483a897c0e5225d50c618f91a705f94d9e9b384c0a85f23e42914d4f99a63b32642cc85090a353a9f3c6e127cd504e8ca8f6aa39313fc8e449e793ce) (ReplayFast.packedGroup 6 0x3b940dc8e4c9b33320499c415189ba32046cc881f103a1d0c40881511dde040c0838c151ac9054618781509bab572499141519e123c2c0a8934d1dfd366664080e90a0a13242618d651dfe040c777830f1b3136ce783800b1aca03fc081810119a23bbc6d986a901463c2c7848f0302a221f477f4db399a239d464080e900ce207c40d87430076000c03e40a38d523c2cb4b8f0880173c1c26e8c8101d2034c045800b1c0601a40fb880f0ec2206c3f48505099e132477f8f031fea15842d3852d00ff48b4782400b9e0e137464080e901a60344065800b1cea04148aa8cd11dde019c01e807f21be393477e80a322f6133c77f86a91b333c2c0a88f0881470484668803d1dde320407495c926721d043a680a30d52366203fc03d190203a439f881b00fe141435495c91b33133c78581511dfd35a6668803d00ce3bbc26e8c8101d203442648c3f0a0a45ec16582cf1036331c77690df25a639341de8efc8017022c78384dd1ad21fdc01d800b1b323c0c26484b69b33019c6688085202535a664080e90e7e206c28284cf09923bfc7819013092e5a246684c8181a611ec6408f050912120c77f91951e01353e6de8d01987a3c0a640cf09190211ec3238c8101a63c2c680922d1dfd34960e0909b2c9934062458cd1020e33263548eee990311ec074936d1e02041c07f810500da136c23e8eef1aca39d477f8f09011631b43a684431e160c3c6474443820e3bbc03684db020a39d407f8d6518da1d2c3fb87af0e9a01546408cc908863c0a664c1071dde041473a80ff1aca022c074866f1dda0c2c647c75903de32260b58e02990313247818c7f885e19bc22d8eed0c1e4a1475f4c6d80aa31e42648f03085e31b45ef4c79993a05d46de4c6d88b632f43078ebe98b73ed47764c3d836a06e4726811b191d30ae9b18e4c98534bec611c2cf182f19bc7764c15a6723342051c0a301420b3c0da92e51dd92f7e28e8dbc975b18bca8f4b9d8fda54425a9c6db0d265392590c897041a41ca57bc6ff1e8d25d6139827512e929f634683d5060e45bc05490f491730ce49c5486984f20d2476a471984c60cd4385886110d21eec3e687f505be538c1b8910d06b220321edc7ed2ae10ae636f870083770ae41ed94ab03762f7c1e682c10d1a2eb459085e901a21a9eb048ea285732bdc15c8c1507b629f45a9833504c6375c62d441fa1ae4b6c33b43db857230541ed8c5b083e32043428ff306762bda20fc2b9182a06ec5ef970300562d4a1edc3db16a60ae460a833907e61fac7e981bb17be107c63c8c6d0b3a48da20fd3f324cd0f6e62d82b903762f7c2c48c7905a7068c45c9266837706ec87290d50f9640fc0c68fd30d4e316a0ddc1bb235a1f9c5ce8c7f0fc240fc874812d21a6316caca858907b506ee12d82d3055e0b340dd8b5285a70ae460a83f30fea0b4a0ddc2b9182a06ec1ea8719083e1fd43f383f517c708346b4441f83760f54169832b22dd0b4e44f82b9182a0fcc6e087ed0fbe46b4b0e82af031a107c38682d316a6316c3428c8105f206ea20fcc5b0b12107a5cec89f21ce31b238ccc5b0f9640fc7e990d32c3a0634353c6812c8e107e63c8e79246d06ee15c8c1514fa4ad444f841f21d255543e587cd21a61fb4b0e83f303761c34ac686a70e31107e0968c6d246e4fbc2ce83dba67a31e215ccc1718462f7c1ed82b907a21a341608421116613bcbbd8ff71d450ae611483db182e2e741a18c2317be0ae41e89639083e1c3c17f8f0f005609f25cec3db18462f7c60b89f98d1a262416086c326b10f6e6118bdf182e0f6c4fc8c8116431a3c160932c93f3308c5ef83db182e27e42fc868d05824a5c9ac86c10bbe1b0c35d85f720622e7434886771642224c0cf898d1b4a1492590c67f182e0f4453e8b2120312e762ef8be3173a1b5c38c8897109e47d457b4c23982e30a434783d1184629f45908be3173a1b5c615907d0e1a1a443f392171bf930ae3408c5a984730a40388c229853320433f8c2918f2305c5f18b9d184e568463f4c299902305c33f95a117c62e746e292311109309e36b8bb0982f305c53e8b5317c62e7462d809d15ee309634194c904c61f443df8f9e982f263c5a98c5b0d1248c45f18b9d10d640fca648af697c7305c3918be304520e841e980ab0276078c7ef948b1f79305e60b8c2398fe140462d4c1799122f8e62d868101562f7ca55931304b64b0463f8be301b646125f1d4ab175b3204a588af696db098c16b4b218b1e16c463f496395da140456a48cd81e6462a3d1d1cb1c150a9e1538cca81bf037c4b1454795b2098c59a43a3a59e3ddc61f8d88872b403c0f2434b8ac216b2116c1b91b11058611680e6815702ac4f282c72da20584170947b04ed088e7c7857e82c3279416387a30156088c2f4868b2da2514c170922f02c206b4a4e93c682c30f2c1148160844702acb688c5082c33c3c13b40ab93ca0b141ae96112da20f641e583a1119a0d2c38a8b210156596c20c8223046612f407340aba8a60f2c1ae83d9074202acb6889e5058a0d2c5908e330f460b1c9d880b92b860e541d1800f269e151cb6a960f2bf20584abd8f7a8a8f279416296d106ba0d2c1ec83cb058e1e8c9d883a128a602ac5908e3307460e5409095c30446151c8b88fbc86970e841ec834a96430f641e589e5058e0d743d193b10742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248c77780cf120235940828cd1000a1afc3628c8126721cfc3d782b509923c0c21790d91c9a15e444481bd1b7a047402f8039138a095475f92851dd915e600280d101960b2c16a82cf1d7e3bb41258061126a0b2210bc0cb01a603444918eef019e24046b2810519a2001435f86c5190203a426782171c9a479c97d81bd05960b546de8ebf023a01744e2917d084a17e48044217819e034406989011aca133c06589231dde04146688c8101de4bea0a8c56102a103be00286c30d7e1b1406882cb059e03ba0a8cea11e0503be6a18eec8147334464093390c86359408195ca800b03bc6b281031dde36cc0778d65042e3bfc02d81510202028c7848efd01a6033c065914f049e46242ee862b0e221c8c8b485790009134e2388467892a3c2210bc1511e0a085c66880ef1aca040473a85c902063bbc051844105665b2c3a488230d5221f47858f03086a404c8dd8633096103be2698eff01de032c06980a301a2119c73a89231dde085c6688c8126724bec39f82cf0fee3bb43548f0b0cde4d3478144d381de032c06980a301a2119c73a89231dde085c66882b599024bec16582d5059e3afc77680611f6a183c78440ef8196034c05180d108ce39d44918eef1b66028c2648f03099e3bfcb4d85770196034c06884671cea248c777821719a2320433786671dda0c2c16784d301de0ad2269c3ab1dfa0ffca4d4467842e334401e81511e0a028c64085c92ed21d043a287490e9a1e44411924f1c9a119c77f84d30992166a269cc8101d2033c64e80a10a0a36f426c8d0088cf085c66881511e0a00f464097690e92208c3a0874d0b92028c06784cf235621f464e8d4e866330f46de4217842e3c040838eef0d523c2c784849d0c8d085e07f8d650116041473a81071dde054478280a301d20cc477f846709923c0c217969b21b2158472681b903da085c7e281971b7a045c269421789b601b42e490ab0eee03243c58333042d119e26d81051cea03fc6b281511e0a028c6409141103e207440288110e9a32746de84670012118c2cac52f09a70574701446781fe35940828e75193a36f407480cf014216540da81b90ac2110e68f8e4c8663041473a80ff1aca320426780492282207c3fe93ac82a3028c0a88f010662359423384431dfe133c269444388ce12840838eef02a23c043548f0b08863c22269c1051cea136c64080e91c8a16e4282881d0e9a31e2233c33102a23c0405180d302161df473a410b9aca334401e84db190203a41068e7902161d3c3c78813103e0cac2338eff09a6141492784c90c6f39342cdd69d1e05134e07485b90b8e40bc2b085950992134c781857b1c9a06e40f68ff30421165607480cf193a02849aa8d4e88cf4ce43a087fb007a133c9d64331814605441598eff02063bbc3548f0b1e123bf48de85170c550ace0818eef01fe334478084db01d237a430e86a91e1646f477e41518146034c78484990c6e46e2051c0d31e0e028c2df8f0502a23c0478484990c8e11dc65b862c82a33c1c28081511e06033c06880d30b8639d44808d6502123bbc15982cf182d0ace06780d101a6170c73a89011aca0414668803d00ce042477785bf1e0a137464080e910da1d3c40287431baa4c8c3bf83310f36166c89d84671dfe1874307849f0cbd05462e18e7502123bbc06780d101a624046b2810519a21374640842b0992054421d874f0e9620143fb92210b2a12d20a8c4c9190212dc4098743066e4c8a051cf0709ba32040518f0102a2359463f8e75020a04246688eef007a005c78184c91ad230fc196917a802f041466881091dde305426e8c8101d2005c282881d0e9a308c436401782123bbc0828cd109ba320406984cf0cde3bfc7769371002e03be6cc87b2802f0b3c185842f00da0acc942823b002e3afc4c685151a5603bc0fa81f71c9a04847014d2b900a1d0c2318dd50a66481c0ad8e0298ff3054045806d09ba320407481f11a5600ec8608759103639e4862850519a2132426781071e063bfc77780551e12128c63f4d2b982a13746408ee119a2041c777830b1dfa3bb4772881f103a2014408866f1e0610ac26492211a5612d42998e4d0ac2380c1de81b29dcb3204074850509923b8e3378f029dc307c460a869109ba320407480d31cf2207c41f85050992134426984cf1e063bfc9b885612b02169a60acf0b0d523bbc083810900da1a6460a4e878ac24dc273ccc811b331d0c99c4c159cea022c640803b0e7e30520a8c0a31e023c1c0818eef1b3205446d9c6a91e15054678180ff19a23c1c39981511dfd1cce43e881d10224d320a8cf03020239d40f881031dde03fc6688db31dda0c2c0a887329b67016c781810301fe33446d9877f05d23ed430791088eff3344663877f1d7d36ce39f880102a244a26ccc1011cea07c40818eef00da13740748d990e86583460bc6a9182d36660808e7503e2040c777806d09ba03a43548f0b0cde3bb4b068db3100a36626d9c1011cea03fc6688c8100125da26ccc1031dde1aa478580ff19a221c40a8c61d2ef5028e7838db302a23c0c6cc8d650206028c7774d999e0e36cc0a88f031b3233440838eef061e0c2c60bcc171e15379e1248fb09b33054478180a31dde04240a88f0309ba320407480d31cea36643a287490f22208c28284cf1fea3bfc34c966f245a3c2c31d8f050afa) (ReplayFast.packedGroup 6 0x172403f411d9e1211ec0518f050002146c22884a3092a334478080a11aca522c68640a1a6721d143a4879110460284295852f1e0e380c0ad8e750b92493c8a08e4d0992436478140a1a6721d14416873f0ed6027c2a28f030b9216fc73a8f0702b643640508e02822f11548f041098b9216fc73a90351e0d028e2aa80a28207404c78140a38a3a3bfc0518f0102ea404c66880ef9e060326245804301875b2c26184292751028e28e8eff000211f4213813b02ea34346688d6500865b2c26793a8813f121c04f40a1a486393204fd149267101fe0b78e74808f0fc466880f7008e0ffc77e404780b6000488b8ebf25de27dc1768eef198e59ec776402d8d2a3c2a00bcdab1b49002e0b38e02800f137c26e8f0b12d23c1a002c4cf0891000600b8d6501fe334403381031dde0004783800b1cea07c42e1800709ba001464080e9019e011c776802d05d2331c321873f0e8a3bf43c884fb0432393419990de808f019c0f885c309ba4e6cb0687910e86086419d8642805b0014068825505920ee477e401780023c1c0058e7503e2170c26e8c8101d2005c28288210f22084c0168dbd001639d400380cf036a06e42214017899e005c77f402d80023c1c0058e750b86137464080e9008a07040168eff002e55ac0504017800e034c264804680170004783800501a6033c068890102123594777800b1b7a005c3bd807f05960b3c0778eed1c9a07d412a82c9037a04448bf407f802e1d3c06780d101a624046b2810519a2001c901843b1dfe011e9b88f02802f033c06880d3120235940828e7919a1002e06780d101a624046b2810519a200f4084800700023c1c00286bf0d8a3204065811d1a3a39340fa800b002e092c4e28425008e572c13e82770bf2183c1658eff099e480c3ff844a808f001400b824b019e034406989011aca022c0828cd1007a042477780011e0e137464093232f4e1d04187830b0e9a3bf47858eed07720b2433782cb08763c0a00bc0cf01a2034c4808d6501160414668803d02123bbc0008f0709ba32046638ebf26465e9c16a8741061e0c2c3a68f0b1dda10ec771400b82123bbc06780d101a624046b2810519a2320402e805f198e3afc77f932305aa44549014007800215849328007036a0014b418efc800f000478384dd190203a40038d6500fe39d4082810919a23bbc00585bf1e0a005c0b38e03013e5a940238e4c813f00f4033808b0ef642ac3a1875101924c8c196809e808f0424777810519a232040778888802f0004783800503ea07dc7268e031dfa0e24929400b80fe39d40848105000e35940008f07008e030c0058d691e02005c781404781d232040008f0709ba001c6b2807f1cea041466881091dde028c0168eff000a169c0238330814700f441f883d0e861d349918337013d01fe0038d6500023c1c26e8005190203a42e181f11dfa048c701802d1dfe011c2d387e90f26084a023c0011e0e034c299852d00fe3c02016c4cf2ad646aa003c005056a000478381011cea170c0818eef01fe334464080e901a6380c6b6878f0f161d0c15496cb01463c043548eff23de18cc7854001800a03a410b8e750b36000477f802d19a25b2c39f87450eee1e440038e4d008e453c08b8d65000a000477f802d05663344b65873f0fee15847508f03086a2ce4925400780023bfc0168cd12d961cfc3fb8007000a033c09381ad26c6054208bc0011dfe085c0168cd12d961cfc3fb80071cea001406781b9050a39347818127035a1584750402d800e000410b8e75000a033c07f8d65005a06e40e08e4d1b7a049c0d68175249500b60008eff01fe35940038005042e39d42cd91ab0e961ddc77e81232d06453c70181cb1c99001e10b8007005a39340da80011dfe001410b8e750b3603a466896cb0e7e1d143bb8791008f084c2dc902f1dfa15840918197022e380a016c1b500023bfc00282171cea166c36186bf0d8a03a4068802d19a2019cb6591e70e86359408182b3014e3bbc6a193651dda3c0c26c960c805b085c003c1071dde1aa478583951df9000600282171cea166c074802d19a2041c07f8eef1aca022c0008f0510323c0403684db000e011c0ba8dbd03c20114077809f0e96203c77e830f03ca3c2a023c2171cea00b466880ff1aca000478280070942041c777800501d2033c0688efd02465a0c7018e4d22ca31b4784400783822f7a000c02d19a203fc6b281071dde001410b8e750b36320407480cf0b92011c0da81b9050a393478180ef2e42136461f83ab077e000400384911dd9011e0168cd101fe359400282171cea166c8cf8793104615e4023842d085e3c0478184c9228115e610b8e75000a166c8cf878d0e9a17240168cd101fe35940838eef01d2482c0508579099210bc781459b83de0cc677e81231c05011e07f8d65000a1afc36280cb008e011475f8dbd023a4b7a016c21700ee166c0168188850b0704198410b8a5e21e2016c2171cea166c70181ef00ee019c00280e910323c0426d810b0206016c77787230e8658347768255050a02440468f031c9a049c0164285800a01dc10b8e7510323c0408581031dde019c2cd8e0303de136c074805b0e461d0cb068eed04aa1b140678efd00c63c2c1dc9153024e4d7c142472380ee00143bf80a304964aaa2cdc005056b048c77e4217842e3bfc06580d301a2)) (q (ReplayFast.packedGroup 6 0x39340de815081d712cc0a581e11e0e15ec6688f05023e3c0424384ed01d6001c6de8151036a071c204900d056a380a08fc4b3029607847838cd1086a1e8408f414b85660b3c77f84eb1e0a001c6de8151099e06f472681631c06052c9b28f06829703c426e852d02950b3e000975285673c14780848305650b269d7902526410ace7808f05000e36f40a880f1036a06f40e38e4d02c6380c15a937b1e0e16fc15942b58b720acc783857b26c600d4b3442b38a5e136c154881b10521414595854884ab001c6de8217838205420f0ccd101d6056e7828f03000e36f4668803f091e01f439f8745100220b40e5815b1dfe4c841428f00839716fc78184eb1e0214ac2a2415b800e41949b841518396056c030825519a2054477781e12b96391c16582b483c30544777825519a2072c0ad8061000e36f40f081111c9a043c701860f042e222416582cf18b5085e6688061012a11ec9b6848f085a3c1423a92530a2e26ba0a8c2550396085c165815108f64db4216913508e1054612a8217059633440e580071b7a07840888e4d008a07242648f03085e436478381511cea47dc77e42558396056c00091631e11056e784815b039600047fe415b82b60acc10bccd1000e36f40f0810f1c06044472681cb0136222423d936d091e10b4782847508e2494c0b386e3226a44bc6a283d503d107860038dbd008a0784782821704320954668876526710ad6167911b1dd90ace165809b0002056c96b82d084ab072c000975304a90a168328ff484ab072c0f08f05042e08640038dbd008a3c0409887630ed21ddc41782551e0e14ac2df854484ab10bc0038dbd21b25a6c72685611f8a58d473a421989061e84780421781e2001c6de80451e0613249d941e181e2001c6de804503c2334410b8f0322624afa10bc1e119a2072c07880071b7a011404d816f1e021d9467441e181e2001c6de817b1cea05ac70181e11e02136c10b8f03043201148c34219813216e42e18f0709da38cc726850100d2001c6de8045000240141848e1b1df9085e264880c83c3072c0bd8e7502d6380c0f780071b7a2064783816f0b863c0c26489ce8397001c6de80451dfe479c8d58cd10e9e1d9c0f084891e0a072c09841e19dfe001c0028dbc8397001c6de810f191100168d5874f0ece03c495c80150009047e04c93391fea43642b0811f1c9905be249901282b7334475f8eef198e564a0a8c0071b7a07042e181508297022c0038dbd0002043c0fb90b52bfe0c243b6834d0e9a327473a411f800e36f40de81110e7e1d043bb874d032e001c6de81bd000207d47838efd09da24a448281ca823b3fd4780411b86523bf208cd3212a7e4ae2081ce030147043c1db40a18a5614cc6448f0480ff001c6de820903fe08147018e751c9a06dc6b6405f812213642618ff8800f01fc051805f01423c040038e032496056c2eb820920e9001e0818cd1000e0284780805f1dfe078426f91ff1e15040e00380a11e0204640508f0100fe028c0b785d709e2470a003c14101423c0402f80a300fe001c0818cd10a3e1af436285d709e210e408cc49d1e11040e05180770311001e02f8eff0276000408e816f19a2001c08140a180be3bfc0518f05027601fc2dc847f0a3e047c0508e030a5e5a3441488010ed60aa491092431e0e30ac78140a180fe017c051924b1dfe3c1423f813b0b7200040ad94111cea39340ae8cd1008603cc03e87450f22493c081405f80be04ec00080a1006a10bc781922b1aca1324003811919a10286780811919a2028c7828483042e02846b241199e02028c78284830b2a04260d784a31e11017e0518f05085a0464668849702ba380c084805f035d046610b8d65023210b400384c91e0613ac269400781463c1424793390e92208c3a2879101d604ec03f85b90a0a137426f84d91e0e3c2c7819363013230a47268eef249e001c73a41198232085c6b24119885a119c08c8e03023639340f9810d01463c1403f85b90212052c3b790230f1e1d149278e7502de33442479338842f000409d8d0c83c304ec03f85b9023a5b2c892888e82a303ac99c81510e8a3c1c3c8884883973bb48af8eee832b07cc3b58777101e429c0ca830906e60eac1f28efc83934ce407591e483731e2c1978218835720043b58463002a052a0a8c0fb26721d043a2874d0f224afc9278636823b000426781039a1a359203fc12d01463c1403f811d1e020544701805f0356334407b8103085a06e409d818914a208340848545105220b43b5874524864ce4b579041039104262968108837304747808103085a028c782807f0b7e04268d78f06820706ac66880a31e0a01fc08e8f011dfe492c08496cb0e92208c43e8102835701fc000838680bf0004244848f1dfe334402f808682a3028c7828151091e0574668415181463c1403f811d1e0206ac78385bf0276404c0a841aba362492c81641519e063c1c9348c2d282256f208ec0a31e0a120c03f81af0a5614bc7838e03027a04d409d815b0412471473a85c9131616b4925850d0356265c61a85b509ea26c203fc0a31e0a3c2408e8eff2496054478084a90b2a01fa0a8c49d19a25b2c3a48823021221f47fa8f0280ff028c08e924b1dfe3c2423d8f0500fe3c0424e8cd12d961d1441681090a8901fe08e8eff08f6028c782845d227612a4403882d0a8a) (q (ReplayFast.packedGroup 6 0x1db2023ccd100324db40038dbd007e002c7818f010856138407b875700f900b600580ee8033380c0038dbd021e002c7818f01085601b40068e750122000426484c31aca3bfc02d925925de336c0da8e4d03e600b407b80fd19a23bbc0bd82e505e23c147768ebf0a5e409c11f8018805b07cc0038dbd021e3c040068e7500163c0c016876d0ede1de49b48197061215ac78381ff120213d4785830f06263bbc1728eec805b07cc0038dbd021e002c7818f0109c201b40068e75012257fc1db852f1e0e3c140ff817b19a24db401f807d008e065439f400d800e36f4000800d03e2095407d85c31aca013477f922b036a084c3c7876f005a3c040508102805b00342e180fb04aa35940268eff000248ac0da805b015e00b40498593041a002c0038dbd085a116c934888d0176380c8c3803f24e502ee0d98121126a278c75693f081433c04050936d090602ea050c00b1e0610ac3a1880501f6001c6de83f901425704668404d805a09546b2800d0b86002c781873324e500b600685c301f6002c78184e3000e36f423d802d1dfe013421484c31ab500b601684671e0100b623d82551aca00340f8800b1e06000421581091dfe03ac782852b07f2201c3c8802d233d04260058f03085600342e180fb09c6130c399850519a2207c050880507f103c626589ce8143028400640bb82d63c12006c00d1df900b60da922a801b00347828f0700163c0c0038dbd000209542e48d65012623f4785802d19a200fc399848f2ed23bfc39f86a900b61ebc77780af25ce0d441658eed1d7e08fcba5402d84aa35940068f051e0e002c78180071b7a00b478080bb1dfe130c0a580f081773c2425180ba81e3130c75a40bb84aa03c2016c001012623f4785820b09e2039c18d8cc8801b3c1c00680bb005a09549b680f1a6a63592016c0071b7a3c1c0848cd1007e03cc03e873f001a3c0412a8d6501e2380c0f7802d04163bf2078cf0701e209546b2805b012602ec0d7800d1e02002c78184e10856001c6de810919a200fc079807d0e7e200423286d900da14ec0488001041200b40f6859b1c9a3bf4090925311fa0e4478584330c3e00e411d87270226045435c850a805b024c0058f0309c210ac400846500da0244000880f0612039c27a802c821303c405d80012e2d03c60058f03001a3c04270842b1dfe043407887410212119403680912d9603ec6688c8f0c3a0c2434a8d631e15043677f800b1e06003478084e1000e36f42dc80fb09861ccc2828cd1103a20843a68791193a35947f581b502d635b4701410980163c0c0068f0109c2200c402881f01e216e407d84c30a0903c60058f0300ff204403f40bb81d602ec0758eff00163c0c2dc873319a2129478440eb893e3c2205dceff00163c0c78484a519a25b2c39f87f700ff0d2c750400d80163c0c40c8eff08521364261800d093633443ab96ca80cf38ac2d6400d89e211c421b800710321492005c0071b7a002c73a800d042e3592006c00b1cea003477f80fb00ce135c27584ed09de3c0478380eb1e1607c42e18213036a3fac66886931bd1019e078800b1cea02ec0038dbd00ce01fc7808ff520264d942b0849b1c9a4f0c668407f81e202ec03f8cd11fd651841ea81090b9a4a8a084c07f19a251847f580f10016001c719888c80ff136c0068eff084e01b40788593001639d407d80071b7a013425996cb1bd21cfc400877722761b6403f85b90b8e38cc726808d022207b40db819722c21c9c7e1850906ae1794821407f801a3bfcb6587450f22136c03680f1001639d407d8099000e36f4000807f01ce0c2408495f11c99042604681ed036e2332078c00b1cea03ec0008f0703e2170c0758213036a02b401184c1001a001c94940eb801a3bfc05d878f0e865b2c66880eb11223c02075c00d1dfe1e3c3a196cb19a2201478380a12275019e0068eff08f611f48098f00801702ec0058f0120261264784400b8176002c26d80bb01e2003477f80eb19a25b2c39f876b0e8603dc0338001076e3c1c2e78e330f6e3934184808d03e64302078c0071b7a043c00540eb82f602ea006c0bb000e36f40758d6502de3c040a880f1038206f473a8e4d02f633449b6800d0e7e059c70182a905223c1a075c0bb0aaa0004977805b015a10bc8958075000e36f40758cd1007e06d405d816f1e02026424280f700fa1cfc3a08801212604c40868015021e044401c88711c063934b13861d0402056437c8e131d021c92075c05b000202ec25080868177001c14280eb1aca047c0278001015a04747838f051e0214ac08f80071b7a02ec7268111036a046477f82190211047e08e8f070966047a08ec5770237001c29040bb81d6359400080bb1e0e046c0da9363003e02b208dcf0501763c1c276857b26e23bfc0038dbd0236380c08792b90ec62004997811c823702ec78380eb1aca102408d95f282971ff440f9140823703ac6b2804f01763c1c2bd81b30242081404c9461226623a205dc0eb1aca3c1425980071b7a16fc08f814b02b6075473a81f1017603ec109878f0ede20ac9d78e030402048410c81cb0132000408d80e682b703ac6b284b31fd6047a0a5c0eb1aca12cc08f81b51fd5047e66880f702b5046e02794610072046c6f740bb8b82109421784351dfe3c0423f852b017503ae07582551ce903ae0038dbd01d6) (ReplayFast.packedGroup 6 0x18020b7d4b115d5056e22a815a82cf0e3c925907482bf0cec7f9415b8cae47820aac6550571054638687f507f60834a82414d81560a220a5d60922ad05262998d24824b581430a411f9cc208b474b411d8d9e4c3208dcf591eaa121c67741198bd61862089d3c9147504462c8868910d504368e78cee82172c0453f826d1541042670589b882070f2c84440fb8afa3f32079c25b1bad03be2f4814304e609d4b7884bf007103ae2c98f0c8187179c309922d12f502ee030855308b501fe2ce8c0480f71cbc404405f81520c0a026cdff19f5010e12d90ea80833f5c877887f0fea3e4a016c68304c64bdc0e88fe2802b1254840400d801a0054b69802d001a2a0402083390676005433f804d00862a12026c6eb0d9e2a1a021c87510ee213cb2394a324964194220812d0d9632bc35a9402805b00b4540804106760ce400a867f001a2a1c02185a12945010e19c833b0cfe2a142c6838c8083010400a800d29823772020ca81001a1b3ca39402d8aa2524200ccecd0a5e37ea00ac00d04f20d246d38019005a198c00a804107520dcc0218e6902e205940bc8db91bf6331402686cf0a7e14bc3758ecd10fe12543fa83fb2cee302a026c03f08f652dc811874501ee01f2021c00d002a369c54090fb07f501066d3827906923b1c73f8a8107f61fb43f787cd10ee1bac359941f04f23b1c29d8041292241949d394b91095010613c822b00dd0056016866308f6197400c8da7001a09e41a4804d00f601041d4805f198a010c00a8dfb06fe3b2200ac47b2ed21d043fd873f0ed65cf4b9880151d9a12542268eca8087010c01f8ecb1b7212540af8ecd021637ea02fc05f04ce09ac546405f88f60104106861d0a76017c0c1838306fe337c079828f1de1017e02f80e901da03cc9a08c8c80bf11ec020815f0c3a017c03f80bb195233b467186352e6214bc66787730eea08f4848880b22ea0a4a05dc61d2ed20a3c39f876b017618d47a597311c2d02ee70097311de901fe30e86330c7233b41478efa80bf11ec020815f0c3a01fc65481ef2e9a338c24a8ce103de01a4106847b0c7211bc66785c909be0c54a48805f1e2e483467290cf196501fe0af847b0c3a5da4147873f0e821dac3fd807f018602ec31c8e011de64ef422786a513e9030e27397311bd2383205dd7690e821fec39f876b1e86383cb58973c80ff1dac30e847b051e057c29d849500fe3bd4707837d274a4ef203fc76b10021a4430e968b2e62384404c842f1be62702020c20d0c3a14ec13c8ec70312062c66e804101e65da4147873f0002200431a86391e6e3cb4ba384e708ca5a2c2958de9084a3cbc7998f2b013204f4a1d851b135d01ee106853b06e60ea44a2818a809b00b4331865d0c3a369c1a484a3093a01347958f2d071651846b9404d805a198c25180190a7632e2016c0191b4e003413c83491daa3cd454083a906e60134016807f1c2a02ec0b9807b1b8d02ee13c8f3500fe083429d8183014304ec037407f870605a4666407b84ce043c441876d212601eca3986cf1fe61a0c59d402d86e63cd413c8ed50a762a34a99826b005a33ac0b981691b8e385408788830eda424c56f86cf21ee01ee0e18130805b08341b98f3500ee03cc016807b0306385439f812d03de1dac9de81490d9e0d64a01404d8692369c79a83a906e609e476a8a81001a0fec74487ef02e205940bc88771b8e385467586eb0096043c367814d20461d1402680f700f501361a48da7001a09e476a8a8107f61fbc43b86eb0d9e011e1318b3a805b0dfc7a040199b4e003400c8c91150100666d38279069249ac2aa8ed0801b0d2413c954f158a49ac94d800d2a9e006454885a516350066aa783491d8e0ea41b9847b0c3a00b45608df900321e9c85182ad0e7e03dcb6595c127b100b66fc91a0803337e43da87a7219a0aaa006d54f04f22b14935800d2af22d4457a8c1328ee4d5c66b8a7a801b0d2413c954f158a3b1c935847b07524a6cabc80470e1a006401687f50f5a1f0c3e98b5115ea31f465a82ad05be0dc4280820f0019011e39e94b4805b2b14abc8e0880332b04a588c12801b00fc0e4400b95260db2003cca30562543a000c00d0002001c2338efe800f003423d80071b7a0064668803f0016030c781400d80163c0c0068eff00323344b6587330e7e1d042dc87f700fe3a842cb8f06801b0004216847129b63c2c664800d1cea3bf407291f0803300041678019000e149a00cc00d02f639d2000c0470002003473a800703f600649b0852080333c040238f050002003473a801902c6334424380071b7a00fc07b807d0e7e1d043a687f7005a3bfc0aa804d001a39d400081fb1e02002c78180071b7a46642648e4d2d2a4d52026d2591ac9011e0068e7502ce000200cc00d1cea00040b3801919a206d402381511aca016c0168efe808f00646688f011e0a121c08d8001024a001c6de803f036a003473a800b1e063c04215806d012205446b2809303aa393408880f7005a01f477f873f08621c9c11d80388033003473a816300033c040068e751c06011c000852f02f63c12000c01900163c0c780842b09c201340058f031e02380c00c80a1244211ec21584e1008e001c6de810f00da024400094b724860dcc7268efd229a3afc02584b710261cb411f92331dd902860058f03085613846df404d9b76)))) (q (q (ReplayFast.packedGroup 6 0x444c44f87f50016163c31e8bf5041e0fdc355884a801754ec44c85b90c7a002c625440f8b321b542dc844f081e140c60f86932a765054a1088991842002c5f0440f889e16e4773844d081d113e2818a4a889b063c96186930a06307a207c5031831086e2f4801b265a5dec353400b8a1a214481f861d266655742ab94f71f5e1aec9259065088204d4a11844d298650b4b3f840f2cde12f407093590d464b4c096953b0d26225c826844f0c7a0504498821b0015113ea4093a71095113633e860b290246fa225c6df20dd1126368927a85530aa465f4443ac6e24fa21dd03f10ee4d1c1b5432d865a43aa21ccff326261c34195825b0fce584c17f44378b0e165ca9042918bce0a42219c6850b1a38b2218c84b112e1fb443587d91fe60fd419f833080e71624284859d273a225c427883300e6508a1fcd31b07f1109609e81351f8224eca3f44098e1e3e6cb074217adde085a02fc3d500bd100e69a8bac87f31a1c8ec43e5a31a50c21ecc45527bd0f261ea83c8877f0f3c71d43b98d7616ba1dbc68928a90eae2f394828407080c27d43758d1a0dd21cad22511b90e4e341925a872317d46e9438d8bde19920a3c6dd028d0e2e9c485348713586c1158df7255a1544974437f86fe0cbc8a38ac30a022b221bfc37f15920d645598a01041e1ea40d7437f86b22acc1978fd1152e157438f837f281e4c6410687cb0bb23f4c981437f865e3f4454b835915661574500812d20ca2b1c0d7858b13050d661ac832f129e2b340d78a0107122b242c7837f237d0e2619783878e423a0a1c1d47b08b50dfe3408ac286b3155c197cacf06b2096c13880411b262b0c567835904b609c4020868500de0cbc55990ef10e621fc43b8fd30fea41b41f996470b260cac53e8ac686b32b3c561835906fb1a043af437786ba03bc6914359959e2b0c1978ab32db6010413888e70b122b1c36593c9051e2a940778a82865f2b3c170825b065e4f24552432f959e0b8412d80ab21a22a5a196c6550ff241fc347963686172fb419c8b2885db1a0461042e3841e1ea20e4c3d311a5050602081c916d60bb451182e316ee09c4877887510ee1f340a042e3a70e0bb451182e30e3e19545ba8693152e4bdc03a8af885db1a042c8927d10962ddc44b865516ea4e74280859324222dc20e4cb6b152e072451182e30d0249f45bb914727450b8e2c691f916e107265b586810b22212c3f681c9025a0b8c93e8b7685c753dc39b8b5f11e62dc20e4cb6b0d021644435903f05c60dc20a0c25b21ca2d541e78d3906e20dac5b7812d06a6068c27c911d078d0106176814116e6010461d81c918660cbc1c98bb285db30bc0208c3b0d961bac43b8d39183901060a08b7300822fa48a58c330393140460e41418282164c0208be9238e2284619414180822fa41b9826118760d5482e9045112e05043e69319025a0722020cacb008230cc1768b73114256a2020c2ed04c230ec38f8b7300820d545659739042a2c92176c30b00820cbc61d404197660bb41bb8c3b27ea0104a7c927d0b7a30cc196835914a50dde176830b9fa20c2a176c30b17660c448a38b731b6a294c1bb8c390dbe0df461982ed20750df68b9820f0fba4ada196c32d18761b2c375887f0fea230a196c30b2ce60cb21acc2ed06ee0d6461c4377a72e2b2a1acc6e306b240ec61d4359abb63072185cdb518660c2c2c68c1c869b52640d7433186aa506482e929f207213a40f88c92865f0d743658331069a0cbc87b434d8d961bac4398fd307b23f5c65f8be90d2230e4b8189b916490cc636586eb10fe1fd44398fd306ba593c19883d91fae32fc5f4869108050cc6b2f8c2f0b123072197c9892d0d0bb6176832d964a57bc56542ed85da198a185c15f15950bb6b398a53256a593c38642d18bd2050cb78898c859f063cb8383b0857338bc90042b58d1a0dda159cb1f03cd0aa62f088971132213c42b942308fa3732149c3cd1661030e37f86df0d1637c406142918dbe19547628616851f1bac43a887b0f761ce4142cfbf03a24f52133c2832171095633f9550848b0394260423d8e1a1f9c86583af0762167c12287b0838f1a0c44541c5847a1a1c136833905be07141b881c1038e55820e2c7d30f9a1c343f681c5196908f613686870f7a1f0c3df903f0fe20dc465a81c30e19085e07788408417492c9fc929283e70cdc13190f329c507b6555823b03e62aac5d2833b04762d6410b8bd903da2d4c5eb41e19556082c0f08bd4841718fc105863d17b1082e11d821683c308ec31f823d17b2082ca7981e0847f19fc134944b0c0508f611d8b4916b108ee31f823b17b208f4096863d0aa62f548328aab2c2e52c211ecbbd0d0208ec5ec863f0c7a2f54555826906e21f44a588843099a180a11dc23b047a2ef434093e3027651a211ec23d27c62f1c36786eb280621d435a884f0f9a0dc412d8bbd2c2e09c494991ed17a908f63408bbc84772ef431f812d178e1b3c37588770d0234e45e790fd142a110422a949717ad08b666e86ff19d50866134833b055a12b43d34205888e1a1413493b92429078610281e0842f2d64109d26d04e1082e0f08aaa840b07b40f9cbd516b226545d241ed96b22e9432a833b2302096c9c541e197ae568c4ec41cb892a492a0e4d3330aae0e9c51286bd0a4506de34994de832f188c6d141958b1a) (q (ReplayFast.packedGroup 6 0x1b0c1b28ec3078a01e447e8e410b8639520cec19d05a60234047850112860ec43f3889f21ce267a12ac08d011e256c49e858d0d0249220cec0bb01520b4c8fd8089011a023c0f683b10fce227c65f8575097e17bc0ce94171396164c4be905d12650676346808d011e0afc13f8e512c5a499205dd2a50e1e02ec12a819d0342029c054838d0ce619e415f89eb1e190956165808d0122023c12a8405092714044a189a120920ec2217c08d011e434c21783b1129110be418808d012215c2202c0b5017a02fc060808d047b269c4e881ed0d02162411e425581764a9438780a9033e06661c68142817706649528e3303aa076405480bb0afa3c3480a86e10dea1bcc929818481774a940cc82e905f20764054849f05d21c3c04480bb0aea1b7c2f79087291227ba05dc61d265250a4290842f017506669528e330e1e07640548089011a023c0cc8435080a269c12a81ed07621f9c38685890a6a14844e885250aa6464c7864435814e02a4169819b033e0b047028109093e0e3477b440581124a94719870f03aa0764054840509261c3c1c884bf085e06cc25386fb23b5101604492a5033238cc38781d503b2029c05483d52256173c01b80350bea12fc21a907703661794337860326a6101432f87530b79180ea0386f92c3d1796883909e8b9f02249528e330e1e02a4249c5cf213e124c786912f0981124e05384931bde067425e87a31fed173e0ea80a907aa0afc15d8671007250947ed81270d8e1bcc74e419981520be40cc9181057e10bc37c893e8b7b320c1bf45a7841a17722d2c08b011e0e4a2cdc7e30f7e0e4a2bcc3932ada32d21dbc579070e0eda2cac5950ae50ede2cd88d90b4a247c045808f0b7a169c1e5895324ee1f8c3df8817133227c41db81990d064a3a2dec39d0b5f16444da45a78b6215e22d2d5a10af1166e2bc95a10b351686b53859f8d1a0b0464a459b9206247c2bc807113e2023c3da45958a1227322bdc553018515e627385498aae030a0cbc5750a92022c0478d710cde065a2a4c0910116366a291c58f0b1a230227ec9b50d0a085c4f844e793d214044da43b7888202441db89b4862318d4aea42618bf21b9c14488bf09ce148c13083d5262e14d4a59967d2326152418885790bf2139c1448261117e0f5498b85352966464cb3e85490a461a1422089a50d1a53ec0f086eb10ea21fc42787df0fea180c12d84fd181a51245ca44fd8a4617e427386e70512098445f83d5262e14d4a5991932cfa152418894fb0dd621d4427934b0bbe05149954261a982139ca31852309ce17e427e82608af316348814523a982148c27391c9163915262a2912b131a33da2a2c2c10d1a22cca3290210ced14d636085110a1a143c24f8e35079200e2291c8bf0512141637382b489cf22fc273828909f717e427cc6e70019139e1ea9317213113866f783d514fa3c3c7864281879e143480f81a3050248d449a44df812e026406b80d926211376b77868f1d5a529401c44d3893e09f2252cded05fd128688f8306893f00dc249c68d0bee124a24dc097056d124e15f82b688eb00e449a96b8883751e413e43a78a3a216a192cfa50916346215bc675286a19e2143c06100a612a202ac52700aa37820f9c2472d45046e8d784f123761964808404784d2011a081c85b21023422061c3a70e421c248318103070e030c2fc865b0282140c15b40c3864a0e1c08181f30e421c1435d86bf0d7a1c24831900108ea1a4c22080c30b3243245be86811d75040e0f983250e421c2483181030052046a081d209298e106c7fe81030831046e39087090236196c249837e82370c941c3844103e6046c39087090e0a1aec4709063050e258ca1193d710a9124e470832521024c3a248d5af130111d654d89bd17090c9639091e8850f0a1c0008d351f8e0c94389867483e71c8438286bd03e6147a11fc683082507ce69092c102361c8438488e120c607cc32d82790882124423a8b4f16062a3c1aa823e88eb11042498aa308ea2bca249c6830882098c24993d91731124e1aa904f0b8a3b6a0f9cd2125821c8438488e120c6420432f860f09262e545778c3503e62d2a249c7210e12238432f8e7d0bf21c844708d210236418c2818b2702821a0c1aa904f0a02124a0f9c35504c607cc76c84871db5124e2c78fef14c112465ca8c7b169611d61aa826d2cf1108e19b938c88374824a638422864b0c948d3841a82371c84382812d1151033608d80cc88d314442878ead04e1119e02085432926010222ed0e903c1113e19d8a46881f0dfc19b954487ef2a1419c8ab486b3549454542e3a1ca0782061ca9f01862e5c31e8b9329623eb48c792a68187030c5c98ea727fe09c450f825b0ebe1a045bd40c38cfe22fc8c792a729f643da005c50100160b8c061400b87ee163c2cc83590016103c227905d112e45aca798c56889f53cc9dd8b7e881f166436a871b0b1e225c44f916b0fea51f45fa435986b20b8c2074359836a163c281835929620102061c3f7036a113c061840f8a062f82061c40f0dbe19543908469266e030c380444f8c7a0fde22783f7089a16e47de444f889a163c9fe8f98889b163c9c043f78016163c9ff83f7222620d443b871d02b606ea1fbd381189d002e2c7953b244e225c44c883310ee444c38e800b189e4ffc62c400b8b1e489ca9d88971066) (ReplayFast.packedGroup 6 0x234047828113aa09541e6894907621f8481f8c9711e10a0614080ba847b08f495142fb811a162cab442818b160234047828110761f9c1d882552ad208f2140c08d0122023c94a8255047a22f44e14255ace2067211ec3cd128d076e1db895e8177000c03c88c90406000c46381d7107202ea0ebc08d01224a5446240bb833a1a3438f87e524ae075a03cc203033a000c0468091011e16e405d88c7047a161c2b8859700f220ec45a87e703ae0d741ce82c11312107c0ed40bb8406023404880bb24721e0441885710b1e10bc3c2903f0f12080c38680030112268402b868504b62754a2b8377125d02ee1db80ba840709541db80bb04050956046808f0406095491c878121a60ec43c4858f0a024f044a182171359095610180030a02230211ec003079a095414081d7047a2312140c08d011e48e43c08fd321a60ec4873894684ab0edc12a423d8fce491a101c68d033a000c1db808d0116080c45d896b0e3e495c49e92770fca1e1c91e812d12b616440e742038d1a06740018203079a085ca0e89a713c21a144648591011a0244045886f0e1a205c3c484d51936073a101c19d0006080c45b81e1011a022c4a186810b22222c3c381cf025a48f2101c003011a023c1d890d30406232411e89a68407023404783b10fce227c65f8575033a000cac18203118a1b549c7869106b6233c3ca88ac8407023404783b121a615840ce8fd1047a47cc101892a847b1644aca4203825a41420ebc003011a023c1d888b6833b000c46c85af033a0edc4bb800311b20234045808f0406247c1c987c10f0e075a101c19d076e25dc10184fd12a649dc3ef8fd51205080e10187890e19080e0ce83b712ee000c46c808d0116075e0e79239025a4cf44f4419d876e25dc00188d913b6162c003891f000623641db8977011a022c4ed858b033a48e44f481cf025a024404790f10a0e1b0428782cf1c6a254a0cec00311b2162c04680910f0220c42ca400383ae1efc3f883b7000625dc0ce891f06720fca0ebc003033a247c1db85a512ed06761db819d05a6000c0eb89da83cf15341ef41d783ae20c400189b50b1256520efca290ae9067600189530006067493b87e51072075cb0d89da83af000c0468091252a27320cec00309cd001e045808f03cd000e1db9147000e075c001819d123224cc1aa973911e9067600181d703be001c0ce8915125e0d54b9c88f0833b01e40ce41e78d0649ba0cec587011a02440ce890680f30234048857121da5902003c00700f20b1c1ae86e10112079c4a880351b9d079e0f3805b29a1079e003820300f20f3c04581e7077a0e946c04203800e01e4163835d0dc2022458f813f083901e600381df074a0d741e783c70122022c0478f1b1ad64b6c0ea8f1f011e36a403c89d083bf001c044828083af02ec4b5419d838e20e42b84007833a001c1d2808d0122023c72e8f1b284e3d5a0cec00700060244045808f07ce06740eb89091e46363419c8f3b062e44620ebc003033a023404783b10fce227c3f187bf0b4a24648738912833b023449e896b124a43843f3889f21ce257a003c0070b26000c0eb81df0339075e001890b127a023404781d683bf023404781df03da0ec43ef8b9d11e9077e0ef87ed112e544487388ee83bf022c05fc08f0f760e4a003c08f000e02fc0ed83e71e49076e1d28f1e83af4f940d9c26311c50676046808f1212442c36a8912818307842cc8946817714044ad40078176000c3378fe90ce2001c060819d036602f42ba966f1f7506cea4a8575123a3eea0cec1db0cd21c5437c86fb03650306001866f000e022c6d086a9069235f205ec6df27b5001e00380c10cd2000c05d8349000602f4045819d0b861aa46aa8d7f03ae39aa0cec08b0b7e1aa46bd40078ce219a4001866f0176076c0ea8715017a15b42e1819d03661bec00341b3a8c257ca0cec6f91d79030605d8003017a19a4060866f011616fc2e18d9f1abe075c38a86f91b45030600180bd0ce219a433781db03aa1c542b685c31d7a16fc37c8eb8817702ec33780bb0006023404586690ce202fc6a98e650ada1aa472b40bf800602f42e185011222256c045808f0af102ee001808d0116023c72a80c1017e394c2df80ba8183000c05e8d49011a023c2e185bb1c820e740ef40bf811a023c37e8e4e817b0234045808f017725ac0f689190b360ec2001c0bf000602f46a8808b0122023c6b780bb1b1a0bec4d540bf8176000c05e808b012203946a894251b1902f605e80bb2322000c05f80e501c613ac1f580c0817f02f405d9191000602fc37086df07ce59bc060c19d036603020cec003011a022c6a640bf817a02ec8c880031fea13049b38035017e06ccb0180c18116363c6c58d410a6626fc2cb89ba817f02ec001808d011635341bc8d4a817b46442d640bb817602440458003011e0b046b740bb858246440018d49033602fc05d82030cda02f205fc08b011e0e946b540bda6ce5a643709586817733dc01584210cd61e7205ad2771279000e16580b5017a02fc060808d033a000c11e808d0122023c249400387aa02ec0ce80a701520e344d38681000501e62ce89be8007269c4e88589014e02a41ea81b5016a000c044808d011e4a0434682c10d860d741b28ec3078a5a9c4998079065247ac720951d230e37921c6c089011a023c940868d0582))) (q (ReplayFast.packedGroup 6 0x3df42e4848306fe023c0ae8e210a5e00440f781ab0371023e74b85c91e6a36246e880a305d6487c3a88791067602da028c003000a020c26d806d020a3a5c0838f3501d24d4c6c4816b02ea38846e881ef00a23e04051808f2446487c1f883730e963d74407935d061e3e12051cf351b12025e16582d52662446c76f405183de170c0a4400580064d4c6c48087229a5c5c0288edf1eca37440028f81012e3dbc27280a30e9e1e3c0578f7d02d605ec7108df51d2e0bac087853301da32f490f8211216a3cd416583f106120d1a057c42708fe0b246968e2102c63a5a04bc0051f02021c028801f2e2e4d4c04b80af1eca37447be8d89016a058c71093af0eda20448498ddf1cc207e40d690130ac23ddc265842909c612d205acf651ba23df46c48e9703e217040788f7725263fd204bc08700a23744b8b802326a605ec175809708e102be0438023015e11c2002c087004600148d78f6e800b4d4cb8b8087003e008c02880051ba23d946c481b505d606f40bd816303fe39847be8e21035a4d8c2b08f77099646bc7b7847f0a5e450a057c1b52e2e4d4c04b80051edd028e402876f26423df40b580a31c410016b8b8f65010e01446e893531b1211f4002409789ae3d946c484eb1eee4de42148d172355024625096b2811f4d4c0ba8d89259e102c6e8408d8642025c494968e8117568c1b540898dc254d203cd6e72abd001e59095848007000c003887501dd001e00380ef0005001e00387df24ee000c41987cd01120234048894301162424047836b28ae1ad41a989212db6251c03c85e904e24f3413988f9250e15d494a8949041611543138940811f1f7c93b80070006096c138807904d2237a045c7df0f76000c045808f133206746538078800f20cc3e687bb011a0244045808f0352001c057825b06e20dac09686b7252602d40ce82dd038e268205ac08d012224440c58914815f001c0d4800310ee20cc3e687bb0116023c138806f29ae02bc0ed89991222004c48a40af879e022494981a3203e04fc09b89351aee00e2003c1a9000e000c43b87bb07e20224045808f088202bc138806f079e06cc4cc89110d0a5114b238575122a17bc0d1901f24ce35d449a8db11df24272057c44100061f343dd808904b60934030837106d6515c09683531962077c345845308aa08f405f890f1226150405a80af28b604041e78e7120aa29c406e82b6816b183c22a8091011602d46cd8d9d1b12404c85b8197070a3a9211ec92b033a241a0efc91b033a26b20d4c7cd000e000c4398fd307e202240ef82d300de096ca3d836b06a64a040d488e904071a4478941df800e21fc3fa81df04b611120efc7cd0006073c419836b0d6a1adc3598fe703b7023404889ad031627520e7c84104b60dac1a981cd842e348a0e3c70b0ae502fe04580bf000d06ce3dd80070116023c1c9891a833b022c047971c831716242b940078006001c077c6eb0d96000a05ac0910116023c6cd866f1ae101e693b894c800f001c03c80b500060a2407795a113c214044d6418584b601ba077c0b510ea06143e68089108203bc12d94ed1a4506163ef92770f9a000c4908ca728ad0306160821a816b000c14480b51236241c13888750f9a511a05ac68300060a2443a87bb0116023c16e825b016a03043dd8683011e022c16e825b0fbe49dc00182890f9a01bc13883d3126e25344d693190346140409681e304622782060c00304e2275205ac00310ee34e413889ac80f3000c0038079298221d400380790fbe02d405588750fbe49dcad08184816b000c0a69277121101e643a80b501561f7c93b87bb11be0304484868304c601e2060c0c10d2615d4371868b0fbe49dc4198089011a02440c595a10eb607842b8894881831f7c93b88df0006229c9df89092b4203020c5ceb3030b250c05dc50103c102d63ef92770156253203cc08b011e0b62003c07912161a0c045808f000e21d43dd81b305b901e6001800710e63f4c03c8fd7197e077a03cc00710ea1f7c05a400780061bac367895e8007001c1db88e3000e0edc001892500f2242c0458c248007067405d83b700f2001c046808b1fa225ac2c781c7039e04b40e6820d074a000c2ab9065030a062c2d694ef28221cd46a941c781760edc003819d1fa225ac2c78787076e01e400381c71215001e03c800711b602ec03c800703b6246491c87870fe623ca0edc19d0e3e001c03c8fd10aba241c46d833b000e01e40ce901716a609a42ba81551235001e05d800703b6083410788f5227e06720edc33901765314046808b011e1e0c3dd81cd0e160b6a003c26301760ce4045808f07261efc3f883fb0f7a40fc1b881c3000d075e82f83f28177000c05d88c701160edc45d80791162023c1c987b91062075a05dc00301160edc45d80791162023c1c987b921a649dc45b87bd207e02ec0ce850d247a04b498c88b528ea4acc2f488ce8177000c464852300060edc45d8079000e22c203cc07903b6080c04689d1012202ec94a89be817701e40ed80bb040627442c588312b2a269a0edc0bb04060edc12a823d12ca162c1db820312ca067438f808d03b6153c96181550d2615d211ec19d04aa02ec04680910116023c140858b05f608f41d882cf0fca141c3c381cf025a448a11ec19d0e3e08f2140c20311e2067438f854f02aa4e5c2ba42558406) (q (ReplayFast.packedGroup 6 0x2fc5f682ed16520c2c1368dc111722edc5bb83cf03460d741e382af11560402176c02d14ae02fc169813f008202fc5f68bb70f2a0cba09fc02d14ae0bb405f8bed027e0f543478335068e10e45db4347805a295c015813e866b30842c68c37005a295c2c4961b186104fe610802d14ae0bb405f8bed16520d1c0968335041a32d43f687cd109616342c48c371862156c5db813f21c90cd61a3812d017e0c2c5948335017e2fb4b818c21005a295c05f8bed0b1230c49208dc1176d0d1e05f830b2a2a0dc43e687ed02010cd6131832e805b02fc5f6802d256a30840dcc681113900b61ad8bb7005a0cc4020402d85da02fc5f6837f005a06e461b96e70fda23ca016c02d10822ca20dcc02d1652266c13a81b8805b0cd45bb835d017e2fb419c81c500820dfc09f8dd7005a162c38c8c3127aa14349438702805b02fc5f6833900590cd605f8bed066a0bb41858c210b223fca19ac0bf17da0cd40208995065d0cd61e681b513361a3c19a8c370aa203bc01082bd04e6500219ac2ed017e2fb4b7387ed11e60cba05fc335176e02fc594834714ae30841bf95e122ba037219ac34714ae0cd41adc59118410cd605f8b290d0621bc3df835b066a2dda1adc0bf165227941578b6d06fd02fe05f95a1186d02fe1a38a570b1e06bc45086d500162edc17691bf017e548a1a3c98f273d0cd6209832e866757bc1bf4331a9620cba18bc7cd061f48541bf43098db6416c82c904a83ff1a2c2f486e72a0e19840ff42fb86c635da175c06f04b61f3442590e529990b7e00292fe85bb41942aa838325250b6e993868116f90476518811d14b10b564e09064823f1a0c34582cb29aa212c43788610f7e0a1408f86930375047eaa3811e859f037c0308ba11f2d0b2687281ec816b43945574061816a31a416481bb04e2096c03090d1170d018605a8c69059206ec138825b00c2272487788750f9a43941bb8bca859302d4634863d035e13fc62240b5816a06ec40a8ae0816b02d47e88c6515c252c42c68c4484df431c86640b5970e02d46228c6505922ffc34082cf112e226444f87cd10961f643fa94572632164494483f304de0fd2167c68105922ffc03081ab10fe1c342c88a692ce643bc0dd41aba832417427483550fea1f4c39d83f307ea515c81c80f903e2065a05ac2c917fe2e1c622858d0dda14e43428ff3224e1cec44b80f9035501861648bff167a018463494c103760b3c38f8c651bf20f6c05a42cf80c231a459e826d05922ffc19c8dc11796071453483cf139237e405a8c450fda55c42c4871518ca321c62f406185922ffc59e82cf00c23f4416a8b86859f2cf4167806180c206ea167cc65167a0b3c5c382c917fe0b56570833504c64e2a167d3010a0606ba164c54905aa31a416481bb05aa31a414490ef10ea1f3416742d58376018459e82d52dfe319216cc5252c32278a16ac1bb21de21d4622858d0d02212a167d0e501562f2a164c26915c10a06a6489ed22190186030950684ab1b4c34985e11086214c96682a30c5109361e78a70816b09b405a423d8caa1b7c81d422d8bce239432542118d064c5208cc4530231082e98487da84073ffcb8c861a83ff049488d41f9879e068c6938e7083b71a0c93e41c7836606c60e385e70dc60d7436381db1b5a06c49c241db838e179c371835d0d8e143c138825b1c6e43bc43a87cd260e076c1c481df06e219f409682b704923aacafd41dfa5921d7a0edc6e3038e02ac2f382710dce1c941ae86c70a1e4c1c12d8e3721de21d43e6868b056e4dac12492c91d5621741b5927d0d662d5ca7e835d0e2a149c1da839f050625e20d8c2730361071e0e396ef04e209cc12d90ef10ea1f349c285e70dc63aac0de86c6838f056c87788750f9a179c138825b0dc61a2ca1b901311a219bc1b8812d2c324c9415b41bd8d8a0d4c99a8524837309cc9bb41b380c209c20d6c27504e1018612d843b113201841018dfc80c30b2c341825b010606b488d805d00c257ea0d6d07f04b61d7c0d6911b28f62b420d6c5e90d16096c15b820b1f4611541bf4083914e10ec34887bd0105000e00184308357000c19841a98006462a031c00300c500ee001803a833b000c85741978006324a0c5c00311d905ee001872682d7000c3b041499a7e078208fc547023e13fc09fc26306fd047e27f8b2882030fcc5f64083810637f2078d3c91609026e59f809b18d60ce40168ae281372cfc341870d0fea32d4106886f0f7e0ce40e2826d14d64c4c65082df179a04b404d974481df4e149d5852081d35b040dd40dd84c6108a05fca29037502de2cb859d170502d63438e08815f2bdc7a440a38dd621d43e690e503da14045dd409781a2034c49c408f8a0231ca041c2af16d901e663a958318dd01a6aa19539162501461168ce680930f3ca0e40098d06083c03c4005a6a6362400280cf01a603a408381051e6a0144041808f02ea057404b80031d2e38840f780691efa17246c48049036a047c68f90130ac23ddc26c84c900121e343ac833327d50026408874d096a0024a2e404983de482c02491951ec9023e002808300a2041474b810726a636249678dd101460bac90f874f0ece023c6858e20811f36246e8921f0ea21e440b58f7d0b92467c0f88f812362404c7b28489074501467b7800509b6041474b81071e6a03a49a9808300a2) (ReplayFast.packedGroup 6 0x113459b4111a1de21fc3fa809d0222290c536957103b5044608890ef10ea1a0cb7341118bf243bc43d873918061a0c0e48282813b06fc2a4823b013a43bc43b806f04b64f240558bbb146a044458441bf847a29740df423d847a152411d90ef10ee29b44408c48837f1a3404e854904764efc348823d21de21d4a0a81bf22d64d44141cc71038e31ba0dfc68d013a02ac11e8549047643bc43a87df0f9a4d4453681e108ba31c41ab81bf14ce5b0a133c269095908f604e80ab0a9208ec11e8185279108f62a4823b146a11345e2423ba58231cc11d8bd314e6002c630423b84765b4404e423baa7a2bac5a3868310d640fc04e95e101562f4a0d4d53d02dd02762a481a9172229cc11d8b4715d6309404e8c4e847715240d48c4f2b42023a0d4c1a90d9601bc12d90f70d0243445bc41a983525684773422d8d061a0459641a983524b0410986cb144e2e2c57e86831bd506a645f8b8d03170614868416b9776478c6264141917e05047d5806f17ea1a0412d929e82a31f4c0dc4141917e1b44375887f10ee1fd41f98141089e282a0a0c88120b62b5209fc6cb1fae41ac9e494730d32012c1668796817b17bc22580bd0e1e040618f96c0809312240034043901605aa020c0e321b500b615d9609226d001e0168043070e010c09f802d028205440038a3f00922e7a003c007005a010c38f854f06fe05540c58101008105060a08151800e00b4021871f027e0dfc0c590e50fa21f2c4218fd321a615740aa8041235a36bc8fa41418282010c0168fd1000e0dfc0c58b9f202e2d520a0c37f02a2001c021802d03160504a2b8fd116bd05060a8802d000e010c38f813f0fa240fc42181410b16495c5f28b0d0a9e492c0aa8441276a01020a0c14110d5054601680431fa205420c5c13f005a096c13490eb00810546003802d00861c7c09f81510082495c0c5899506fd062e0e28af882a3010c11e802c800f001c5f58043005a001c09f815100922ed41999673164d05460038a5502a2164460f4151805a010c2a7800706fe0cec0a88681183d040625687ed0b4e4862021c007008600b40d4854917d5010e080837f0352062c021804108662f82080c02d06fe010c020813f0e420402021c02d00861954044c557011106be25694b10fda47720d4c37f03160cec1a6418b805a010c4c58007186a1b8409f818b0082326487585e708b2114c12d8c1b1b6224ec3408c2d0b124c4c650823b025a51d4752828a83170dfc016804303162f9c33f8007186a1b8409f8269067612b43d388610556099cab1418b805a04fc390837f020352c47f78dc2808700b42a4810100862f9c0c581a9008228fc2c781af0b322d7c36b802d0dbe04fc33f95230d221924b6041a9827e00b419681008317010c4ab8be7020200b436f813f0316010464c90eb0caa179c092814108a6096c5f0858d26262e7c4a8862f1d89062e0218b5f17ce062c5f2867f184d062e8c8802c82831a045f04043800e05049d180431b86000a021d3a3005a062c1aa822d036a261c080813f035e051c3e6828328ae010c02041478fae1fb444b9039028e0fcc82e9419062a03e42d181a885070c5c9d1422da746040401683f50fda1fbc3e687d906aa515c81c825b05060c3c148804083174e8c080837f0dae00b436f95a90676416ca7287ed0d22062c02086550459062e2dd916a8283062c33f8140831704046da86d7005a1b7c32a837f06765394348822c820300b42a48007035e2dd461a8beb0b3256a41bf4007800e1a041bf8101272e2f82003c18b000e46fc0d7418b83160dfc00394b0831700b40c58fd106fe00a40a04263879a03020c5c37f02021a4c003886517cd0406080802d027e50b2080c2d70201045638687d31096225c3eb86d30bc2101ca0c9319251241748938ff3022a1a7434d853103150726349952e820304042a4802c8203098c5864007800e00a41bf400784c600b40038af905ae2c340e48fd10201072609f81c90059001e1978007254a04fc6e1830b16aa288c176935116bd0c2e7e8802c800f00b438f8dc3065e00b4390871f0e22159418586930da6001a197c263027e00b4a6182d7161a495c38f830b97ce16345f042d7a72e0dfa12ac5e10d261c2c97195bb0f92225c44c889b01f209542e3884f10ae1e949e58dcd10461334b66426386fe1a4c4c093dd10bd06c634986d30672539209fc1b1027e098c5f0868d05ae098c58e42ed997e4ad444f4007800e32fa16bcdf9173a0dfa131c37f29621a34a3885f904f204fc1a4840f09a213142668d611d9e44ac765413f8d1a0dfc09f81b18d16010209fc02d018604fc58e81b10a022c8a0d8c54f005904fe01680c3066e1ed41578df90f4e2184af182830a9e52c44c0869110c633547ce40eb813a3092053c0a7015248041ae8e2f25025a9c0cf840c805b00b407590ef008221d409f916a82af2f8ca7c413fadea0cba080cfa1164503ae01680eb21de21ec39c88750f7609c412d837f01e326040e882d68107098c04140eb805a0404075825b02ad03ae01680eb02020dfc877887f0fea03c4055903c81d7040401681ad21de21cc7e988750f9a21dc0d8950704b6439413996ef06ee2eac5da8d3911024e745d780eb145d04062fc8141042600b6610813f008200b46188589066102feabf8002805b04fc020802d14ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7cb0e904729f241b41f98fd703ea0c4c07c84e90f61027609f9046811f1b442248899197e06ac97a4083813a044404790ef10fe1fd40418c0520b62b9a041c009013a020c1ea9567011e00ac0d6849f011e09c412d90ef10ea1f3404e836b0d664ddc0514083813a01a4041808f21de21fc3fa809d07e62c4a041c09d001a023c877887b0e7221d43dd808304e2096c1424083813a003404780831571044604e85f9001a044404e80090d1a3fc439280090bf2486a088c09d00120f54346849f2ace3fc429a872501d337640f340bb9fca43ba04ec08f013a02ec07494c1151103a604e867f2b4248ec04740bb8176023c04e80070d960534170825b2596111cb5f8bba8177023c04e86cb001209a4ab792ca813b03a404e80bb011e044458480ab04262bf2088c09d0366023a079c5e90d160adc96982450be503a604e808f194e4f2205dc08f001209c412d802b00e24f2405d8bba813b0274ad08009013a08c4573808f07a62d0c45386910d2631d42f782e125a209ec78796691f6a19ea04ec08f21de21d486e879f1095023e0478c7702de313c0d48009013a2e44a5a808f18ee153470f8c09132a2baa04ec09d0156027404789dd001203a4053853519ee51e426940e9811e003204ecbd3189e023c63b8685013a001c223959715d5027604e800907922774a5a854d093e0f7a04ed4b50012027466b8006813b023c63b8b4704da2f4c6278685088e34da047c08f001200ac627868115d62f4c1ab808f00120274a5a95a118120be419d82af03ae0eb204ecaeb011e313c2808c732b42057c604408f8012023c0388c09168e313c27f800702b606c40dd408f811e313a03cc6910d2603a2004c0090222027453980792a7a1c3495a8bd310d640fc627811518ee073c5a3833901e6047a0d4c4ff000d04560048111035100260048fd1022a289c2ae871f00f2070c54e8f3d2962212c5c6886102aa275c5c741c3813a00247e8811506762a720cbc7cb0f9a3f4c3f6929d20b9045604e80090aba1c7c08a939902d7164c2ea411580f2027405f86d706aa00242ae871f06760cfc08a8cbf2832417434b85930bb2083473b83f50f9e1fbc0cb87d903ee4a2208ac09d112e227c3e687f526320fd40e18a06813b0274004811118123f445b28355022a001cac18c070c7a30144ec8ab8822b02740b58115180905ae04e8ab9013a00240888c091fa22d942ae871f02aa05aa08ac09d157200240888c091fa22d941028bf080f301e408a867f0d062d0a08ac00900f204542ae8fd10e3e02740aa80690d062bf45898b53168904560888cba80f3044400480790e3e045203cc0790cfa495a03cc1110012027403c8c091fa215745b2867f180a055455c816b8052301a03cc079022204563408c4e80f300242dc8fd1022a19fc5378b8d17a2317436e816b00f231d436f92b528561d720b5c0091fa22e341848ae6822b00242ae81550d0204545748aa905da281a08ac0090aba05547e8833b02d62de2088c009022243bc43a806f04b61f34427865106d604b435a8c432bf5044600486cb022229bc138825b0dd621d43e68371025a5c4c00384ff14b50446088811500de096c13981c503bf16441be41c58012268c0dfc55101dd045604e806f04b643bc43a887f10ee1f343fa8371045a22040ef875f23462fc2088c06f1e4e312c044c25b06f9000e08a800280130224088809d00122e8c521800b17f104460048089037e29940889498837f06fc107858f038a449c34094f9189d0716107944d0cfa1a045dd87a906ae0bb43e7825b18ba43ac62641bf841e163c33f91268113027400481ed180629b495a81b918910026004808915ca027460181bf132a31ba0dfc1bf28ae532412d8841168106fe04e8c030f9a3f52044c1bf0b1e00240e2809d01122ae4a58823f180a2c4c34782630d1e19541d58c992c4e0b42044c58f28fa02fc3f58fd30d4a5062004c1c5037e002404e8b6517162a7447987ed04ce02245c641c5837e002404e823b038a2d9450f8b8b172223cc45f87ed06022e343e68683039e2bf20e2c23d013a071211ec23b013a06fc6048c73041e23cc14087ed168e1f3413381cf18ed08ee0df8009013a08ec60481c516c908ee57586af15c907161098140801300240dfca6d0a02296a088c33b140d002604e811106ba00240df896729422c4c90083e107c64a040e694bd1f9a301400f803522d6264444b8cbf180d06fe088800906ba06fc6398b410dc208ec9be9411038908ee0df823b18de19fc08880091682274c04e835d06e60f841f19281297a3f3400f8035132231c436986930552095483e423b822200240df8b4106ba07320dfc11100120d740df81cd041e163c11d83fb0fda08b4425423b813a01a20dfc58f037e2d0ca588a88838b0e941cc41bf9b5a0f34107858f06ba0274900928105821a341f083e322b24754add8fcd2782007c01a899118e9022631e81da80133b9c04e81c50d06212c43081bf011200246018c050cb6076e281800680131a0c00481c929d231ba0e2cc09001231ca0dfc09d2962071455c4111a1de21dc43a809d022206fc0ed823b2942297c0e28a74847745ac64f8b4283b743bc43a8111037e21fc1ae8ee724fa19f404e916b180a261463741bf917e29ba088c09d0dce1c9408883cd11fd04460888b411432) (q (ReplayFast.packedGroup 6 0x4065fe82690cfe2ff44e38060817b3284a8e810a816f2d74a2f951c811739bc71f856b1cd9021e3468dad24020b0415c88fd276d01a60d5806900a6021c13b815f2dde23e4850805311f2001430780ef02ea1492043c1ab0492057c2f680370d1637f415b80690356014c0af808701a64d4c003824b006e1b9c2868471011604fc09582df07e205fc087408b8c561982041d5d7006300dc018937680d3057c0d58145016e05b40bb80690dce183c30486110222096c003808322f243bc97f885b10ea14ec28e851702fa1f3437286c7202a022c1b397250a02049c1e8821b05d2321408e4083800e057c0d58145016e05b40bb806904b6020c05e86c90dd621d43e68503011502f630784530c125372034d6ef0c1e114c3048611079624d40e6911b206e0adc6fe9655017a158438a83fd00d204020bbc15f035602dc30784530dce001c0bd81a5035e05dc0d041af82be1b9c0d5860f0c121844003917903410696373860f08a63a9459c81a187524bfa0bdc15f035602dc30784530c121844003885b22f205dc6f8919482ef11c432084eb24f105b60af81ab016e183c22986090c2205143738551258205b458583a908e205ec7be40b7828a06ac0af8007016e154428f924b0d82143c684860d02db5bbc15b824926ed02de0af81ab04b61b9c05b85eb0d961bac43a87cd02da59d433085eb2cea143c0188037000e149407781771e2206f4316416d816e41fc0d540b78dce06ac05b80070a1a492c949820b202a05dc12586e51e2218b49a440b782be1b2c37588750f9a06ac12d80070b5a02da0a2c1ab04b6057c003845928f60174afd86cb0b5a1bac43a87cd016f02dc8f081af1a0d02de0049457016d04460d5815f0dce001cb7785e90d1604ecb0c811123c20e2c94981af056e447488d8729034904460af813b2c325bbc0d584590c1e051449f811102fe0012088c15f035611640a281a10c1e001c0b6860f010604420d0c13b2c325bbc01c868b0bd258241a8895125aa46dc6fe82b709de0684443416dadde04ecb0c893f11f200e48fc868b0bd248bc0b695cb1f4505b61ea817d02da4aec9bf8a4f05d20ada0a2c15f0356183c22c813b2c3247e434585e92dde1b9c00380330492092c13991091bfa0adc9c1947f09de419416f83a902fe3fbc37386e5028a09fc4ac8cc12ba2170c76041afaa4e4e520d5c27102bd069602983a91e2105ee0af80070a7604fc67c415f80fe098445f813b0263154484b92ad045637dc91292f92c021b04895805b03c619e4a8185d7058e40a203fc15f034a001c03f8503181501fe0af81a5000e06ac58b8b6902622e9c5fe8541114a4f844398dc500fd04c60a081b50da225b487790d112aa21cc135825f025a20942ad8bfd001201fc2a085370a1604c422f817b0ec506ae0af81a516d2486c0a041a582be13e40af8007034a05045c2814114561504452887711022df20d2c15f000e0f540d586ef10ea21cc3e687df1fa620940d28b8502ae2d6c169800920ce53845148b988357486c23341a58d960f54375887510e621fc7e987f5045e08340d283f3065606ac82e8fd70b26167434884e1001106ae8398bc8834b4344b50947282df28ac5c9844d1709057e6288289000e56840af806f04b605bc2a18181a1a22e4a0b7c06f04b60a24a4086ef10ea0b6c425415fab420b8414486e70452365c1e8800702761ca416e8f0f0b5a3a149a9866308b60c9209fc53b04e2453406980c70bd21a2c8f0800502e64194a368d1482570ea4002410f82d205cc0bc8de31d6e38e46ce8045038203b40f7810f22cd0446345862f05410406b708222817b4604b7786bd0d8a14542be8975221101a6004815b02025bbc2f4868b024a589c4e591e1022200d403491af082a15fa034c1012dde17a434581252c4e272c8c091e1022200d44c880830c9a344434f80691d52001c2da8e45041204ac8a683a680d31a2cb7785e9024a0404b1389cb23c201a410b8111006a2644041864d0d421604b5b81a50242438c9e8813f0e4a08cc05e413fadde3aa2088c039085a03e2080c5e90d16049428696371b62020c8848e99292a18ec07cc2df000d02f620c82030301020e3458403020101a631e80690aae402a034c00723c2460434585e922f201a48a6855710b501a62f4868b23020344069932d1a7a092425f96ef0aae0b52004c0f9017a001c03480830012451c2818c0281f3152404140bd810618f40418009228e020c2bd811101f201a45fc8c030b3216b4041855f00d2259c0048ab91296301c32c80bd1f6e1a7c35089590561044607c8069010615ec1d28bf918061cac55c85991296301a07cc069010615ec60240778cb61a2c3094069810600248a380f900ee01a44ca93fa80d3044403b83f100d10446041800907aa557498b853480ef020c09f80f900120e9403b8083074a3f4404180090b5a155c5728adb27f604447bd8ae90a7a1cac003407784ce0cec10c87ed07f6155c09d80771ab904fe0418009228e03e454e8269035e2e2a088d559219103e6004808301f2044409f863d23f205ba088c0090106451c0888e8502bd05be9f6800680d301a49cc415fab522b9a09fc0f91719047e0538cf6822b09a40d740f981f2044457390dd0f3e057a088d3ed000e18f404140f99fa2020a051d0ef10fe1fd44398fd310ea) (ReplayFast.packedGroup 6 0x51200bc069023e01a400b805d06ba5c241b0835321de21d43ef87cd10ee17bc0a58009029a0dac1b6825b025a0b8403783d501f2571415782bb01520ecc49d818d0082025a0a6c013177e5334b234097ae12025c34685ef1272382c25d414b802e0174b84868d06c20d7c1a986c521de21d43e6935106d6096c03792a50b560dd41ea836b06da096c0968408802f01a408f805d06c20d7c36286e300d2052c170801721f209f20a5c05d06ba01a4877887502961414175414b80ba0d7c362806900261b9ca4081c1056a050e034811e80bb01a402e811f8dce0476628800c813b1b1cb538143014257f202ec09d2e1217bc37186c70a2238dc287811f093e00e4037899300ba57ea05ac2e707aa01ba04ec069013902861e681430582355a04ec5ef0dc61b1c8778875002638dc287811f1c6a43741754069838e01a2047d07f04e101a60ad806880eb105c9e44071811e01d404e8217011e027403a80710012165caf68691277d0276047827104b601d403885b9013a028456894fd0ebd027604e80710b723ee44fd8a030d1249f2050c1a302390276038809d0d061134543409d80e2163c93e408f8026023a03ac01300ea023e87788731fa601c48738ade80eb09c412d807121de21d43e690e5154e16341be407180e201d4037825b011e43bc43a87cd10ee0dc4096888115a623ac878933d08d20024a7e962e80e3023c03a807121de21d43e68a0900de096c1b583710d6a04b4b8981c7140a001c3138a0c811f01d4009806f211a096ca1e875e80eb43bc43a87df0f9a21dc00986e700ea023c55e800d07aa2b5469c800902ae0b4c556408f931e023a03ac08f131e028401590ef10ee004c03a80091a722ad404e8aa680eb02841ea808f0d1e4a8403881c707b209c4139827500ea1a3c37386611e1a173422140a180e2071ca7e8271014209c412d90ef10ea1f34b2b80b4814343bc43d873910ee04740d180a0823b0f3c693903681430024b238a85156a072456b408f81422a2c047801315da43bc43a87cd04e22b4c12d868905920dc43af812d03f22b42050c08f11ee004c57690ef10ea1f34138825b04e609d41648371025a0472047c01315da01c487788750f9a02ac66981e080e3004c04780a100e205440a58aed153e078422487e111323f240e88f12829747e46284071811e004c038814a8143023c009814d02a206d44c780a115d905460a6808f0026052e0a596ff05c2096c0098aa114162b540a89456829b023c0388c5105c2096c0a6821303be27f20a6c213153101c6047801300e2052e0a58aec80e3004c03890ad00fd028601588af02fe2822047c0a1011e004c47d814d02ff0f64034414d811e052e1098a9e8143052c047821314fe1b2c050414b811e084c54a40a184e2096c147408f80262a84009808f1579004e0a690ef10ee02842868012823f143428786c10d1a126c29a40a1834217e4050815f0512098445f8dd9263a15341ea81ab08820f7c36582bf0bee381c07cc68d05fe052c182401380260022050c5fb00de06841ea90ef10ea1f7c427814d0bf21a34945811f014214942908441288a32bc2ef81c301f24934a45817f02fa4aec0c691932cfa44ac5b080390cf219cc21682af05ca0dec666962b247e2aba07cc5fb00de02840e190ef029a149422081a1254a511429081b310ee1a1437380f92c8e00241ea868d06e60b2c2048cab015200041378f21057e3c342e6872481f301bc0e190ef10ea213c0a68525088232bc2ef852103420f54346928b254a06cc37192a91be21b1c204922d06c202a401c845101f1070e2fc86e713ce198a050c5fb014106ce2fd82e0835f5914003414d8366068445f828921de21d43e6867f0d1a053426f853503864aa4170825b28ce06ba0e1c8bf034206cc34684df0a6a17e40e0c41b05c106ce33f81b300de096ca5f41bda51a26420d9c1b3034206e634684df0a6a425a0d9c505034106c69498008812f033c04b41afa1ca2f020d5cdab235106963548f32834317e462884fa82f715fc0044177a4ca0022098c13b0bf2335c0984145917e05045b4413f828a04fc0bb414598fa140462c413fa7fa0514004817b14f6162c09f417b82f60fc4006417b98d61b540a293450e36225c44f87cd0fea0fcc195817b13e63814b4c825b014e515c5cd417b828a2f741ab8c6b268a1b5489c871b0656225c44f87cd0fbe4ad487283ad14f6096c15782cd16a20f548b74177a582304a0bad28321d206343e5957d0b0105b62c385971762221435888311fb9059e0d182c105a6330c6c189b307b9051657a814507e200340b38a7b20b61fd40dc8c5882cf0fc4169414597ba416c3f687eb0fbe3f4c65f81bb0bde14346e28b9b0dc638dc1a98c6b075e1b540c6927f0e3504fea198c6a8257075cb0e4127879a523c682411da70a0b62088c0070e3e15749088cad2d561cc40b3410f95022a5455e954d157d04061c784a9000d02ee13683f881132fbc044810f17f604040d495830175043e2c6810117fa52c455b410181122fbc31e81a881132fbc0d48c01253204040448bfd12c237e484c8b10820330040448bfd21de21d43e6884f17de01bc342825b0bf9022660093ff1d4e09c45f78a41011102ee55b8bfd04d2018408080bb1801040638f806117fa153c080812d0a42141c46b83e916c5))) (q (ReplayFast.packedGroup 6 0x1a0efc47f000d075e247800683a3158483b40098b0200220e2c5830011070e2c28008835f12f400441a3897e00220c2c5a9001105fe0d1800882eb144c00441438a2a0022084c20d1cf5029e2f48142805b1a3401640938126029a03bd709021100c62f480768047008c01841478d1a137a0a1c68b279d0506b0d839480bb179c371805c824b047c2c680a281bb0374041407f8826028a03ac18503864c24286814100ea4aa403f81d11d5101fe0e1850d030a43c40a080750dc6070c984842480eb01d42c880a300ea16440a883550386061499e812d06da1f343f692c120b6052203ac14300fe1b540e1850d261205040928075255205fc0ef8175025a4a4c2208eab1c7a004a092c07f0daa06140a380e7024a225c52e871a824b050c0a380e7030a1f3413394c900265bfc092417f838614340a086e30bde01720a3c35500fe05fc0e1850d030a16e40a387cd1e9e0db20a3c7ed028e0fd20a0c14103ae05340c281c30a1a06bc92a8007038a4dcc0dd86931616028c33083371f663fdc7a441d7830a06bc0e1850d24aa06a20d7c1bb0026070c0c2850d035d05060c28141038606ec28681af042e004a0d7c2a9035e21320a0c18503864c24286814107b24c740098441109a06ea0a0c00703be06140eb96ff0281077e0788591018905060dd81410b220bb40a4414189fe05020ebc1850386154473941d18a26510a081c103000d03a61ab835501d1073e94181ec80af513c02b41cd9f32025a09fd2670011004e009813e816f004c05b4079802601e20e5c0132bc9026e009809a8377004c0dd41c780262b120e2c01308c1070e009953c8383004c7de41b7802642ca0d9c01327f906b60098a78834f004c3e241a180264c2a0c5c01329590616009948c8303004c4db417f802623520b7c0130a95059e0098c6682bf004c5d441578026303a0a8c013170105360098b348297004c623414980262fda0a2c01318a9050e0098a0e8283004c53141258026288208fc01315e104760098b4c8227004c58d40f380262e5a078c013178503a60098b5c81cf004c52440c5802628f205ac0131561028e0098ad88143004c59f409780262b8a047c0131521020e0098ac080ff004c5354075802628b2038c3bd284d01bead6800880d31434004405d86ba1b1a009c06900265bbc03f85350d9609c4139825b0bd206b4346806f0dd64f2443a87cd106601740f080710b6e11541ef89e7093204b44ce843f06de12cc99f800880e301bc0a4405d80fe004c1388273035a020a00bc50118ad004e87788750f9a1f7c02e8075001201bc00b80710026023c5ed94cd174e0cec0db408f80d201fc1ea8017002643940ab825b18225524a0a81b70b260cac53e4075802e43bc4398fd310ee004c69c8cbf18ad0176034898f00de004c03a805d03c101fe373811d00d209c483f806f01e643bc43a87cd04b63a9cb0d80070a060b8a037c06900fe3a9c037407f823e0b043468069036a005c03886e70cba137c0b390ef10f61eac04b889300fe017c269407f84b60b04165832b06860bc415582ad13f210046ca8f2080df01a41e7801700de057c05596fd00fe1a3416982c1014e5a64b36912f24bd01fe037815f015613e2037c069079e005c373868b0bd200ac04781ff0cc24cb46fe8125065225c2034c01700d2028403f806f00d2028413981ad2dde4ddc037825b21de21d43e690e503c201bc12d90ef10ea1f3487288731fa621dc051844d11022ee2051c06f04b6005c089953b1465028600980a30142062c5c240a181460284034868d00264d44037825b016a14fc0c040b58026028c37788750f9a01bc12d80690d1a02849a8945702dd028e05080690d1a004c87780ab10ea4d4478a40a1a1de21d43e680130142028c05a8ba6814743bc00980170d9a028c4228bbf257a422a051d0ef10ea1f3403482cb00e2004c4658a3921ca097405140b5830a4392050c069012f0f3416090ef10fe1fd400980170d1a3f5c3488def1c4e0cac1f99657182102469a98fff012101fe346826280d301bc12d80712792047c345806921de21ec39c88750f7621dc07890d100fe0df4440858d14360314508407f960e02ac57d406980e2005c87788750f761b9c006887b0e72541c12d80f110fe1fd4034868116ae2ccc50b9219282a23cc106859321062cba034c071002e43bc43a87bb0dce003443d87392a0e096c078927d25921434a3c911b1bfa1a443568a13067616445874041866e0cec58c4017828601044dc86a1002e17bc1e682c100fe4abc009806920f25c240388d971c6a059c04b814116fa41ec8454097ae1217bc6cb8e3502ce0b044dc96a7079a1a3404b96991c4e3fac02c824b12e202841fe86312b95025e1e6834512de0f740d383c480ff0b8407c404180d2005c02082e127ea1a341e885b104b6004c03f8599030101fe12d801321a22e1202ec501177d01060348013002e0104004805d1e7205045be8b850d0250ca02ec04100d2005c24f805d13be1414009849f2e121a3403f85ef0ce63fd432986bd01d101762f7831f05321a8400d404193be005c2f7801b00e201a43469709057602d433984bd00ba1af436480130dce1bac43a887f0f9a1fd402087150e4a08842d580e72e7604b4a1c405d8bde005c00d831f00d2004c03f864b0ca6390c0e54041a0b6) (q (ReplayFast.packedGroup 6 0x164c2ce8176801744e409585930b3a06340bb400380ce00340018075002606cc0058097013a4ad4386409780ce000c03a81ad018a1a3421c400b80ce000c0d980750112039c0af9095001601a40ab808f86ae51ba03fc4a100a900360068067a582019a037c0f300e9019e0e0809702b606cc0338145002652c4051406780d20704a4581c100d201bc033809700ea01fc1e885cb01d206cc38687d30d1a051c8b885552006083c15f812d06d2500203fc1c1036e01bc0338555041e04b405b407981ae1eda037c06f00ce2e2404b89b90d2201e4079807520f901e60d985cb038101be0db80f300ce01d403f807900ea140403740798a020472033c0ab00ce1a2c033868d0382019c03c8013012e1b8c04781a70c0217bc03a8119028a1b1c0608e3d1bb611040d1828c80f301a4009867d028a1a340e38e0880cf025c07d81b307420704033806903160d2c0a284df0aaa3dec04982972b860ffc74a85c9023e01e40f040938aaa143c47c89c10fa9019e1d080fb0366025c954806703160d2c0a2841b01263b74109811680cf025c95481c100ce0264801406780ce025a08bc501023d019e105939300cd03ee04b96530381028e0e6811e812f028cad08097038211549c496ef014f17a49e690068147025c07d811701461a4406d8dfd014e446c2aa828681474b0407d80970146036c83f825b022e029c3458455024e446c8b68131036204b4094812502ea1634248814c82eb124408e4129836e3282093c0fb012e036c22a80530aaa0402051c0fb012e028c06d911d1bf9028e08b809701465422090c50f0a3d028e07d80970c0e183483f84551bfa49e488d935b2e2606c419e818b069644d47d38da11ea6133c051411781f6045c04b40a381460cdc0a640fba582070204bc1bb0026025c03a867f2afd025e96080f30376004c2f0809723ea084c4a588552cc6072a04bc1bb012e047c52680a281af038482b40c183c21404078407f829a01fc0a840838106057a05acd330385020e1088082814b143c47c81430e260bea04ed4b1016901de2b58e5a80b3389c123909e80af1674030400380ae33dc12d80c10026000c03a81b31c11015e0018059014a015a02cc00300ee01641ae928105820f34a47868d09be02740948121037a0ee49ac409d86ba4a0416083cd291e50fc34684df081a06649ac80fb0379016634684df00ee016401a801f00660f3434684df25463abc392405986ba0b0490083810d1a02742068059024d01de00180c105821a3426f83cd01ae1b0c1b2867900ee0f140ba8057019e0294b4a81a3126905d61b186c5083633da03bc2c101ae1b0c00d96a72b16462403b8057220e5a6206bc2c10d1a0f3414989892e4e0344ac38ea281831a3c00183cd09be0b0406096f101ae056c7568023038102de03a92fd016d059e0ff813783ae33ca08cc1a1030103e66508e490ace3b3a047c08f0146065408f40f380561a2c02f40d78bd203e2054c089258e0282049c0a301e201e6109931280df03cc11f811e80bf00ac02f825b0232000c26f85e90c32116403783cf00f2546409b814280f300ac02f825b09be17a430c84590232059c037405f81521a0c0498eb300be01e40c6806f03161c34a0d856e812700ac03780a9079e035c2c48149117205441ae80931fc2063441d889f02964a542ce86d5096612ac38b4167833e050a06bd36b0e4a035c0968ca081af4dac037802b0006137c1e7961901ae54640cf85e90285035e00f84591d36149c30c85d31e1d00ae01583cf0006035c055816682db02640e14167845204ec39481e328c2070492985550305017e00181451352017a0a1c039058e3b0c33c813189de0cf206bc013000604c2054c003029a1a0400180a90226023c19d800d0d1601bc2c48ff28153263c00181a680bf0f3c0bf8069246a0f3c0bf805f05f6245ca8c409386720f1c15794ce80df05fc037407980060f3c03c80d304524d0a03cc4df012601e4829406f80de026406580d501ae036401281c51d6616ca037c3cf0e2a01bc05482fb00be059c362814307860f1c01c832125b9059e1e7805f05f600242e88d29077e00e20b0c6c10d86211c0e140a9830a04fa037c3cf0e2a024c03781af038a070c27a950c81270f3c16283c7078a1b0cb71406f80be0f3c17d80931a52257449a8039078e01bc7228a3681271c9403cc21f02c1017e0ba81a3038500ae0068003879e000c4c7802500f2066c0cf802b00e20eec34680a900be0f840499699220a0d3c0f48f0f081a23a49ac81e5037a1464861405f8d1a0094ac390bb00bd00ae001898f00f200ac1e782c1078258e4362841b01531a34012843519ed01e600190970d8a000c4c78025079e40c415e82b3015223e2001c00302fe0f3c1609465254a0f1404c81af0b3e1c92001c1450056004c33f8167079e1a34160928109be0f1403c86c306ba168421b800282cf05b408f802b031a05b400981450316059c4a592c3145206ea0b6c02b036606340b6405f80be23a20e2c17f0389000e0ab800301e508662768f8e842f038c06980d912fd084e1348012841f01a429041458b0e16240a2420b80d205ea03ec47b00f9020623d808082df11ec0b7420588f61192101c47b08c5001e23e800683ff120c00341f98902001a0fbc485000d07be243800683db122c00341e7891a) (ReplayFast.packedGroup 6 0xc030817b03825dec798827f01063dac03684e50a6638740738001061a055cafb8f7d0946058c7b18e93082203f40f8804282f7166457740e7acd6039caea4157abee4534a96400384f60704798827f00063dac041c08325b1000e001827b03823cc40d8828304965b847ac40039efa09ec0e08f3104a6000413f828102ae1884312800302f606c612a859904c105ee1b9800103823cc42c982cb211e3c7469d866f0582038c7b981b12b860e5c355817b06a6158a001c4df04a65dec0e095f72a5a3ff48a680530006372c13e919b04f2103415f93c52b850a06088815104f60704798827f0502095492b8283828a3d62140c1510b2614cc2ce8e1d24a605da13fc5930e1e1a34333811104aa1af42ce817a84a74bcc69a8311064e054412980270e1e044213dc6931efd09de7bf80491ecd09d693a884c84e7035c6b1413783da07dc00a81371ed507b60f6804903ae33c20f6cf6303da33d20fbc1ff03ee33d2108c13b042109c61388cf503da07dc7b191771ed509c602481d703fe33c48bb8cf284df0514167406f9096475c0374105820a05b40cc8111298e453493141f983ae33720f7c1ef03ae07fc67e41ef99fe07dc7c541df9d2607fc747402f806e00bc010824c815f02bc7c580071f1102be02481ff1f0d01460f781df015e01420f3c033005e008420682c70ce902be0fc80ae83bf077c0f38ce283df33847a181ef1e8909b66ac843c84d709ac68781ff1a2509ae0eb81f71f5109a628d814e8317051406f8028818700ac01c89350186062a0dec60f245106160de818529765012090c4f1012f11e48c18120811f025c0474263812e5cca130c0972a51019e04b8066839f025c68241ab812e073a087c097021d010604b81aa8063025c02040038062000a12fd147000509768e0800280a30144001425b812e1d1a12ac097241d01c604b807084a3025c72f40af815e000a08dc11b000505560aa80028497025c2a24247812e0d62122c09707ed08fe89f8002847b025cac3423b812e521a0a7c003012e053a11cc0971b4d08de3fc80028467025c4344231812e0bca117c097225d08b604b9106845728740014229994a000a111d3e7000508862398002843f025c8d4421b812e4a82109c0970cd9084604b8e8c83d3025c6db4065812e01920f2c7370005078e6988002839b25ec00141cba21e000a0e4c0972161071e04b8568838b025c54041c3812e43fa0e0c0972cd906fe04b958a837b560c00141bbaaba000a0dcd4eb000506de04b92608367025ca4241b1812e49c20d7c097272106b6a0e8002834f025c88241a392e6000a0d0c09722d1067e8388002833340cc0014195a016000a0c5c09707ad06162ac800283031c24001417f8e02000a0bac6fb000505b638f800282bf1bdc001415b8dea000a0abc6f1000505463708002829b1b7c001414b8aa6000a0a4c0971819051e04b8bf2828b025c1f34141812e08e2095c097069d04a604b83ec824f195400141258cb2000a08fc0970691047604b8abe8233196c00141178dfe000a089c70700050446382800282131bf400140fb812e08da079c3a5000503c6896808081d73ff4069919481d318f40014089812e0222073c253052903765508a9b154614b42978e6681b7000c04b836100661b8414d839b2ba656c2048c09104f1009604b80030cbe0094970955d29a2143c28884591cfa050a05ac069035e02d2064c935057a5d0a062c00300d2147c228844b023659bc10540c38006025c0348e252c4e09cc32a8def057e59b4bbd9734801b46c400640c18aae000a05bc0b7000502fe2a78002816f01a4aae40aba9a2000a054d0812339024e0499002814f484400140a39f9e000a050c0030aae57ec04fc1710015027604b80030dbe3f3c2ab9505022249640b8814f21e1026e5cc8aa10d26486419d87c681331b4c36a8060812f1524001408fa72e5974605402980c22e0c0148adc811714bc030408387225cb2023c00304f2030c1a486e919960a9c90780471d9e358404f8cc480eb01d48d2810080eb000c0618279069201d47678cc501923b2a03ac003274e030c7048da680af015c57795a9172901be05f8afe80cf2c545228abb17e603ac5b3405f82e6040a02ec08b02123ac4774856b1c95008e00187010dbe040a005d5050007017400581b90006002c2f493cd00ba017c34780230aa206fc01982731bde0afc26e86790e2204c40d7820f0baa527c17e9609124632b202fd6ef0005017600196ef0006002c0e084552712029a005c06700160524005806700be16340ab811300ba039c2c4806e80bf002c033811300ba039c03380f30105017603386890b2221bc3df80dc8017000c0058069013249540d4805f00ea000c04c81b7001601a44378739029a023c05f80f102a2017404b4099801601a400188a30381017e001805f01b60704005806f80d2425a02fc003001604ec0d8861100be11540a081c0805702540b6400b836e002c037802a812f07240dd402b8056026c2ce850910de1ce47f693d5096612ac001402b800602840a685090b12167436a80968017002c0154097aa4609447f6402b80ce50cc054400b8b1205342c480f10b12002c0a5400da026082a005c3390015000e033802b001a0ad4001402b800600ac006813b0456425cb9f921b20524832009c6d50e36)))) (q (q (ReplayFast.packedGroup 6 0x9c00481510226007c08c804902221c44387800f231234ecae184a4804f005c013810100120544089801f02320124088870f0e22086c6f78e2705820aec06d802c806b0a1c13e402d82a2115c228893b1b9d009e004801f0092025a00bc00902a2007c02481110e1e005c1c88478802f00241118151045a16d400f804903820cac08981190006003c0008101088200b400b93a1009a16fc152808e802f00240a88113003e04640248223004e005c63d40278012007c0248223045a16d4a58802702921e5462981e10b1204fc53b402d80120544089801f0232088c4b1867f003e0124111884d023a2bbc0138ff2803f0544088822300da001200dc1ef2e2e02ba004c00f0002031c00d802d24a6011400480e309ae08bc8e28159003e33bc72c8f291b920c3407a803f033a07d47ad84f528b1007e66395cb0232465a004c045005a006c007800100f20b2c029804f045a07040ac803508f20024ac48f192cc2219a004c079005a031c027822d02b200d423c801f0066006c89081a726c207040229253001e08c4177827d01fe0464004404f80a6011400d80c7001e0004165804f19de3ca478c830d01ea09040784053808a00b400d80c700f2003c69d8053006a41840a9847900ca013c15d89010199014e982800100d60564adb81eb045a07ec0318cc700a6379a031ccef1ebe3ca4745869700c603d43a18080808b00b4929801b042606fc0918145011a40c2016c01b008a084c0df8145079a03ec645812f031204a44868187005a098c0e981dd026604e418182fd08ea1a3c6cb402d879a028c68d86bb0059011603c8045010a09cc34680830382006c0078001030e062404589f92d3207740f4408b8312061c9028cef1c323ca472c8f551eb60c3407a8894810b011406380790d1a020c0e0801b001e00040b681990222046435f8989030e0624902820d010a33bc70c8f291cb23d547ac80dd061a03d444a852f2e1a0222042c01b001e013e0868000808b01e4022804f012d014eae58cc70232365a027c0450036031c06c80d301c608bc2358053009e44840c381d3026604e423a812a80a713c40534045801e01e4022404f8282448200dc079001e014c11681c1047a006c0228053018e08bc03c9183093a0412022c0011c3259847aa808b1eb1006e00d8053020e08bc1168927047a003c00082cb02ba494c0b185e31e323a2c6e48d8101da0114880401b80a6031c117822d047a072403c81c104a2003c02782f505ee03fc00d815d26c2494c0ac8033006a11e400484a3285d0026abb806127ee002200dc0c700a6006c089849d020e013c116822f03920bd417b80ff026e08f403c8f59124e5ba404283c50316051e2df8f5a8037014c03c81c1045a08bc08389270d76006a09bc1a3015903fe0d680d6810b494c66d81d923b5014e06380850946014c10f800f0a3e149c35e86c10d8a143c12c95be810b014c0c0870f0e220c1c07f804f045202b2029c05303021c4498f80c7010a04dc1248092826f0604388870f04523a8a082d5910225014e02980c70232128c13e81050e1e1c4425080ff015602b2095c14528b1041606384a32b220442063c079018e04ac00281990cbe1a3c082823e825702447ff97190222060435d83410cbd031e07e8079829a06540928111025601b6117809100da07b48ca8166801f031c007831f00f204dc0a6822b022207cc84f4137801e0a74b358dee801f031c0078079845a08bc161400f818e003c0a881110e221c3c089822300f20162007c1510226088c979800f024a0012063c13702a2088c088811300061c3c38880c725e6049431c80050386059a063c3050606031c18c92f126ea04940b34137863e0f940a6822b02221c3c388879900b104be0fe8207031102461178090825705340ca8125022203ae0b6800481cf0574293407982320012013c5c5000500460018005009200ec07380eb025e04dc000830d028e009c72282731ef201e4276812b0b6a00441048e22804f3e0c7ba86670cd619bc0134147800a012406b8f831eea5b847ad4137826e035c1938f82826f0124979829b053e008401981510222044c38782531d8504be07386a901d504ae74a8e9109da093c74540eb9e5e3ccc276824f1e51039e01d80050092000c03bc52b00c202242df939715b90126092819480773cb400280030d523dbc7b8812504a65dec13980011eda01ac18685bf025601dc7b484c9098601246c28f611d1e48ac7fe81f1007606d4679878b26dd01deb708f54809312cc26484c31b0a3d8491581d500ee3da42648d851a36083a002c00301ce07fc0028049298e03ac0ef8f2d0b9206a4095cad30676051a024c0e7000600140ff80491ec23cac32386a904ed039e07380fd826e040a073c1950006039c31981f903ae35e2073c1670005010e29582548007010cac78003032a04940a68111045e01b4048c1071ffe4d4c11d406d83ee504c0f640438006065409286331ed6010c0e3810703ed010e00181950c663dac31a8001029a0444388870f024a08ac30e8f3103ee4d4c0488d87025e3b6a001c0031ef6391406b82730256563a003c6770cf61c3c35d81108007000c021822f000e01b403080e7023246ca073c17b0b32052463d82671fa901b602181c906363d62003c22f08ee3dac00382711efa48247b14043ab1e) (q (ReplayFast.packedGroup 6 0xe4360820f02621a34697400180be0002011c1730001007e0bc8000803b05d4000401982be000200bc15b000100560848000802305c40004007800205c40008011024a049c00a9193003a045c29080071bc100560008011022e05c42934011800205f4000801102e2149c2909259029d00460a6817f0e220014387821b00160044001862f01dd00460008171000a05340bf87110e1e086c0b2821d2a0205342f79150801703cc000400780b6053a002c001023e0304004800700160014293817300a2028413040058002002c00280c101e600443058605039a005411f822502e2083c053821923f90056000801108b2114c00286050c1605d40af80c1002a083c0348715026a04ec06190bc802b000400880050c1603cc00581cd000e0024060834b002a00940a2818b02d207ba00ac0010012001400892130c1603cc00581cd00ce1d54037805680230004003800502ea002406080f30cbe004408581c52922097c0cb9319025a43c42ee82351ace09a2008c007000a197c8a280090022098412f809c8023002c00380c1023e3b440ff8ecc80170004003800500120304079811f0152049c13c800b2362465405382612922084c764400b8002001400380c10152049c13c90130c6618e40ba815f0012047c28f80ab0a4e1b140348cb7025a05c42ed93a701c60984a488d4701f1001e000800502ea002406080e9024a002c0038495018a048405580a729221d5403a400b800203042518cb8800f0004004800b04c2047c06080e904f25244768816f105a1d147668cc5000a05d4079810101ee114489e807d0a5600f40038d61291602ca005c00101d24e9c002812502ea0304079825f01625aac00585d5039608340b88593041e43c48fe857701ca0a7c023810f2e1a026c54d8a9900e62a8a002c001000a00440f281730309004600280e900120984a488232801f00040608497197100160608005041e01a428f802b001a0004060851f027a04d40b980f30046017c0ad8d111259001600080c1000a027c0f240058012047c130834b1ea216740024009801203a40ed4009801e00249d38001018203cc008812d041e149c2c391df088240fc00a843d289a071200ad01b1f95003e00481db01d24e9c007812d002300042dc80f3017a06cca4081151f71003e0ed80e9001216e4060820f0a4e148499d84570d821444007801101aa038c7438015002e06bc052401781c6038406a80c1041e09e40c1820123d60824136805c802b16e400481db001e004406a80c10a42144436086bd0a4e115c228820f094605fc38781428023000406085210a221b1435e8527041e03cc85f96950282060c251817f0e2206da007c0c10a42144436081db0a4e115c004820f0196033cb4a80a4801302ac09d8009001e0f3c82a400f800216e4060925d00d20d2c07981451d3a003c113813b0156030492e92ef2816053c388801504b9003e00080c124ba01a42dc834b01e6051474e816502f208342c381ef01be03a404482552d924fa2004c0010b72030492e8069069603cc00481452c52087474e4009800202542dc80c124ba01a41a5850f0d8204ec05580f3079e066c004802f049a0154049805b16c2053c2cb80a904d50026109812924660ca432240079da6078cb40811b003100060608000800b06a462040038e221c3c18f8059063242140e740018002000c0a68195024a044408f80ea8007000c0008007023e0012003c16d02221af428f819902da000c07e94c71959000e0038003033204640048011001d002600080070006066408c816d02221af4004810e802305b40b5400982da1754290851f0016164c0968441041a5c3453f8aa301762a82001c00701d2000c000811f04f20024007810f2a66004476393990215004612a8247048a1aa475d400f800209e408f800f04723b1c08595a90389003e000811f129600c476382652951000e04b84f1042659bc000800302324422001c003000209e476b81472921001e0a8811102261c3c0038495012e147c3608216800f00040a88113023209e4111811f000e00240078f331dba09840e2850125d5003e11180d70b6a093c10482208013000413c8003023e16fca488ed900863b1a003c0d900020544089811904f2047c004800f000e094c4ff8092800f0d74072815102221c44387822303ce0a6c1cb84f70ce6001c1a5807102c1003e1118026801303940a881110e1e088c000811f0012009c12b400984b60544088870f0226000412984ef2b8602e41914001801e00241b98151044600040898003003e012408c8099002e038c26b822f005a1a4427984f5002200ec21580770e2e3ccc44b8899061a213c01f8529006a06841cb835310b21884121807b040900d6b538e050bee00d201fc42b013201841018621100620244089091269a12dc25c82a30bfe131c5d88c62805b00b42c98009002e08bc111803f002212cc27b403f802e002400f846b00920544088870f001e555c10b82c104b602e2016c017045e00b427881a51f0500b60048151003e044438787110436088c0168f830696024c05b8069004246d2016c02d002e096c0048017045e034c04381a4805b00240a88111002e08bc3878223001e02e433980278966004200bc0170012007c0a88113001e009c6818770804f002400f81510226128c0734017802e) (ReplayFast.packedGroup 4 0x4b400140158696164c36a871b112e1f3422e812d0182083a001ce9d035500060028001002a000c007c0250022149a001c0010e1e1c4410d8093006e0084074800b0006003c00e816d002a005c01580fb045a032485f85b5095e072418e864d04dd00ae000870f0e22086c0498021001e007400a84a12d8a4264056401780021c3c388821b012600dc010800b002a034c0718213045e03242508837214a02b2007c00100161c4400e870f002a005c090966f012e082c06c80d301c6084c117846b1c620014049800f00661284064802b2456074401290a4802f1c4438780170436001200bc005000211bc236800701d2002c00e8017002a024c00785f100060084325802d005e034407080ad217e3642017c0010126008438880170e1e426415f91b5239a04c4034402d80560084000800b0e22005c3878015094208b485f83ef0306146c8da402b8002007400a84b08003002c388801d002e1c3c00a80050436000401585f1005a000c71494dc80031c3c38880050436007400a8103000202449a9807e805b1c3c388800b000a086c00e8017002a00ac2f880030c9d00ae00e870f01d24f4cb1b8236804f067c00380c102aa17740ed8add2152405a012c45508a2115c00885210a22001402080391bde115c00885210a22114422a80050082))) (q (ReplayFast.packedGroup 3 0x16e40a2851f00d2003e1a58e9c8007051400780130006001c05f8014802708fc001c00301122e0c00080270051003e001800101d2067c0a58061001e08fc6318b8318821a1436b869320fa16240348274801f052c0074003828a00040018007002602fc2ea8121046a007c00d80250201004e00181450182001ca288013004a0056054801f03dd004e003851f0a4e01a4108834b012e037a001c23f03c2051400a80c1002e000c00e818f0322064c2ce80131f223a7c44b87cd05c611740258827233d00762ce8e62800708fc000818d24a6000c06f812d2522149c29081b92c5212540718470802f08fc0bb820f031a) (q (ReplayFast.packedGroup 2 0xc00082148007002c0018007028a030400f80110a4e009405481ee8007000c006800f029616e41a580690a3e083c000819f0242391466c81bb0126008c09a80b51a1a12bc2da8019037a4bb411682fd0011003e0068003028a052c74e400d8182000c2dc81450026003c0a2820f001a008c0f740138006) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38298 : (runProg 6 (evenMask 217) (s38298,get4 s38298 0) p38298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h31 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R Z4909 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R Z5623 u107 107),Z1637,Z1637⟩,⟨(R Z2585 u58 58),Z7216,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R Z166 u12 12),Z3866,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5060 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7435 u31 31),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1125,Z5216,Z1125,Z1125⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6853 u31 31),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R Z3118 u122 122),(R Z7590 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4480 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1374,(R Z5462 u102 102),Z1374,Z1374⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6992 u28 28) u31 31),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3451,(R (R Z7766 u28 28) u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,Z4935,Z788,Z788⟩,⟨Z1657,(R Z5661 u102 102),Z1657,Z1657⟩,⟨Z2629,(R (R Z7255 u28 28) u52 52),Z2629,Z2629⟩⟩,⟨⟨Z269,(R Z3903 u84 84),Z269,Z269⟩,⟨Z969,(R Z5096 u84 84),Z969,Z969⟩,⟨Z1859,Z6744,Z1859,Z1859⟩,⟨(R u117 Z2864 117),Z7461,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4315,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5250,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6887,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,(R Z4523 u102 102),Z632,Z632⟩,⟨(R u76 Z1426 76),(R Z5510 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2417 63),Z7035,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z4980 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5718 u102 102) u107 107),Z1712,Z1712⟩,⟨Z2656,Z7295,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),(R Z4079 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1058 117),(R Z5125 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u102 102),(R Z6791 u52 52),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4375,Z493,Z493⟩,⟨Z1203,Z5285,Z1203,Z1203⟩,⟨Z2250,(R Z6908 u31 31),Z2250,Z2250⟩,⟨Z3352,(R (R Z7703 u31 31) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4598 u107 107),Z663,Z663⟩,⟨(R Z1495 u125 125),(R Z5537 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2461,(R Z7119 u31 31),Z2461,Z2461⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z873 26),(R Z5007 u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1773,(R Z5794 u107 107),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7360 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4138 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z5160 u84 84) u107 107),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6831,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7536 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4436 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1277 121),(R Z5432 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6948,Z2295,Z2295⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z700 u110 110),Z4651,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1590,(R Z5587 u102 102),Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z7157,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R Z4914 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,Z5630,Z1642,Z1642⟩,⟨Z2596,Z7227,Z2596,Z2596⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z935,(R Z5065 u84 84),Z935,Z935⟩,⟨(R u40 Z1829 40),Z6717,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2792 62),(R Z7442 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4199,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5227,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6861 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u122 122),(R (R Z7595 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z597 76),Z4486,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R u62 Z2356 62),(R (R Z6999 u28 28) u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R Z7772 u31 31),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),Z4959,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),(R Z5675 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R Z7262 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z290,Z3967,Z290,Z290⟩,⟨Z982,(R Z5107 u84 84),Z982,Z982⟩,⟨(R Z1866 u104 104),Z6753,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7470,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4326 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z5256,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2191,(R Z6891 u28 28),Z2191,Z2191⟩,⟨Z3318,(R (R Z7688 u28 28) u31 31),Z3318,Z3318⟩⟩,⟨⟨Z644,(R Z4528 u102 102),Z644,Z644⟩,⟨(R (R Z1442 u84 84) u90 90),Z5519,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,(R Z7058 u28 28),Z2429,Z2429⟩,⟨Z3510,Z7827,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4989,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z5725 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z7309,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1070,(R Z5131 u84 84),Z1070,Z1070⟩,⟨(R u40 Z1928 40),Z6799,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3018,(R Z7513 u31 31),Z3018,Z3018⟩⟩,⟨⟨(R Z514 u12 12),Z4391,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5292,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2267 u12 12),Z6920,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3359,(R Z7716 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),(R Z4604 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1499 u125 125),(R Z5553 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u40 Z2472 40),(R (R Z7128 u28 28) u31 31),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 Z879 26),(R Z5024 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1791,(R Z5802 u107 107),Z1791,Z1791⟩,⟨(R u117 Z2755 117),Z7400,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z334,(R (R Z4146 u84 84) u102 102),Z334,Z334⟩,⟨Z1108,(R Z5167 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6836,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7561,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4442,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5437,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2306,(R Z6969 u52 52),Z2306,Z2306⟩,⟨Z3420,(R Z7748 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z704 u110 110),Z4667,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1602 u127 127),Z5592,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7189,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),Z4923,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1649,Z5638,Z1649,Z1649⟩,⟨Z2605,Z7242,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z942,(R Z5071 u84 84),Z942,Z942⟩,⟨(R Z1842 u52 52),Z6724,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2825,(R Z7447 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R Z4211 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5238 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6867 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3203 126),Z7615,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4492,Z615,Z615⟩,⟨Z1386,Z5486,Z1386,Z1386⟩,⟨(R u62 Z2368 62),Z7012,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,(R Z7791 u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,(R Z4968 u102 102),Z800,Z800⟩,⟨(R u65 Z1694 65),Z5685,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z7274,Z2644,Z2644⟩⟩,⟨⟨(R Z297 u102 102),Z4055,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1044,(R Z5113 u84 84),Z1044,Z1044⟩,⟨(R Z1870 u104 104),Z6764,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2940 57),Z7475,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4342,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1189 56),(R Z5262 u102 102),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2202,Z6895,Z2202,Z2202⟩,⟨Z3324,(R Z7693 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z650,(R Z4535 u102 102),Z650,Z650⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5525,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7073 u31 31),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3519,Z7831,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4995,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1740 106),(R Z5732 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2664,(R Z7334 u31 31),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5140 u84 84) u102 102),Z1082,Z1082⟩,⟨(R u40 Z1939 40),(R Z6808 u28 28),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u57 Z3022 57),Z7518,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4414,Z519,Z519⟩,⟨(R (R Z1234 u84 84) u120 120),Z5301,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6926,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3376,(R Z7730 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),Z4623,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1541 126),Z5560,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,(R (R Z7135 u28 28) u52 52),Z2490,Z2490⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,Z5031,Z887,Z887⟩,⟨(R Z1813 u107 107),Z5818,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2764 117),(R Z7409 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4159 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1114,(R Z5176 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z6840 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3102,(R Z7579 u31 31),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z584 76),Z4450,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5447,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2319 u61 61),(R Z6980 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4687,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5600 u102 102),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7195,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),Z4929,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1653,(R Z5655 u102 102),Z1653,Z1653⟩,⟨(R Z2611 u122 122),(R (R Z7248 u28 28) u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5091 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1852,Z6733,Z1852,Z1852⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7453 u31 31),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5242,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2166 106),(R Z6881 u52 52),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7643 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z4507,Z625,Z625⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u63 Z2407 63),Z7021,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3495,Z7799,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,Z4973,Z808,Z808⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z7288 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z305 7),Z4070,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R Z5119 u84 84),Z1051,Z1051⟩,⟨(R Z1897 u53 53),Z6780,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7485,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),Z4350,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u56 Z1197 56),(R Z5278 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2212,Z6900,Z2212,Z2212⟩,⟨Z3335,(R Z7698 u31 31),Z3335,Z3335⟩⟩,⟨⟨Z654,(R Z4590 u107 107),Z654,Z654⟩,⟨Z1484,(R (R Z5533 u102 102) u107 107),Z1484,Z1484⟩,⟨Z2454,Z7084,Z2454,Z2454⟩,⟨Z3527,(R Z7851 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R (R Z5003 u102 102) u107 107),Z859,Z859⟩,⟨(R u106 Z1758 106),(R Z5741 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2700,(R (R Z7353 u28 28) u31 31),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),Z4115,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1099,(R (R Z5146 u84 84) u102 102),Z1099,Z1099⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6818,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3032 57),(R Z7524 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4426 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5424,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2285,(R Z6937 u31 31),Z2285,Z2285⟩,⟨Z3384,(R (R Z7737 u28 28) u31 31),Z3384,Z3384⟩⟩,⟨⟨Z683,Z4642,Z683,Z683⟩,⟨Z1580,Z5570,Z1580,Z1580⟩,⟨(R Z2503 u110 110),Z7148,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3575⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨(R (R Z912 u84 84) u90 90),Z5040,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z5830,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7421 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4166 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,Z5210,Z1119,Z1119⟩,⟨(R u40 Z2035 40),(R (R Z6846 u28 28) u52 52),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3114,(R Z7586 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z589 76),(R Z4469 u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1368,(R Z5456 u102 102),Z1368,Z1368⟩,⟨Z2334,Z6985,Z2334,Z2334⟩,⟨Z3443,(R Z7758 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),Z4704,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5617 u107 107),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2560,Z7203,Z2560,Z2560⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R (R Z4910 u84 84) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5625,Z1638,Z1638⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7217 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨(R u76 Z178 76),Z3868,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z917,(R Z5061 u84 84),Z917,Z917⟩,⟨(R u40 Z1823 40),Z6713,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7436,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4183 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,Z5217,Z1126,Z1126⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6856,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3119 u122 122),(R Z7591 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z594 76),Z4482,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1375,(R Z5474 u107 107),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6993 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3452,(R Z7767 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4954,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1658,(R Z5672 u107 107),Z1658,Z1658⟩,⟨Z2632,(R Z7256 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z270,Z3923,Z270,Z270⟩,⟨Z971,(R Z5097 u84 84),Z971,Z971⟩,⟨Z1860,Z6745,Z1860,Z1860⟩,⟨(R (R Z2876 u120 120) u127 127),Z7464,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4318,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6888,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3306 126),(R Z7654 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z635,(R Z4524 u102 102),Z635,Z635⟩,⟨Z1427,Z5513,Z1427,Z1427⟩,⟨(R u63 Z2418 63),(R Z7036 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3505,(R Z7813 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),Z4983,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1713,(R (R Z5719 u102 102) u107 107),Z1713,Z1713⟩,⟨Z2657,(R Z7297 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),(R Z4086 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1062 117),(R (R Z5127 u84 84) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u40 Z1925 40),Z6794,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2962 121),Z7497,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z506,(R Z4379 u102 102),Z506,Z506⟩,⟨Z1210,Z5286,Z1210,Z1210⟩,⟨Z2259,Z6909,Z2259,Z2259⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨Z665,(R Z4599 u107 107),Z665,Z665⟩,⟨(R Z1496 u125 125),(R Z5540 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u40 Z2463 40),Z7120,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3534⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨(R u26 Z875 26),(R Z5010 u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1787,(R Z5796 u107 107),Z1787,Z1787⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7367 u31 31),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4139 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1104,(R (R Z5163 u84 84) u107 107),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z6832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7548,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4438,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),(R Z5434 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2297,Z6953,Z2297,Z2297⟩,⟨Z3412,(R Z7744 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z701 u110 110),Z4654,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1591,(R Z5589 u107 107),Z1591,Z1591⟩,⟨(R u57 Z2515 57),(R Z7168 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z751 71),(R Z4915 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,Z5632,Z1643,Z1643⟩,⟨Z2598,(R Z7239 u31 31),Z2598,Z2598⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,(R Z5066 u84 84),Z938,Z938⟩,⟨(R u40 Z1831 40),Z6719,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7444 u28 28) u31 31),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4203,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1132 7),Z5228,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z6863,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3191 62),(R Z7596 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4488,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1381,Z5481,Z1381,Z1381⟩,⟨(R u62 Z2358 62),(R Z7002 u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,(R Z7778 u31 31),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z4960,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1672 1),(R Z5678 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z7264 u31 31),Z2640,Z2640⟩⟩,⟨⟨Z294,(R Z4050 u84 84),Z294,Z294⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5108 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1867 u104 104),(R Z6754 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7471,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z436,(R Z4327 u102 102),Z436,Z436⟩,⟨Z1182,(R (R Z5259 u102 102) u107 107),Z1182,Z1182⟩,⟨Z2194,(R Z6892 u31 31),Z2194,Z2194⟩,⟨Z3319,(R Z7689 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z646,(R Z4530 u102 102),Z646,Z646⟩,⟨Z1447,(R Z5521 u102 102),Z1447,Z1447⟩,⟨Z2431,(R Z7059 u31 31),Z2431,Z2431⟩,⟨Z3512,(R Z7828 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z4991 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5726 u102 102),Z1735,Z1735⟩,⟨Z2661,Z7316,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z318 71),Z4097,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z5132 u84 84),Z1076,Z1076⟩,⟨Z1931,Z6802,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7514,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4394,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5293,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6922 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3372,Z7717,Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R Z4614 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1530 126),(R Z5554 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2477 u64 64),(R Z7129 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 Z881 26),(R Z5027 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1792,(R Z5805 u107 107),Z1792,Z1792⟩,⟨(R u117 Z2757 117),Z7404,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4148 u84 84) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,(R Z5170 u84 84),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z6837 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7564 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4443,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5443 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6972 u28 28),Z2310,Z2310⟩,⟨Z3422,(R Z7750 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨(R Z1603 u127 127),Z5593,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),Z7191,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),Z4924,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1650,Z5641,Z1650,Z1650⟩,⟨(R Z2607 u122 122),Z7244,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R Z5088 u84 84),Z943,Z943⟩,⟨Z1846,Z6727,Z1846,Z1846⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7449 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4219 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1145 7),Z5239,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6878,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z7627,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨Z1387,Z5488,Z1387,Z1387⟩,⟨Z2401,Z7015,Z2401,Z2401⟩,⟨Z3475,(R (R Z7792 u31 31) u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),(R Z4970 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1695 65),Z5687,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,(R Z7276 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z4062,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1046 u53 53),(R Z5115 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z6768,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7476,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4343,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u56 Z1191 56),(R Z5263 u102 102),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2207,Z6897,Z2207,Z2207⟩,⟨Z3326,(R Z7694 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4546 u102 102),Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),Z5526,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z7074,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,(R Z7832 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4996,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),(R Z5733 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,Z7339,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z4103,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1083,(R (R Z5141 u84 84) u102 102),Z1083,Z1083⟩,⟨(R u40 Z1940 40),Z6811,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7519,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z520 76),Z4415,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1235,Z5305,Z1235,Z1235⟩,⟨(R u106 Z2282 106),Z6929,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3378,Z7731,Z3378,Z3378⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨(R u126 Z1542 126),Z5564,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2499,(R Z7138 u31 31),Z2499,Z2499⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z5034,Z897,Z897⟩,⟨Z1814,Z5821,Z1814,Z1814⟩,⟨(R (R u117 Z2766 117) u125 125),Z7412,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4162 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1115,(R Z5178 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z6841 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3103,Z7580,Z3103,Z3103⟩⟩,⟨⟨(R u76 Z586 76),Z4451,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨(R Z2320 u61 61),(R Z6982 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5601 u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2548 121),Z7199,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z784 u12 12),Z4930,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1654,(R Z5656 u102 102),Z1654,Z1654⟩,⟨(R Z2612 u122 122),(R Z7250 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R Z966 u84 84),(R (R Z5093 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1853,(R Z6738 u28 28),Z1853,Z1853⟩,⟨(R u63 Z2842 63),(R Z7454 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 Z2171 106),Z6884,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7646 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,Z4508,Z628,Z628⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨Z2408,(R Z7025 u52 52),Z2408,Z2408⟩,⟨Z3498,Z7800,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z811,Z4974,Z811,Z811⟩,⟨(R u65 Z1703 65),Z5696,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z7289,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1053 117),(R Z5120 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6782,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2955 121),(R Z7486 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4362,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u56 Z1200 56),(R Z5279 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2242,Z6903,Z2242,Z2242⟩,⟨Z3339,(R Z7699 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z656,(R Z4591 u107 107),Z656,Z656⟩,⟨Z1485,(R Z5534 u102 102),Z1485,Z1485⟩,⟨(R u40 Z2456 40),Z7088,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3528,(R Z7852 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z5004 u102 102),Z864,Z864⟩,⟨(R Z1761 u102 102),(R Z5745 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2706,(R Z7355 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z327 71),(R Z4123 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R (R Z5157 u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6822,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3033 57),(R Z7527 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4427 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),Z5425,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2286 76),Z6939,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3385,(R (R Z7738 u28 28) u31 31),Z3385,Z3385⟩⟩,⟨⟨Z686,Z4643,Z686,Z686⟩,⟨Z1581,Z5572,Z1581,Z1581⟩,⟨(R (R Z2504 u104 104) u110 110),Z7151,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3862,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z913 u84 84),Z5045,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7424 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4168 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1121,(R Z5211 u102 102),Z1121,Z1121⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6847 u28 28),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3115,Z7587,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z590 76),(R Z4470 u102 102),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1369,(R Z5457 u102 102),Z1369,Z1369⟩,⟨Z2336,Z6988,Z2336,Z2336⟩,⟨Z3445,(R Z7763 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R Z4904 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5618 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7204,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R (R Z4912 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,Z5626,Z1639,Z1639⟩,⟨Z2589,Z7220,Z2589,Z2589⟩⟩,⟨⟨(R u76 Z185 76),Z3873,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z919,(R (R Z5062 u84 84) u102 102),Z919,Z919⟩,⟨(R u40 Z1825 40),Z6715,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2789 62),Z7437,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4194,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,Z5223,Z1127,Z1127⟩,⟨(R u40 Z2052 40),Z6859,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z3120 u122 122),(R Z7593 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z595 76),Z4483,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1376,(R Z5475 u107 107),Z1376,Z1376⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3454,(R (R Z7768 u28 28) u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z791 76),(R Z4955 u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1659,(R Z5673 u107 107),Z1659,Z1659⟩,⟨Z2633,(R Z7258 u31 31),Z2633,Z2633⟩⟩,⟨⟨Z285,(R Z3939 u107 107),Z285,Z285⟩,⟨Z973,(R Z5103 u84 84),Z973,Z973⟩,⟨Z1864,Z6750,Z1864,Z1864⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7465,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4319,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6889,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7657 u31 31),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z638,(R Z4526 u102 102),Z638,Z638⟩,⟨(R u76 Z1430 76),Z5514,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2420 63),Z7042,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3506,(R Z7815 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),Z4984,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1718,(R (R Z5720 u102 102) u107 107),Z1718,Z1718⟩,⟨Z2658,(R Z7298 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R Z4087 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1064 117),(R (R Z5129 u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z1926 40),Z6795,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z2963 121),(R Z7499 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z509,(R Z4386 u107 107),Z509,Z509⟩,⟨Z1222,Z5287,Z1222,Z1222⟩,⟨(R (R Z2264 u12 12) u42 42),Z6911,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3355,Z7708,Z3355,Z3355⟩⟩,⟨⟨Z667,(R Z4602 u107 107),Z667,Z667⟩,⟨(R Z1497 u125 125),(R Z5551 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u40 Z2465 40),Z7121,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3545⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z877,(R Z5021 u107 107),Z877,Z877⟩,⟨Z1788,(R Z5797 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2746 117),Z7396,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4142 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R Z5165 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7549,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4439,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),Z5435,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2299,(R Z6961 u28 28),Z2299,Z2299⟩,⟨Z3413,(R (R Z7746 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z702 u110 110),Z4655,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1600,Z5590,Z1600,Z1600⟩,⟨(R u57 Z2522 57),Z7176,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z4916 u84 84),Z758,Z758⟩,⟨Z1644,Z5633,Z1644,Z1644⟩,⟨Z2599,Z7240,Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,(R Z5067 u84 84),Z940,Z940⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7445 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z387,Z4206,Z387,Z387⟩,⟨(R u7 Z1135 7),Z5235,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6865,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z7603 u31 31) u52 52),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨(R u62 Z2362 62),(R Z7003 u31 31),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3470,(R Z7779 u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,Z4964,Z798,Z798⟩,⟨(R u65 Z1689 65),Z5680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,Z7266,Z2642,Z2642⟩⟩,⟨⟨(R Z295 u102 102),(R Z4051 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5109 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1868,Z6757,Z1868,Z1868⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7472 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z440,(R Z4334 u107 107),Z440,Z440⟩,⟨Z1183,(R Z5260 u102 102),Z1183,Z1183⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,⟨Z3321,(R Z7690 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z647,(R Z4531 u102 102),Z647,Z647⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5523 u107 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7061,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3515,Z7829,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u42 42),(R Z5727 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,(R Z7322 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z319 71),Z4098,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5133 u84 84),Z1077,Z1077⟩,⟨(R u40 Z1935 40),(R Z6804 u52 52),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u57 Z3020 57),Z7515,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4399,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1232 u120 120),Z5296,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u106 Z2279 106),(R Z6923 u31 31),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3373,Z7727,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R Z4615 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1535 126),(R Z5557 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2486,(R Z7130 u28 28),Z2486,Z2486⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 Z882 26),Z5029,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1794,(R Z5809 u107 107),Z1794,Z1794⟩,⟨(R u117 Z2758 117),Z7405,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4154 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R Z5172 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6838,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4445,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2316 u61 61),Z6975,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4675,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),Z5596,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7192 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z781 u12 12),Z4925,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1651,Z5645,Z1651,Z1651⟩,⟨(R Z2608 u122 122),(R Z7246 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,(R Z5089 u84 84),Z954,Z954⟩,⟨Z1847,Z6731,Z1847,Z1847⟩,⟨(R u56 Z2832 56),(R Z7450 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4223,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z6879 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7630 u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z620,Z4495,Z620,Z620⟩,⟨Z1388,Z5489,Z1388,Z1388⟩,⟨Z2402,Z7018,Z2402,Z2402⟩,⟨Z3489,(R Z7793 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),Z4971,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1698 65),Z5688,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7277,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z302 7),Z4063,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1047 u53 53),(R (R Z5116 u84 84) u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1893,Z6772,Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z7483,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4346,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1193,(R Z5266 u102 102),Z1193,Z1193⟩,⟨Z2208,Z6898,Z2208,Z2208⟩,⟨Z3328,(R (R Z7695 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4547 u102 102),Z652,Z652⟩,⟨Z1475,Z5527,Z1475,Z1475⟩,⟨(R (R Z2452 u107 107) u127 127),Z7075,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3522,Z7837,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4997,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),(R Z5736 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2694,Z7340,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z324 71),Z4113,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R (R Z5142 u84 84) u102 102),Z1088,Z1088⟩,⟨Z1949,Z6814,Z1949,Z1949⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7520 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4422,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5419,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6935,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3380,(R (R Z7734 u28 28) u31 31),Z3380,Z3380⟩⟩,⟨⟨Z680,Z4627,Z680,Z680⟩,⟨(R u126 Z1546 126),Z5566,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7142 u31 31),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨(R Z1815 u107 107),Z5823,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7413 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4163 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1116,(R Z5181 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z6844 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3104,Z7581,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z587 76),Z4462,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5449,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2321 u61 61),(R Z6983 u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z7756 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5602 u102 102),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7200 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z4931,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1655,(R Z5657 u102 102),Z1655,Z1655⟩,⟨Z2613,(R Z7253 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R Z967 u84 84),(R Z5094 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1854,Z6740,Z1854,Z1854⟩,⟨(R u63 Z2843 63),(R Z7457 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5247 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 Z2177 106),Z6885,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7648 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4518 u102 102) u107 107),Z629,Z629⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨(R u63 Z2413 63),(R Z7032 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3500,(R Z7801 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7292 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z307 7),Z4074,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1054,(R Z5121 u84 84),Z1054,Z1054⟩,⟨(R u117 Z1911 117),Z6786,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),(R Z7488 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4371,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u56 Z1201 56),(R Z5280 u107 107),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2247,Z6905,Z2247,Z2247⟩,⟨Z3341,(R Z7701 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z657,(R Z4594 u107 107),Z657,Z657⟩,⟨Z1487,(R Z5535 u102 102),Z1487,Z1487⟩,⟨Z2458,(R Z7097 u28 28),Z2458,Z2458⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z866 26),(R Z5005 u102 102),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1765,(R Z5790 u107 107),Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7356 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4130 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1101 u30 30),(R (R Z5158 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6829 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3034 57),(R Z7528 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4434 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2287 76),Z6943,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3386,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1582,Z5575,Z1582,Z1582⟩,⟨(R (R Z2506 u104 104) u110 110),Z7154,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3589⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3863,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z5049,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z5841,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2772,Z7427,Z2772,Z2772⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4170 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1123,Z5214,Z1123,Z1123⟩,⟨(R u40 Z2041 40),(R Z6849 u31 31),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3116,(R (R Z7588 u28 28) u31 31),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z591 76),(R Z4478 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1372,(R Z5458 u102 102),Z1372,Z1372⟩,⟨Z2339,Z6989,Z2339,Z2339⟩,⟨Z3446,(R (R Z7764 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R Z4906 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,(R Z5619 u107 107),Z1633,Z1633⟩,⟨(R (R Z2582 u52 52) u58 58),Z7212,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z4913 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5627,Z1640,Z1640⟩,⟨Z2590,Z7224,Z2590,Z2590⟩⟩,⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z926,(R (R Z5064 u84 84) u107 107),Z926,Z926⟩,⟨Z1827,Z6716,Z1827,Z1827⟩,⟨(R u62 Z2790 62),Z7440,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R Z5224 u102 102),Z1128,Z1128⟩,⟨Z2083,Z6860,Z2083,Z2083⟩,⟨(R Z3121 u122 122),(R Z7594 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z596 76),Z4485,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1378,(R Z5476 u107 107),Z1378,Z1378⟩,⟨(R u62 Z2351 62),(R Z6997 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R Z7769 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z4958,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),(R Z5674 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),(R Z7261 u31 31),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,⟨Z976,(R (R Z5104 u84 84) u102 102),Z976,Z976⟩,⟨(R Z1865 u104 104),Z6751,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 Z2882 56),Z7467,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5253,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6890,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3317,Z7672,Z3317,Z3317⟩⟩,⟨⟨Z641,(R Z4527 u102 102),Z641,Z641⟩,⟨(R u76 Z1439 76),Z5515,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2423,Z7046,Z2423,Z2423⟩,⟨Z3509,Z7816,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4985,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R (R Z5723 u102 102) u107 107),Z1724,Z1724⟩,⟨Z2659,Z7300,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4091,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1067 117),(R Z5130 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z1927 40),(R Z6796 u28 28),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7512 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,(R Z4387 u107 107),Z512,Z512⟩,⟨(R Z1229 u84 84),Z5290,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6916,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3357,Z7714,Z3357,Z3357⟩⟩,⟨⟨Z670,(R Z4603 u107 107),Z670,Z670⟩,⟨(R Z1498 u125 125),(R Z5552 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u40 Z2469 40),(R Z7126 u52 52),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z878 26),(R Z5023 u107 107),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1790,(R Z5800 u107 107),Z1790,Z1790⟩,⟨(R u117 Z2748 117),Z7398,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4144 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1107,(R Z5166 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1996 7),Z6835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7550 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z579 76),Z4440,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1282 u90 90),Z5436,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,Z6964,Z2304,Z2304⟩,⟨Z3415,(R Z7747 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),Z4666,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1601 u127 127),Z5591,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7179 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R Z4919 u84 84),Z774,Z774⟩,⟨Z1646,Z5636,Z1646,Z1646⟩,⟨Z2602,Z7241,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z941,(R Z5068 u84 84),Z941,Z941⟩,⟨(R u40 Z1836 40),(R Z6721 u28 28),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2816 126),(R Z7446 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4207,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5236 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6866,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3201 126),Z7614,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,Z4491,Z609,Z609⟩,⟨Z1385,Z5483,Z1385,Z1385⟩,⟨(R u62 Z2364 62),(R Z7006 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3471,(R (R Z7780 u31 31) u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,Z4967,Z799,Z799⟩,⟨(R u65 Z1692 65),Z5681,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z7271,Z2643,Z2643⟩⟩,⟨⟨(R Z296 u102 102),(R Z4052 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1023,(R Z5110 u84 84),Z1023,Z1023⟩,⟨(R Z1869 u104 104),Z6760,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2939 57),Z7473,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4339,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1187,(R Z5261 u102 102),Z1187,Z1187⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨Z3323,(R Z7691 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z649,(R Z4534 u102 102),Z649,Z649⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5524,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2449 u107 107),(R Z7072 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3517,(R Z7830 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4994,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u42 42),(R Z5730 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,(R Z7333 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),Z4099,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R Z5136 u84 84),Z1079,Z1079⟩,⟨(R u40 Z1937 40),Z6807,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3021 57),Z7516,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4403,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5298,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u106 Z2280 106),Z6925,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3375,Z7729,Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),Z4622,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1536 126),Z5559,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2487,(R Z7133 u28 28),Z2487,Z2487⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u26 Z884 26),Z5030,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1797,Z5817,Z1797,Z1797⟩,⟨(R u117 Z2761 117),Z7408,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4155 u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1113,(R Z5173 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R (R Z6839 u28 28) u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7578 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4446,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5446,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2318 u61 61),Z6976,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R (R Z7752 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4686,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R (R Z5599 u102 102) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7193 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,(R Z4926 u102 102),Z782,Z782⟩,⟨Z1652,(R (R Z5654 u102 102) u107 107),Z1652,Z1652⟩,⟨(R Z2610 u122 122),Z7247,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R Z5090 u84 84),Z958,Z958⟩,⟨Z1848,Z6732,Z1848,Z1848⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z7451 u28 28) u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4226,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5241,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2164 106),Z6880,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7636,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4506,Z621,Z621⟩,⟨Z1389,Z5492,Z1389,Z1389⟩,⟨(R u63 Z2404 63),(R Z7020 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3491,(R (R Z7796 u31 31) u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),Z4972,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1700 65),Z5691,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z7282,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z304 7),Z4067,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1049 u53 53),(R (R Z5118 u84 84) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z6779,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2947 57),(R Z7484 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4347,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 Z1195 56),(R Z5277 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2210,(R Z6899 u52 52),Z2210,Z2210⟩,⟨Z3333,(R Z7696 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4548 u102 102),Z653,Z653⟩,⟨Z1476,Z5530,Z1476,Z1476⟩,⟨(R (R Z2453 u107 107) u127 127),Z7081,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3524,(R Z7849 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1753 106),(R Z5738 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2695,Z7350,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z325 71),Z4114,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1098 u30 30),(R (R Z5143 u84 84) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R Z6816 u52 52),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7522 u28 28) u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z525 76),Z4424,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5420 u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6936 u28 28),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3382,(R (R Z7735 u28 28) u31 31),Z3382,Z3382⟩⟩,⟨⟨Z681,Z4631,Z681,Z681⟩,⟨(R Z1547 u90 90),Z5567,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7145,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z5826,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7416,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4164 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1118,(R Z5185 u84 84),Z1118,Z1118⟩,⟨(R Z2024 u104 104),(R Z6845 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3106,Z7584,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z588 76),Z4463,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5452,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2332,Z6984,Z2332,Z2332⟩,⟨Z3441,(R (R Z7757 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5606 u102 102),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7202,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z4932,Z787,Z787⟩,⟨Z1656,(R Z5658 u102 102),Z1656,Z1656⟩,⟨Z2625,(R Z7254 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R Z968 u84 84),(R Z5095 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1858,Z6741,Z1858,Z1858⟩,⟨(R u117 Z2863 117),(R Z7458 u31 31),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5249 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6886,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),(R Z7649 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z631,(R (R Z4519 u102 102) u107 107),Z631,Z631⟩,⟨Z1393,Z5509,Z1393,Z1393⟩,⟨(R u63 Z2415 63),Z7033,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3501,Z7802,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4979,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5717 u102 102) u107 107),Z1706,Z1706⟩,⟨Z2655,Z7293,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),Z4075,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1056 117),(R Z5122 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6789,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4374,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u56 Z1202 56),(R Z5283 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2248,Z6906,Z2248,Z2248⟩,⟨Z3351,(R Z7702 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z659,(R Z4595 u107 107),Z659,Z659⟩,⟨Z1490,(R Z5536 u102 102),Z1490,Z1490⟩,⟨(R u40 Z2459 40),Z7100,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z869 26),(R Z5006 u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1767,(R Z5791 u107 107),Z1767,Z1767⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7358 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4135 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),(R (R Z5159 u84 84) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6830 u31 31),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z3046 121),(R (R Z7529 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4435 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1276 121),Z5431,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2288 76),Z6945,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3388,(R (R Z7740 u28 28) u31 31),Z3388,Z3388⟩⟩,⟨⟨Z692,Z4650,Z692,Z692⟩,⟨Z1585,Z5579,Z1585,Z1585⟩,⟨Z2507,(R Z7156 u52 52),Z2507,Z2507⟩,Z3591⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨(R Z915 u90 90),(R Z5058 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,Z5845,Z1820,Z1820⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7434 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4171 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6852 u31 31),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3117,(R Z7589 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z592 76),(R Z4479 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,(R Z5459 u102 102),Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6990 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3449,(R Z7765 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),(R Z4907 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,(R Z5620 u107 107),Z1635,Z1635⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7213 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38298 ok38298)
