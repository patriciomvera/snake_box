import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726504) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 981879285223211052) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 138001058529300) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 7010429357724455305228) (lf 2056419) (lf 2056419))) (node (node (lf 110511187370117) (lf 1117018061242564708) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 8265123232001670463546) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 1130494776941264932) (lf 114912724066449) (lf 114912724066449)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 10201415704) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287171734) (lf 136353133035596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510338081) (lf 138001998348358) (lf 6510338081) (lf 6510338081)) (node (lf 3391789) (lf 127555160834080) (lf 3391789) (lf 3391789))) (node (node (lf 50029859659795) (lf 123151745187880) (lf 50029859659795) (lf 50029859659795)) (node (lf 11953940561512800755716) (lf 137997836353544) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274597) (lf 828744803935240200) (lf 7047274597) (lf 7047274597)) (node (lf 3285391) (lf 1044942878038360132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597573) (lf 123154631229492) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 1026926274868150324) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1130494776001740822) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991351) (lf 7674539165976971395084) (lf 991351) (lf 991351))) (node (node (lf 1155085) (lf 864774695634141208) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 112163071557696) (lf 4228243499) (lf 4228243499)) (node (lf 581655) (lf 1130525563267301412) (lf 581655) (lf 581655)) (node (lf 3195149) (lf 936831191234117654) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 864776894657396764) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998078618) (lf 14630764634) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 1103490773510832196) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 855780697230000164) (lf 3473729) (lf 3473729))) (node (node (lf 8043618172539944263818) (lf 15033172008) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217785703672605851654) (lf 1130514566271811592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 6125057697579801018376) (lf 128108608659657) (lf 128108608659657)) (node (lf 3187075) (lf 8560199086184591867974) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 1116994971498381370) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 868404) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 1103472078994309146) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1121531563521933496) (lf 8560181039900245147660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7527046286980775231620) (lf 1026904284635496472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 9150611986836148224064) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844702937114) (lf 138004682555430) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162391) (lf 130853696094230) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 981870486713958428) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325087) (lf 8412724223781565628506) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 138004682850378) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244363) (lf 130853696225318) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 1117019159478976552) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 1103472078054785036) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307430383788) (lf 855780695350951944) (lf 130307430383788) (lf 130307430383788)) (lf 774702707851493400))) (node (node (node (lf 1105927) (lf 15033524320) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 8456585268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 138000118136864) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 765693303332274196) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 7527172385566955733016) (lf 1695883) (lf 1695883)) (node (lf 12416606375) (lf 13422805064) (lf 12416606375) (lf 12416606375)) (node (lf 1008927827197264028) (lf 138001864065092) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3277089) (lf 101165404782618) (lf 3277089) (lf 3277089))) (node (node (lf 2214797333) (lf 10469851164) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 1035953267077333092) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 7305541231908302716936) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 114361558761552) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 9150449846254446313516) (lf 14966841503) (lf 14966841503)) (node (lf 110514274869385) (lf 1103464382010146836) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 8560172030501967134728) (lf 974899) (lf 974899)) (lf 837755301926486044)))) (node (node (node (node (lf 155655) (lf 136348770959400) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 9150593961442522431532) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1103492969312894996) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 7674512144379207122956) (lf 1859763) (lf 1859763))) (node (node (lf 900799099506311300) (lf 126453166358630) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 981886981804605498) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 138000521789476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 1071978767037743124) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 981868288764755992) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 1008918473831350348) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 134705074077790) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 936853181466918944) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 12482723880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 1130494775062216712) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274537) (lf 7674521149379438624776) (lf 7047274537) (lf 7047274537)) (node (lf 3457393) (lf 999913478834339920) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597575) (lf 9329164340) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 13422362676) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301387) (lf 1130507970141470742) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130791) (lf 891789696731185164) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 774702702281457688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (node (lf 794649) (lf 1130496976098770982) (lf 794649) (lf 794649)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 1008892084880736284) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 138004682801220) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 130853696208932) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236565) (lf 16643981352) (lf 18143888236565) (lf 18143888236565)) (node (lf 927851487757353094) (lf 1130525561388253192) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108541542600) (lf 7010501413119470108680) (lf 128108541542600) (lf 128108541542600)) (node (lf 3416479) (lf 8560289160376162697290) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 1026926277485690944) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 119853881704500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 138000521707546) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 828744804740546580) (lf 1007723) (lf 1007723))) (node (node (lf 385031) (lf 102264782405656) (lf 385031) (lf 385031)) (node (lf 1466419) (lf 112163608428616) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 1044936278686892054) (lf 3293463) (lf 3293463))) (node (node (lf 10268893331) (lf 7379535384781250838556) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028256) (lf 1026940570264436826) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041038983332) (lf 138004682899536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490125) (lf 909828290939273254) (lf 3490125) (lf 3490125))) (node (node (lf 6375612447) (lf 11543150636) (lf 6375612447) (lf 6375612447)) (node (lf 5436416069) (lf 138000521592844) (lf 5436416069) (lf 5436416069)) (node (lf 16040706222) (lf 999895883427069960) (lf 16040706222) (lf 16040706222)) (lf 900803497418096664))) (node (node (node (lf 581639) (lf 1106046) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 864793390150582330) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 12349038624) (lf 16040845519) (lf 16040845519)) (node (lf 69826975096895) (lf 936830091722489876) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433759) (lf 8486403077401597247512) (lf 1433759) (lf 1433759)) (node (lf 12416508055) (lf 1008916276150272072) (lf 12416508055) (lf 12416508055)) (node (lf 8523620447) (lf 138002266718282) (lf 8523620447) (lf 8523620447)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462613) (lf 9150566931048665137180) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624729795) (lf 1117019159881777254) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 6051198663690790535176) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 891817191635730494) (lf 3391845) (lf 3391845))) (node (node (lf 53328528777241) (lf 900814490588217388) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035269) (lf 134700106776596) (lf 128107132035269) (lf 128107132035269)) (node (lf 811059) (lf 8191291192222633558024) (lf 811059) (lf 811059)) (lf 1026906486007955484)))) (node (node (node (node (lf 286739) (lf 1026915282369413164) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1035922479409578028) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1103509461987557396) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991349) (lf 792716007184711692) (lf 991349) (lf 991349))) (node (node (lf 106507) (lf 136348502573176) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1116994970223198266) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 1103489671851704356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 828747003898052630) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 8486529178191163850776) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942032) (lf 15973417077) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 936857579513495584) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 1008911876090232872) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026932878649893058) (lf 134701986676744) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258153) (lf 6051225685288554807304) (lf 7047258153) (lf 7047258153)) (node (lf 3539315) (lf 130856783380574) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 1117002666804314164) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323589) (lf 1130514567211335702) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147497) (lf 891809492638416908) (lf 8121147497) (lf 8121147497))) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 8120967241) (lf 138001058676774) (lf 8120967241) (lf 8120967241)) (node (lf 3260687) (lf 101166882144278) (lf 3260687) (lf 3260687))) (node (node (lf 10182728842672787832836) (lf 7084324429206577840156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11732417495893935505438) (lf 136354743648356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134604255219359170596) (lf 1103503967784779846) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162439) (lf 8560181053094384680996) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305635348) (lf 1026943867054456872) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 792724803009429512) (lf 58830516477995) (lf 58830516477995)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 1008916276754251848) (lf 11074084997) (lf 11074084997)) (node (lf 1333122667058069512) (lf 123152416636980) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 5302214727) (lf 1130514567479771162) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 6051225691885624573972) (lf 2056379) (lf 2056379))) (node (node (lf 81605370723245044590002182) (lf 7379562404179991855128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 9150503904843137646664) (lf 1466515) (lf 1466515)) (node (lf 9224362949183415074970) (lf 1103496269324222506) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 8560172038198548529174) (lf 3244315) (lf 3244315))) (node (node (lf 1253401) (lf 864776897476165660) (lf 1253401) (lf 1253401)) (node (lf 106115624272048) (lf 1026943867457142880) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400238713586335814) (lf 134706148212840) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3260753) (lf 130854233096230) (lf 3260753) (lf 3260753))) (node (node (lf 4228112407) (lf 7379535393577343860780) (lf 4228112407) (lf 4228112407)) (node (lf 4899512329) (lf 1103490769752735756) (lf 4899512329) (lf 4899512329)) (node (lf 3014760) (lf 909828288926007304) (lf 3014760) (lf 3014760)) (lf 1008889888475185176))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 900822188511789114) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436448841) (lf 138001997414432) (lf 5436448841) (lf 5436448841)) (node (lf 1720444884831944766) (lf 792724803814735892) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1187857) (lf 112160387203096) (lf 1187857) (lf 1187857)) (node (lf 12013854871) (lf 9150620998433449492552) (lf 12013854871) (lf 12013854871)) (node (lf 123160269373646) (lf 134705745100904) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408169) (lf 96768029392928) (lf 3408169) (lf 3408169))) (node (node (lf 84122707067016) (lf 85770363551772) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235375299) (lf 138001997799494) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 7231790284410349322248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 936857585956028486) (lf 3408231) (lf 3408231))) (node (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044949476249747652) (lf 1130493676355878932) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056437) (lf 5534689831825006821388) (lf 2056437) (lf 2056437)) (lf 102263909990440)))) (node (node (node (node (lf 1106053) (lf 109960223064116) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 102261695397940) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 134700240994326) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 6051225687487578062860) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 85772107743256) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 109964048269376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1103492970386636836) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 96767089836054) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 1116976278525526040) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 125358956118106) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 1026930672914726952) (lf 120409073901723) (lf 120409073901723)) (node (lf 1026932878448541828) (lf 1130507969201946632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032745) (lf 101164196823048) (lf 8121032745) (lf 8121032745)) (node (lf 3424633) (lf 8191291221909447508030) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 1008908580441292858) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253702) (lf 14630469684) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793800333) (lf 1103509462121775126) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956185273) (lf 7674701295563557027852) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6346382602072256233604) (lf 774702707247513624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 981890280339488832) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 909823891819020310) (lf 3195157) (lf 3195157))) (node (node (lf 702645114753925252) (lf 8412490002516081475612) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115691405471) (lf 15436071014) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 138004682817606) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 828755801064947750) (lf 3293511) (lf 3293511))) (node (node (lf 120956816408724) (lf 123153758814248) (lf 120956816408724) (lf 120956816408724)) (node (lf 57729259987013) (lf 1103466580496564236) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355992207350703931434) (lf 792727002032717832) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 1117002667811340360) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488291) (lf 125352782102580) (lf 32438747488291) (lf 32438747488291)) (node (lf 14027448519) (lf 138004682457114) (lf 14027448519) (lf 14027448519)) (node (lf 2056413) (lf 7305604288900155785236) (lf 2056413) (lf 2056413))) (node (node (lf 1433745) (lf 8412580072309605793816) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 125357748158536) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853149) (lf 16443179184) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 8191291199919214952470) (lf 3490077) (lf 3490077))) (node (node (lf 18143619768329) (lf 119857237147676) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 1117015860944126048) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 5682227753418909384712) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 1071961176327831594) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 7379562415175108132908) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1130517865075179532) (lf 57729796874249) (lf 57729796874249)) (node (lf 958563) (lf 130854232850440) (lf 958563) (lf 958563)) (lf 83571944439832))) (node (node (node (lf 79791760533807327459983364) (lf 123154363039840) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 164929764409356) (lf 918836587021303866) (lf 164929764409356) (lf 164929764409356)) (node (lf 114912858317001) (lf 138003608223776) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303889002688) (lf 1044931880506163220) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214731785) (lf 119856968712216) (lf 2214731785) (lf 2214731785)) (node (lf 855785096216887446) (lf 123158993305676) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123160269275294) (lf 16846274736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 101166210138144) (lf 3244331) (lf 3244331))) (node (node (lf 101165338624136) (lf 1116987273641295912) (lf 101165338624136) (lf 101165338624136)) (node (lf 55530505183301) (lf 1103463281693196296) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 1071938084301602824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441003) (lf 130855843790928) (lf 3441003) (lf 3441003))) (node (node (lf 2885984291) (lf 136350985551916) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 134701986775060) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056439) (lf 6124985642184786214924) (lf 2056439) (lf 2056439)) (lf 1105960))))) (node (node (node (node (node (lf 155653) (lf 126453166161960) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 8412724198492798189612) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1130507970007253012) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403))) (node (node (lf 110511187435657) (lf 125353386295396) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 8412697184591615311930) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556881) (lf 1130496975964553252) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 7674755343157132083220) (lf 3227907) (lf 3227907))) (node (node (lf 14026940557) (lf 136349643374616) (lf 14026940557) (lf 14026940557)) (node (lf 1107989973884518550) (lf 13691240524) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332689952801) (lf 138002266783818) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 108863999754272) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 125351036878888) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342723) (lf 1103472077786349576) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498665) (lf 7231799291609604079624) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375473) (lf 936857586492899398) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138823) (lf 136348502523956) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 105560230330420) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1130496975025029142) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523800679) (lf 738667307118886924) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 10200875032) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 8412634137495366893632) (lf 4228243495) (lf 4228243495)) (node (lf 6375923735) (lf 1103509463061299236) (lf 6375923735) (lf 6375923735)) (node (lf 3244301) (lf 1044917583901622294) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 918820090991149084) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 125359358771296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15369789635) (lf 1130512371275055172) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 891809494249029668) (lf 3522881) (lf 3522881))) (node (node (lf 8043618171440365453450) (lf 15301640232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113812943986883) (lf 1103496267042521096) (lf 113812943986883) (lf 113812943986883)) (node (lf 136904835915977) (lf 6272631650169745866760) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 8191291226307494019142) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 102263910547514) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 16643981364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 1130493676758532122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153058410180968632) (lf 675621310113693716) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 385041) (lf 83569997676568) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 1116998268758081600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696388194831515674) (lf 134701986955306) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 891813891356016662) (lf 3211543) (lf 3211543))) (node (node (lf 85772108734596) (lf 1008892084880834588) (lf 85772108734596) (lf 85772108734596)) (node (lf 864796144299262110) (lf 1008926170412744794) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041039229092) (lf 1130525566220091472) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342667) (lf 855785095410728998) (lf 3342667) (lf 3342667))) (node (node (lf 2214846491) (lf 136347898544168) (lf 2214846491) (lf 2214846491)) (node (lf 7047028807) (lf 1130494775330652172) (lf 7047028807) (lf 7047028807)) (node (lf 16040902862) (lf 882802293115224072) (lf 16040902862) (lf 16040902862)) (lf 83571943833624))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 136347898544180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 16443113504) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 96766955618324) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 109961363914776) (lf 1302663) (lf 1302663)) (node (lf 12416606359) (lf 8265123239698251857992) (lf 12416606359) (lf 12416606359)) (node (lf 1826911) (lf 134703463399494) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 855768595756744730) (lf 3326241) (lf 3326241))) (node (node (lf 1677893641) (lf 136349911810076) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 125352782151780) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 5534689829625983565832) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 122058140155998) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 7527172396562072010796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035271) (lf 1130485979774369812) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007715) (lf 7674737322161552801800) (lf 1007715) (lf 1007715)) (lf 10470088732)))) (node (node (node (node (lf 155659) (lf 9060728872) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1008900882987483180) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1130514567077117972) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 900803497552822404) (lf 136348502524010) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390243469) (lf 1008908578226700346) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 134702523777060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3350935) (lf 1071984264595963924) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 981868290106933272) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 9150593979034708475980) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564942032) (lf 122058139721822) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 999903577189629984) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897477251082) (lf 981886979388424232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 112713432342661) (lf 1103475376321282056) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500754985) (lf 8191029983444245594120) (lf 66527500754985) (lf 66527500754985)) (node (lf 3482023) (lf 1044949475108126800) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 864793392365174842) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 981894675969933364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 1103489670912180246) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040055) (lf 792723703766220812) (lf 2040055) (lf 2040055))) (node (node (lf 95118293082253) (lf 6862963498122637312024) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 991305) (lf 134701986922534) (lf 991305) (lf 991305)) (node (lf 3162383) (lf 792727002972241942) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 1026906483658653724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 15033417824) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 1044936279626416164) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236557) (lf 1032232) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 1103509461182251016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 7305649318299359805448) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441021) (lf 1071984268219842634) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 1035933476740448320) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 1117012562409111604) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 138001058578458) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 7674521155976508391444) (lf 1007707) (lf 1007707))) (node (node (lf 385055) (lf 8043618169236979400728) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 8043699260418551283784) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 1130511270018580522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 7305766419586253045782) (lf 3326231) (lf 3326231))) (node (node (lf 10671562903) (lf 7527109337371195686940) (lf 10671562903) (lf 10671562903)) (node (lf 21475368992) (lf 1117012562409242714) (lf 21475368992) (lf 21475368992)) (node (lf 1892455) (lf 1103509466953613406) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 936849888703545382) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 1008900880973856812) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 134702523580428) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 1044931879700856840) (lf 131407076245678) (lf 131407076245678)) (lf 900803497686532120))) (node (node (node (lf 1122439) (lf 1008926172627337306) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 7527172404258653405242) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8781650092566125297862) (lf 16845832224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884832141406) (lf 1044916484389994516) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1695903) (lf 900803495471939608) (lf 1695903) (lf 1695903)) (node (lf 16577405095) (lf 8486529204579442917448) (lf 16577405095) (lf 16577405095)) (node (lf 8523604059) (lf 134704134488144) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 7674737332057157451802) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462601) (lf 981870489130188828) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 136347898544234) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 6124985639985762959368) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 936853187909517374) (lf 3424613) (lf 3424613))) (node (node (lf 53330676293661) (lf 900814491930394668) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455598217) (lf 81372115107860) (lf 114912455598217) (lf 114912455598217)) (node (lf 679987) (lf 8560226073697495678984) (lf 679987) (lf 679987)) (lf 1116978478555529244)))) (node (node (node (node (lf 548883) (lf 1035922481624170540) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 94566456573996) (lf 29139809902627) (lf 29139809902627)) (node (lf 981896882577490058) (lf 1130531059751780372) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958565) (lf 828744804203675660) (lf 958565) (lf 958565))) (node (node (lf 221195) (lf 702645107438092312) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 102263037968442) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1130511269615927332) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7010456384819777716246) (lf 3178761) (lf 3178761))) (node (node (lf 5570224147) (lf 1026904285038542872) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 1117004865827848268) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668560) (lf 16443621560) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391803) (lf 1044943972181000224) (lf 3391803) (lf 3391803))) (node (node (lf 120407060603027) (lf 1026926274868150312) (lf 120407060603027) (lf 120407060603027)) (node (lf 918844288368394372) (lf 138000521560072) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 828747002958528520) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 130857454469224) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 12483387450) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 109959619084340) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724033677) (lf 1130517865746268182) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583272) (lf 936845488912203788) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112710479093893) (lf 8264916047727113371672) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 12885934144) (lf 12819226791) (lf 12819226791)) (node (lf 6510157849) (lf 1130507971215212582) (lf 6510157849) (lf 6510157849)) (node (lf 3293455) (lf 855780696290476054) (lf 3293455) (lf 3293455))) (node (node (lf 10182836929063844724740) (lf 94568469331996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11732696719070832476190) (lf 15301853284) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13134604253569890156580) (lf 1130525565549002822) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211591) (lf 8560199067492894195748) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 1035951066443415592) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 666609718919331852) (lf 1646665) (lf 1646665)) (node (lf 1630370142498865226) (lf 828753600028393480) (lf 1630370142498865226) (lf 1630370142498865226)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 1026930675263766600) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1117015860944044084) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130517866014703642) (lf 6375989323) (lf 6375989323)) (node (lf 25502367860) (lf 6125012668180596998164) (lf 25502367860) (lf 25502367860))) (node (node (lf 1187979) (lf 7527136356769936703512) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 918844283602698312) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 1130517867088445482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 7674737329858134196246) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768341) (lf 109961632350236) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441922744) (lf 1035951066711900256) (lf 140750441922744) (lf 140750441922744)) (node (lf 13208400238713586335782) (lf 138004683096168) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342673) (lf 7674737338654227218470) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 8043618180232095678508) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 1130512367516958732) (lf 57729259970569) (lf 57729259970569)) (node (lf 3014736) (lf 936849886690279432) (lf 3014736) (lf 3014736)) (lf 1026904286984699928))) (node (node (node (lf 1122313) (lf 1035951068926492768) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8043699252721969889338) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 138002265882656) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 8265060162915189489688) (lf 1140957193) (lf 1140957193)) (node (lf 12819161239) (lf 109959619362888) (lf 12819161239) (lf 12819161239)) (node (lf 1008928926708908190) (lf 138004279984232) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 891802890870751264) (lf 3457321) (lf 3457321))) (node (node (lf 101165338640532) (lf 864785690750451752) (lf 101165338640532) (lf 101165338640532)) (node (lf 8338874188302428700867) (lf 138002668888144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 7305577260705321746440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457383) (lf 999907980739330118) (lf 3457383) (lf 3457383))) (node (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 936859236700815496) (lf 1103473178103300116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267)) (lf 105562444922920)))) (node (node (node (node (lf 1138821) (lf 1105972) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 1116994970222805044) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 137998775877654) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 8264843990133075312664) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 8486403099391829803072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119860928987282) (lf 1130514568150859812) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293449) (lf 101165136347158) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 83571340296216) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 1130517868430622782) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 1071947981785448484) (lf 3375425) (lf 3375425))) (node (node (lf 120409073868947) (lf 1117002666804314152) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878649892996) (lf 1103489669972656136) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047028777) (lf 891787497707929608) (lf 7047028777) (lf 7047028777)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 1026922978950807610) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 15033172020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 138004682424342) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315284712) (lf 7305793435686459179020) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7526974222789667537028) (lf 900803493190074392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 8412724209487914467392) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 1103496269055787046) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 936845489583292438) (lf 3227925) (lf 3227925))) (node (node (lf 702645114753925252) (lf 864776894657495068) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953575599) (lf 16643981418) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 1130517869235929162) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 101166882275366) (lf 3342663) (lf 3342663))) (node (node (lf 120956816408716) (lf 1035953265466703912) (lf 120956816408716) (lf 120956816408716)) (node (lf 40136939708425) (lf 1130488178260787212) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 7305676339897124077576) (lf 15906676941) (lf 15906676941)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 109960223506504) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 126450951569460) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 134701180551200) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 1071941383641841684) (lf 2105589) (lf 2105589))) (node (node (lf 1695889) (lf 8486367048604578218008) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 126457259802696) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305037) (lf 16845832368) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 1071984264730181654) (lf 3178785) (lf 3178785))) (node (node (lf 2214797335) (lf 123155772080156) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 123153758896224) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 630578716770140168) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 7674737340853250474026) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 8265006130714777223212) (lf 14966579355) (lf 14966579355)) (node (lf 7047028745) (lf 1130525561656688652) (lf 7047028745) (lf 7047028745)) (node (lf 958547) (lf 7305793433487435923464) (lf 958547) (lf 958547)) (lf 774704907143184412))) (node (node (node (lf 79791760605864921497911300) (lf 125353386131556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351104630041640972) (lf 123157785346106) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 127551201411104) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 1044936278552674324) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287270054) (lf 125358016593996) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610177917086) (lf 138001461477438) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260715) (lf 891803990382395424) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 94566456066088) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 1130485978969063432) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266164902) (lf 5682272789415183171592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457387) (lf 1044957171152650334) (lf 3457387) (lf 3457387))) (node (node (lf 2886000675) (lf 11543756844) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 96766956363796) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651)) (lf 1138728))))) (node (node (node (node (node (lf 286725) (lf 9329000488) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8486511174787770613804) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1103489670777962516) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 7305577262904345001996) (lf 2056371) (lf 2056371))) (node (node (lf 684626317392527492) (lf 125353654730852) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 8486484160886587736122) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 134701986906148) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 1071967771921301524) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 10201579544) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 8486484170782192386124) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 134704134553680) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 127555697704992) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707987) (lf 136347495333928) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907571876035) (lf 1130493675550572552) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 7305586267904576503816) (lf 8121032807) (lf 8121032807)) (node (lf 3408241) (lf 1044943977549987910) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204359) (lf 136348770959412) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 1116998268757737524) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 134701986791446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1040503) (lf 765688905285763084) (lf 1040503) (lf 1040503))) (node (node (lf 80999653353768227677749252) (lf 1008889885857480728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 8486421113790339317824) (lf 11879702699) (lf 11879702699)) (node (lf 794697) (lf 134706147655716) (lf 794697) (lf 794697)) (node (lf 3260685) (lf 792723704437309462) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 10469310492) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 126458870415456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789603) (lf 1130517868833275972) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 909823892758544420) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 15435874344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007083520195) (lf 1130517864806744072) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835899593) (lf 792723703497785352) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375485) (lf 8560226107782356140102) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 12886007872) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1032244) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1130494776270176282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056315) (lf 6051207677487115059220) (lf 2056315) (lf 2056315))) (node (node (lf 647185) (lf 7379535382582227583000) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 105561572851776) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245066907) (lf 138000521838634) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 909828289865531414) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 1026906483658752028) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9150593986731289870426) (lf 1581121) (lf 1581121)) (node (lf 9003056068993060733092) (lf 1103509466014089296) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375437) (lf 882806693175001126) (lf 3375437) (lf 3375437))) (node (node (lf 2214846487) (lf 864785690750517292) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 1130496974353940492) (lf 4899528713) (lf 4899528713)) (node (lf 16040902830) (lf 891809492369981448) (lf 16040902830) (lf 16040902830)) (lf 837753102634795032))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 7379562422871689527354) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 16845766688) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 101165002129428) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 8043681219631762702360) (lf 1433735) (lf 1433735)) (node (lf 12819308711) (lf 981894678385999944) (lf 12819308711) (lf 12819308711)) (node (lf 6510338139) (lf 138001998282822) (lf 6510338139) (lf 6510338139)) (node (lf 3309861) (lf 891797393312579610) (lf 3309861) (lf 3309861))) (node (node (lf 2214797321) (lf 10470015004) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 1117018060370149476) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 5682263782215928414216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3228003) (lf 127555698294888) (lf 3228003) (lf 3228003))) (node (node (lf 18143888220177) (lf 109962706092076) (lf 18143888220177) (lf 18143888220177)) (node (lf 114912455614601) (lf 693635714730115092) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007667) (lf 8191246156226359771144) (lf 1007667) (lf 1007667)) (lf 10470121500)))) (node (node (node (node (lf 286731) (lf 9329164328) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1130517865612050452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 8559955859918876213260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 900803498022609030) (lf 136348770959466) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577765) (lf 9150593969139103825978) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 138001058660388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 693636808134836246) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 1008889886529028120) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 1008918475173527628) (lf 136352328261784) (lf 136352328261784)) (node (lf 123709958095056) (lf 138003608961118) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473717) (lf 891820483057057824) (lf 3473717) (lf 3473717))) (node (node (lf 85232590957989897410068490) (lf 1116994970222805032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 1130496974085505032) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032805) (lf 8559964864919107715080) (lf 8121032805) (lf 8121032805)) (node (lf 3359091) (lf 130855843856464) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 900822189115768890) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 1035937872303685684) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1103490770423824406) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 8560027917512914272268) (lf 2023655) (lf 2023655))) (node (node (lf 112710479126669) (lf 7084324427007554584600) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 598041) (lf 138000521805862) (lf 598041) (lf 598041)) (node (lf 3211535) (lf 7305676347593705472022) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 1035913683047612444) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 126459138850916) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1103496271203270726) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 130854233079844) (lf 3260741) (lf 3260741))) (node (node (lf 15944730714125) (lf 1008926169741606952) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035937878814244998) (lf 1130531058946473992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093896) (lf 1071946880394756104) (lf 136355080093896) (lf 136355080093896)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 13422362631) (lf 9463472261) (lf 9463472261)) (node (lf 1333122667058085924) (lf 119855223881780) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5436465223) (lf 1130507970409906202) (lf 5436465223) (lf 5436465223)) (node (lf 1007675) (lf 8559964871516177481748) (lf 1007675) (lf 1007675))) (node (node (lf 647199) (lf 8264979098121896673304) (lf 647199) (lf 647199)) (node (lf 1532083) (lf 8486421118188385828936) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 1130512369530224682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 7674701301061115166742) (lf 3162395) (lf 3162395))) (node (node (lf 10671546515) (lf 8043618171436002656284) (lf 10671546515) (lf 10671546515)) (node (lf 106115691389105) (lf 119855224012890) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 130856782831710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 999900283486847014) (lf 3211601) (lf 3211601))) (node (node (lf 4228112411) (lf 1116987273641361452) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 138001058463756) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 130853695979528) (lf 131407076245678) (lf 131407076245678)) (lf 10201653272))) (node (node (node (lf 1237127) (lf 1117012563684425818) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 109963645616186) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712209) (lf 138001460477984) (lf 1712209) (lf 1712209)) (node (lf 1720444884832141374) (lf 792723704303091732) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1695919) (lf 9150485864056349065240) (lf 1695919) (lf 1695919)) (node (lf 16577405079) (lf 9150611991234194735176) (lf 16577405079) (lf 16577405079)) (node (lf 123710025195727) (lf 138002669371472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 8560181047596826542106) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 1008892085552283676) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235342531) (lf 137999045009434) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 792714907404632072) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457381) (lf 1044939578966605886) (lf 3457381) (lf 3457381))) (node (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595131529) (lf 137998641659924) (lf 128106595131529) (lf 128106595131529)) (node (lf 111830139851395718072385586) (lf 1071978766232436744) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478823964700)))) (node (node (node (node (lf 548899) (lf 102263909990452) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 1116987274044571692) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 138004682407956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958517) (lf 7305586270103599759372) (lf 958517) (lf 958517))) (node (node (lf 352267) (lf 6346382606463792283672) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 1116994970625966138) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 745555) (lf 1103490771363348516) (lf 745555) (lf 745555)) (node (lf 3211529) (lf 7305604289999667413014) (lf 3211529) (lf 3211529))) (node (node (lf 3422773267) (lf 1026904286380720152) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909018) (lf 1117004866230616140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589652176) (lf 16846274744) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277119) (lf 1044949469739221024) (lf 3277119) (lf 3277119))) (node (node (lf 120409073885339) (lf 1116998268757737512) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412634141899923931268) (lf 134702523547656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139051561) (lf 738665108095631368) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375481) (lf 8560181067388035842110) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 981886982408585274) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 13690830900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1103503964563554326) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956300009) (lf 1044931879969292300) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 112711552835717) (lf 8412490000317058220056) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 8265123235300205346880) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956157976) (lf 1130511269750145062) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3326223) (lf 882802294054748182) (lf 3326223) (lf 3326223))) (node (node (lf 86321931657363) (lf 8043555121041219354652) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953575611) (lf 15435907174) (lf 12953575611) (lf 12953575611)) (node (lf 13134604255219358924836) (lf 1103509465343000646) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3227975) (lf 8560226089090658467876) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 123152416636968) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 1130484879725854732) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630370142498865194) (lf 7010510420318724866056) (lf 1630370142498865194) (lf 1630370142498865194)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1035937874518523976) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 123153758814260) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 1130525562596212762) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 6272586620770541846548) (lf 2105595) (lf 2105595))) (node (node (lf 1187975) (lf 105563317338136) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 119860189937736) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 1130525563669954602) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 7674755344256643710998) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 900805695837372444) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441922736) (lf 9150621011627589025888) (lf 140750441922736) (lf 140750441922736)) (node (lf 131407277777123) (lf 5460866824533992112136) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211609) (lf 1071984265803923494) (lf 3211609) (lf 3211609))) (node (node (lf 6375858207) (lf 837764095804915756) (lf 6375858207) (lf 6375858207)) (node (lf 7047094345) (lf 1130514566540247052) (lf 7047094345) (lf 7047094345)) (node (lf 24696914000) (lf 999900281473581064) (lf 24696914000) (lf 24696914000)) (lf 83569997447179))) (node (node (node (lf 40134926082057) (lf 123154362876000) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 918836585679126586) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 138002668584992) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 792727002838024212) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731789) (lf 8486421091800106762264) (lf 2214731789) (lf 2214731789)) (node (lf 16577454231) (lf 1117002667207360584) (lf 16577454231) (lf 16577454231)) (node (lf 123160269373598) (lf 15973351541) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162411) (lf 1044925280483049504) (lf 3162411) (lf 3162411))) (node (node (lf 828746454143238280) (lf 11543085096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 16846274677) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7674512142180183867400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359083) (lf 1044943977013116998) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 1103475377126588436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007251) (lf 666609712812425228) (lf 2007251) (lf 2007251)) (lf 109960223064104)))) (node (node (node (node (lf 1204357) (lf 1138740) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 900825483422728244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 828747003226963980) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 774702701744554008) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 900825485704495168) (lf 1433647) (lf 1433647)) (node (lf 778311) (lf 1103496268921569316) (lf 778311) (lf 778311)) (node (lf 3326217) (lf 855766396733489174) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 774704900767809564) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 14630600794) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 792727003911766052) (lf 3408193) (lf 3408193))) (node (node (lf 6862900449933387776138) (lf 1117004865827602472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 1103490769484300296) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 936823494652723208) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473785) (lf 8191246189211708604484) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 1035930178205564986) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 15301640244) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132676) (lf 134700509429786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445854497302812360888) (lf 7674737324360576057356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7527046280383705464964) (lf 10200973336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 1008911876761583680) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 1130517866820010022) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277077) (lf 999895884366594070) (lf 3277077) (lf 3277077))) (node (node (lf 85772108734610) (lf 900805692213329948) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953575583) (lf 1032298) (lf 12953575583) (lf 12953575583)) (node (lf 128108474179749) (lf 1130525565817438282) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 891809494383247398) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 1117018059967332392) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436416071) (lf 134699569905676) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 1071950178929688584) (lf 15906676909) (lf 15906676909)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 1035940073810214988) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 126452293746740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 137999715434528) (lf 16040730831) (lf 16040730831)) (node (lf 2105581) (lf 738671705165398036) (lf 2105581) (lf 2105581))) (node (node (lf 1302667) (lf 864774698452910104) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 13422641224) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101304989) (lf 138001461411902) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 738675003700281370) (lf 3211553) (lf 3211553))) (node (node (lf 1677910025) (lf 125354795368476) (lf 1677910025) (lf 1677910025)) (node (lf 5033730115) (lf 1117015861346893920) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 6124949611188743929864) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 8560181056392919564330) (lf 3473755) (lf 3473755))) (node (node (lf 12819095703) (lf 8412580083304722071596) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614661) (lf 1103509461450686476) (lf 114912455614661) (lf 114912455614661)) (node (lf 974947) (lf 7674728314962298044424) (lf 974947) (lf 974947)) (lf 85770967089180))) (node (node (node (lf 79791760605869320014209030) (lf 125353654567012) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 164929764360204) (lf 126456320278586) (lf 164929764360204) (lf 164929764360204)) (node (lf 123709085573321) (lf 134705744511008) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287270038) (lf 126457528238156) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 891806189405683744) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 105557411659816) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 1130488177992351752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 675614713043927048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506539) (lf 130857454403688) (lf 3506539) (lf 3506539))) (node (node (lf 11208532131) (lf 981879283881033772) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 138000521658388) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 792714907673067532) (lf 2023635) (lf 2023635)) (lf 123154362794024))))) (node (node (node (node (node (lf 548869) (lf 136348502523944) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1008900881645305900) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1130512368053829652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 7379382255801213173892) (lf 1117019160754192486) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 981886980462428218) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 96768030105636) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3285391) (lf 1071971070456234004) (lf 3285391) (lf 3285391))) (node (node (lf 14026940553) (lf 8265123213309972791320) (lf 14026940553) (lf 14026940553)) (node (lf 16711688377) (lf 981896877409255500) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212113) (lf 138002669437008) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 891817184522125344) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 8456142888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 1103473177297993736) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 7453160220494521352200) (lf 7047274569) (lf 7047274569)) (node (lf 3441009) (lf 130855172767814) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335431) (lf 9060728884) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 918844280247222324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 138000521674774) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 101164465258508) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 1026904284635398168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 9150503900445091135552) (lf 11879702695) (lf 11879702695)) (node (lf 991329) (lf 138004682539044) (lf 991329) (lf 991329)) (node (lf 3293453) (lf 8560027923010472411158) (lf 3293453) (lf 3293453))) (node (node (lf 12013756563) (lf 981870486713860124) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 15033253984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007363) (lf 1103509465208782916) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 1044931881579905060) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 868392) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 1103503963624030216) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093924) (lf 828752500516749320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391869) (lf 1071971073811677254) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 12886040640) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1026940568519524404) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1130496975293464602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040507) (lf 792716007721582612) (lf 1040507) (lf 1040507))) (node (node (lf 385035) (lf 7527109335172172431384) (lf 385035) (lf 385035)) (node (lf 105564995944592) (lf 1116998269160849472) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245001371) (lf 138001058709546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079))) (node (node (lf 10256524826167014998022) (lf 85769020932124) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 21475369022) (lf 1008926171754922074) (lf 21475369022) (lf 21475369022)) (node (lf 9003074083391570215076) (lf 1130531063778312272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 891813892429758502) (lf 3457357) (lf 3457357))) (node (node (lf 4228128799) (lf 900814488306352172) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 134701986709516) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407076245678) (lf 936845488643768328) (lf 131407076245678) (lf 131407076245678)) (lf 837753102903230488))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 8043645209526441345082) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 16443179040) (lf 16040714439) (lf 16040714439)) (node (lf 1153058959936815324) (lf 891794094777696276) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1695879) (lf 8265042148516679974936) (lf 1695879) (lf 1695879)) (node (lf 12819308695) (lf 9150593976835685220424) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701915) (lf 134703731834954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 792723704705744922) (lf 3162407) (lf 3162407))) (node (node (lf 84122774184073) (lf 981870487788011548) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 126452293779558) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 666607513789169672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 15973417136) (lf 3375461) (lf 3375461))) (node (node (lf 35736342732825) (lf 8486403088396713525292) (lf 35736342732825) (lf 35736342732825)) (node (lf 128106595147913) (lf 1130488178797658132) (lf 128106595147913) (lf 128106595147913)) (node (lf 811091) (lf 1071965572092706824) (lf 811091) (lf 811091)) (lf 981870490002604060)))) (node (node (node (node (lf 548875) (lf 900814492534374444) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1026915281496997932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1130525562193559572) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007157) (lf 1071938084570038284) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 9060728938) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9150611983537613340730) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 1130507971080994852) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3482023) (lf 792718206879088662) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 1008889887871205400) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 134705745166440) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 1044942872669356064) (lf 3522869) (lf 3522869))) (node (node (lf 102815008792731) (lf 12885426216) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311429) (lf 96766151008264) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258185) (lf 693629111553441800) (lf 7047258185) (lf 7047258185)) (node (lf 3391859) (lf 1044957171689521246) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 900822189384204346) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 109958276907060) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1130512368188047382) (lf 121510062301381) (lf 121510062301381)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 7379472332187444281368) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 12885770304) (lf 12819226795) (lf 12819226795)) (node (lf 991257) (lf 134702523793446) (lf 991257) (lf 991257)) (node (lf 3244303) (lf 7674611229068567592982) (lf 3244303) (lf 3244303))) (node (node (lf 29139004497941) (lf 774704901304713244) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705567) (lf 15301689444) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134604255219359170628) (lf 1130517868967493702) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342661) (lf 7674737337554715590692) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 1026940568519524392) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177416278150) (lf 138004682309640) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080077512) (lf 6272640657369000624136) (lf 136355080077512) (lf 136355080077512)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 1026943867054456884) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6376005711) (lf 1130512368456482842) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 693635708623208468) (lf 2056411) (lf 2056411))) (node (node (lf 647215) (lf 837753100688637976) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 918844282260521032) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029609626) (lf 1130514568553513002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163))) (node (node (lf 711652314142883974) (lf 837755299711893532) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 141300197695665) (lf 1117012562812010586) (lf 141300197695665) (lf 141300197695665)) (node (lf 56631493189671) (lf 138004683014238) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 1044936279760633894) (lf 3244369) (lf 3244369))) (node (node (lf 6375596059) (lf 94566456131628) (lf 6375596059) (lf 6375596059)) (node (lf 7047028805) (lf 1130507969470382092) (lf 7047028805) (lf 7047028805)) (node (lf 24696914000) (lf 891813890416492552) (lf 24696914000) (lf 24696914000)) (lf 10201686040))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 900822187169611834) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395977) (lf 134703462531104) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902398014) (lf 8560027921910960783380) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7600842271574581133446) (lf 900803496814116888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819259543) (lf 1035937872572366920) (lf 12819259543) (lf 12819259543)) (node (lf 123710025195679) (lf 138003608895582) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375401) (lf 7674755346455666966554) (lf 3375401) (lf 3375401))) (node (node (lf 828746454143238280) (lf 1026906484061798428) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 16845766773) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 828743704423596040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 891820490170613828) (lf 3539301) (lf 3539301))) (node (node (lf 87045020344130017658339344) (lf 9150503889449974857772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035209) (lf 1103472078591655956) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023669) (lf 1071984263790657544) (lf 2023669) (lf 2023669)) (lf 94567328481320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 900822184887795764) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1130488178931875862) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 7674521151578461880332) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 702645108243398680) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 7527172407557188288576) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1130512369127571492) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7674539171474529533974) (lf 3227913) (lf 3227913))) (node (node (lf 5570256915) (lf 1035911485635477528) (lf 5570256915) (lf 5570256915)) (node (lf 11585104749883086422042) (lf 123159932829786) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 792724804888477732) (lf 3309887) (lf 3309887))) (node (node (lf 102815008776339) (lf 13422362664) (lf 102815008776339) (lf 102815008776339)) (node (lf 1026930679425286276) (lf 138001058430984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032777) (lf 96766150311944) (lf 8121032777) (lf 8121032777)) (node (lf 3408249) (lf 7674755366246876266558) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 981886982677020730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 1117004865827602484) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323533) (lf 1130525562327777302) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456441) (lf 1044936278015803404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112711552966797) (lf 8486276976612030644248) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1130512369261789222) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 891809493309505558) (lf 3178773) (lf 3178773))) (node (node (lf 86321931657349) (lf 8264916049926136627228) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115691405487) (lf 136354877866086) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108474425509) (lf 1130531063107223622) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 1071984265669705764) (lf 3260743) (lf 3260743))) (node (node (lf 86321998758028) (lf 1117015860944044072) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528773) (lf 1130485979237498892) (lf 4899528773) (lf 4899528773)) (node (lf 1630370142498668586) (lf 1071947979906400264) (lf 1630370142498668586) (lf 1630370142498668586)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 109960223342664) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1117018059967332404) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1130531060154433562) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 828747003763834900) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 8043645190834743672856) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 123158724870216) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 138004682588202) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 8191264178321450680342) (lf 3326235) (lf 3326235))) (node (node (lf 1677910037) (lf 8265060165114212745244) (lf 1677910037) (lf 1677910037)) (node (lf 140750441873584) (lf 1035951068054077536) (lf 140750441873584) (lf 140750441873584)) (node (lf 128108608643271) (lf 5534653800828964536328) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277145) (lf 1044931881982558250) (lf 3277145) (lf 3277145))) (node (node (lf 10671579287) (lf 9150422824656682041388) (lf 10671579287) (lf 10671579287)) (node (lf 5436416009) (lf 1103496267310956556) (lf 5436416009) (lf 5436416009)) (node (lf 974965) (lf 1044936277747367944) (lf 974965) (lf 974965)) (lf 1116976279532273688))) (node (node (node (lf 79790579942186610048679940) (lf 1117015861950873696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 164929764409380) (lf 9150503897146556252218) (lf 164929764409380) (lf 164929764409380)) (node (lf 101553310987325458780586000) (lf 134705073340448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 891809493175287828) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 918817895323631640) (lf 5435957261) (lf 5435957261)) (node (lf 16577257623) (lf 119860458373196) (lf 16577257623) (lf 16577257623)) (node (lf 1008928926708908190) (lf 16443621552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 96768163627040) (lf 3195179) (lf 3195179))) (node (node (lf 101165338640520) (lf 1008900880973791272) (lf 101165338640520) (lf 101165338640520)) (node (lf 42336097181763) (lf 1130480481410842632) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 8559955857719852957704) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391851) (lf 130855172702278) (lf 3391851) (lf 3391851))) (node (node (lf 2617548835) (lf 11543593004) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 1130496974890811412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219)) (lf 112159246352424)))) (node (node (node (node (lf 1335429) (lf 123154362794036) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 12885426228) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1130493676490096662) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 83566373699608) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 900825487046672448) (lf 3154468903) (lf 3154468903)) (node (lf 778263) (lf 1103503965503078436) (lf 778263) (lf 778263)) (node (lf 3178765) (lf 891795194289324054) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 85765396955164) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 136354072559706) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106993846205060452603936802) (lf 138004682752062) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3440961) (lf 101166882258980) (lf 3440961) (lf 3440961))) (node (node (lf 8043492070650799079562) (lf 14630469672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6912811079) (lf 1130512367248523272) (lf 6912811079) (lf 6912811079)) (node (lf 136904835916005) (lf 1044909887320227848) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 8560226106682844512324) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483101701) (lf 102263910383674) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 15435874356) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 137999044313114) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153058410315284664) (lf 8191246158425383026700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7527046286980976582794) (lf 1008889885857579032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 1008911878103760960) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002650) (lf 1130525563401519142) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326229) (lf 1044931880640380950) (lf 3326229) (lf 3326229))) (node (node (lf 83572884127876) (lf 10469408796) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325103) (lf 16644030584) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 1103509465611436106) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 1044931881714122790) (lf 3195211) (lf 3195211))) (node (node (lf 120956816359564) (lf 125352782102568) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729796874311) (lf 137998104789004) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906480301) (lf 101166882029576) (lf 15906480301) (lf 15906480301)) (lf 702645113813434392))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 136347495776308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 137999849668640) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 747678904554356756) (lf 2105565) (lf 2105565))) (node (node (lf 1433739) (lf 864774699795087384) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 136352864600136) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832738461) (lf 134703329181764) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 765696601867157530) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 126454307012636) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 792710509358055432) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 7674755355251759988778) (lf 3490139) (lf 3490139))) (node (node (lf 14966579351) (lf 864785693569187884) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147973) (lf 138004682342412) (lf 128106595147973) (lf 128106595147973)) (node (lf 974931) (lf 8191237149027105013768) (lf 974931) (lf 974931)) (lf 85771235524636))) (node (node (node (lf 84122371432581) (lf 1117018060974129252) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292645) (lf 136351925076026) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 16846274592) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675349635222) (lf 13691076684) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510338129) (lf 134703463465030) (lf 6510338129) (lf 6510338129)) (node (lf 3375405) (lf 108863462883360) (lf 3375405) (lf 3375405))) (node (node (lf 50031738724379) (lf 426024) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940559313576148996) (lf 134699301470216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 792716006916276232) (lf 1908841) (lf 1908841)) (node (lf 3539307) (lf 936856486981271620) (lf 3539307) (lf 3539307))) (node (node (lf 11476967587) (lf 9150566939844758159404) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 134702523645972) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603)) (lf 125353386082344))))))
set_option maxRecDepth 524288 in
private def p32102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c42869c1c5039630fa7e6c7a30d411e362f686531f9a1e32868c6910cdd433e3088691205943367d98766a197015c05c50c98f461bda84cd0990dd142c603390b0a18f119485750c5838606ac06880a721871aac3d0869ea183026402680b8a17f01b432c90bd010e059c0dc50bd8cb2013402781bca0c7115c831468b8e76034434586b48d0b1a1485dc6af01a142e606883a10d5e42de3c98734a16b019c0348cb6a1670b9c68650b183f608d2831c0990c9e418a857c64f09f542b60188270a15733a48058ce4845b026c11650a9a01634ca853c6c5028d429603b8003028d3fb60288feca147013c04250a1813e115c077509ba136034284fd09701a142763c986c4a1371b1484cc7930d5d425e3589005028d42560e581cf186d424e0498095188d423e3d086c0a11b0544042508780ca00fc07c815920d701dc830c0d1209f413c34946d38f021b4a66dc2e519b5410e32a865101ae410a649cc93170a0eec64b50598ca208141385031a06219f268ac1f9012a10cc2158d291a82012c1ae80168d0f0d140f7467da0d6329c33e908719821a1c1228247175e34546a9806b009a021404483e702d634e42508c3a8d0f41648358ca7198207dc033867d0132421c830865119f20aa41408cd7012a0a7c343908d06860d3411986e90f2641d435780ef08920342846d0610cfa0a0466b829f012a019c0f08d4f20923f7606886af0d0a1ba482946879982418433e8cf90502335c14f906b0c0218141078c7f194e07dc04c908701f203f45d78d49009a3f740ee81d918763164088806b00ce08cc37580850d0e054436381469fbb01ac15486510c0a180c30085f9068603bc1a6845708b23f7404282ff06e60524801506b8cfa41841458cf88dcf41ac37350738396051a832c5a10451415e3d086e68d0301ac042467d8cfa0374832467d97be41848468c7f01ea024432c8657211e335c14c906503c207740ec8d4f187631640dd81ab0cfa05440ac8153212519f608880652092415c83980d1028e1b04361867d0d021b6c36781f10312061c273825b12e14196830908d055219448325093982a2ebc02d900ea0cb41941a150918f461b3a847cbdf20c2423463f80f520ae0aa404882730ca2193c13f8271194e00c401a804520e231640d580a50d3e19f4366908f068603ac0f081dd082a353c61d8d41022212e40c4508fa0c24194846c6570ca20a5c14d809d055e4222845c29b211307fc1385087a0c2194406b80d906860aec67c5085882e193c805842d085634e46948d49076a42046a7908388c213ea398c7a10e6142062268069039e0344355867d0e96139423b507f8d9e1e8c3565061a0c2345283ec6db03e141ce0889072a0f719441a180ef068a11240f780d1209e1b6a83cc6510c9e41de04d81a0a09b41340d5809917bd41d630285f900da01bc17f50618ca2418467c834d0686035c15e50738d561ab433e86810db61b3c0f884e5031141c60ec9034a0df051c03b906d8d8241ae3d08692a0d31b74833c7a30d7141961a68d14a0c710ac2084ff9813e3fe2344c6890dd941861548cf8a0bf0134042505d8f6e1dde3d48776a0b7040416050518dda034434486b2845b19443279050844b089400f822ca0b331fc82bc1c10ca2193c0e181c518b230ec82ac09b20a1414e0fd8232a0a304840d2504f8f421aaa826c1a7035206ac60a8bdf2097015405c50498c9e115422990479a72402c6a0408b80d6022a822c7b90f131744347c68f0f11410e1ab8342a083195c30085f100a2014c2a3503f80e20d841d6503d804240ee01a8222a073014c7ee50378c4619b4348c7b30d221e963d28652a06b19443279033813606927dbc61d1f6d40c61728d14a05f03ac1a14ffd9ffa1c42104c20704121832056c0ad088d40b630e901ea0571e5c814c7a90e111a363cc868d0e3e0d1a813c0ed09f1409631586170cea0c1c31f5023840600da810c6910e35407e323866ea03b1ecc7fec7b50e0d3e9e16d870b8ca63ff4385439f873e3e9a3acc7b50eb1406e328832106460b4c13550198f361c2a80bc4df202b02b40dd4491855a09aa243c48701b61242809c01d00660e4a100c20103fe0c92808c321064a02740ff82af04d5403e035900d820a02127f1c3691fc5402e04f845f06d21052804c5810b1a2c42321c6730c850c963288324a00f01c41d450058f021b1a2abc3ab0aae1584306500381c2039c01b50018c2614d47ffc6530ed63ff63cd87aa84070804101860c9ff701c422f83a89ff3118420a4ff788d203ba7fac6750c853fce31486409fe300cc0a04fef89b6111a7f6c06b07de02227f5c5bf0ccd3fa6035810501113f9e03583ed01113f9615585ca9fc7027c22f840c9fc3195432c85149fbf142428386669fb32e8425c8ba889eb027c1b18fd889e313d407584f09fbb01ac08383eb01113f6e035810707d6021a7ecc42708ae10327ebc45907ca0ea27eac653068e1e9c3d4871c9fa7137c3334fd18c96100425e8fcf8ca61d647e6c7b50f493f2e32584010b6d3f2630886330a623f1e3cb87698f521da27e2c64b1f8709dc7e0c6530e061e2c3d64fbf8b7e136c3334fbd8c9610042614fbb88fa12140774fb98c22187432385790afe3ede319866d1f6b1e547d9c7b50f653ec6094819e9f5f192c272849509793eb623884751615) (ReplayFast.packedGroup 6 0x4c0088113021a068c88981a70e1e07bc39286df0f3e1e443c991270bda1d942c9858b0a3d097e07c864f1212194448d8063065e026c0a386c10f421b6c87481f3034e139c0d1811b228a303a109c64f1212246c63c84e7121a44bc63f40c38cde2374183834500c60cbc116809b134e193c30285f90c8a19440d09035034e042c08d8a8b1236233c3ea88c312320b2c4a790e917da1c4c0a386c7223a1e0406186fb18ca0d34892830318ba0a9c109821520b2097c630471383a6074481683150f6e1ea4389511d807a185403186c10f421a4c03c859d220f44f489347a78f521e9c32950e980c603e40e281ef028e310e84e86de929f19bc46e832f1516230c3ea8651119e246c1168c1b01f2309c197822d1836026c32786510342069c1a289a70c0a17e41a691250606446460f82a7038e0cb4109821520b207bc611894f0dc12a2e81a811b045a2a2a46ec66f065e08b404d86590c9e18142fc86550ca20d5c17e90f503b2068489281bf11ba2a2e8838be31227057c60d48dd820218142fc832f045a0bf483a82a905fe269c8388031048600cc00e809b0c9e19440ec81a10be20ca403986450caa246c46788c305960c5438887b50f2a237448c863d0b46167c2b188eb12260b0410c80b7072a324a46ec615224e092c646466f865e2a2c88f88dd068e1944467891b0c8a1c7439187a90e4a1c4c3de83150bc244743374a8b845a2a2a5f3c0d705892a2e0399132865f31241978be70c0a17e4545806b009e0414044808502da059c60b82fd21d20cf424f8c5516db1964327865509e213ec23e851495172df4545910f15160cbc5b689a70c0a17e43288c43182e0bf41828307187e056448d88cf1232230c16582db0e1e1c943cf914c98872a2c1978be700da04648988c4301d2053a621ca8b065e2f9c8988119134e19648a48c45048a310c02d8139037645060809140a2930ba462551218ea61c64354511f8ca24482545d0e915150ea6038845906c20ea2874c65105520d0c0ee81e1182e432e24f8c5495170cbc5f389a70c0a17e46268a8b128e0bec6229111048a04640b48c43217b016c09f4a8b8cb21954328810918a630fc28a850515162d6c1958abc92e3310c4a8c10105160af24a3c2a705890cbe6258c3f065e071c86982e718990cbe6248659025a06e4625832f060a251c878896f1886040404c815112a231344b882e9054e305c82c82bd00ca43a4623909304e61b1c15081f9129f1e044a74971865e312c4d38c45222209140b58b7c92a3312432c812d0372312c1978305128e43c44b78c430202054417282e70552311460b82bd00ce07dc874827305021b1c62390930f020a7c4a7c6fb04bd251e3228651128e25444b8894f201b0b2c195902092df0264080828b21950cbe625896f18860cbc0968651217a2df4035900d00a2439c04290f101b2035c4a88971129e0d0c1958c4ca17b42f419786511432298451188c30656055488f8c4ca17b452485e8b7ca29325bc19781630c8a194448d88cf11ba0cac7fe496f865e269c328896f189642f45be8245188a0b941748c4d182e0554890c91b119e0cac46e50bd825a4514806c06b0cb206f485e90e6865f0cbc4b7c8c302c230fa197c32f16fa04b44d3900d025e44846218219189201ac32c810503720214820896ea2430cbc5be8c4b025a44848a4500d865e2df43228651119e40346218ffd06524522806c06b134e08644898c49208240328a5c205055a09c28a4c6552292403c1aa432f98960c1c0968b6d134e19448a5891b119e1f544618919065e1ea43cb914d8b32449a197c2cb00c62db44d386450e121c4c16c8315062e084c10a8245065a0cbc12f8c450df20ba43c98c170d8a43a28a5c15f187d4526096865900ae06f48a3ca41228b24040978960a28713f4278512b845a44aa8a0c28b058144fe319913d8ca61e5c3d487a6a2771c3489cc78b0de5413e068904f00f144de00e804d226b06fc0d15133a266306c0b28b7aa26705740ad8b80a147035c07190a2a26319540b48352a25f196432a83550a2244b61559102a25703ac894c5c91875449e30e8632a24b026c3278651034a068432c8031003a046c111828b037d448e3db875b8f521d6a890cbe7187e054c88fc2e7182d4476327891b09d6242288dc79b0f311ace35980d0a23331341168c28a22f08b462551158c2a444e16582da93bf19444ea8a130656277a888c6050bf20c0a887c34d1895408618a834720421c42886c62509d219ba885c2cb05b108b60eb822ca213026c32786512211300e04d864f0ca200ec01e8bcf1806442608d81b30345441e0ac815517d9441615b910388ba17223d9c7b50f6640b235cc6b90f461a527eccfd916f9440623984011a7543fe23485c8a1fb117407750fb86be005a87cc0ff218143de15b85c8a1eb046c83850f383fa088a825c0d701ba412a878d0f121e62ed40d48bbaa1e706bc0d58be6a1e32fb461f81ad177d43b632890ec9ffb18547fe50ef80d6021406d85c8a1db0c141a150eb81d617227fec2cb1ff9434e8698c170386306a874c147022204345f346f58f421bd2873c0ff010943960f084faa1c7193c667900b199943863c986e8a1bf05540a350dd82d6021286dc6df0d2f1e4c34b50d980ca051a86bc64f094613ec65f4ffd85b23ff418a50d58f6a)) (q (ReplayFast.packedGroup 6 0x1e0436386e10f2207c462884fd201613c45f6cc4f09463152484c15901f21a645f6890892e325c46244bed8d62196434381bb01f2070407580e901ba018c327865100822fb4805841120c610b405b8d231a4a09b42268ccb053e03425f6c03f01d22fb2484c6590d0e06ec0dc80e900c601cc03b8079048a24245f6cc9b12a233a2484c05501d60374327900b082210542168c93016e40ea384c6590d0e06ec0d3815901f205140e080eb01ba018c3278c45012604443c886c10d8a1e843c986930da206243848cb920161044831842d196e32f465a83c1008201e2384c6050bf212e465f81e106051a1e30285f9045a076418190a501d603a448691290e1243b43434709812a025c25190e28d0f1a1c48680eb01d2172466b4687a14a076411681c101ba018c327865104be1a1c484815918da44245f682a10076046c06881a30d56069c3d0869f014a09cc13a870918b91a1e12f90a503b2070403186870006300c0a382a121351a1e12f9129214a07640e080e901c60374031864f0ca21a1c0d180310216051c36387810d62034415082431a3e15bc816c4a31a2d1a1e343906f03b21a1c89781a7225205ec06181c100c6034435586b1205a1e843c0912b0db61c5412b8c6519ba07c42748332a25f0a8466e4687834e44a40ec81c101d603a4031868704be40b406882a10b92347a816d0a503b208b40e080630c9e18142fc86ab0d5e1ac43d087930f021a4c36d86c500f2051c0869109205a07c4274890b05fa0c242588b4ea2132efc8848bec84bf03ac07480f904bd1a1e0d3890d02f6030c0e08063014203cc895827304aa09d406886ab0f421b6c343870983fa1c24111512b81e644a485281d9038203ac0718063014a1f5435083b30f461ab406884a30542345c68f856f075d44a60ed80eb01d2449e2e48d4ea24b03ac07484511a66353c88fc56f0b9944762e48cc0a227018c02083d300f143b62e490489a6f15bc83f8c97049634da861c54b04854296116909981d603a48945089868a0b1283fc0eb01d2157c2e6506f81f23192376c06320fe1d84376823300220014837507f80c61a6c36490a4a0b3426411c502d8dc21b1c0e080dd00c6193c3288159028e042c27281a3034e07c2810c345201b09cc15e46878382035c07486570532317434382bc991304440e580950622061c3c8909d0da1303e15482fa8dfb1d8437e4bf18ca23224662809d21112d9e08c8ac284df07fc1374ac5854a1722561c06d03be053a395c7930e552a460ff82968e771c6439d4a6f853a040452f8ca9054232cc534c34d0589297e04c8651050209b2511c4491982286615585c88dab1c5c3b086d493bf430c06849d580ae0a144d3c1ff0445253e35680d092370c44068907f030d24660e0907921a5244e662831119b9243604e866e84df194404e827f04dd24260aa891291bb0d3418148cf85ca0d52461c311030d1f5603180f30fa9223e01d803d17e22ed44b78bfc8fab029403c87998d2e1a8a3c8c111028d1c46188825c8de7125427284be8b3b19440ec831785520d0a16bc5c919f106860748be682df025412e40c38c0a17e44d3832f045a0684061830303b2449437982491959030e4d382d702de0cbc0d08711062e01cc0618113060a1e4438482290be2195c3008541045a026c3228651045e01bc3cc859d02e2046c01b838514de2a748068a2e8f33084c126c24d22721e723c8c57f0de70cbc0b783170c2208b430285f90c8a1bcc18183291f6d1bce4d382d702de0c5c109879d0f161bcc117824c8427184489341a1865e08b40d0809b00e618142fc86570186044c3c883030cde084c14c47918cae076487682af0e270aa414a41a185ae0cbc03987130186044c18281a103b243b41548c88834308b430285f90606322404d86590c9e194415382bd01ae04040d08765a06a046c0df4713865e1c241118711845a18142fc803103fa41c41814709813619643278651003a016c02b913485af05bc18b8611134e092c19780730ca2449c3cc879b0e3e030c16b8113060a286451186fb86560d1a28fc2a504e10c5e197807301860c5c089830914bd0c5e0b780c3065e01cc0898309060a19143288ac3201a2a4216bc9a7042a092c10880c3065e01cc08983050c2a05bc116809b0c0a17e432b8651224e147c3cc82cb05ae1e6c53489d50e3e0d1c19483030cde0c5c14c910917ed147e4d3824b0c2a0cbc03980c302de449c3cb87a90e1208b428f466f8ca2452a18bc6570df5084e884817082df269c19780730186044c3288a9314c20c245b5822d0c0a17e40b78303045e0b2c30a888f013617c4300865704260b64386878b0de609342bf859d0b16164c5798b6716c608fc2a1854100be0e1401b811b02e1084e32289a7065e01cc06181130ca22a4c1828ac514c2084c11686050bf205bc18182cb0cae084410a89df0cde1ed438883170df7094c14a82990202251a337c6150e0e147e16d812d02e1084e165902082df191419482e503b23ff48768245055232b2089c22d0c0a17e40b790f505f9030e19780c3022603ac074821304bf172463f421381d205648954113865e030c0ed81d9038219bc46e8307068a08b4327891b1212230c48c8213022630dc273890d225e30ea089c0f91236187432888cf05961854197809b134e193c322825f0216) (ReplayFast.packedGroup 6 0x2f8c20150438972325c81dc4630b9134de69b845d192643dc6644d3780da07e432c864f0cae325c04f84630822345420a8cc906c60adc173844701de04048214c979a320b9c6814c1f8972060c04986510622325c60f809d0cde0ac413881f503fe34546958c9b08b2172268ac651013a0ac413880350c9e118c20a4c9b80c634ac69d8cb91936119c07d844f054609142e6854b12a1325e1888183178b115425c809300c6193c5e2846d08ba324c6678c6104be027c20880f90076105c862829d0b91324e22e8bf7856217225e2c4550972024c0fc86590c9e195c3288a75013e118c2088415082e00d41b1844701422f145f1825f056209c25f1c09301f60f048404bc58ca20a7407782710202331253ac0630ca231cc6678d3b01f2027433782b104e20f0465c81ff0546326c537c0d1048a00fc357869700f51b066a784a318751a1e5ef90631a91100e68e8d1b179e12e4649425f99aa2f1466984b920c6333a0fcc25f0d821a1c07580e917ee07e4627911f21d907e65e1840303be07840fc86870d82243484981c100c629bc61d8d1f02220c440c686d1207631fa537cbc30d82288e4868cd688071b045118bc301d203ac5fb90310805288e5e186c117ee42640fc8687121a424c0e0806301a240c435687a30dee1b3c84981c11446062c66b83111a3d288e0e080d719ae230e63f8d1f209a0c44139818d0022097216bcc37097230c20fccbf70d82070407580e9226607840ef81f911860b5c88f8d1f062230ec5378c7e85af077c0f08bf70d0e1b044869093038231c461782d702b2288a461c90d199a447c66b440388060a8468b911f1a3d100e4868cc9199a447c87442d7985e333468b8111118507e60fc8bc318fe1b044868bf719ae0b5c343909301ae018c0d580cf02fa05fc3289047209a2f7c225840307fe09cc1458d4914ea09846538d150df21e4c34141f9a266077c0f086c1121a325c0fc8bb7a1d2347a0fcd13303c2077c64b86870d82243484981c100c6034435686af0f461e4c37b86c518fe05fc0d381df05ae1a1c360890d2126070403181a9035633cc5f18bb712de07e264bc1a717ee0b5c34386c1121a424c0e080eb01d2173488f8c71185e333468b81ab05422f4c4b78d37210e325a84cc0eb01d2193c2e490491a66449484c513397ee2f0c854cd4f0972411e3279046a097193c68b8d1d201612e468c4c1fa1c612e466a4bf7978640c48548bc31a3d1bae63081a917ed07e66118bb7183e412c0fc86eaa26304640a050a98d8224345e18cd7178643b418886870d82243484990a90382018c87480d10d621e0438a82d701ae03a448690e921120cc2895c0d701d20b02894c06301a21ac43c087150d5e1e4c39a86ad0f461bdc1dd835b0742152c12181f5204309748108330a23b007c1215109894630c2876c68718b143a61508cd6a1532f0c1ce86c1121a1a1c0e08455089a332c62c8cd72062353c6a490631a3e077c5ef831118fe30ec0d58a6f82b229ba853c415199d429634b874e85af03ac07482d6a13706ac4a4440585420c440098015031a10141315099a01634f281dc15902221e4c8534d2582b243a2679c1590f21332e69c84511a8132d635580d09927418c68c4c8f85d233ea360c0eb01d217243604c8d99e61574672478f86222a02360c6c103ba1e3c644ccc10546347a3c7cc030d8207743c78687038203a406e80630ca2330462c8c7f1a3e353c824809301a21abc3c986e91912335c13881f503fe329c122823299131a1c62c80930382018c82480d10d5a1e8c37b86cf01d6035c06e864f062207ec12e8273209a061c0c58003097235048058411082a34e420b8363218a34a45ef83bb20c642046a44c83a15234f262ec3110665300e07c8c7e92a3414411a46c18d8242623c7c6050bf207840ef83028d83300c36080d701d231ac5348c648bdb1ea43c785ec92130ca4181470983f60c44375c27304b91b063848c030d8203ac074911c8d831a1c3608c4918960d344a846c18382056407c806302221e4487486c10d8e069c0d587a10f02254434986eb190224241a68c5c9903018c122803f00ed31765e6896f1919300e0a2911097e30c441984bc381d603a42e44a6f8222024c0c38a238c9e1b3c3d186dd228607c2384c34502b203e434381c101ae03a4031870912a2311404987910d821b1c3d087810d3e1ac451180d11806320401f8cad19620af4537827317e22f0a601c687188a024c1a280f901ae03a4656896f057a2f0c139803b17e1288e5118cac92a31a1c06b80e912a20b146244951838225440ac80f900c61e4436086c70f421e0434986eb03422f24484803b048a01da5f8c1ab014925c666b826f194d25460ac81c101ae03a403189710f221b0436387a10f021a4c3758c03048a0b14484c0eb01d22fc40fd829f0476152c2e68cf88e130d14343865903761c244b880930cb21a1c0dd806302b207044b887910d821e8434986c70f021bac60182450d8a1e4c3688111034e03a44848189030e12e44a88bf119de094c0f0891292a303a452f89511942320c0f08c89191d300e0ac80f9038203ac07480630dda01dc14f8005007e2fc411b8a5f0a96173466b497182b203e434381c101d225c4376829f1892297c62349718d0e03a412289709213069c0ac80f90d0e0704031864f1212))) (q (q (ReplayFast.packedGroup 6 0x6341888970a1370734226809300c6426c06882a3093a32fa84dc46301da113435686af0f461e4c367873514ea09640c246eb839a03b407080930ca200c4085811904e206340c483110dd529d60e6817d0126004c1af818d062229d2130d0f7124505f60be864f03f2098427d509982f6070c86982f318d94256080908688070aa420150858c9e105604f841484c309840be906388d2248a130c26101f231948319084a10f01bc15380eea10b286463f508397b2097c669506384c203ec65c817c99c3027c3278461082a0d8c0fc84f708220c4450c8ced20c611fc32c817b037619446708bc918ca0eec84d42618c9e05f40fc908304c142061e68476a0b3027c327841506c600a42088657054e0ccc07781011fdd09860be81f90c9e098422484faa0970ad488f5043a1b607ca130c26102fa07e43278d1f09f53f7615385c8991b018c2a589510492323268fc46508d234e2650c0db0cdf03b4160426182fa19bc1308d41192f11a441fc2b50b9109860be81f90c9e325c130466f8cde347c674466f82fa3f74153826121fe3502130c06f0cde0a8404981cd00c6034435787930e6a1ab43d186f70d561e843a5831102fa07e4327865119e60604650854b082e100420d911d107e098427d827301b611a405e8bde9fbb05f468f8d411a6f11a450c4d1f8cde0a8404981cd00c6034435687a30dee1aac3d0874b062205f467981f90c9e3284200826309f607ec2348cc099e707e432784fb1973116c2348d489943193c1e0914308ed19be0be8ca10cdd329e66b903b05563312650c64f03f2420a64dc1f9215d325e07684fa8cdf05f45e281f90cde431c665466f99ae0274337832919120734049806301a233e44b8c6af0f261ba466b809d0cde33041948c8900c625c412281f70465307e5f18d2b199a112c6498d2e97c711442268ccf192634ea5eac2a319592f1632781f90d0d29d66678c9314e9297e327868788d213ea12fc2a514bd05f60be825f1a9d100e1998c7484bf05f412f89228667027c3278bc484bf05f4201825f039e024c188833301e603ec34343338542412403180d10d621e0438a84eb06652f1622b8109144734dc20a425f82fa097c491d0311a3d097e12f8923054a05f467c492382fa335a12fc40302fa097c511892284bf027c0fc865101e203cc07d825f04e2009c077845719da297c5ec492382fa0ca464484032092073c049806301a21aac3d0869f124529be01d80a89247027c04981f90c9e194466b826d04e209cc01a81ff0826329c20b9085007e02a45ef46a1a0b20342201c17d097235020c1c0db058905f60c1817d080640ea33dc6970df105f60c184032206060c0be8403855633ba0bec17d0b910606225806306be06020c2c06303030f041d0417d830634f46a180e108ce34cc1af83c1030a34740be8cd5030242cc84a41818782060c69e835f0896018c2018d3d089603ec04980630e6a1cdc3c987810d5e1b1c068829f197e0bcc63c8cf305ad05f63288d4301f6024c031866f04e232fc0fa81ff1942091401f807b0d261e8433d8017030205f435041858306119c69983c106be038422580fb0126018c0e6818519aa0a84342c0d10d5e1e4c39a8403874209662a585c4830b018c328866f04e232fc0ff82a314de32820c1c18503060aac14e80ed01be12e40e780930c9e0964805841120c6109c20a83591246170c2a58ce500c611543428402924703cc5e4440380c61cd41d083bb19c109661558ce8830b060c155829d01da037c25c864f19d2402c208841719da2f8c67241838b92060c25c846708c634ac64b84a305ad060e881903b030a0a845e284b9039e060c049806305ae34ec08880fb089e034435586ad0d5e1e843d187930e961b3c37b8735030e172469d844f01f6038407380db08ce34ac1e08923080609720c2c4b9039e024c327818504b2027c231802908292f16881806d03060964150903b0b92024c25c8d3b01f6073c031844f01a21abc3c987350d5a1e8c37b86cf0d561e843a5869300da07e407080db08ce34ac1e0892304ba100c0c3810b000601e453cc151029d248e03181f5002a07ec1d090c31971100e0d386590cae09cc20180b9017e016421e44039a76113c32c86570ca2110c5ea80a314f2139c23b42598972073c04981851a2a2f1487141858ca234ec667844f013a19bc1388a7503ea07fc64d4183830605fc0c282591246307c15b84031a39307e61b81f90ca2100c68e8343068a349463c49239246307c15582b719b934de01480ee983f40ec49184b904b206140bf81f90ca20b5c68c82b706860d146928c72924712e432786510622307c0138023005203940738271214d09660c2818304b2100c8598d1c8d43350c049844b0d42335414f8fdc8d43350c1fe817b0cb2195c6778a5f17b6110c0dd841b1245100e04986510622335404e866f056234541388cbf1a7a07d40ff82a31942091401f84032206350a201c06301f6112c4a880d10a961ab42e687a308ce19fc87d8d3284b301b460f825920960adc821425980da307c25c818502fe060c04980630c9e115469b908108da117488284031a3203cc01d809f0822105420b8359014e1a8c35087930f461a0c356801704b20342840c4b900da307c32c864f0cae325c04f84630822105420b8363088e0284821829d056e) (ReplayFast.packedGroup 6 0x339423390f68667045405f809319ba33940e6846717ee412c6628cad17aa07ec64685c2822b02fc67c833321ee0ccc41f81f90c9e1cd41e0811510d7024c03180bf225e034435687a30d9e1aac3d0869304a605f40fc864f0ca2244c41a818d0216000c088807914f2309a08ac0bf19ba331468a82b1022916c667784a3184d153e0e68922866702fc67c8469017e1274677432d853e32b208ac0bf0126018c5ea854f01a102fe0fc80bf054e0454224832d0b9241240fc8d4f218e34e2196c32d08920a9c1ce845108aa16c41998a19199516c63278d431a76416427b432d8892193c226844b1906411c27b904b20b234aa08ac0bf10d6045419680bf054e2434037817d03f220dc2e4892319ae193c32885b0906f426c22e84671a5d045608a8c6b022a02fc179832d2062117408b8669894630ca08ac0bf054e04542e489230126018c05f890d054e0cb408a85c9176e0344037817d03f2193c32889710b630c4441b80ef0212352208ac115065a045c65c8d4e822f11a422e8d42822b0cb405f890d02fa018c5b98bb71246024c03180d10d5a1e8c36780db065a02fc153806f02fa193c322865112e20c445438a89225206343348d29022e04545ba8d4909ea35042d8878c96e7024c32786450ca2118c22e8d3b1a362dcc65b8cd2865b02fc196886b839a426239ac4fb14e91bae281886a865b1bac05f82a706520cb45e646eb865a1bac39a81f90c9e13ec6a746eb817e2434049806318862edc068892309c61baa621c32d0e6b3f7405f432d817e0cb417287352062119c6804b71988607ca39ac32d20620cb405f82e508d2343419680bf05e611a423686550cb214441949099121a05f404980630c9e2dc439a80d1111e096c5a684e91685223e3278651151213a4540473588c60cb405f82f322121abc3c98735017e0a9c4474b718946308a196c0bf065a07340e58c8f18510cb61968923017e24341968bb70126018c06886b10f021c5435687a30dee1b3c06d82a702fa25c4188818d00224082196c0bf121a05f404980630c9e1914328846908c6119c53a832d1a2e2dc46668d331a5632de18882a1150e2a2406885b10cd21ab43d186cf197a063253ac1cd039e3472196c46308d202fc486809300c60cb453a80d118da0a84630432d88da02fc486817d0126018c32c86550a2229d4068832d0a0634741508cd4865b193c3288a81168e2d0c12d832d199129d605f82a70a9f096435787930e6a1ab43d186cf0302061453a8d18817f02fc2a7844918d5153e2a780bf18d70aa41948bcd8b92248a39fc1f9055219441a1834d18d5153e2a79031017d153e0fc80bf055219441a1834d08ba341c05f84690e12119c32882a903f20d0c1a6854f1a011c260e781c318f1153e05f8651055207e41a1834d0a9e32c2360c29f20a5153e05f84630ca20aa40fc8343069a024c2a7829f04b2340c1af81810ca20aa40fc8343069a05f404987330f461cfc203841b198e097c5e6454f80c6034435787930e6a1ba42a78185002a08ea2a7c2a904b102fe05f8cb70d8202fc68d845d124502fe0fc864f017e112427d854f2092353a2a7c449143102fe05f86c119e502fe3848a191982073404980630d821c2450c8c8901a2153c1ce80be880b04245e740bf839a024c03180d10d5a1e8c39f86f70d9e05f432786511a9225c48238109062207ec2028407106e062c12e84170146069c13980bf17bd153e30085f90afa34e435687a30d9e07340be80930c9e19143288d4f16ea25c41888a89031a2a143348117022a153c3c647098d821c246449062a13734e422c8d48a0c70734049806301a21ab43d186cf02fa193c32286511a9e2dd46a4897108ae35041888d23950e2a240c685b10cd232f608b81150f191c2607681cd0d82024c031846308ba119c69d8cbd1a5e0d7c15180d10d5e1e4c39a8259078a0e82360c7090d8207e4327906309f5347e3d1873e8e131c24224844d0896286482347098d8207e4327870909f52f3e04e82a501dd104604f84108e131b042348c890e120f0468f470988d2039c04981cd00c6034435687a30d9e1aac3d0869302fa07e43848311031a042c001811100f229e461d470981260734031897101a11b06360870919062f3c65bca191245320e327844f0896320a5e7c7091432322404981cd00c61bac068478f820203ba384c6c10e12345c23389228e131124360817d0126018c0e68709191203443c786ad0f461cfc36781cd0892036c070817d0126411c4b884070622105c20c841b031634a45ef81a700b202ea3c7c6ad0f461b3c0e6817d0126429a384c1cd089203b407080930ca2118c2338d2b196e0a8c06886ab0d5a1e843d1869f0d9e1bdc39f8709080e001c2028ccd04be09b45e9827301511c2615180db01c2024c20b84190836348c5e9825f00b2333438480bc8d831b0450c89230d822864644844d0126018c0e680d114321bae23686550cb214440be864f0ca2353c63f89710a061e3a360c6c11a3a32cc0e7892301da11340be809300c6118c68c835f0dd6223e12c81808dd71ccc39a87a30f261cfc357840701a2106c14f8bcf04be3322360c3c1089a024c03181cd2136322406886ab0d5a1e843d186930d9e1b04073817d02f607e403186590c0a17e4375814f05f605440b48079037200fc44750a78026)) (q (ReplayFast.packedGroup 6 0x34ec07e8c728cd30c4432a86590a2212e4447450b9a3603f46364403817e2e0407e8ba484ab095466b433382ce0212196c04d020a01b40444255a25a334c15580bf171a04146238ccf00da05f432c864f0caa318407e80c314be03bc2888cd509721baa0bec17d05420a7c659417d8e7e3322061c467216a11a4224909301a21abc35887930f021ba438a80c302fa095212cc4b91a19095606d81f985560b120bec34508ce42d40fc8bf102fa31120fcc467216a32cc0bec2ab03f6096411d40c3999a127466a40bf818605f466d825502fa030c0fc865105660d0c1a2886b017e11a4818425582fa1b14061c50b0666030c67c41138f021af2061c17d03f2193c32882b706860d1434380bf8c9e194404d81f9034a042c83c81a7045a02fc0618d2503a631e2061cc1b039230da05fc17d017e030c1968cdb02fa02fc061832d03f20acc363886b08c640c2061c17d03f203e407d840320dd02fe0be80bf0cd241bc8969030817f05f435582b305e60b94486873519b6193c3288913013607e40d2810b20f2069c0be90f506860d1405f80c300e6196432a886b1516044c54481bf04b6095481888cb115644b423480b70a22231c88088cc922702fc48985c9182e11a42338bec8e6b05f435581f90ca20acc17283430caa1b1c1ab864f0ca2026c0fc81a5021641e40d3817d05660bcc1a18345121a01bc031886b15162a2406d8449012a41ec068873518351b1e0be86ab0d8b0b9405f8c4a8d5705f430285f9065a1aac116906f0b3b16741a682fe8d5703e405f8c3e865b05f40fc864f0c0a17e432886ab053a0d0c1a286c5013608b483c81a505fe069c018810b069a09c41968a888d8b19440be81f9053a0d0c05f910f18911aae0be90310d56112487b817c8d570ccc0be850b0d560adc67c46ab8c9e194404d81f9034a042c0189079034e08b40be8063068609c41a28a8b1512025406886ab0d5e1e843c986db0d8a07bc0a38c1a8a171b1c199c17d017e07e430285f90ca20aa41a1834d222e0bfa0bec50b19ba142c0be833319f229e6231883e8e6b018c84b417d82fa142c67c43338a1625c4363417d82fa20fc0be8a8702fa07e432784fb0a1632b4285817d0e6a1b1c04d81f920de193c32881a5004a1724158803317aa142c6748ce5012e0ec4662833303f6323239ac17d107e05f439a8a870a1641bc2e482b114f233a2543c0bf03f2193c27d826094f30d7c228809717aa07e4116806301a21ab43d1867f198a29e486b8c2094f3193c328809b03f2069408d810b00c607ec00b803d17f91cd628586c682fb142c05f81f900c6193c32880e101da112422e846908ce19a413086c7045a0694018810b023609c453c817d1a5630bc6038097150d05f6285865101da038432781f90d8e0694018827114f2046c11680bf08d2098422e80e702fa090c2a5873494f344bc66247358e6a33b20bec50b08ba33b467484490a162f5405f846904c2117433480ed02f91b1e05f8c488a17142c491850b03f22dbc36382a710d6244a363c50b19122dbc0fc864f122621ac27d82a5017e09843278651013607e40d2811b021608b40318cd71a9e29e404a90490d8e1e043588c0301a121ae32c864f0ca221aa5b7c50b122608b4327865101c207e40d2810b20f2069c06d80ed058a0d1461d8d2518fd2a266118d2518c12a1e0aa909e94f3018c61d90df18291cd61e080fb089203b40708063022a1cd46188c0b012a00f40aa904e92e308b48884913817e316239fc2a31951142e15580bf03f2196432786510a16313404d9079034a009408d873f017e44642348467205a3472435c09b20f20694012811b0e7f21ac077450b855644b4334850b0b9119a607c80fb18e9142e05f846904c2119c231844901c2142c1508095225a0aac03180d10d5e1e4c36289130e7e19a2489c0bf03f2018c3278651189e08b40d28c2f0216046c86f8c068e7f02fc0be8c511a7a08b4884450ba25a0aac05f81f90cb2193c328873f121a311c04d9079034a046c285908710d704040df450b817e311c1168c23013611a42338cd50946142a41ac7310d251cfe50c886b055602fc070846308d2119c39f850b0e6a0984151883490d703cc07d9082906b112415580bf02fa19a66298117045a19a2285c0bf03f2193c3288c4f0a16333239fc0bf03f2193c3288c450a1632a239ac0bf03f2193c3288c51199e142e85681a484c307440ea8c37045a31520bec259022b018c04b868b030102fe05f80f918ca045405f80f90e7d045608a8c03017d045608a845d143241bc05f4115817e03ec07980f102fa07e4327865119da346c5ec908305560c4404c883501de11a408b817d0cb21954285888e817f02fc67c826102290cce674845319dd045605f8cf9017e3374489886b03f20454672873508a60cca08ac86b022a02fc228845519d233846774913817e33e4435891312e2438c2298bc519a925c66538be2922711245fb486b817e33e443582618652045405f8ced08ba0982435c0bf19f202fc08a8ced08ba20fc08a80bf19da117466e81cd16de05f404980630c9e19143288bd501a21ab43d186cf10d61cd45fb8c9b198a244c6918cee90d702fc66e81cd022a33b46498cc5078a21aa08ac115089a112c6418bc5208d1cd632790aa8667431c6774115817e33e408a8333017e) (q (ReplayFast.packedGroup 6 0x110c62985110a06106c33e895681a3011434282a90bf218142d882ff20ea034432c81bb020a193c12d84b90fce19f619990f084b7038489340d1808a1c2434281050bf218142d882ff03ba41d4154809701de112412d8c5f18f231845df8067053e12e433e912d08ce1af463a8c7101a2106c1af86b5080e1b3638c874284b7011438486850bf218142d882ff03ba41d436680450bf218142d882ff03ba0aa483a8685020a03bc32c81bb012e193c32b8651198e19f489684670d7a42d419990f1129a095c12d893520f60a640a886e980a2403a199c04f06651b36154810501de112438480970972100465f8cd517b6019c14f81ab01ea431483d803921191a1637585b1808a1944154834d17ce0d0a0d2c7a10d99011602281a50c0a17e411682fc834b0694374804504aa1a1439f85b103b6127c67745b1834a0954022865920f206fc07f809b034a08b467c806f056a1ac40778ce508d216c239fc1a5008a08b46134685823605b48519034828f04340a98146834b1ba402281a519f602fc5cc8685010b01bc0828085054e1bda0d2c045045a18142fc81a505f91cd614c871582020b120d2c6e9054e01bc02281a5020a1a1404286f7860a0b120d2c6e9008a02fc5d081a5175d100e04d81db02f9069605f8b81038e025c153890d00de026c32786510d6244b419684030a96173412180eb0062069228fc6510a3d1bae05f8b968dd325c40224685809e026c32c864f0ca244da12ec2191f91011612e8c4904ba3144022890d18b21ac4627835f08a20ad46268c470542424c896832d18a6315c1df8c3f00d2071c07e86848d9f0a9c16046c7806a0e62196c2a70abe171212ec25d19ba0974674825d065a33e2362c1fd0451142e0fe822688d7035c06d84fa865b011415a825d0caa0d54486806f107e0384075846908d6142a12ec25d008a045c08282a70659097612e8045054e43fa35ec6bd18ea03dc5df46bd81fa03d45ec4403817e2e342018ba5173e2eb4150844b00d20d7c1df90b884bb011412e89231a3a1ac424e8d1684bb0114153825d0d7a045a12ec045054e2434896825d0d7b0414196c32d05891ac6233904a865b19541a9832d020a0a9c486806f0cae0b0414c830520bd0cb60288305201d097605f8b8d06220cb2022c25d008a312212ec04504ba3372357c0531fb51ab615885cc8d5701ac0288088897712ec3c6426d813a195c328908b04d909760228cf9008a33a4022825d056243ac32b809d05621944136827103fe0a6c01380bf0d5611a407780ff17251aae32a835508d702fc32c864f0caa19445c98c6519de03fc25c80ef08ba14446768503156a2a041958b4684bb2f0c0228ce904ba117432784fb08d519a635880d088d7011412a850b009a01ac30285f908d60c0c2a7c16b21cd142e32c81bb198a0c44327865118ca2f2467781ab0972253212ec25d008a32b2235c6050bf20bea12ec04504aa2f54327846b0d0e03fc03381cd0126331418881fb0a9e1ab43d186cf0dee097413990c10a16069c0c5818702220b5a2a7cced0896034407e8c648a1703fc0358659218206e408c8167029d11ae32a804506aa19643278657088606ec3438657052e196432786550ca21444662831108d612e44a68a731502299c4e980a303d62efa12ac0bf1725011602282551786316212ac6050bf20c0c022850b04aa045c07580d701c6052c30085f9010a023401083e70aea0ec2285cbc3008911ae3288bdb18f2350c0d5841b12950cb632a86590a2202fc32786511fb22ea45d28b810a062a0212ac04501d62864491804504aa03ac50c8d4084ab17e43028303008a03ac50c80e901c6037430285f90ca2077c08b846b19ae0954138426f87ce0222131c10908b203ba022c6050bf201141814261892a3f4212ac10504a905f608480c388b603ba022c0450ca2030c04e82a504e2045c0828260808b1944061809d054a09c405f86050bf22b1406d804516fa0984181404581862b14233846901b6194404e82a504e202fc0228b991a3a345c13084a318510116049817d225a030c04e82a50ca209b4139827104be09bc12990b51432307c06d804504c24442022c0bf008a2e82130c6050bf2095617d8027003e4372022c0bf17122e945c28b770546011420d80f713be02a2061c0c302fa153c62c417d82fa313469b826082fb34dc53a40c38c0a17e41818255018631640be850b022e248c62c8311218e0e74082864f0ca231fc854826307ca42fc196894d03562f7a131cd4f0cb21954131450b822e248c6a0806d0c9e13ec235c5f90c0215f408286590caa34e46a784b90cd2142c131c5110d5635220bec0c31a82030c849806d04aa045c23590c708b605f449190b50892036c1888d4904c631fc07e80d10d5a1e8c36786f71186062a131c311216a112406d806d198231fc0fd80fd01a21ab43d186cf0dee09741318273080241340c38003021e431460a8bdf00aa059c873446b88d60e7422c8d410caa19642888d4f097220dc49186ab8c9e19441888a810a0631fa235c0db0c0217e42be846b08da142c6a08d4f0bf218042be84b9106e248c334c64f0ca20c445428cc10a9a354a285c3ef0b5241040444117817e2eba061d12d02fa045c6298c3f01fa030c50c4117943244b412a817d08d2030c28586ab0cd231e407e81168d57) (ReplayFast.packedGroup 6 0xd941c94c5f89b206542664c598a4a00da260c4e70981315e2928523006d31563b987aa98a7146c2dc4c5180ce1ce485b86892176003411a4c4d803a088a625c4d709a1312602c80ba988f016c1144c4586be0f1c41ac3a1106a01ea621c04300ca03d461f81470d3f423c34f4c3f835e029261dc619045130de26e81be986301041dd83a1106a01e2617c3c507a23dba614c4d509b6067c00e80ba984f013405d4c23855611742e34c2183ae04840ce48378b7e1112289c4c5106d1436289865f0a192e260528b8903e1307e0828c1b80a63f9a60ac1d121b1302e07b8047083e02a2603c055027d300e08482c097fb00fc03d44f3896e13ca5f8c45b09f115ae019811d023e09642b2c5650ad618321b6c36d06d6183248dc0950542246a5f6c6e704692f9e154834d17b12f8e1b3839292d70a3c4b54bdf809a25bc14580bd09be06e24b8c1f712e232025ecc10905892f561ef83aa979b113c39e4bc980da07740774bc58a7a16ba3b5c05b12821daa5dfc07917771e640534bb7820a297a5d7d08f20f9297e0278a5e975b2e841a14ba985560af25d2c2ab0581061e18881cd030d2e861668324973f0d3415482c486730ce40774b99855207840be4b9783c22e025c9c50508ed1ad60ee806d0d692e360f880a717133f3436e4b8588ca09625c0c2b71fed2df623283ae96f71aec3514b7783ba1ec25bac3d70a0a01f486d81f096e70d845b7c465200d2db635d8130968f107c0534ac588b2401a545c50503e12a262ae8258950f14f44ab4a8588b21222540c75f097929d684e88cc85230a4433341b5820606d421a80ba94e70d848034a6f8e7a41f2533c2b70b95297e0b6868094330d8412c49df804e088a4e9c46706c20eaa4b8c69320ae08ca4b5c4370179259e23380ee92af0d841ef839692a31d2c23b494d8a7a0e5a4a5c3451a4925060188140926b040c21980bc924f0d841cb49138ca61c8c1a4436786ce0d94306443b80ae0a4421d80bc921b01dc83688cc8fab1a4433547b5809e1a023d8c119029d0c060ac88cc85f30be42ff83008f5f00847f847a980ce2542350c0670d411e8e32390d08aaf01c42ab411588a20452388c0950e211e8607d90808f37191c867479381221f523c5c6471f6d1e063289010828f07140a3426f80e209ba131c07104c5061622681848ef7024453747758c9a3ff23b5c05b044501ee031807a80ef018c03b407980c601e203ec06300f916de32485b68b7319242dc45b58c9216d22d9c6490b65130632584c0897b192c25e45338c2614ca0c3c093030d08ce0338232815302440544189812606220c6c09303190e8603483a0814b0244052418b8126062a11bc067046d08ee033823a846b019c11a423980ce08e2203c097080d029e04880a685bb185416e42db8c2a0b6a16fc61505bd0b6630a82d88c671844319466b8c8e19aa261c64b098512fe32584be862b193418a466d8c8e19b2338c6470ce114d630985348a5f184c29745318c2614c2199c06d06651d8e3cd876a8e031ea438040178f26005a35dc7930d751cf63d08cb48e4b1e8439e47238e4a1c8a387c7250e1d1c1639287048ebf1d8c3af47498ec61d2236cc7630db11dce3c5877a8edb1e2c3b947478f161d1a3b0c78b0ed91d4e3da87748e331c643a9472f8e321cba372c7610dc91d5e3c087568dc31e04370467f8f4619fa394c7a30e51194e3d886528f5b1ebc32947ab8f5a194a341c7ab0ca5005e34180168cff19fc00b46c180ce1b02466c11100ca41ca2d8c1c30b61232e07f804d0d01231e30a910a8de7192c37948c38c8e4432248c09d0921190e30b86429157185c7f9488f8c2e3fd2435c0711fad103604f840c8183026406040bd813202f22a1c6190a85103e04f840e8827027c209424380de090a138c09d04e109ae04e826a86431944190463b8c2e18ea266c64f0999133e32784ce89a3193c26844cb8c9e132a1d5c0710755021e0358086811b01ac04640bb813202ea05cc0990171053e036814e8a8318642a045498c3215222a2c6190a89151e30c8546811301ac044463d8c2e18f2320c6170c8118fe30b863e864f194419343238ca20c8a18fc651063d20de04d8fb0833f026c0cf419d813606720d1c09b0345134e32784d2875b01c41d643af80e20eba068c3fd01a11f9e2268c828f230da47fd478d80a23fa23a1c1071fd91cfe05f8ba08e2f02fc5cf4709817e2dea381c0bf17591ad615b90fc8d0b16ec333467d82ca07c22d8c093021e06a40c3459d8e1a153e3c587028a3f16fc14a43b1809a01b42a743a38cee3efa1c1c5bf08790cbe0e680670f21097e29e839484b7015409c425980e20ec2116c7610e2d034602286050bf20344116859c81a3011419486590be218142fc86550b6241d417f81dd0d0a0414068809d04be147c0dd801f06660224878863f16da096c12c8c4a84b7193c322896b1282249c4b486150b323eda068c685008a17e430285b105fe0e0c068825b065e19640dd810520ea193c19990f104b2259a1c1c1050bf2181417f90750cb20e0c860833303710e0e02281dd0552041404c80ef009a196430286010c060a2c19990e70112083c0dc8149006e02ec1d1838306e5034602280d104b734dc81840d18cb206ec34281050bf218142d882ff20ea195432b80d1187e315462c8bbb225a))))) (q (q (q (ReplayFast.packedGroup 6 0x141c2848ddf086202fc3334f738a120ecc03883d107ae3e747d191170a1d142607280710cee0f147da85091ee53ed603890cf07ae3dc26f4c2130c3a3ed43354dc3a2120ecc038806b1b8637a46f183c91bb6372433b90cf1b8937a603583b3077a0edc6ee8dc90cee433c6e347958f2a084a6e4c5150052006426d83929b03373c2508d809b870ecc07380d5091644246e48de91b8642be038806b173a0edc5cd4dc38a12141c8578dc31fbe01ac03880e501aa16fc1608dc49b87039406a806b076e199c2df82c11b8542be07380e3215d37a61d98ddf086244246e48fdf1bcb01ac88682549b7337142508d7e9abf357c6d282751b71377e01480190c320e5a6e4c3b301ca01c40358de5077a0edc6f48ddf222e143c33b8bd91b91445e0148019085e0e4a888c4310915443e07280d505814436073806f00d600a4842873f81a21cfa885c19521694426252885ea20b0f5c1ed8fa4a20718b42be51018a42150a87dc5af0b5a14842a350f181ca03542d785bd058143b615186ec8af740a416f45778af617ec2bb494d805200644a64ee5835e2dea70fce1f1dca06b47144e1f835e06a470f50eba11e4362874c07100da3a7c0aa8e66a1cf18743354d8f8b7e02dc2234d65a0520b626adc1ab1ac935666ac8d5b035a363a6acc1af0352356229ac21b0a692dee0538b7b026120d600a800510693ff631583071ff940061148ed98b7a199a431c7f9204a3b64236807100d6006401390e90fa2439c1fc88630afe16941149000a1d301b4035830902ed439e3e184a9103d218e236807100d60fe42d28862a003086406a80e5058a11b4038806b07e60dd46439000a1c71c741a54c3186b630c279ec07100de3cf27c4cc891ec73f9c16c4ed9a1c63b623e8c7d1095212b442847d18fa212943e44ed980da3e2476c8f6300da03945ec8ebc9ec70c1c7b14f899f123d8c0ae90e706161f32873c07109423e8c03880e51ee72f647b94f8980e201b40358d8b094237927b1d0e31f1218ac072863f0cea2f647b150e381ce038c27c4e6582a63602724ce6502b2057c7244e659cca055474d4d759b12054c6ba50df804a006409f50dd8b9215ea86bc34721a71c8c3de50d182b2057c72550cf81ca0354162506fa0de1f32863c2451e3d43162de8548a18701c403790c18a4215e285fc0e701aa123a85cc271216b0b3419050b389b206fa856c3a1019e08d2855c04d01fe021a854c44b0832101c1bd872b0e81429e80183aaa147119c1d5509b8ac6343284cc42d212f0d8c2065093898a40ca846c4b90319074e03281d30d65422e1b8860ca107131c7f15081853e08ea83ec05d073141ee07f8088a0f31eac3b985b28ebb1dcc3ae5075947a257409788fca0e701b40358170a0df1f8c831c12f1035417e0378243005a03ba82cc6510ccd414e33b8666a09f013c045452f8a3614ba826c4dd0a2132ce2738cb30bce177c825c5b320ba19aa824d031056e1712659c4e7196640da823c7850ba9410633281bb0372015405e4ffb8a423fea641c51b190616ca81bc4e7097940b628e85b2a04316fc05b8296a0230e141c680368e17185438547878ec61e1a807c8870b1220227fec6750c792fb65f6807a9ff716842a04ff788ea31fa7fac47f0a293fce7d9866c9fe3137c2214e579cca395c0d58dfe9fdb026404e8297052616f46a14fe78ec21c327eece5d035637da385c70b118d3f6e3cb9029118d3f663088fd89cc3446c7eb4e258a3614c270dc09d1c3638940d581ad1cc1389670d8099013a37ec0d48e249fb344f47ebc5990c653f1e20085b29f7f164429847e58fca1f3c097881c9f6f12547de4fb18b2220222aac5550c193b7e61d82989cab1e243d54e218f561d842974e1b8132027404d8e1b1dbe06bc72a4d4f8ee616d26a4c29701be034c1624c4588a231126a1c01b005a08a262acc550b6935063d58d3d8d1e174a69dc64d0f4d34e624784429a6f0b2c7d34799807601e43cc877a9a67026404d84dd037534be0d781a91c4134ae06f80d3058134a634787aa9a4b0ab410282429a47444c83690d89a3b0a9c6864d1b80b202f268cc6150f4d345e32390368417082c106860c9a2b183410683249a1b07f41214d0189f2035c2464bd586c22f5267dc09708a61cf267cc2a303aa42ea679c1d906360672677c6230cd933b623383ae8f670a9416047958f661e52674c58d0a6a3f1c31945338a3614ca672cccb01de026c1924ce1883610647014cdd8ba2336e347879c99af05746f84cd5a24612fa669c03b0836029a667c4b9080d333602481309997027415780ee999313d470346b987a21ae403c4cc7821a04446f946b98d7204c2662c127206519ee33d816e9983017c01b4cbf8a4e32f6316860c8183151c2dd85bd018132e607680db0486007c0444cb78b6a32d61948253063d32ce3af87bb0eba1dcc2d985dd0cd50c661a1831917590b1e08080bc857f0b1c06c82be8e3f406438f4cad866a32a6166831e994f137c05b81be9937324c4c2859114ad324e2cc858d130532366468356991f16242e84c8d97321452644c5190a61050e33a8666827b050c00e813c990714bc3b18778873718543d54391872200841cd4c7f8f561a3c2ea4c798efe1c1413b4c73820602f2636c363072531ae32387a698cb1eac3b985b898c3181c2a1854100be) (ReplayFast.packedGroup 6 0x1ee43364f73871e08842a34f6f8c22290a7adc58d220d31963248c649033018440c484f80c2213a7a9c6131e79225e0f6889694b708141568270945f0f8c2be85a6873f28bc52d8475073d31de27f850518ed3cf6324851b18c93cbe323864914c135c66f28d709e1b16047c44b8981ea2e2248dc1cd12352dd607d8b7497bf04045ef4133809204ca1e5c0f90795141e07a85069dbf198476f4f078c461542781c35d215133e60338cf88cfb03e433e4d0188b6340262ec2a118b915ae233856a822b03ec08a492f813224ba6e4c0671b913bf60e7908c968f03dc5a34c2989ba30a261fc043187d1c4615087108f2700ec3c9478b8c221e2a77dc64309e13b0e26c8ec28fa3017c3e8470988961c2237cc1db0df13bce0ed846e9b8b010c6e24d8f89be363a775c581191125ae081896a828f01940a3426f820a09ba49cc64f0ca2068c019907701d610540ec80448d4f076c49c45598ab21a9a772c04d20f5144e0ed8512836b01540da4e7d9cfa02f400f802104d603b42074ecf8bce130a761c195099d3a7e0ca84cd0c160c9273ec0d901b609ac01a840e9c7f11940774e3b88d20ac40774e2986360d5270ac6150c9a1eaa3a3c21b04f5108e3d58747084509e67e082789bbf0b3417d4d8584323efa640c77f0e0a09e2378c7690de131be018801d045120d641a8236985f05648764c278c160bfa60ac05121e52f4623186ac975f07ec8404b8d80b605025b4c6270c4218945b4494d8b1e2532130c4eb04c12e062c785870b2e2d7a578c62d0a4215ca576c10505892bae192827f0f01277e4a68aed0b3226624a6c59b0b2e26f24a5c5810b1e1634578494595da161457549398252424a497c06b01fe2e0248fc04d07de41ea48ec1f7054608ca42fc0ff184d1fde027811902ce04ea3e8c27f0a7a07fc113477b8c1a0d9c38bc529006d1c261ae8419080d1bf62ae90a28923081424843cb839605645d783008097012c1e5852d06f91be623084c709ed17162e286f9125e086449c46f9842a085c4a245c5923a24ac10d891e8b87170c07685c48d4f17ec2f986010c0e082433fc2a704850dde25484af165102fe253885e80c3018405f83c500da01ac38483b3077a0edc6c48d8306ee35fa33dc4df037d141e0218b8c89130d3c186446f898e067a21cc2230a8d10d6339851486ef141c6ef80e701ca03545ec848b091e10bc8294331884e122a12fc427072508b61e98d2080c336143e8807100de19ec7818efb1dfe0184887828f045a0a2c779824501aa006405d807118de01ac38b83b301ce35c43fb84dd09121ff42378f10845b443c147807118de01ac38b8d71086a10e412f406180e201b474f810d00de3bec09690e9007a0ecc0308029003238a404880f3045a0cc435180a5014e09cc20b89df1de632040fb86950cfe0ddc1c98f0c866301c471480f300da3a7c086806f1df604b4874803d07661a5c84e8077190230541248ef31e0e3c4c4a68be704bf3c341e68f10845b01c471480f300da3a7c086806f1df604b4874803d01ca038c06a8025034e387c0ce830f0d4e3c1c0e882a3182a1bb43648245045a3bcc1988345057a09cc13f825f1df91a9e01280e3033a0c3c07280d500e20d346798efd201a097e03780711df607ec14f80f301220ecc0308029003205bc37c86fd0d2e005c353807719021dec1248ef3082e0ddc789825f1e1919ee038806d17a219ec4a58c2f038a3ada617c0711ee236143e8815f01f200f41d983cd07b211d40f886df0d2e01dc61780711ede25347ba494b9b0a0f5c33d8bd11b0a1f44038806d1da604344a590ce8cf72f446c287d102be03e407180d500e201bc0128019034e06bc0d48e151ea638f477580b9033a09cc1878e3b12de0a047978f5b190207dc14f867a9c7701c47b84e1587ae36125e8c3b301ce03545e8848e985f01c479e82451e452f466c287d117a239f40af806b025a0ecc07380d500da05c43df848b01ca03540388ca708660b046174bd19b0a1f440af812d00da01ac61b8bd102e21efa4efc01913bd2f4603887d11b0a39f40d783b317a2141c1e88e3a97a301b40388e1517a201ac38b8fdf093e38fa73ec1a700e201ac38b80d500da006405d8433086e0f446908ecf1fbe127c7ce4dc5835e37126e4c09503f619fa6e2c0f5014d366e35d86d0971b06bc5c64d858fa201ac038806d1b0a366c0a9812d02e21f326e1c04301ea3b926c0c5210a8135c6867834f869e199a696c70f05bd1f463e883b30052006488484db09ba0e4c0128019028201c40358d2d1ae60f4473e4d2d878a0edc6b847d19a5a0f143e8807100da3adc05fc49f017d34b605f87d100e201ac24e8dc499b7175466d82128fa302fc038806d00d61f446c0807100da0f1424f8ec28fa302fc3e8834f219d1f4627183b301ce035403887d11bbe42bc287848f078a34b41e68d208fa3443427186670a1e433c1d990bf00d637243e883bd061643c46e14dc9876642fc0388dc9220a43c418587d09b9301c4036806b093e36126e1c3c3078a37aa05fcdc3078a02fa284c1fb0f5102fe8848dc30a120ecc03880bf07a20f5c6e48f9a92e30a7c858450781ce03548884431848a25c205fcdc307a244247b985070a1202fc1d980e701ca0354038848b086234846178feb058110c606a83b301ce122c8848dc31ee6)) (q (ReplayFast.packedGroup 6 0x466e27484e51499416e18f8355054a416a8c8c321064602748c05187813602741914f99a30200dc785c19122e13c267848f990a0a3c2a784c50109fe3c228c0c2d305aa00da8bdc525041d3e9e30a8fa6a2e7192c3248b4aa22344442224abd868e2af28b6c2a504d54596098906903e1453e3d287591f7945161b1840ea25f186432882d30a4a1832659c4011965446627486250cd543a628e8cb719dd42c62cf8640a10305ec1905037a1ae19b27f9c335059a45927adc21505b125862008fcb12c216cc12983290bce0c8c0bd8fbc9d3f15048a2854896a733741094b2f9f6642a256ac5790aea2abe23390068b6f03a40f0901a8847462421186490c2a0ff480585b715aa2cbc3d58773205a2ce43148aae965f18541fe84c120160ff43158aaf163613a48b04ad5884616dc324861507fa2b548b18b2095ab108c2db861507fa130458f8b2f0a422d4c56a85a119b6460401a802106c6088c2a24cdb8b7643a25a9c4750b2e336a597cb1b0b0a42c2577c6190b76457a2dbc61507fa2cac57785b71656402c3158b2f164a2abe290859f155d2cbe1fe916916130ca44fb4aef962e192404f83fd08222be407687ab0f4a1dcc7d987590b6625842f3832922e63ef22dbcb2b1652186432885bb09be199c33c861d195a094c2db45b98afe1742260c6490f4a1d643d5877309ce130481b817b0bce177c2dc87a304a645b2557d08114f215e2540c495223127de31582cd22f525862d985dd0cd9108e21183710c2a27dc59e8961165e086c54091511eb62cea540c6150c8e194c8a78aae86e3108c1b8861513ee2cf4597821b15de136474f8a8122692bbe32383fd22c62c72540c4df13ee065474f84cd04a6182c190832911861edc380827686e3108c5a8918716b22a048c0836f06e2459a540ca07043618541fe8a8109be2d6c0ca896d099a2d4c30586251dd60c843b383291fe525b631484df032a3a7c2058409099a12445fb86071f45108e8c88aef06ea18541fe919b0846281c5ad896d1612191c897519b95de0e245938615167a2b7432384751a8146663c285d2a3232bbc1b191810b7645245938363082a118c80583892321465e32391958f4e438a8c8cb3d15ba12c48c851818826136489a8e9e95df460430a83fd164e2bbc2115193865242d257fc4730ba5108e4fb8b3d15fe258432384730146108a8c7d0f907e92bbe5938aef0b76185459e8b3b0c8e36043d28b351f6646328c5c3291fa946068c0918989b23a7c89a85bb229146068c4918b231e1044231900b0c2a0ff48c091918c2a191c3d28fb3167642048c1518fa312186432885bb09be463c333517b86420c7c0c78191092245ea8c7d18f0cea2cea8c7c61507fa19e46c091810c2a191c3d28fb32305463627490a8a3072c748c18b3495df185459e85bb2162161457790e91669462e2539188a30346045a651898c2a0ff4540ca8116851dee328803705a61dea8c3ca0716a22d6c10d858d0c3a3f22577c57f0b2e16142a0852115dd46161b18412a307139c8544a81892a192c5ad87ad09d62a028c0c64b22c53f261098d659f921e5c2f48d6499d3086c2c68ce90a6a45fe2f08f62a2fb0ca4346517b8606377c184814e92ef086c10c8976a2f318b4294860ca2ef086c10c8978a2eb124418f517382f6406a8b7c6070bfa45ba8b8c32506420abc135516f847e15f28b6c329064526c610a89b0a2d70b3419f831ea2d340b482e8ceea2cf185c32882cd0c5618327dacfb504d545966ef8303060a053a346c68d0c65458e3d6875f1f5d4586816905d215125ce10d821912e502b626f80ac9fff3ffc2974fb58a4a3ed28afc6511fa5457610b8fc8a2b7086c88e51598bde17cc2b951579c0a45562518e0aa2a7094c6565151859a32b419a862b060e124417d497b843225ea8a7c7230e0a1c3c1a5914f04f931662a48543071e31624bac21912e9453e0d782dea29b129c5914fe79fce0b7a8a5c4e90f45452626b8195099a181c30587810a8e10b40dd51458c121e028a1c2cd227b18b417f5139996a19b289bc1eb03ce22fa74fc4d91d3d422e1b7908a9a5b34b432951359cfa06540dd5133859a0cd4190512f81461eb43a48424a253015c05d51278ca20b3465f512586d2117c20751238c923f5288fc341063d4476324851b1ffe14c283cc6490a3641e288dc36f0252400c20a50f181b2036c878511989d612f288bc62509d61e8a888c41508ae111a887c6110c26295a42cc06110b1215e0308856a21b0a94138510981d203ac878510783b20d0a882c107011139860198021027d16de2db89a11cc21de27adc6471eb543ce24080ee9a6f00a469b502b8c2e19cc3334ecf831e06ea69bc0e70829319632686151a6d176e88a902b0425176623182b121e1130e63285d90bb616e43ae84c298cb1e9463287591d9d083610681ff0a8543c613880350829428e51c90a31481407680e866c9f131dcc1948f88a1d30e247fd50bf83ae04840cf50b18c8e441a851d0a3148942062cf8521210136062cf8d80a15f1ddc82345cf88ea173a854c6230cd5428e6598a3aa127146c6c2508d86820bf2840c6290ae541ee80c82de84bb164c12e5077804208a2806c5ef0ccd3fae01380e504e1050e30b81429f7f0cac5474fb583fe151a7d1c57d0aea168c803438b8716111a7cec7731f13) (ReplayFast.packedGroup 6 0x46a42218375014209ec30a85351426284431187a28a6b19247ff427b843614d413d87050edd3cf60ca8c4b0c160c9412991a504f2185426c85b7099e0ff479e837084f3080451e819509b21dec166862b061246948b88325064218fc0138253055e0d0432e901508f203bc204844301422724797861304f11dee3bd8c4b832a312c62f8409235e13e244fc217113d3d8e7b18e248de31bc41284e9f95fe0d1a3c3c7870ba9353e236843e9a6f1eac28d8d4e9a533f3c3794c078812133a597d02722e111e623c90f292cf1d742d945cf80e2259a210c4010841124e3289171064a00c424944e786da0962249c0350936082a161c613223908360dc8c070375080627381950586083440d91730926291427182010afe167c2d285cf147e2cbc3c14cf5894a31ce25488e2960b31cc0dd44939ef2124a57fc68f0e4125862e88785160a1e0a273c4e7058628ea273c4e705862bfc1c491b30b7625842d28e9f0a82026c7cc919b10c532de0f6919496b3118420844e789ce2582583c45708212c163bb8fb321d1139e8a884e70b3e15fc1618a3b057e170c58e8a2908ea33d463f44e7858628ec57f91b30b76137c69c8d37070e0b0c5208a29148a28e440d847509ce460465b85d295ff2bfc1618a3495ff0b0c851488f8616223a161c20d22a20b0a3bdc19509b23eda211c05903790b0e21182c309270654106917309c6218c10082cd16b246da161c4230ef634a41618615041a124c57f4b03a022150257fcb1d0f4a1d4c3d6875f0f4e1e141668faf02f61bcc5818aff160d2c0e57f8b04892746cc2dd8d2908460b0c1068493071246d2249c61509262c0a69bd1b309be16ec69b8f990a812c0e59c8ae10b0e3ed2249c5bb059a46dc0bd91b3163a185424987a50ea62c0a873c3090c812c0e5818b1a89270b348d284e70f5a218c3af8f99097e124c8b34d2988460b0c873877b841a18a429086190ca20b348b3877b1f5e06448c48d290cba18f44fb849b05ca0db42bc51898a42459c3148c610cba18ea8c1c49122930b9418f477b859a469429085bb236615041c3877aa24715fc8974423884615fc891512f8c2a3952891c6151f6b192472a44238846448c7bcc1952362136410682cd22ce3ed48b8849906123de27dac195041a1694166862b1f6a197431f5123841a167c16190e78c2a2c743d387b72305409e00f803122913ede305849922e23de600f9148858708348a882c2961b17f426842c3858618541068f791f6e2c345ad86490f4e1e1481382cd1f5e46dc5ac9172a04f15fc2d285d508e22ba27dbc2c30c2a08343238b270f4e1e943db87531f5e45cc271866b0ce2177419490e69f5f0b343159171006a44ba7bcc5bb0586108c16691b6884708347bc8aee871f15fc72a420189be16ec74f8389071e34e410042c3832a46e40bd861505861eb43af8423164d34a66c083850935108e58b8fb715f10b0e0ca91b90c2a108c69482c29ef3167c31c82bf1a03170c7b342c389be16ec1614cb78f0a1e0c3bb8fb30cd619c42ee8cb68587174c2e8846d087a0e2456b859b134108361068a4312c208347b7917309c60b0a5acd1af20821e6e06d84f885873cbc7d78a44841b25840ca91330c2a1e6c5ac820d12c20b0c8b94b138c8e19245b542c3832a46bc27182cd064a0c8419482af162611cc68084f901b611a41618f7896272c4c58a86490f4e1edc3384b598f3618545ac86490f4e1edc4b0819522e62d7427191930ce1406e230840e9f6b0c9419082af1f691e6e4b0917309c6406c19486150f362cf48918ab2a03706548d78323013a409c80d5173832a13648c484cea2c719243d350e78646094c2da496192c228e410689611ede28ec8cf8a4122c628d27d7c7a51f66439a4b0c20d12c22c7c8b986150f5a1d7c5948b3b160210047d7496192c246fa582cb03160945b60ff916ca37f129c58b4961841a258268bc5210a892c0e68b851d196d258658189610c9618548df91638802458a8dfc2cd0c96185459e861d09ce1eb43d1875f06520c840bd86f29607258430a8b030c961e947d9861d09ce19aa4b0c64b0c2a2be43d687a50ebe3ecc3a98b2b12c22c9a8dec2a506a9428e51c8a410802428a7dacfb504d646ee00f8035072546e63258649168546de8d887810a8532f630c852119793e6629285231f3108068d885bb0a82150c1c382011f31173e51d85cf14512c763258649163946d62a085490a4a088a8d9c4df0b760084059838f2221460e8c18b3c88471be421151b18c1214948b85149827e06e221cc439146212945294439947612c4514420d887206548a491af09be16ec27c80e101ce102423284692352312c1c38389071e17f4303860b093200dc1928491041a15f42d651af81ba16da8d4c45b081210f28a4c5bb22923b0a69cc099013e034c0708d38887310e41c491a28f9301843e440238136008c8c851a3a352129c8d1477ba25e3e64012849b0ef544be018849b225d46b68c0831ea357009c107826901dd1dee30c912f0ef6400c037807101ca17242be51a9965212ac56b51a7a00e15da8d2c09b005a45c269bc0d51a6d468e2528ade887316ec21c8aef0cf2137c2dd9111013202cc8d18cac9a6f039c69b848f0879468e7da80e504d23e6221cc0350042148c21c51a18a3a16d28cfc64b0c9229228cec46109f1))) (q (q (ReplayFast.packedGroup 6 0x29b25a6c215118d2d2e558832b14fd2d0e092860c967b0bec56ec2cf15b924d602c8934965f077c0bb4af5829205c256ec2d1006d2b2e15a824294c305945ba4a0b89d2282a52ac4a51451292605b8ff09427182c17d4a0b89d62c5a502cf3b218e36fa4ffc05d027d27f60ef82f893ef13748154875823a047c306484f8b3e18a42bc48379e7609246df466b89be20da30ec4d90995084e7ed82128af7126426645338af61e1225fc47508e62b2a19cc3370671120e54c84ad11a909e633582cd0c26080426e848304f2213c25f8add08fe3fd4286865d149a13ec230843d06ea33a45244279963a284c13c89fc897f2c744ff44838c3a19ac58e82cd0c2612fc241853304f22852241c66b059a120c4f844bf909e12fa335c2cd0cd512fe32482cd0c2612fc43a853314aa2cbc8ad858f15e921d61668a0a8c3b192443a44bf96260b34309820108fe12fc4ff82cd040211fc25f84dd0a662cfc521821b0c4a13ac30e44bf832a0c948b88a6104d212fa427c2cd234a080433989f706820cfc50284dd109e11ec28a4a05840213745024add89562b72597c61304f1298610091af0a19292658e8a6104f2292252aca5514610dce1b991808a6b118c29a45338a662d3a3bcc2cd0ef2080433b8cad066a0d541a982a5060a09ac82d801f161304fc61b4b058c421a3255fc62d0ae92af63238649167925d610d897494ab163c37f4a51842e1dfa526c18f235d27fe5b58279169514ce10084dd13fe1894525821b0a6619b4194831f04a631e43bd4a0b840213740ca8321064a094c15784bf09de3b0c0dd83fd01423204629474d9a3e1d3230dc6290c3519ae0ca8321067e0d0425f461b8ce6168c31d44838c96293430d8629090613ac511866b02f61edc50583248907120c59c4a4d8c96080433986ff0afe18ea511c62509d6125466a866a940b19cc7fa44bfa34a08040ca9171202e009c077840909da3b0a241c5810dfd11ee241847b01dd09e627584be840309e41008a0516451d763ae8fbc940f32d41a34a018c92453a4dad17f0a611c5e29387168c3b14cc33544bf892a1eb488b875f0652420425f44bb860a0d4a13cc279140a2804503821b09762d6c30e8fc90b2626d2500ca0504f212ec595851b0c3a09744d04279940a294450289cb04f2288c30e8a011301288e5028a5484f3281413c8a529417094c3bb877a9403146c5004a05894e12ea500c59322b912ee25d827904022cc2380c18f1fe50dc6329870506e232b2260c7010e3912ee13c8b3b0a362ca459f86131626280458f84bb0981280613c8b13032a2cec30987a50ea60b3419282530ef521d62c686ff8c2639521cfc54f06e3094c13b4279a2a209e4100837116a2192455d8a4f0c2a2c247ea4371a2a209e41cf837116b62d0c31284eb13ee0ca480f87bd0e462af21b8c37104f20e7c26c8195140e294410d887516b6312c312860b064a0c8412982af0652405413b86ff1f660d0480f8ce509c6301a4b6c2cd22ea377a3bfc59105850e7e8a8839e8e8f189424a84eb19aa407a1cfc279073e27dc19487468ef300c478547478c261d1c32486131fa91d1e55f9117156914ce28d87b70f721da438087770d1e14cc13e85b31402174a2dbc0b30cf514d604f8a22873f25b426c819504f214d41b886070c164694190832522e21e041948253092240541cf91ab08123b0c271846908ca45bc485877b14162d5c3bc821b0ec63baa1cfc1950a6a182c192849104a60c8419491a509b225b424b86070bfa09e407585b7073e06ec26780a107fa314c3bf87050e8e282c8b48a0492db065413c85350c160c84192832904a62954312896c92f7086c4bd4279a2a209e2523c17b037125ee4bd89ce92171dec82e867089771e943ac87a70f6e189446186f309760ca40bd82c906411eee3db866a892716442e842799216080413c8b1d092605ec5268a4709d21894379875f0f7619aa523c20109d22c7452386250c2a1f52526cb490de61d7c3d6861514b1242e13c890b0c262c743d387b716092806050837507fa353a485c90b0c26124c0bd8279163a29346948a00949b184c58e87a50eb22cbc3798a4c965f1bcc3098b4d22b618ac184857f0c81242e4858279163a2cba508c4e914212cbe274861314212c1658488c29573253c68f87089217124c309817b04f22c7455c8b1d0f4e1e9438e8759069607b4379890a957334a455c4a118c4a1f52249c2790c2e0b34315849292db3e743bdc51b0b690e7e5fb8fa284f309e41b8c4d9032a14d43059171064a007c59791af09f2036c05e81ba84f7194468a917084f309e426c81950402312c305849722e2007c1cb877b04f646bc27c8a11235109ee0ca8c4b0c16136480a832106520c9412982790402133c1fe896d08122f44247827b06e213640ca84cf07fa3d4a1b8cb3322d22cb213dc79106e20e7a13cc27909b2065410085350bfa182c24b9171064a09ec00f849103720e6459791af160a13e4184846505fe059c1f94b2f89b2065489a84ce8a6b13640ca8c5f09a246bc8ce427b89b20654597427984f2312c13d81950c160c841948615040214d2508c5fd0cba1dbe184863e8a6b2ccc312914a84f70654625860b06420c94157877b0bfa136480a832904a645c401391a504f23cf4665847906121024320863f1d8615fc2d1865d09c6) (ReplayFast.packedGroup 6 0x1d0485b83a107660ee41cb8d82872b362c04f8d87013635ec25c80991aae00bc00d8417083610746c48d830f8e0e548ef886c8f8f027c6c380991aae0384069802f0036105c20e8d83072a186c2464227844e3ec22cac0e101ba13e2113c62901c2037c069809900360274016809b0afe3ff419185950c7a19742e482c5052e089c3f78dbc8b2b026c04e83230afe3ff400d802d061208a440888290fe620ec3f887c7102a20ac2ca8219105e186c41c81ed1b291fce00d802d0452027404d832b1092205c40287f29053006c0168229013a026c4428843101a20a4402c2191009204606f80d3058a3702402cd910622368a3f7c099013a0a4c3f7859110fa204412b883a8fdf20143f782570fe13ec67d88880a3bf027c04d84cf01c2034c017801b09aa135c246839907e9477607080dd09f5476e6f391d981c2037c2e44c598b7631628ebc5bb0a8117762c985dc9907111c221837507fa320a714ce29052d475614c91d3820202ea8e7c619239d255e30c8cdf12ae338a8e8c0fb19d5293e8438574846f07dc122823694072cc44d8c219135126064c08a4f042e272a4bbc9771362280a8e7c28b044947362f482d8a397186430b85aea3931864028822903fe08943308ee50f1a0a5a8e3c6191646268410c8a3aa38b1c9c1bf51c3885a0e628e0c433189146fe28c8e20a37303ec7db51b78c2e2b7a8dac619124d46c630b8866a35f198c32d84850a2921a602488689a63128424f8d30a19b18b4181466d8cda433471251a58c9a3f528cfc2171c49467643a8036a337099c19245dd843217728c9c64b0d053cfe2de85428af7076c2bd4dcb9b963cfc1228f26a31311347bb517f806a00b4013801f235945d60fe8c46a2cb04340e29164a2e7135426e819e9dc3199414b4e6798960d8c0224c3d88d243da5afc6151179270661e89c116bd397e2dd8548987b06bc5af4bbd854608e2509c5fd142527b613a841d13d92ee65de8c3d035e2ee25dec1ad03522ef2713ce271c09396670e8df89ca72b1401080889c4f399c0d58e589c3b394c0d58e5e96bf389c0d48e1c938306b477049bb93762d7c4de8581138126164de8985043625e28b4c215042e295a4ddc5990b1a16144dd4b5f8b2216245af515d807e01e28adc24305d608228a8c1110311453e23084c7212d452e25b819e9d27071c749514587ba0ea289ac35f08a20e8288ec03b00f1443e06b80eb091535fe22b914490c7218c6bf8d6c86a30bcc174835096e307145b890d8a1eb40e428a423583ee08d2879c72f0d51435e02882290446431e2de8540951703f454550af8a42167c2a14947820a251a672c12119c93596027813e98a3117c1b48258802b0f94044400f98a20e8400780150f5133be86b8cee97270aac0c18fe48ab3156468e8546936b0ef45c946c786c6406a2eec6c70bba26d2363cd650c6508ae02f86c70455428e230840ca13f0cf41a84eeb99de43347755081860a0d42838d0af0b654176339863a9a6f184c69b505b906e3d92813c06d2322048401b501d89723ba23f7c09d01320a4c3f750158c86123a761c03d021e06a407c81891d8601e2025c41900953cc617082eb09cd030e083806b03c2030a6cfc3dd16e52efe08781c3031121e61e8841d177d21de28081c90cf921c60908ef28d7300f435c486986b60edc1bd469f9b8a1a7c0a3486382be0564723484f909e218a432c869017e13a4431886490df01b4035817690a3434c1a446f382fe1bca18ac2cb0629213e27487d8903f05540a98d9e8ffb01bc03686090bf60bfa05fc0bf0ff915de038806f00da18b46df8609060502fe05f806110a2207c2bb807100da00640138863109e168c43782290b22086475384a31e61213e290807100de213a2bbc57701ce03942e54577a02a0184428901d10ee15dc438858910f20184428857710e24114677832900de01b418382f88aef01c403785a30aed407643c859916a5405606a80e5058a405405fc0bf10ed4056038806d10c63ddc2518ec090cb02fc43250138562082c85c4fff8ade2b2a335c0b70cd53fc633b904c9ee716fc7b9492f83c224ba61fc0f5187d064e26c81929b3316f46cc4a938c8e2a4a7edc615221d314e3288c529f9318ac339876e96db055c5b6444180ca427a21fc4410cca10fa7dbc3cd008201e27d7c2bb057203ba7d1d01313fd3e7602e83929f3309941914f7985360a6415c82709edf32b419a827f06a93d4e029808a975b026404f84448047026c04e80dd01be2eb40114f3d8656285a6bfc15f02a635fa785c6090bf60bf2761d0910d2939962b6860c9c9307841a14dbf8c5a15e26ccc525043e150a6b7c1bf0376046c85e4909806e06448c8468d92121a326a7c32b203a231a694c25704ed347e7248d991cca35ba549c64d0c922a4a68ac09b013a0c9262fc09f18bd15ee0f083208327064c2bd47658cce1d940dd4ce989f2133a672c1d7029d335602f8540968f011c5a34c8183b240ca626c031189931e66f281bb037e026c629811b21ea01740228c5f86c600da5a8cb5114f53176209852306c6151a157c2af04e1314e01a80310c9e40cc83880eb189742140224c0789d613a45a243738c1618241b94bd18c2a3dba159c2b304851b5608781870daa31721a4c32b06912dd60a581e296d718b456e860c96b700f403c4b518962)) (q (ReplayFast.packedGroup 6 0x128c03e8e0b0d26076c8478ce9860237ca660c0e90ade343261ac27f058120d64428e008def0f1c124854d1069021608282a704861bdc340808502e51bde6f88105054e014c6ff8c350dee041404683f1192b15bc7074c35820a2fb404683e5185b12847024bed820a1bda5f5c35f074121ce439848a846b091411a4be5838a2f925a1c12316852f966f881c705e638025dec6e700f52ece1738dfe967b0f9c2b18cb907552b0e00d809f01a6023c7038e0d01120fbc70483e70ea2381253ac06b020a03ba4e4cdfb132709fc15f4933834e067242ec095054242ea061c0c31325101614f8dfd080a37ea061cbb5176224cc704885d1c020bbc17a89c91c0a030c15b8e0e93930db4435493382d601b4226844b1c0a381c707809f06d231443c889330c5a15bc0408b3c932711245da8bb11aaa05e417482ed05c60b9c6fc8e01132621741248e091c1a11347028e0f0aba139a4c9cd5502a203142248bb5176205e417682e305ce380442e8e09089a0f5c702807d09ce1a4c2a5899290bb21744c8c1091bf921760a5806d02a203142248bb5176221746aa817905d20bb41718df913223814273836d0a962b141ee83e31c06383488982490d26264e82b8bbc932311242288e071c1e027c077897d855637f24b3c36910d524ce224809f089a113c7028e0b1c1e0da48038083172d24a61748df892430d9c660488d911237fa3a8cdfd00d6041424e8e0b0ea2071c0e18e011be6026c5cb8e0e8ea322340a88c1f19c2041407e80690896025c28289b50e961d4439e86e1053a42240f9488d893a382c0828681003a12845618df090570e842a68e0c83eb08140fe82931c12113403482731bea03f449082990cba19940df81f5040f0d346ff41f5840a37ec04a820703ea00c4700831f06a62234150819d129e20ac6f94921840a07f44a38292916300d411f8258914b401c06d8088818711540618e0a91430fbc046489381f601ea446c1d111130ba46f8488785d237fa442c2e51bfd22061f087da8a130254284487d884e35fa061c451089a381c704809f018521ce2138e02801b00040068bec90db37c466b86ec90cf34946fd485d82d637fa2adc28b126915562ad855490970f7c37e4849868e1c7c7ad48479382395a421c9a1131e3c244d5832b131121067df8ac0907b05740b181651c8520ee4588933025e272241cc8391d0610747044839883e10647034833983a128464a482f8c321b122cac0950b2920ae86487109053017c1cc479981e61e62412c0550281207630c91b715b2164c4cb405980b2186440e482180ba050240ec3632385205e30b8817238e129c5214817a38e186430b84a714052056250849d1869204e6988c2c9023349468e8298901301648da4805900a3cac7a782451bad20164028249048e369a402cf19049636ca3f2c247049236b227bc4f70fca07b40f489208fcb26440f3892889ef229445081eb11250c4e27b831301dd171e6e587e50b8e36923fdc97d12e6264a3f2cdcb0496091c6d847e194ea1a8a3efc1050fb7014c04446d986564692047c08f0b321fea0d8c1e70f5a1b640d847c78802259c25e408f811e219a189c0e101ba027c04d8ce8811f023c070802f062609622cac2a108810c4e2bf8ffd0c5215fc87383950b2a211c00d802b027e026404d81b70fca1f6c3e38833059620843ef81eb1c360c4c72747db8132026c0db864d17ca2ecc5f581ab0fc11f1e04c809b003600ac09f81b70fca3e9c40e468b84ea39b22cac08f01c200bc43390070c36096215ec61320f1089e2df8fd2811f089c06f80d30b2a1f1c04782c51fd9023e3fd87c701a6037c15e824b00c6027c04c808f00360274016809b04461f6c78f8f251dce3c8c7158f1d04860ba4172845106be0f1c079854b1d4a3c841d081cb05421a2a3f9cfdd1ca106b67118edd035a39723edc0df01a6006c01682bd0446171a3e3c57f1ff9171e124824b1e2d16562ca8809111a1924113824b0e1620922cac39510810d0e0f59194844f1f6c3f982270afe403c315905d0afe0d0c07080df0b8e00b412180990056006c04e8805101a3b8426f8223028216543e38812901b16ec4064805805a037c12180e101a61234402887310ba11cc6e34805900a36da406cd3907122eb2402c54d1bcd1fce3ed80df01a615fc1628ffd201d1f6e113857f23b22bc23e3c099013a026c3e387f30a9a36ec6d587db1ae51fce04c809d013636bc6d08d6b0fb709d46ac87da8fe3356c6b347ef9c3e389a3e3cd610a9a35722cac099013a357a269cdf70a5a380a113c2270afe3ec41a1c62b01a6006c8738680844f089c06f80dd0afe0e542698887111220f47fe834310960cac06f801b005a090c40182291b6a091c6d444d3872a089c8ed857f0a9a134c2c1880901be03740168ffd0686090c40687f10fe636d2269c0df01ba00b4440888510763ff41a188490656090c6da4395813a026c5d04227844e47741ca91db23b2128c6f64227844e027c04d857f0b2a133c269865f0bfa181c2bc82e50c7a219a2cac595013e026c2bf84d509a217f430391d90ae50e5611380e101ba027c04d857f072a477427c84d509a217f43038c3d0ae51d060d581f0872b0e5411380e101be15fc31682f321b90e562a591db013e00bc00d809b0afe35ec6c58d87097211541af8395080e) (q (ReplayFast.packedGroup 6 0x382200bce0f018e119c2348e051c16101400b8bb51762048409282f705e638048098184880b128c6f840c7802e0a7401880c704e237ec1508834818f00ac14e8025002e00cc00e8031176a2ec48c080c7048603262b38e64818f005c14e800f024a12646f885cd0ade381425184fb1c15005e14e8e0f0b9237e414f8dfb053a00c41388e0f08c6381c2338e0506be11a47058025080a382414f8dfb1bfa0a8c70080cf0192031c0858033003a00ac1879181063637cc25c8efd0da21b5c85b86cd0e12380c5758df703ee005c01f8d55183e0ef441544059c1e003c22e840483ab07541738e0087a70f8c5624205859e45bc8bc4185854237ea042c1d10d2e01940cc885d1bf61a4c39881450016004c39e82a31bf237f40428d551a4a152c2b781851c0902161028d250abe02121d1c1d100ca06640ac830107461a4c34b8731211e43640098e0f0d623814226818510ba152c43343a383322ed45d88fb71c060d9c03c83b307820f647028e0d0ac60eb2180c1d1000e000c01f90d91bee1b2c68e873b0a96061464a8e0482df38040e38df482231a545f383e307d238047028e0305460d6c0888dfb03f63724085816f04df0aac707416f822237ec5f38e010d321b8434986f5001e2f64601834504e637d40b7871102ca071c1878df3126607ba088c2a5022108c6233800f055629d400d808f04de38320f2cdf50212003c0358ac31c1e077615590fc809703e40b28078801f07746aa804b0766003c70480d70fb60f2470141dd8096003c1eb8e0883833edc701404b801e3824025844f1c16077c6f88df503b6331c0cc850502b60e8c5b8404b9252003c7048199009607746fa83011bf2019c0e082a30cd21b841188df103be382c28183a303ca07ca1d1c0d701d20d141628dfc83cb077c0f28e0a84630c046fc8067001e38240cc81dd03820a8c85d90e1047600440ad844083bb024c6f981d703b61ea20ccc0fd1be9012e2a584d31c0a003c70481991aaa37d40ee83e707c2383470185050746134c7028c51001e38241808df900ce07040748e0710720d7423b874f0e961cac39e804b053e37dc6fd8dfd03fe09fc13541dd89a6381407583ae833306641808df9054608c470081dd10da24aa0ccc54b09a638141808df901d633043608e0317aa383412483d300020662360ccc1001e38241808df900ce07047db8693211e1cf4049800b1be643640eb8df08747025c674432f8a96091e2e58e0e801f0c046fc80d7001e35541978e0d0746091c6fb86c10d550e8e1d186c1801e35541f28e0509a7127466443a3801e355406b808900420074355832f1c1a40e42698e0301c603748878c59079e2662197c00f1aaa2ed45d88dfd04730fbc07580d701d20b045ec848f0746443a007c00f1c0237fc5f38dfc801f003c70683011bf2070407482a3047237c40eb81df1be6382c6fa809301f233046fe86c10dfa1b6c19746fd860237e403381c119f61cf470384551c1e38141f183690df91b061a28bd8865f14040f9423999820c046fc8239065e356211cc3011bf203ac07486c90d1208e41228df71bfa300c13f8dfb175e152c7f28e0e84730c046fc80e9123a1b046fb8dfb1bfa044613f8c02801f003c07c8df4801f08e41808df9049207040888e050a9a0f1c00782a3185a3802436d06d00f90446660811083bb077466b41118222381c04b823907a70c046fc8249185e382c1ed807d0d2e33e470081dd093e37c2088c3011bf2092461782390f220ecc1ee8cc11c0601f402086930d2a06943948199053e04446fd419999820c046fc8067038241ac0498df303ae21b2088c3dd1c060ecc892900b082e10a408881ff09a60e02088c4b7038203a4138830f033237cc266818d0c16044419081dd1be1082e105827084730c046fc824901d6035c0628c2f1c16114c703823907660f4c4394239818a30bc70584551c0a08e43498cc100f930be1808df90382077c0f08df1185e380211cd057019e0c046fc8d390a9608e269cc0c5060237e40e08d5b1c0234e470581df1be230be6178df49ab707847058d3988a633a66288e06985b07740f091551be124ae0ee81d91bea33a46f84301910e383c180892a967b37c4458c15b1be90c0606b801f060222c434043019bea35546f88159060122c60758bb5176205cc17082eb185a22c41b68b3d1a7130b66168df09a7302146fe4d23858237f2495cfff1c0a24ac664ce0b03be24b62508df092573ffc6644301860224a670081dd03c21ea66ab8df0860337d41028dfb054235540fe87a9012a37dc01f8063038203e4835892920fe382c70681df060237c2494c4550d6238123d4cdf7049641fc70641e59bea056c6f88dff125233046aa8df502b637c40eb8df3012606dc0a880d70d0201446fb805303820a8c0fb8d231c1a134c1238d390f5207944958d17125934e66608d5502a2035c3408df51a46383401080eb0a96153412c8e049a4705946aa8151011a0f9c664c49d1c0933060b28df48603355407c81c101c603745da8bb11c1e37f469c824b1bee37fc0fe8d1d19820bac170854b0ace381430683c70946382c0ed8df3198e0c0469186cb200a380c39d8699124201e424c8007030a0e847048451199134e66aa80f91a7237dc01f890d1ab337cc0ed8d57893e382a69cce0f1aaa03e46608e05078e) (ReplayFast.packedGroup 6 0x2ed45d883d71c1e37f46fa817907460b9c17682e31bf2380427382a3038e152c2ae800d1c19048e1d987908223005c6aa8dfd03ca383408881231bf20a9c2b18556824707047048dfd022201c400781d50246112c7078e070556027c077412382de074c6fd829f012a005c6aa81c11c12066411b8063024505be6ff8dfd173e05ba0eacdfd0d6204420e9c0171aaa074c12286c883a737f40888071001e074c3588bce83a737fc0e08e09033237f40888071046e079470680171aaa018c0078dfb012a0a7c4b8868904de091c077844908ca1acc70581d503a637c2123c8030aba383a0e0c4051bf904460f2835f022104562458429091e16fc82941118222381411b800f1c12091c70383bf1bf602745e790871bf2100c0368df1002e3554217811505460702217c1c51be90efe7028237002e355470482471c0e060439c8689077e2ebc6fc43bf82220794706800f0a12383a123ce09048e0efa201c00f219e2f3a123c111001e027c8438df91c0a08dc707824717ee37ea123c44d002e35540cc80631bfe0d34700816f040f21748708bae822338140768247058a112411b81e5002e35542018df91bea03e4707846908c604447058e07216e025c67c81c1840e3802088c0171aaa044423181c11c11100e337866503ca08dc2248e0d10220d3c7048df5002e355407c86650002003c11f85711862380c1f4842f090e45cc89983910a7a3de21a7c0171aaa15546fa424781da100c16080ed002e35541a782c505060a346fd8df7048a37e46ff834d1bea091c700434f81da0b145da8bb1069d100e11b8e05002e35545da8bb1080a38247078ba503f2118c70381810e761a74201803f1bee0a341a7c34f1bfd10160f2835e88070f0444943bf83f2383a10ec24503ee00fc449821d0dca1a6a1afc1111c1d08de2a585c31c1d079600b8d55011e07942a582371bf2100c1af8e051c1e11a47058dff094622221afc2a7002e155c6aa423783ca023c007854d1c1e38140f9c2ab0b9d079600b8d5503ca01bc6fc824903e620020fac237007e2ef20f9cdff03ca07cc0728a6883e715fc2bb41e59c1e023c00b8d55001e05f41558e0901de0664224846708c6381470381810e721a240f981f5188a00fc6fb8d1d03ca37e20fac0171aaa09241258df91a3a37da0f9c00f011e05f470480171aaa118c70384671c0a060439d869d0e721a242348e0b08920f640cc81e51bf215b40f9888719ae01e20f9c0171aaa00045da8bb1008200fc7018df703fa2484178840483cb005c37b8d54802f005c2a5871103e5005e38880171c0a079470681f51bf215340f9cdfd002e381470781e51c1a023c6fa806b001e05f415586c1058a38240778e07068a066422683bf08d20d7c70583a10392140c39b90b70dc21d3c0f9847702a23384029868083eb005c7028e0f03ca3834047806b001e0ad4565871101de11740fa8d228e2304146fe46f580a2269a364cdfd1bee0a9461a41e583ca37f2118c3e70ac632e41d741e59bea2b0c70781e51c1237d400782310d8238143a88e0683cb07946fe46c188c60aac53a45578aae1ac62338e0e8aaf155c007905e8d43003c2328dfd054e155c82f4403801e155c84342479bfe37f4153857117ca03e4037800f05d20e8c6f88e09048e1654663809b0806098c8ab42478212003c2249087048e383a2b8c1591119155e6fa81091c1215566ff83a385d20b9417582e11be20e8c7004111822237f2284c2b50abe417a11ac36110950446706845d176a2ec408482ab1846044424584291bfe04245ec834f0b7e0b02088c55f1bf207946aa854b07660fa470180411bfe2f9c6fa8e0101f2012c15186930222415c11a8df68853122c26d848e83bb072467d417d82120772062cdf51aaa05640be8dfd00e238142288e07018a033c0378df91bfe039406a8449176a2ec42188df705820a346b88fdf085212320bec247001e37f4155817c848f0004016801b005e027c0478e071c1a1144702855d07c6429a119c095024741445d7400180023814091892c83830604703400581b6401a000c1231be200042328d56800300cc80380011bf237f401882a7048d000600b8d550a12401434c86c90d1200146fe80c50001005e6fe82311c1d00161d98123002e00141248e0d07c60f7c66b81c11c11001603d80050465142628480cd000237f2284c1231be2042c45890d8801b092400686a0800309bc0918df1002e042c01980250056003c5da8bb101de098c53a80f11c1235546fa8159038a436422090050126000434c8df300f2049c09483b307b2155c70642479c1e15bc1214123824625f47074123824606365d98e00824704846f98123021600c41948e0f0d821b4c0c6846908c61bd4705418d8d821b4c70786b1024237cc19488871bf20494091802b00622ed45d882470a9615942aa8e051c1a1bf42b881cd002e042c01983110a12063422884b7082a381a37ec00f049237f453a8d548deb381c77e83110ae11b0670786b1024237cc0e688871bf2019c04981250246005c5da8bb10cd21b04226844b1c0a381c2b28c508d83383c0908df3039a024c00b88871bf2019c358866900560094007844901de1b047058e0902fa37f2360c44f018d1ac6012802b001e03c40cc80ef08ba38222b8cdfb09a70c8413841858ad215c430640c79322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a2603c0510d892fde57883e11ff52f9e5ec80ed176107060e08044951b2e34410854694a7015c11442dd94a60b7454641d18c8e193454a41cd839a072c0e281d11dc507365f381c3039a3a725f3ce931d192f9603780370486126465e4bcd8b422bc25dfc463081d2ef604e8e3a939f140427f8f14930f01ac027919c92f725ec4c382170432273a5dac135036d1a2e345800097670afc7b04bb18212123a128d13b04a12ea62ff86090ae92e962319096917f164437a48bb917612a451d48bb9176129445f4b9f8c3e162c3194b818b4244025b8c52102dd2db60ad8d62960724144b2812f14892a1e6cc8b029143017c5434107820e22825b4c90312c604bc521434983d60d225aace6b103e3a8a5a7c615143d2cf616582191ec52bae30a897e95cb18241688b0295c70cac6774ac396aa42a45ae42a185460a8479c4a898bfe17dc302860b041529d620d87988d131a242684a69980e2d3a3a0c1c30e810c6e168831a8d43070c350450980821422525c65118f11f4608487d0905719dc415430186120c02360c09f0d8129260848ba8948f026484a4a2f81e644724e4c46317ed26660d48bbe805f0c1484f4023805e008a4c9c62f16d126460eb905492fb17e430085c30af2119c327900b21ee01123c7d035023624e432c8de5013600cc62581bf05521e3a4a5c1032381251651785ae85a70b4c8d544c38c96130a499c10d16d91b560e686d48047006c011492d89b63fd2495c4d7235124a6264911a92432b942748ae287531e441d484428c23184430a8a4a923b016c811474181ea1d023a6c4530832140c384874d0f41243626d85150cba10f21d5d1a707550cc622b833091ff01b404d81d71f7522c60ec8cca9127131c7fc488d8bfa309a444c889078a0ef41db8ddc911322241e883c91bc522267cd83d71bb5221e26d85bb08fe0e2421e4885840221ce2df915e90db090c68e85250a85219e29090c1192e15ca107c23f041d21762bf905c9097189419586fb21a6407a0eac67709ba32340ea483999ba18ca41ac12d148d20ae26e850e902316fc82c48038c323b62400c5a311551f9626b85bb08160e1c22247d188ba123a3d4c0a31f8209f23c3c61315b114be3c3852e8ec333d456b84ad11f50b7616582dc8ebb3f9c644475189ba145239cc2191fce361239bcef91d5205646d947119e720c447a146fd88021d742d9420984122b2a37bc611227d1bd610c85308ddb011c1bd90f3014d14c630a87ab0ca61d8438791cd0a611b960ef84f88daf0cac461469f9cde3bd47168ea71e663cd420d869e8ce3411433846cd80c221643c5885a8d9307140f846b382c22a2a358c16119991a860af8ec28d370e2472f4689833a068c0ed84ca8cdf017473083968b9f0db48034571806200d48dd8c59072d15b64af88ff025e28fa2b1c44709ae105421f45578cee41622aac27f0de914261e8887721b6012a22ac161151641a46664441821e1ae2217c453199d10a60dd80550371095e12b91a0880b046c0cf440380aa02ea1dfcc0716b900465c0801087473bc46cb82451ded0d7e028808a869f18547ea432f865e3d5479b82451bdd0cbe3f28db704963c6a18dd133195a0cd40908d25060509362cc824d1fad0c06315864085db052c166908c84df3a7c2e842478066008409c423788ae10ac2084085810a38d20f2c1e51205081e1668cc483cb129c47d41d58cee0d4a0e9cce505f9070661e9030833301bc0c6416f8b7a151a088c37507fa19aa067c1e109f103362df8a488197191c72a40c7885a4612062ce910356384a061c44f01ee106c25c81890dae1b4c36686a5080e001c05340859eae09d4793401781fa2f32008c94b1289003e08082810f6500362168d1a800337f40008df9106a04440848e09000237e4061800d1be2005c6aa8df502b2004406780cb01e20c0470780770d26021487540019bfe00346f880171aaa37d40ac811101e203146fb803f00220a8c700829f1bf6030c000800f121a37cc18d8cf3216640ca062c011054638046fe834d053e2722061c011002e35540cc8df905460a7c1228dfd1c0237ec6fb8dff069a264a008c01101863814066800d1be2044407880db01b2034c00b8d55018a37e40e0844b1c1e381c1b48df502b21bb437e8a891c19031608880c70186381400b8d55089e382c707856f0d41030e0068df1002e113422a8e091c1e03147054011818637e444280108187030c0b7800d1be2044407880171aaa37d40e286ec82df00346f8811101e2036c06c80d3002e355403186fd048a37f47068df7021238246fa8159038a05bc39e869303a6000c220416f801a37c46fa81c5002e35540ac816e83a7044407880171aaa0f5c03c4011802237e40ccc1990383031c0884199869e37f20c6c1fd124100460068df11c02074408880f101b6005c6aa8063018643b421882491bee38346fe81091c1205bc39e90bb08821a4c870800300223edc03c823b1c060f042a58bd51c0905be08881091c1200346f880f1002e355404a800b1bf643643e890051c061a647db40c3967a00366fe818d022205bc7028001001e053c061815101b603644438df9065e044407880171aaa0a8c2188df71bea071c0848e090782018c618800d1c0638343e882071bf505be08880c70002003c0a780c3022203c406d80171aaa) (ReplayFast.packedGroup 6 0x1a0406c8d0d024a3034095862d105e01ac0fe812707c21ba40c3818d01b6035c465815b026a2fac064849909f5056e1f68bf6826b0b94085882f17d6032409481cd186904ae00380510d02036468681fd026a0fb402880070d02036468683e1023e01ac0fe808f024e18b40c3815b105e06343068129093204ac81c80510d0211ac28683ed1156232c0db83e103820ddc44c41c189421fba095c0070dd20f8409582e509423da20c3c68101b21804877857282b7014434080d91a1a18b4047882f03fa01ac0c6814790ea04d62908228825701ac02881fd07da047c0478007024e1a0406c8d0d0c5a036c41783291cce063409588750a4245d2095c06b00a207f441783ed07c2047c04780070d02036406d8d0d0c5a049c1948e670256063446586e9026a04a485c4135997a142c13984a11c623bfc6218e768257001c37488cb180e14fc14b8c14824f0b44616400783fa001c565867f0a4e0f8439940078a4e0fb408f808f07c20ecc0fe805100d609045f58c07070a14fc1c4901114be088c003828b050a217c09a812702560ad463c412b826a069c085805117d609042a581510256073487f814702b61b7c54584a11d31056e85b909d226a436424e8ed6828f073477f8a8b0dbe1b6c84e90d91d963ab474a81a5030d049e0fe806b07da047c0478c0720220e24003885f026a149c093812b85ca05ca093c1fd00d60fb408f808f180e404402883850712001c42f81350a4e049c0a381a720720f845f58223050a042c120853f14be152c0a883b3039a436436186cb21221cec09591351e22056c73f412b9dde3e5c0c38f5e800f0fb41f085272072001c095816d05ca051c17982ea8257001c0fe83ed023e023c603805107c22fac1c285670c5a149c81c882f1a0e261c0b9400780a207f4035903907da047c04785270c5a0f845f58c07070a404456e822304e6090429f838914be159c1808151076620bc1088595176a001c4c3817317da0b9485c8296800f2f442a586030ca2191432780451fc2246435e81c102560ca4096800708e6194c38782dd0b3226e488b89ac800f1f9c3278af705ae30bc3618c331f9a001c0548bd309462f6a16bc2d7182d16562ca8659149624e261acc351d1d051e2939039028e392a61acebd1c8e3a647088eb90352030a619c6cb213a1cec36f83a118e22f4c62781ab151530be46690ca97d707f45788228923701940348eb68e673b04367c4a11eed149e1f6811f011e07f4028806b045205248084147828e40e475d414787da047c04783e120720ecc0fe805100d604143748d1d054e1b3c14681470a9608a45788273070a0e248088a5f02923b547698e1708a22fac3998fcd187e3a82179c15b07c240e4179415b87c230340419039185e056c29386cf04e6310c2508e3c82b740e40938d2f07c201440358ebb1d2e30cc7698e171d9a1554087806901ea056c757891b08a23b52617d039181a020c0a38ebb181a020c0a38527a0720f842934c0d823e023c1f090390dd2049475d852789423dc2179c4a11e210496028868101b618b441781fd00d60bcc1788e67031a049461a42eb894239fa093d039024e0bac6068051105e07f403582290a721652175c1fd15963a1a093c11f011e40e4028882f03fa01ac61782290a720e148088129024e1a0463a80d916d63432093c1fd00d6047c04780510452404409381290a7230bc2939039105e31d40b982eb0c1930be60a8527023e023c1f08051105e07f40358c2f065231e434080d901b634347338c890ace16541144c8995e2301a63cc82f03fa08a40b985390a7e0e24572901105d604a4306864f230a0112617c2730a4e40e461782e502e61ba44658ebb188638ca617c2731d9a3dac621828b1c710ad615a805105ca05cc8774527823e023c0fe805100d60484616414785161b3a08fc05103fa08a4293811f01c220fa08fc3850a4e07f45658567023e2fdc0a38051105e01ac8088ebf05e604940228b6a8a4f047c0a3805103fa01ac293824301be036434082292022052475f4bf794f20d8c0fe80510a4e090c07682290712103a52fca5f08c6421208fc11f1a3a149c5f6c05103fa1ba41148385054e2bb418281730292400c2e441478942051c1f08f1294bf027c231840d15ca2f922cac385013640440948b6a828f047c1f081c514be16545f68147213a1b7c25086b3034e06bc720828521f12fb62508e808b2b051408f8c2f0b2a1ba45f681728b2b30541f08a5f185e343429380fd038a051408f805100d6301c1c2853f07122fdc340815102e60b9473c810d0b2a056c231864f081916562508f5d1f2a3e84225859497ef03fc14b45278c5a0f840288af117ee15cc28585bf0a4e0e62617c3e1054e323252fd03907c232520adc1fd18be0b44417822902e614e41c482eb0c1a12648c2411fa07230bc63c8a5f02b6322408f816d1f15047e6a3811f05a207f4028868101b230d46864c8994be046c0858c2f18f207141f081fd00a2436484e86df09423bb42828a8b0e82069c72080ff08060e241144a5f9912297a64ac4a11f49297e52f8c7907c212847c24c8d89423dd2644c05103fa01ac6444c7980a207f40358c7906660464644c0d3185931e675f8bb71d91312e08f8c35997a08a2617cc2f02da3c12617c6e91e0130b6808822897ef2fdc6034c2780a2)) (q (ReplayFast.packedGroup 6 0x47228d6902b23972000c01900c20c1401281a70272379406a806f00d6093c00080bb0b7e414c5bc824517e5000600c8061060a00940d38139049e038c037806d00d60ab4000819d195a0b3419a8283219a06b2000c01900c20c1401281a702720004037806b04990ab60308de500de01b4829829b0bee17bc46e424f834e038c06a806f00d6009400c917309b602ec126800080ff006401281a7027201846f280e301aa01bc03586190b7a414c837917309b602ec03f8000849b396412287f084830064030802502ba37940718027042230ec11485bd20a645cc89988311036084e326870a830f0184037806d10de061c10882f9066a09043eb87c50fb2166410987c2848321bc0d3818d803201b403580250272347a0c3c1a700d601bc402857f10de0184036802500320be419a81391a3e1f5c3e287c30fb241bc2ed415d834e009400c814120e641bc0ae407f8fe23874122807e82bb039406a82c100de01ac0128019004e088c09c8e711ada09147364061a19e01c4036806b1b7201840ae816500da3a6205fcf41048a3732030c18700c202fc120905d00c21f240c385a3031909063158186817f213c05f422f896e06220c3c061061a061a0f2c62b20b906b62d385c680c301840c6c0e501aa0b140d6406180c218b40c685a1218506360c3818d061221140f2887f0ffe166458241e583ca061c0c68309108a08bc4118219068e1c74118c769205247346c2422f80de01ac07280d5058a009c00c822903ca171c2bf8845031a2c120f2c1870612201c0c6858d0f16202a0c6c18706120ca42bb857f031a08bc403418d865215dc2bf8187061206341178822831b0ca40c380610aee16842bf8309031a222c2ee887a831b17443c28769212608bc43f4061830e0c2403088590fea20640c681e50afe08be310883883cb018410c8853042a203c2de8211108a01bc0368f3f220218242fd88550606162c30f917c831b061c40c830910b201843fa81e5045e21542c58b9f0c3e1e5c3ce90290eda0b6446385e9059220b42a8855300c2216c42a885901ce01b40c686cd06520c7c35684a31db508be030862d2186214c42b8593058507962bf8845030e206418488590b5a18b40f282d90e1e1e7c310863283cb01bc03682c90bc21a320e6c0b70b7e0a6a0e0c5bd13ed06b607380e500e201b42e58732830f061c43787cc834707240f8418d8a9a37a20c3c06d00d6009400c8151027e347a0c2c2291409056e02e842282570e248eb40c98a4a07f42a140c3809e022204ac977130101fe3f981ad035e06a470c4005800a251c80382311ffa11642328094800b01fc11888ab000e0014118807f1a2e051c7b240859c6e06bc782407f82d605b4182830900fe3b9400380050462345c4a38147052602147728791200e21ac2328f7b0d3e14344e78977139501fe182807f1dca001c061866502561242061c309060a0b94772816d018603242484147828e16344ef4147929a277c2c8899a8193197477281468187296c0df860b0642144c28791a280ff1e4403f82e5008a0b840c2407f914a0b9403f801d00363b940b68007000a08c468b806b0cc217dc33181bf0192056c14c831f2016068c88880c3177217146488ca3079e20720adcee5060a12443308147800e04ae4a3829a8193198c2fb80c9055a1e4434484cb0af638fa064c31f0f221a22061cbf51812000460289ed17dd001602983e101120d841f08004800f01440fe80070112036406d8d0d018608c453980c88187014400380890186036c41f40c3800e1e347bb84a1000e1e3476082e91ecd025628691a2800f07f40618acb0cfe025400382310d9d001e0fe80c31596014412180ed056619fc04a8145000e20bc09590d70c023cc4367410b933a164458740a98896106c23b9121015103161bb81e4818707f402890650215025600381fd0186025406280c903fa01440358243029208a406f8c5721ad031606281fd0cfe2b2c760412b9e16435a062c10b012b07f4062824301da0254074812b0cfe0fbc27e84f91d7a13fc75d412b812a07f4062824301da03a406f82b31a4a19fc06183ef00a220bc108822f00d60bdc1788351029208a462b85a5024e13ec18f8f0909fa210c0958b4b167d02560fe80c5048603b407480df0566349433f83ef0afe01444178211045e01cc03582290b4a14dc04a82f705e20d44093831f09f61434421824f0dde3ecc09583bf158504ae4c9824c812b031402881fd025608a42958243053a2b2c1598d250cfe08c41f780070766051c75d891b1d6e3acc7238eab1d6a462407e81c7009202541ad873d2389051e06281fd0cfe3a6209ac04906fd04ae0fe80c50cfe030c0b3816d1d61031602880c4824f193c306811f8932047a092c4dd0371047e24b80368217001c0fe80c980a208a429090d6818b07f483240c380a21a0406c8d0d000e07f4061855f0ace435a061c0c50462030a062c0510d02036468681fd179a08a2061c0510d020364686800703fa15a486b400780a220bc0fe806b07da0f8408f808f000e1a0406c8d0d0c5a049c0c3818d028e04ac00380510d020364686862d07da047c047882f00d607f409383e1030e063408583671196303409280c90d8a14e4578859517ca29e42358e9b1d223b147098ec7018a070c06140c987da047c0478051000e) (ReplayFast.packedGroup 6 0xa623e4cee51b65165e16485968f8b129c57c47c39dca307c14d4425880210923e0c19d02dd1efe1008a7a8f3f07a44ed479d8532443414d479ba156413c0df47979b1e0ab4066476792e61fec10b89c48d9f44dc36742d781e61d9a015c02b05ad144626a851081ab137c06a42f7805a0bda385c0fd0e1506b61fd81ac8f2b19dc3a8478b89ba10d23bac65914950fee29183fa8edb192462a4767808e21e2169c02d05a51cd601e89328e670a9c436471f8c9234da17bc01f05ed11060b18440802f072400b41f5848a07d2385c44d13691ae60b186b88ddf461c81344b1896227e2367c897128512c64f284b113e51b36253895a816b008405a805d22211af62558ae08c631454062461d89ba30dc08d81ba8b2f094c19245858cba0a52163c28b058d159e33b85148acb05e408c817685af00cc00e82d7048209940cb80ee8a7f449443e83f68a7331448c744c58d7a0a52257c10322510fee1c391d686a33494377432785a20d52171c05700b606fa11fc4dd20a5088e30e8c2082eb0b3487440c98b7a414a014c599005216144d2408186a6143c0ae8514805305d43858567019216f481e853f0a72084429086cf011e15fc04083fb08fa0b8c12e89a7044600a411f90f7060a0c7c4bf898f0c620d42171c70b0ace03242de903d0d9e14e46268657042214fc040805b064e0c141718cbd093618c400f86650cba143c262917112fe263c1a8c9ab1a9e2622171c2e302e10c9e385805b0ace032429f8539010205e2064c0c902eb12bc45140c9811e14e42b38ffb070a1c2c02f825d0afe148436780c91b320d4431686c300be2bd462586550cb2165c7f040c98e1614e40ba83050d9e023c2b38ffb070a017c12e85210c5a18642bf8c4d134e088c06480290d9a43044be83dd0aca126c28684e3098a43dc193898f1356212c4c44175811e159c7fd838500be0974290857f0e3e36640ba83508e3f023c7fd838500be0974290857f047e088a38bd1010cca197428a470b8ace15fc31686cf0a721bde88086650cba345c28a85978a1e0f7443345398b2e265a11fc62d047e00a429c82b705f51bbe12182a705291ba606c80ed09191b3e2cc861e810315fc29085450c5a023c0408007218215d41d383a521ee097431946cd8a4218b4064802908ce4302288c4ef0a211b2e047857f033a0b842a040d181a2340a362c305067a052c17c46c387c2001c86042ff894e2caa0bac1490c5a0bfc00381750dd6312a35ed129052d1a7e1af8f530a911a36153915a8d131354333467f82e605dc02791048cdb035c3cd46458e7e0952319c2fb02d60c0a30fc4a71341178619f834101dd176e17d82ff067e2f222e5c361155d165627c81db09a1164e14a8a53052d0fd602f83f48acf16342b3458b827214522bdc33506a515de26a85150a1e13bc09c4573918e15c638f86fa8ad30c140ea45678b32268a2a9cce506051546323864916c514e631685751b7e0e9c2e44537867a03ba09dc11b0275149e0a991648a27136c28a450b89d6248224cc0b709be06ea23dc67706a9075669981d51055080e14b820314a511e63098e2088d71d9c3a9877a8847079c8ca43cba06606ea1d1c73505290dfe67281b886e7188437b400180022ef2093c001024d047e000811e86cf000448e435180022a1a19cc00115c90c4e00088b083ab00040ea42f7800215c2179c0010e2d0bc600090a082fb00040be42eb80022daa170c00118ad0b76000831285af00048d642d180023eba15ac00112110ace0008372855b000462f429380020ce2146c00108f509760008adc849f000423c424d80024602120c001232106b60008c58833b0004808418d80022f3a0c3c001199506160008b9682bb00045cc40ef800203ba09cc0011f7500de000803681cf07ac1a540e583ce0d2a071c40105790356408827880ff443c82640718b7e050a037c5bf016e0a62036c64715c101ae1a58aff0ba101863168258805308fc55f40278212421a012cb43029d0006000902500c1000600087f8803319dc1ab400190ca018433b84fd01ca0354037806d00d60064013800100fe0c1403880290582088c01287c10f8608541aa8ea51b4a0e8c194833507961dd43e2402580c201fc000830500e200a401380190446039406a82c1004a04fc037806b01c60e8a038c4dd0fc500a6030807f060a19dc6f2807100de01b403581390052414c2fb85ef0be6186486f830306520d341d185c70b4e038c3eb8fb90fb1038e036806b10c500a6030807f060a000401280190b7a00a41478b090fd61fa42ee87dc805300a42df80e7081e16f4030867700fe04e418280e501c601c4037806b004a171c2bf85a70c5a05741aa8329066a17242be86070a2e0834819861d09c60614411887f1122222c10c86250cd906163ca88271106188412e415d8b7a01bc03585c70b4e18b42df806101c60354012801901760a4c7f98fea8273379400c80271876400203fc0610cee3794037806b0032009c09c815d030e199c2de807f0309061e437800109ba06343df415d81ca0354037806b0032009c1608223140904e6037806d0bee17bc17f407f8ffa039c072807100de01ac14685c9100a440c2d34001830e05740308305048201fc00087d30fae17743e1400182ba061c0308305048201fc00c8025034e04e4036806b20c6))) (q (q (ReplayFast.packedGroup 6 0x16b2066c1a1206502b60568ca70932046c04d80b7123a0e1c3f2866b019a442481940cd994e126408d809b123a0fec31a80b70fca02b4038818f051a19e2056c5fb1ee617fc65384990236026c03880b700de408410f891d03421e5c3f28bd911ba40ca038c071194e126408d90bd00e2033424c848f0a7a363c3a1866b08ae137c2de80ad0b4a050c0ec8254815b02dc03880cd194e126408d891d0fca088410f848f0a7a19ac6c784570c3216f408a8cdb015a08142ac86c505a1081624c90210626420208ac66b093224a4653811b1b1e115c2d681d92042081408a87d921e108163289109206907661688bb103b219dc25d4071891e033426f8619016e16f403781cd054a21b4653849902360e2c2db82e10a8e0e241c38775006e01c42d684df088a08121c5cca70932046c05b84df0b7a0e2c4378525032a1312247c48f019b027c06980e11a660332247c3fb113a329c08d8498819b03343358389091d272e194817b216915c61338278849f185432687a50ca6435412743158ae24452127c70f062902ce2df824f01661e5a4e2c473128646624a8c21504ed243e19a895090ff03e453748658c32151c32b860c85c731bc171886510fe08a2432c865044923de47b8473121d26e626390a28887184c22149b58312269e25b84f093272c448548b14930b08946518981930a26048b491771399261e33b80c493070424318456f8ade0fe24c0c9bd22d228324bec1e1030d25de31490b0851b099413391b3051a1e5a4b9c2c9063d18f6314863c90a3214436b4951860a21124a3c61500da2232422c2cd108a0d424a1c6151a7524de31686190ca20b345f149339faa32d47e1459d842a34a42ce8b4c92433cf450e491d8442087c01b491b8c560c32425c4e9109515462fd86090aa23c2a366c6cd12c51fee07c807c8ecf26544c6832b138507b648d81be812b02540f687670ff6288410a89dc923706ec08d8d6492330a6414d82a515d90ce619c8ffa9213167c79f47d98ca20e543ec48f39ba2375425c8d9291cf185469648e184fe08922aec55d19d920f622584190f41055e41e88e102ae05846be48e1907a2db46b3418381da060a1cbc1070869007600e839691bb0aa418f47658c261d9242ac8cb10aa0232458ce691b3a055475048198c56206231ec59f0c7922a65ec9020841f099c10748a58b86045a262c5bd0f39090e2de8d250486156406c84c4913f46ec292489d9b3200dc11081ac912f16947fe45258b7a149410f8546910f193c26b80708ce319c44e1453999b611fc44385bb071214e47f7489199b628fa3b6c51d0ed922362c48e549117169418048838c8e192c5a441d3859a074c190487f98a608323b2c61513051a1626f85bb0ec914be26f86848887185451e42ad855a110a088c52f022241c2345c68b1ce9086e10d889d043222a21bfc7b106fd208e8a1913d05f222344118ba890fb189427587d490f7184c31348798c8e31fa313c62710f111163c883a9088921e627487d48297052c0bb421b8436227a3ecc2cd0fb11d9e29587668903099c8bf42c3858629021c5c0b709be329c43c81ba8167137c059838a815b12040564879823627fa437ce6113fe4442436cbc302fa40ec066486b8bf240322dbc1370b6d20d601a9076862b445441a831490cb0a446b7407f83b601fa427c22505fd1bde30986828d871c944a846bd8c261e9a346c02906e51776427879c8a53191c341420f8a52083a288c6770a21154e32a86590c9e13c428a847f160e011423e90e4864f034c193433987da1b0a167c2cf06711546346830285ff00a45a989ab0aa617745a982ff137e0bfc2a886211fb1154e2a98a448af70c142bd455385fe324c5a942ff8d7a21942d0862d00522d4c37b82fe86a30b342a98320847b08f41a840a981ee02a23f1c7e30a29213e02a884e90cf13e406789fc90cb264c014883890c703b481746bd8d7a00a45a9485b90ea2a32107c2cf041d216662e80448797137430e83ca90af0c1400c42b5871a0e1415a44ab8956265a42ac1050535214e0ed80ee847b349411e83a2909f207420180d904e1211669291488d1319dc344484397b2132406644c184ee13041a3446b88d63892420c591141920fe2c8899c906326a42c88b30858f015c163482d931a1644547461f8c3e26a2411c2b71045206e40d8ade904f21045b244c38802130a051c9f91602028c4b147f9a1a235d23fac7f50ff1208e8838e490999207e0f681e7126d202e30991be86f30de440347fd90161ff46bb47d58c8e1f5240ed1d50529206e598837916011ffe7d687fe903319cc31f46898c9e1a221dfc3bf09ca29a23f5c6590c9e195c0228e670fd51c0e2d781470e05203e051827c90172d540af81591c990f5640583db079e0f546ee42af85260aba405c80b07a20f246f5480b9bc20f5c7cf439780660e5a403cf0f1bc2056476847ff95a211cc57347fd903e36323fcc8e108e6239a3fac47508e223ca1e0c3c11b6515367a8854d1f0d1fce7c58f81083e38da3f8c02107590f067a383c11e951fbe2b78cec84eb3c6471782751e710a8e14f82a31eb11fae22384108fd3107c3cc47e784fe45b22e7c36d2006173a285c50b1242139457447e388b6143a3eec64f09b2200a3ecccbf05e70bcc17547d7813a02646a447d39dca0a6a3e6c09d0132) (ReplayFast.packedGroup 6 0x7640bb869d03be1c640d68f49089609b2146c0fd02c204542018417085a3d2422584770e9e1a5c8ae831c800736cc7a58ef901223d340cf8f4501860ecc0d381d9000638ba0ecc0fd02c200ec51786950d323f3437080a719a61d0420b828c8007069c6d980911e9a3d2c06183b302c206cc77481c315161b7c36e86972122012c00189b48123067c7a28f4b01860ecc0b0811509fe113c04881a7093e3aa41998db301f63be40e4887714c21b7c371849d0d2e1c647a38a2f22ba11dc1ef8e2f1e32105c163905a81233be404884388277058409d82eb113502460e48f4b01fa113c27f819f1e8a030c1d98161022a0ccc6d98063098211dc20b8c491c5e024401d8a2f03b21a4c1a282d3002d130607e81610e9e1a5c517915d1c5e0c7678c81f992de3cea0cfcf4b02c204540cf8f4d09fe113c77c849f1d520ccc6d991b90a121a740d38719091e1e820cfcef906ea030c08a819f1d52077c19983f308ca13e20cfcf4b0a0a03f406183b30982123c0fc8ee90236076c779831d033d07e60b084c51e9614143a08e2f03f236cc0a28f51125e0be2262cf4b0982123c06181f91b66141407e83b3195e32c436e86e31f9a1c6425084771e8e112c7a88f491e761b048958273181638bc2b58824898307147a58161034e2a2c36f86dd213a3f345a38e2f0366233477441f9838a3d2c07e80c30766045402081d9068a3d440fc8f3a891f045420b841f080638ba1d5d14110090b4e14e82c51e75030e1698f45022a123c3b083ab1e96030c27884b702c236cc8dc86930e4a1c247a48461165e13e2247c48f1e9912c60618db2891f3be41698f4502c2045424e8f470f223d241ae8453091e36cc02083d101f201e42858693096e1c943a684071e96105c542448f8ec2059c21cc49f1d510b4e1698f47087211be24e8f4c88730b4c7a384a11d52077c27c84691ea10eae5f881df0cfd0b862e18f5085a701746578cb1124e0b4c410903f0a4221d431491a285a701741b08393124e137c406805d124e0d841c9806f05a6313402e892705c214844e98f5085c301744938361072616ec6578cb110ea150c2b083ac85a701744938361072611bc774803705c201bc1d58f3b05ee3c6408a82c101d203b415282a905a62f5479c8f4312ee0c44258843916a208544c643ab86c204544508f4f0fb636cc1ed83ab20b6265a1d5c2c101da0aac1d5446f80ba249c1b083930b76026c08d82e1151a01744938361072616ec26f81b30751111e24f8b6f1e9910fe250844702ce3aa21c1c43f070643e2223c49d09423d345b38ea8882b141477c43fb87ca36ca1c5c11508ae1232197c1670d5d05860b08ef882cb45147a340a984e602a20b0c151022a05946d981611d52054c3da8e72856f107c3764161856e058473942b782ca36cc08a833284db106c23b420b83563be2102c04f0281078e3508ee883b314140b290430095045615b81151df1050e2258f48822b082c6d9803b022a08140a18f4b0a0a012c0b286950d321a747e686e10e321d0477481e31e8a076420b841b04d9076610281431e9603c406b8dc5014e11dc739844b03b1078e1058db300760814025869d0e321a547e681431e96141408a80d7083e2d1c41e8dc503c50c767a484b708961b0c384428d9dd209b68a78f48822b050c7a58f4d09fe3d341468e2f1df209b47a881431e96113c10280f1022a1d3c23b84170836107c7a48f4506c62efa08ac073040a035c34b811486272efc7a842eb83563ba215bce2f051b040479d426d9b66082e0828f3a840b050c7a580db07660f241de8f4514e63d1a0f1ce7303b306b47a441cd87a20f6c1e28f451e9e08d47a341ad834e06ac774811b08dd045651781510e6e057c08a414382123cea08ac7b11ce504466098c110ccd03ae28d80b7190611b408840cd859a065488583250652094c26040c78c3214ba060c6290c7502be1978b930b8d02b6492897f025e228a038c6011ee601bc2de807107f63cfc2a08389015a25bc7728254815b02b404487df01b209b414b40ad8c9e02b420a8463022d02b6022864505ca1baa038c6590b7a01c4056827f0a7a0a140758446815b19440388a5b0c9e181430085f90c0616f443283890f8602b414d873f0bb2045a056c28104a901c63008f730c9e01bc2de80710532030428f80c7183e011439f8329065a248a038c6590b7a14f4038806f12de16f43008f73015a02bc06681150cb214f421e814304aa18142fc86330d01050e53c8007022d045632c853d087a40c432782b70a6903364b780ea815b16f43008f7300de02b44b780cd01d71d0c12a40cd8a7a25bc07580d701d219645d689390a26033408a8bc904aa035c5ba8680822b24e44b780cd03c609547728cdb2091033632784f0815b14f432c85bd00e30a5c223912d0e86045a037c619016e01c46538499023601bc43982270fba1a146408c5301d203ac3f58271115101be65384990236026c03880b7015a01bc8108221043e24743cb81a10fca2f648b59032815b02b432a8ca70932046c04d80b70c32033448e83870fca19ac845831d22123312066cca70932046c04d8071039a04548d982e102de0e1c01b8267019904560e682a5093202b432a80710c320654421820a815b195465384990236026c30c85fd0bf63dcc05681ad02de18d41c4838705d6)) (q (ReplayFast.packedGroup 6 0x11c02a8f4700ba050408c809080ab017408a8361012636cc1f0808702ce0152049c093228a3d2a049c0c31c5e024c0018137082e106c7a4809f08be3f8c7a8846d022a3cec15580ef0a22068209bc16107ae28bc34e87190d321b840798047000613f423b844f08963d347a48ef3026e3ba2061c04702c2252c7a580c31b6603ec1eb81430e9e1a5c8ae807d1e3225bc82d82351ecd030e02e811507c20222049c361008e000c27e81150232046c7548ee900ca024c0e580c31c5e100c4a58f4b0276111a0a1c04712963d2c08a8403000613f407d83d7028504ee2168f49089605841d983e107be36cc7a780fb02861d3c3a586970e7a01f414e83ab106d030e08c8ea902363ba41b080c307c20f7c1ee8db31e9e3d2c105813a8187046402ac4471d51011e00180471c5e062c0b080c31e8a01547a58ef903663ba40e184fd034e03f40f886df0d2e46e46d986e30e320f240ea81d9048e3f8c23b84191e9107560b080c31e8a01547a580471c5e3be40d98ee90386000c27e81a701fa07c436f8697237236cc36e9091022a12dc8a881d4848f112c8928f48831705840618f4500aa3d2c0238e2f1df206cc77481c3000613f40d380fd03e21b7c34b91b91b661b8c38c86dd2122105c286890d0e163d1c7a8892f13923d0c79c8311031612dc805405581863d140238e2f1df206cc77481c30006069c27e816100aa36cc02080f903e21b7c34b83d100f101560238e2f00aa000c08a824708b20f9404381671d52122c6578cb1086e3f7c24f8f4c848f3d1c0238e2f00aa000c6578cb11e7625ac7ef846e8187011c7178ef903663ba40e181a70006030c8a2824704c740e46d942479e8e13f40b080f903e21b7c34b82471e320f148ae42478ab63cea061c0471c5e3be40d98ee90386069c00184fd02c23d2c07e81f10dbe1b8c34b87190186091c6d983c122ba050c78c82c71e75091e06181d9887e3d1a061c115018622046d940c3808e38bc77c81b31dd2070c00184fd02c2069c7a580fd03e21b8c38c86df0d2e137408a8cb100e6030c3fd915d1e3210ec8158143058e416c1ef8bc48287105c216814308ed030e1eb8f4a808f000c26e81a709fa02840238f45018636cc77c82471e96068c1d98751078219741b083a91f39068e0798161145e076434c8f4d0dc2068a123c2471dd23be40618db3008e3d14001809b01e6069c27e8161228a3d1c1e28a2f0d321b840f88877038e3d347a1815d82ba3cea123c0a1000613740bd81ba8277072c01d816107b20b4c517841708361a4c7a481a522a212dc5d28f508187030c00180471e8a0454286819f027507561998ea8833f0f845b940c3808e3d141f5832f1d52030c7a38361088d030e0238f45065e0242023c2d7022a030c7548047033e06d6774800309fa05841e88a2f0d321b8409bc7411df1011e0618ea9034e045477c81371e8e0edc0238417083e10747a58f49066636cc2848f4d098e2c1a023c04702c20454169819f866636ca09bcef90136030c7548119008e069c00184fd02c204546578cb1033e105c05386a50dc207c40e481c71e9a3d0c2328b7705de0bd42f0813709ce0db435382f2833f3be404d8047034e000c27e8161022a067c05386a50dc207c40e481c71e9a3d0c0d6c1851ea1067e20f841d1e96067c7a440c3808e069c00184fd02c2128424f8f471e9a030c77c86c90dba3f340538417083a420c7a440c3808e069c00184fd02c206b420b80a701861a920d6cee90006011c0d38161035a1f8405341ad828a075426e841f083a3d2c7a483691fc631441e98822833f11640d3811521063d3477c850907f6122a061c6e10d923be2001c161022a030c1d98003033e3d140d681b5034e098c20b842b1c5e011c16982471b650b5e07a8ef885a728bc0798bba84c7000c1c581ac836b06b40018115036a10ac20141b5836a36cc08a80c30006091e1f2813a836b030c7178003035a115c0da80c30766058400181ad08ae045424684170f3209cc3b541b5876638bc0b08115091a105c3cc827304ea3cec895818c835b067c7a28115035a0ccc6d9804101860ecc0da82631c5e04540d683331b66067c7a28f4906ba1a4c34c87250dc2091c0ef81d71e9a3be47748877085e069c20b8402848f098c71781ad051a091c08a8003035a0ccc0cf80c307ee11646d98f45034e3be428484f91e990a3608c882484c7091c7a7808f022a06b4199819f01860fdc6d98f451e92000c0b082d71df206ac7748f3b1ea2075c1558262848f04540d683331b66067c7a28f4906ba000c06183b302c20f8c7a38451048e38bc517841d0d2612743928f4d080e116c0ef84f2848f3d24061800307c63d1c228819f1e8a04540d683331b66010403180970766026412381a703663be477480f9009614240e186931e9a1cf422d81df04db0a74077424780aa44c40d6c00301863aa40d683e309423d1a0dac04b1df106b675480030186127c2508f4d1e8e116c1f281ad02ee091c06288ab04b106b66d98f49033e3d140018161034e0b5c71781b5036605dc0628efb161a19020cfc00301860f747a380910186000c1ee8f47093a3d3422d86e480073d2c20a819f1e8a030c08a800307c204ee1998f470123128475440039e963be407e80911e9a067c7a2805d01860ecc0b08db300060a34717813b145e) (q (ReplayFast.packedGroup 6 0x36cc78c91b90d2a1ca4833838112ea04ca030c0610042406a030c6c71e8a010c71781150176005e0d38ef9000639cc0058ee9021e058466686bb038611547a5814303be024a005c0431c5e002c7a68ef9098e118484c8f4501223d2c00b841711260f240018e7300920d641b4837b1e8e1cac3a7870a802f002c7a684c716b1002e0488f4b008638bc1fe80611df2030c24f8ea903ae002c7a2842d0246103a005c0fd09fe05840e481f10dbe1aec36d809f07fa000c73981150d620024005812304da005a030c0431c5e0ff40488f4b00aa013427f844f013e000c7398115034e217c20b842d1e8a01241e4811908ee1d3c395849d093e0dec7a38ea906b2117c610806104ba176a08cc0911e9603f477c40559b6603ec02a4091808638bc0488f4d01e710ac22b840f01870da40534091898e08da021c0031ce6045405080431df203d40d7809100263d340618ee903b60bc40798ea90a4e13f437c40f3898e21c408c8c370dd1030e77c80911e9a000c73981af0026043c0e1809303be050c35d86b101863d1436e84f5212208ba048c3fd01e6000c73981af0026127404840f39b6603cc02acf49000639cc6d9803d02c201547a583d709fe113c03c869d0e3211dc20b849d224a3d1a091cf4908c63d4207bc0031ce6075c0f18ef880ab36cc08a845700aa12340018e73007a058420b842b084e38bc7a283d105a606bc77c407787a205e4471405589fa000c7398db3007a058407b80770d321d5c0918f4507a2127425a8f4706d20f4c02a4123822a048a07bcdb3022a03dc091c33107ba029a07bc4fd000639cc01e81611e8a0f4403c86990eae127425a8f4706d20f4c2cc8f4e81531164053c49d1e8d004e79d8013031a048c13980a707660f041b08ca1200d029e0098db3031a000c73980a7021e3ba47a5804302c20b4c20b841b1e920d8c4dc8f4d02ce3be2009c18d0026017c0018e73014e0434754810f1dd2075c7a58043022a02241d98ef90a0a3d4479d86c105563d2405482c08027028408a801304e606d2009cf4b01ee000c7398043014a1a8c85b81c51e9e06340d18053014e043c774809b0026058408a808907660f8477c8f470a0a2e2422683a1038e07242a68f43030a3d320e2c1a3031a045460d41a3838a048e6d98f4b02c20f5c3c940a7831a3d2c0018e73008605840d183630246029c6d982d30f26105c13981cb038a017c11583930a7a0fe20e5c0031ce6010c0b08f4b0346048c0538db305a6105c89241c584e6028408a81b59e761ecc13a40a7831a045444081a3031a0d8c05384170625029e7a58f4701ee000c7398043014e1aa438c81b38e163be2091c3bd02463d1a0d1cf4b01ee000c739804302c23d2420d8b7a831b3d2c7a283c91e963d140b080031ce6062e5a386a30d7603dc6668013056d059e0018e73035e140c0d141198cf642fa061c0031ce606a40878161018633346d981191e89050e08a82f108ae000c73986d10b623cec0c682a90e2104de1558f3a82330d8c02983eb04bd030e0018e7303861acc7a580f910ee11047a68f451b3e13d47a384b7078a1a82049c1c3000639cc0878ea9012636cc07c873508821b447a28189096e13d2049cea9094202464b38f46802b045400a8881002a0d84048900708ca1432048cf4b1b6603ec0018e73007a05841d983df00f23d3c34c86e10122023c08a8f3b03e63d42048c4fd0a1a01760018e7302c2077c0ed8ea91df23ba40d486c880ab00a47a74047a372429441e4015800639cc7a280491e960f2400a8ea9021a3be428681c508ca11540d48ee903b6011a00acf451e960f240018e730092143423281df002a13740dc804789f612dc2638f031e9100562868ef91e8a3d2c1e48003002a05e4023895307ce3d3c321802912c5011e0ef80031ce604540d781a91c5e3ba402680bb185221c41c14015800639cc0b08ce5113206a47744003808e01547a280151d5204640018f4b091e1fdc6d981370121000e00180151d52046402a8f45008e1fdc6d983d10125000e02e8f4708b2000c80380470f5d000e34a872900ba3d1c02a8f45008e000c08a83b307ca11fc1f18db308063d3c32180411c5e030c1ac8369074a3d2420e900906f9030e02e8f4707c63d3c04780030c860f9400a8ea9023201547a28caf1962030c30585ff0c120d9c78c88050a8a0bfc29689bc818701747a383e51b660454023800308fe100c71780f307c63d3c04780630d321b843498459002a3aa427e81611df21d0477490bf184223fc14e81431e9a030c0ee84c91e91050e5c2862d0bb5030e00a8ea9000604640eb9173008e42fc02e8f4707c60f9423f853f0995005600a805d1e8e32bc658856b1ea1005602a8f45022a00541d983d1096100560a28047002a3ba406182051b65030e77c80551e8a011c00184fd02c201cc04381770d321b843a0825b1c5d024e0238161145e02464128e2e802b02440a2805d1e8e011c00181150a1a00540bb813c802b013c00a409181360514032805d1e8e01547a28047022a11940ed8ef3080a03bc7a484b7053a025c09e8ef902ee0714027808907ca3d2c22580fd1571021e020804a80bb011c02e8e2f09420a34754405d812201547a2804702c21fdc02e8db31e9203cc2288c310a960b8202ec0551e8a011c3fb8db3093a3d3443881b480ab) (ReplayFast.packedGroup 6 0x1a65928065155201a403b8d251a1a45ac53d8ae3165501de51d8aa9164a2cac030862b0ae633bc53d832906a101a6030862b0edd0196812806080c72c9c129876c80c32c9c324806480bb2c9c324806500ba4094554405d964e017413987bf14f61924030806300cb1a3459440638c9209cc315830914760d3c194896c80c3256c32488fb03ce0d2c38e87a70c2a28ea02ec9a10b3a28ea02bc32b0c4a40da02ac219117e179478640478086188402388390085012645a88c1042a229a023c0290087010c023884112f1011e15f82251302010c6438c9b1fb63f0c109801304a620b47ea82cd06520c7a021c22513020afc7ed8c871ca9005e29882c28027265451288bf1581002e2e382091efa37341258f28801316244d4400381b20aac52740019df200047a280030012172c7a8400980c23d1a000c0030012004c71780011e96140c0058f4902c2011c3e44003800200247a5850301fa002c7a48453000639cc1d980171e8a01241ae841908ee1d3c395837a802f01847a383b30012004c71780011e96140c0e4800b1e92025c0018e73022a0f846d98063008604ec0d38c488013015c0058f4900123d1400084530392025c0018e7300aa36cc0328ee900ba01a400b405d80163d2404b80091e8a000422981c900ae015402e8db280d3075c271800b195e32c424e8f4708b22b141d7836b197e449c111820680cb043c0d484b90d62366c4cc40578002045402b8db300ba01847298f4680c31274000405d87ca029a02bc29d0002015c05383b3022a11641f18f4f093e023c754805d01dd015e004807300ad01760058f4903ae407407b40579b663d14001816100ed002600080091d52128c0b24009801240e46d980571dd2026c0eb806300163d2400084530392025c0b081150a0202a4136887e80af36cc07c80031ce6018c004800b1e92000422981c9012e058425c89990da6069433486db053a07bc1a28bd91e75010e01e804b21b619f2004c0031ce6069c0d7894b1c5d00060058f491e9a0004228844b1e8e3d2c0048d9f1e8900267a6800b1e9200042288f471ea200240018e73008636cc01e804b0d2a1ca4224811506ba0dec20e83ff1c5e1a8404c80b880873d340058f49000211447a3844b1e963d4400483e516fa15744558f4f00522b7a00bc0031ce6002c7a481611d5205cc08690ab00c238ba004c3b316e63d141e7800880033d340008043002e3d2a021cf51000207346d9804320723d12021cf5100020ecc1db83cf1e8e00262ae8f4e80033d440218f43038e3d340058f49012e000c7398115001236cc01e80f90096024c34a869905423f343708f3b0002029402e81db1c5e141477482811e9606a422089351e8900267a880431e863d340058f49000639cc08a8caf196202ec004805705423cec000855503b6077c78c8ee902e6043c0d4806504721abc7a78f450a5a0d7435881350e5e1afa032c0031ce63d347a8811500863d0c05d800900ae0a8400081db1dd206a408781df1d52071c7a5845509423d140cf8f4680133d340058f4900ca00240348ea91e8e030c7a5819f1e8a106404840c380d23d1c1f2884c81773d34001816101fa03d47a58e2f1e760264026817d123e25ac0ed81df1e9e2f7c0b990391e3215247a2852d11f9015e7a68f5108d2010c7a181c700163d2404b80031ce604544a7873d1f9a1b6c0528e2f0132015c0d480b99dd2076c09b80ee80af071c0058f49012e253c7e6873d0db6029471790bb0e5605845378a8b09fa3cec7a587d1123e0fac7a780571e8902960e380031ce605840d78013187e07bc1398f3b068a2922049c06320c2012a048c00b1e920d740018e73009205841bd87270e5a1c940898407026212dc0d381a9217e3ba2030c41d1b85015e0058f4906ba000c7398049026a0dec2968417058e3c6202ac06307a203e4830808680873d340058f49000639cc08a80551e8a01241ae80571b660f4404386950e520dec20e804280af000c73980551e8a3d340058f4902c204547a8892f030a38bc04d841d1b86043c774405580aa098c02a8057078a059202bc0f9000639cc01e8f4d00aa012c34a8fcd00ae38bc0d780a504e63cec1548c0280af02640ae40559e9a045400980439c5e02640d6401787660f241de8f4516e63d1a009c0031ce606bc00940158b2a13c2005c0431c5e0154026805700163d1421683e118d9002e00a81a700ae0da422f800b1dd2005c7a681cf000639cc08780431c5e058466686b7034a062425b840d08563d2c22a8ef8802b015c0218e2f00aa013400b8f4d00163ba40018e7302c2045405d842b085a3d2c7a283c909fe018425a862f002a02443664061800639cc08781610eaa419c0488ccc80af005c0538f4c80ab005c7a680431c5e0ff402a80f31e95005e0018e7300163ba408780431c5e0184215842d1e963d1400b8db301f6024435c401780c2010c717842d1e8a10ac7a58417000639cc00b8f4710d21cac3a781b2802f01840218e2f002e02dc0018e73085a3d14024842b1e960f2420b800b1dd2043c0b080571e32024c66689530d7e0f9c3978f4f0a5a0e02049c0031ce602460d48ef880af01840218e2f002e02dc0fc40178006010c7178061085a3d1408a8e7300163ba4087841708563d2c02b80170171015e0018e7300920f240b0804d00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x49a13acaf3146629c42ce89ea84e34094136c18915bd059603886770fba059423d82c7045d09a63e28b0084cb169482e426183122cda12dc25b04bf097c55682610b460c0446a861b04c712a402e426184c20c2424142619566191c50f898f1532166c130825f12ee2ab2130c6f51555009629082cd0ca2167c30c862d061209846df857508ce43dc01290cc84c30b348c1425f9566263c5a781a284b7062455842578a3a1bf2012c57517860092107c21f041d094689986771c5108ee373823a80e3136c0388064848f186442d40cf88d2033a07ec0fd132d08e63098422846f40942d3422f8b7a01c442c41e98c2a166c7fb41b7842a203a0c5c18b03d2079c55a418b91ae07ac48340ed968a0d0c55b4085841a04f2027c04f020a3d92027c18b1f1e013c24e8f84809f062c7c78089009e00e43ed86ab011a3b9407681511cf638dc7828085039214042838b89082e1fcc17f827308b2405405140ed81120084076900683170224010818b16de3e120c5c6ab0fb63e0479583b7132e28a410a821913ca431456c40ed8112013c77281b7034e03b4044801b045e3e140c58f8b041612747c7418b8fb63e04044804f1cf602340a88ee51c6e0ed40c5422f88ce3e4a115c1d9184d088e79f87c10b59085e51c899f0456017410b888b044508ae315905d0b4a085c51c4223895223e210dc99f042f2c6458e88be8417116c429420989ba19dc0dd807f0795081e05b8c36840b44e42da42038b122582018c99114b609c4544803119020c0a0fcc05d1f9222f20f9c6130ca507c6077826522d507be3158309108907b619d853683c71fe445841dd84060a520ecca91053500de01b824d2335075602e88bd0d9e07a449d41cf8ca63e9c38782cb05be263410a89d6839b120410041cb80be01441f941c7a0ea20ec10b80ac838b233c1ab41c397fe300433341b585260c820d9c13d035b232c0f641a98432160c3ae41a58a7616a20d1c6471119067e63790bc831b14cc2e84189957a1a320bfc58d166d04de0d0817c826b171c3fe88a2825704ac44a88ad03d622ca095c81f0f3e24c200ac01508e6446469e87b8802b0054274862508861f52093c8bf132d005609385bb026a0e2466d81370b4a170c095860702fe062425480151116240200ac4d709d213f48b080150c4d062626b85a50256145c3038cdb0b860e242dd84e90c4a191c27e91190f6e2cd482587a7002b0ff46a6892b002905fe09a812719b6062458d817f1445062627e84f1024e04d466d85c309d2191c8c68d4d0d2104de093813519b6170c66d84a7166e463425487bd0e460d2466d8b371562240c1828d110c4d04d625284e90c4a1eec4a1875b0de61ddc0938135094e31cc1878921146228ac33a830b110e18f44e38a4104ae28b209ac8c30f6e12944a18a28824f049c0cf9025026a06340cf81370dae2a942d183010952234a09bc6470f6e1ef435e872306922a8a09ac137026a068a09bc647094a289c09b88bf15b1049e09381888347129454b4127833e14ac0d188c30f7a1c8c254812706922a820d1c32b112e2a820cfc4a7160106362538b0110f612a457d888b11e1049e57d812711e106262528ac882cf191c08fc8bf114502be10a8212801723ac05781671146002c457806d0afe3ff446888bd0c2a08542ce8fd51f86231419482531951002e0b39025001615fc057c06d0ba21e1468c88bc8017228c46881670c2e047c47485890a3a17443c2876920521ddc81685b507fa094c31588bd212609bc56c83290b7a1a7c022800b0422231c16c89731189002e2de8f3f015e181c399800a823f228c0c488d111de22f430a8167028608442de852101d636643e58573118a459c08f887d11c9062656c877f043222f20b3c8ed005201b41b9416589ba200a0b0c8bd0092084a01dc03b05a5029668a80a482bb0ce45c040d58cee0352043c3d1010d047608e8b8c82871484484408181020d5a09dc3ed0f85035606b8326818f194406a80c715b104de81284ab133501c632a8070826b07ac42841338c2a1a0c10a907a826314747e341278b4a223a091c5d7206d04661c28ffa822b0af463f841908f1044e10a82511eb5043e39c85e3117d04365d58d350776349a07ecacf14d6278c2ce8a268183167c06040f798fe11b421a40f589b62042079c5910dfd03ae66a854281930c7c19182d522e5030e29185468177037c07085cc817309a48b540b3848a3cb2054c97b137e283c10a8a58814f2604645404984360122052c293063d025e33385f7063d024613280b280d3137c2df80ea80cb1864064405d947618540328aa900ba29ec3268fd500ba29ec0328aa906562caa031c7891c29017602e8b2500ca2aa4031832919de2caa031c05d164a0b3430a8063063d017602e89f3059a19440328091164616f40308861197a36048578365042201a448e827f02520c92049c647117d02464d088bf0c8e2caa03bc35f10a901a6554806100d218a44d0861700ba27cc4308b2b00ee15fc2c8859b16462b5c2de821f04420b3c2908cdb1476049c57c8615162e0984593407780d228ec595864713420184314861700ba27cc4308573117e29ec59182cd0b3e087c1108521024e13c45058f7a80d301a459280611656268433a8aa90b1233bc3158329065629ec166831f1a4a170c6ef86391ef9) (ReplayFast.packedGroup 6 0x1602980030016186430b80050b5600445d581050fbe02246938021075a0edc69a40058076014c00186190be617bc30b857522b200140a38baa800b0414044808d00420012029c0970006014c8e5800b228a0212029c003012e1e44331866100e6014c22240738076000c039800b0c320e441ea40978006472c001800b012e0f1469a409780060f6c005408587b60f446934057821a015c1168b9c80af0ee41e38b9a80a7202421e403b8006472a016c003004b186430b8146803b002c33186190cc235145d583b51a4e0e4400e82f700a60ab200dc3b70015000e00180138036027401680991dbe34aa001c013004a0c1401d80030c3208dc2af8d12807700ec00980030c3208da01dc0130006198c2f985ef0cb602141a9803b07ce0fbc2be8567019e33fc24e8d088077025c012808500ae00ec6338d050a0a017204bc0130cb602141a98003004a18642f985ef0c2e04244a286b502ed021600983050049019e8a68b3080af004c012865b055212ea01dc6630cb6052c2c540138cc6196c0d08013054e162c0018013054e2f6430b802502a215fc1d986630c3217c432d866115da169c02387150abe09cc40b8ca5019a20bc02f805705ca025c0c4803a80af2f2c6828b950fd233f201dc6190c2e183c0e88653002e1c3c52b88c7151d004e001801317b200940a883b30c32185c57685a7058a1c542a580f1235e19b401d80cd00ae2dfc5c38ba717462e2c0e48067089e0a7c119405780ae32ec6688bd703f60a7c11d8a2e80af31dc02e403b80260b148d7866d17b200ec62d8c9f193a140c02e403b80260b148d788168027000c2bf81890552185c2fb82a5063e2a4c30c860f00263f544138767002e086408d805714c500963318025035a0094042861702222e0c0fc8c5b0076042a088c0250c2e044408a8a430c2e26c208ac6190c2e2cc2088c2ff010b198c8e78d6e804b000c012813d0c2e0214083c18916d10216331865b0c2e2de40838630804b0214012861703f1009609e86630cb619840128be9038605641748be0804b05540af802518cd021630b81f900e6185c06286630cb604f428a80030cc618642f985ef0cb6185c287815703be05f44a240038312000a01dcc5b0cc6057c1018bef03ae053404240038076000c08886170c3220c2088c6171206198c32d866118fa343c0a98c3903ae0534106813d16d20442001c03b022a000c0d380ef0c2e240c331865b0fc60dda0d3c617054e0ae418681b6800700ec00181158c2e198c32d89828217080c0af87b117dd00ee01d81150215046e30c8617151e286c10c898c821709c40218271031200ec33186190be617bc30b85f51376326c2bc91590216117423184690ace132c1df811b193e001c1fa882e8237186430b8b310432187a085c2710312042a08ac10502120fe2085c65b060a029c15d81ed06a5010e1828d0e8077062401d86190c2e0e9c08a403b8086054401d8003057203bc19e865b0975000e30c85f30bde185c8958ca10582049c00189ba80770ecc30c861701ae036c082810902020aec1368981024e32745c18c5b178226ec1d2803b224a042c20d8c9880772f0451786951f9a198420b8563007637140d381ab17de310408d8820808705441d986190c2e09c40828109020246bc13a9125082e010c140827317561e645ee42818c2e186459885910c3d09d630b8619008609cc41882748217186430b810a84eb2eac6a28d3f14ea2f72138c183034218642f985ef0c2e03bc001811593760452136c6191a860b44112420382a218640af815917c2067c60e41f98312240a0a9c6630cb619840ac815317562edc08840a78c32185c11280a6836f17bc2fb8c0e824f186430b8984822b170c6a840fd8c2e26ea066c61911c101ae4c08bee804b0ba460c400b84da4094035800b019a0094136895300da29b2035c06b022a265c5708a2901fa15ca08ac26d00d618a406686730c7601ac514899704da15fc2cf8ad9167a2a72005c997145201ac066826d01fa045416f812f1f92002a08ad01915c228a430a852881fb00941368211043242bc56c406d89ba01b2066c0cd1452049c56c40cd80d609b42cf83010ec101ae56d854b019a09b42e189970b1203f4183806b128e265a07ecd11019503365798a330c2a265c2c48fb4818f458c520406d8ca240aa035ca1d19de248416682031481009608a802504e2033450e80fd0cba09b430b806d0b76031c56c8787127a0a041a1806b03ce07e208ac0cd146500960668a2700da00942de8a4115b21e1c1408114804b03f416680cd0cba09b452085c1132e080c0128a2c81fb03341388a1d142e015c51940cd84e2033454f812715b209c40668a9d0cba195c332880313b209b44cb859d14ca0b34101802515350336066866504da195c0938ad90cba200c2dd861500da1eac32987a70ee61c8c3db89970db20d1c1948275034606dc56680fd004b009431e427584da18ac32e86570cca200c4f489d1059a25b4874802513cd06de30a866500da1a0c80c87ab0a9e08547ad8951036e09f447382c904a60284096831f037e2522066c6650cae049c56c865d100627ac2dd8ad315e618540368997042a09d43d482cd12aa0a3406685eb16423f1450088e70daa3f52146c84905b20ca4386839f063d0a062c88996822b146c08a412780da)) (q (ReplayFast.packedGroup 6 0x1a62e18f8c80cf3e2c2cd899e80bf2d0459088830c2a284202bc05300ae2c8432389af042a15cc541805b859a014202bc0570016016610b801080af015c2cd84a51359015e59086470c2a462c02b8b210c8e09cc1a28013057e3db4195820100b1015e590864704e600442bf85a5001609bc02b832b00b301740f4898a80af080400940539642191c30a838f03ca0042028c2150c2a24ca025c59b18fd00ee238800a8027062458f80131f9200ea009c8f90312004a021c5a503c9004e00984ad042e002a020c1e71226272c0d840139642004c55b896903ce18448cb403b8076256201fc647069d00ee0c48b211472004c323861501da1e9c3c285b90c2a1e9c38e801300760d2c180818a8077004c12f402d800603d200ec2190461004e812801183122c7a002c06904f1000e001801d005a004433186190be617bc32d8617000a145400983e70b4e15f440b80071065004e331865b000a145430c8617002600e630f859100cd0016001801d005a004430c861707de0f948ac89bb1a6a128461c40038022001400885f3005a007401c83e70bde185c30c80030cc2169c2be800711960a6c42782e9014d00e600186190c2e021c3318011007206cc465802d0006198430c85f30bde15d46728007037a2fe41748c8b0536071a01cc011000b05ac002402d800a0044330802d0c3208940288c3b000607641d88039003a00ec1f38815102500ee039803900220014330802d0c3208940288c3b000607641d88c39093e352a01cc011000a19840168619044a014461d800303b20ec407f8d43000e17bc2fb803a805b00740c480110c32185c01c802d07ce328c01eca03148500b6016812d0312185c01e8b69018a00444658c36807b00b40c491b1025a007400280110006198c30c865b0c2e19840b580831066260440b829b052a145423f850f056200fc42f4039807a15fc00e8189000a00442f985ef00820fac029857905d220cc01c8d21094230aa020c03d0afe007400283f10022198c32d861721ea18c440b816b106500f600e818900220f8401e80030072321201ec00319bd00e630c86170a5a2cc2016c0110cc600b40d98661000600e414d81890c32185c0354039805a232c008402d800a0044001816d17f1007600880030cc200b43e9801c805b4724008401d80223b940088005003a05b40c486630c2e06fc021804b18b62f040d78962803b062400280110006198c30c86170cc20d7c855879b05362da4035801102da04f2008c01d0022000c30c8617012e152c01680411722330c65591d112e2415c3498039076625342d78cf08073000c30c8bfd00f601f46428039007a0544637813f17f1010601686610006186400e8099044a164c00f8297106a31bc04b854b0022185c6758b91198632ac8e8805719e216bc1d9804119be255c02c882919ce02dc02d818102821cec5fc869d16b5010602083b30a96016c03c869320ae2eba02dc0030c3205440b1819f17f100b600880030c3200b411281ff13aa09cc61d805f00b633ac5c88bc719be2fe420f83cd02c61e62016c01d0022000c30c861719d62e446428cab014600b46788273129a08742c688308147000c642801d19562e4400891d10c2e025c2a586190b5e0ecc0fa409980062e4464282451955012e30c8617009500b600e80030b8e026430b8619000632144c0858d005902660c48126812f000c30c8617012d007600186190c2e007404bc5a7010f26ec678401d803a000c0668cf0809706244c0401d80062e440088ceb07b2002c2bf856f19ed00460018b91009600740088003190a337c125852d005b18644d140258b0205fa00ec02507ba000c0168087003a03e4631403f88b6082c092848c803b004402580030c32185c6718c85049600fc00e8c44810f000c043842719cd021e001808700b2339a043c0110006185c330829b010e0bfc0518bc6810f000c67386630c320d8c83e81be804b0094025408583122822025c011000632140018b91010e000c67180970006012c1f48cf080970214043809700060fdc66f800306b6012c12280ce809700fc1d9854b0006012c349873120ae0264067ccab019b157c67b404b8766000c0258c62813307dc8564097810e000c5c8800b00060f1467140878026186430b83e30b5d02160018cf10c32185c2d34013800633c2008c011002601ce30c8617005300a44184057800609245c840538c3203f200ec54b1375004e0098003003a0f8c678401d802600b41fb8013000a000c30c85f30bde196c30b8d430b4e0074029830d1a6207141aa857d06760cf406785770d0d014e0a281710c3231bc1128d430006198c2f985ef0bee196c3309175188e2e342be81d903fe408422e8103091a143c01dc18506050076002800300760074612403b8076010e0018bf88077185c30c80050b4e152c0018c250006337c1748619044a09cc0018c631956021c349869520ae3f345d78c3f198627545e3402d80062e4200ec61902d2067a009c00b2396015c30c8459106a401a008c05f000618643308225106a30ec1cc843303b1001666c8003805a000c30c86170b5e000c00280110fde014c0098bab1a6a04143c6808d1dca010c09b801c8023014c00185f30bde004401d8ad5175600847f44011800a014c00186190c2e33b42d58d3517563b943c68c230039) (q (ReplayFast.packedGroup 6 0x2962758473027d02761ba82690103125420084210e8a1d6410684bc80e3094c0bd84c2803300640a2406b8cbe004c2de8f6f1702468a031c1b7032a00ac0538011013e181c1b785bd006e24740ad854680330a0c12986470032017e2e887851a320562015c195036e074200cc57f2202067c2c8877b031205543bb8473233100261308019001203ba00cc157019216f4015807103ba004c00c806b095e08840908485009a19dc29e83e307de06c4322805f00c6020408e82b3013602ec08140819a2a02940da827f1c51018e00c80c90b7a04841f7806b0afe00ac0ab801300c62e3409e83050ac901ae0908019090a03242de802b02ae01c400986770f9a01ac04085490a4a05bc2bf85fb013a1774031409d8526020e4878352810316f43e6838d07d20e14624881d1b32033c3ce819d013a0b440cb82408033055c0988019019216f40158071002601342de85c302d604240ee84011d0a177400f894080d7200c82480d4805703d4035401980320cd4068401982ae03242de81310f9a020c0388013052602040158019103a447c00f86090445006606485bd02621f340ab8083010203a4149802b0cee0d5413382230c12134c0eb801880d706cc0354131819205641088071009a159c28681b309c60b7c08482610e1a1c1c3b98fb30262064a0abc157024211f4286415784c2042428e80c900e2138c0e284950f8e05aa090c2610b5a012c0774063819201c402685c302120774742840102ca018c09a410383ba396c74484b91d0903be06480710b7a004c02685c31aa601ac0d98e8b02121ebc0ec8fab080205aa064c19f13760324130804d03520562064c05702a5013e528810c809b01348128107009e19dc4969025009a042c09683050af605cc0bc8c2110be2702040c0ef0cee0cdc8de80c8809f01340819025021a07d4096812102da0c148128179009e19dc1ab80810f1a1f7c33290fa8243040c096815702e605e47728847013604840eb91730101055e1828102809f013c0bc4103a04a041c026c82b025a013205ac159029e0854086404d8cee02d41aa8569186e1e5426e81b903b619dc3f1878f012e25ac026902503f233940ab40b5986e1e54081867709ba1f8c05a420f833e08640ac420d89d6139409f400b877a002a105c3c5001508261e8800a840f0f0c005407580ea002a101c475001507fe1eb800a83f712b400541f7894a002a0fac59b001507b625b84e083d312dc27d41df896e126a0eec4b70821076625b841283a712dc8194011899a00420e8c4cf0021073e2688010839b102400841c9881600420e2c4ed0021070e27780108337066c0084195832a00420dec497002106de26c80108367135400840f58c9e004204ec09d055d036e10780f48033180400c40d58c9e08ba068c0db01a9011619682ab2076011432885c910c60d3406841b18a4a090a0d7c84503a5020633b808080b314843168058835b44640a241ab8b1e002a0d3c19f007a11aa0c4c189107d067e0c48b30833306240e74009831200220c9c1891325062e0c48670830b06243ff41818312206a0bfc18903a105f60c48b4a82ef0624589416d83121fb20b5c189160105a60c489ee82cb062451b416383122a9a0afc189161505660c48a4282ab06244db41538312270a0a7c18913f105360c489e08297062450a414783122b1a0a2c189162905060c48a94827f06245ae413783122cfa09ac18914ed049e0c48a7e824b06244c6411b8312267208ac189139904460c48978821b06244d4410b8312258a084c189167503f60c4827915de2cc207ccf9901dd030e2dd83870185029e0c9801080b31944166805880ff3b943c6822a80cf137c0c8819510dd00c626580108033181c053401389ba19dc2b480130b7a019403787dd0106019c10490ab0032137400980650c0216f42a3806f00ce15a404186770fba0824855816510d61bac1a68295067600c47d181b880cf19dc00987dd09ba01942de80671702412411740678026137403285691ade232c00cc28b04a9004e00c847b00ce004c699807f0f2902d669981ec80ff116c24281ec80cf004c00c847b1a663fc4242847d03d9006600980190aa620aa00cc2b9057634cc26e806b051e06ec3ca820b1055004e2b484dd0f3601fc00c830709ba15a43cd807f0032002c0098677016a11ec0e282e70e06019c0a385af05fe171c09a8903166226743378378816b01fc26e85690f360a3c38180968033137400c86eb051e01aa03fd025002615a426e8677016a0bfc1c881bb00fe18743cd8903028e16bc40d814f100d00f610882ff007903d62de82cd043e099c8bd8cad0479024626f80b71d9e1944078831f039a0242078c5bf09b601aa076c88907e6002a067c6650535000e00181dc819b000c24440b580060b8a053c0030aa1028e00187d88133000c2e74097800608fa043c0031109020e001855680fb000c0cc407b8006139a03cc00304f501ce001905880d7000c829406780060a4202fc0031fbd0166001860c8027000c26e86770b7e00b41038227016e126434480b518a608a43ce401180224094008825f002628e202bc6470dfd014e2c8801d208d012e2c3800a8027086c295805300ae017c4f8805d00b2002c2598b2100b2002c009806f090e12fc32386150022019c184804b1145019e00880670b3e) (ReplayFast.packedGroup 6 0x1b62008c137004a00340088159024e05f4127402584b6056430a8029006e006401281088053056430a86470ca61c141a7832b04e600440928199042a04b413e80a1037d009616686470ca61e9c3d58e551a82011c3db87730afe11b410890e90e2e0982011c12903bd005e2c981fd0b0900268128009002e40940848cad04a600a48128023072a0094899804b2296194401780f1001218b401c813d020e32b40eb8bc300a20a0c0fc82670a423cfc0b787c10276443c0f1803d00ea35e201ec03b023500be8128023001218b41ca802500721944656805105060cd416691330096452c0eb82fd019a05640f6802f00b2030c0ef402f807a00ba028d02500460e5401280090c5a00e419a898706a9012e8128009021232b41299133025201640144039866a44cc166830505da0bf40a4914a801300241829025066a32b42e1802322660e5469286c505f205248a580250fce3d9a004d0250012031200bc03f195a1f9c1428287002e0944062402f820e05dc4734017807e18b465687e704220014133833522660b340bb8857005e0c1417e81492296012c110819f0072005a025c6ef037a028a012c03f0ca200940d98065021232b412980298052069a012c2cd02b204dc08480250096067c01f91530e3d012e32386150b7a44045c0857f18fe080c02e402582120014130851d0c4601ac012819f0ba216f4311857f0096366434d90c5071a067440e819b04a60c847c491a0804b098428e862300d600942e8403f807e05dc0cf80510dee1d8c084851b02b236140a94051807e067c0848177059a0142035c7850f061ddc7d9820480a3146c30987ab0f4a1dcc7d98625040900fe0ac80db02ee042400286150b7a1944085825b026e458c3d2871d0f6e1d4c0ba82610a4218b408682471caa3f54072857f03ea0ca40fc80eb02ba04643778170802301ac5e880510cca00440db812704b604dc195803e80d706dc3258bd10ca61c8c332801109be04d40b186fb028900fe3d185df007d014626e820d036d00fe7e88108805701ac0ca8011000a080401580510cca197401f406b800a00441008d330056014432e82cd22e202e409c875080c707d401d85d480bf0b34023c7230e0a011a01bc0370031014606b818f208100fe01f850e806f00dc01580050b81011e5038276806f194404b8036807f1f8c0f4402b8cba001407e400d800a00ac0b4803f001a197407e403f859a00140118047007e0144002802b02d2008c0a6811119b607d4194826e80a30c840c880050ca2008c023803f197a001401581690046011c0ef903d018500fe0028023029605341308cef06520b34190817b144500ae16680050046053408a814b021200fc1948321063e05ec0ca82530985008e00287788023043409b800d0022098464787831f6613ac8544011821a00440fa800d0c96017a008c6510032025c12d8005029e0434006864b0022011c08c8ffb071a09340288158801b065400640118ca2008c04b8200801b19440db800d013e034c06e80df01c2008c015809705b90036002800d0c0e18242fd8078801b006403181b7000a003401581cf0c1606ec19083250f0225f408080ff187a001424883290ca2025c02384e30a8615fc0c580bf1e51003600c80630ca2025c0db8005001a004452681bb085201c4192806b049a03640e480bc80e339f480b81c9030e0902006c01900c606dc002860b037a0c943c09171081e15c480b819f037600342a34063836e00140e280110056182c0e683251cfa06ea01bc005008d0066100800582b200641948037032a05ec002801300c61d1c0a34063803200dc19481950c960d3a00cc2cd063e094c00c819f0e3e042201bd0b5003200dc2718329033e0424166832504a6242c09b40378932001426e81bb00c6028400c8037033e0b34192810904a6146c2da877d0e9210940b54063800a0d0400980230032060419f81390a1900de00284dd03760014009802309ba02c40558037038a018c0e180f880c7001426e8013004602c401b81c50156178201bc0a7002206f401b4005800a06548998005036e19e40398005036e065403182890375018e0ca8ba0800b001424c8137000a00640cf810900c6038c0af4063821200640cf851b0c2632cc32384950c4a06b43db87770bda165c2da40058032067c00281370c8e184c7e74005800a04dc0318108800b0b340c8809b0032067c0b580870cf2042419a809103560012031c401150100660318019021201bc0ac85bd02d6100430a864923261eb43d290190ebe1d4c2d98fcb0bce17a41298fbd05b205ec10883230e260e8a035c3250646078418c40638032008c3288195036e018c4018679038607140dd80ab03e1006600c81952265006600989a7002601bc00c806b00e2036c064407180de004c03585bd1ff609840848495226605ec12b826880d717ec03590c70c5a16b2035c185013a042200cc06f0102227c03780130102121c041826100d616f43288cad22660cd41668cbd0322318400c82210a7a1f9c04c90810f3603b200cc06f021216f45b88937016201c400c829a8103020c130801300de04242de8b811ff604642d0821f04420dd40ec8269080202ec7d480a50101032619a8395056902ee36581912265020e2a58cad22660c6c692870080d701ac2a5865f066a020a035c06b04c1)))) (q (q (ReplayFast.packedGroup 6 0x605c80008037029c00040198086000200bc0790001004e0388000801f191c00c400d80462412003c0010086004a002c001008604f400280af1076398a002c001027a029c1398007001600340278039000a0054007400584e6001403a8d6d1dca022c046835f0d16007c06c826a801f08942e28e6c801b001c09e8273009e2fec7318097026602c2005c8bd04e6001c451813d009e2fec0994007805e02b48a38649000e22f42ce805b1191001e00591470c9202b413980bb000e00340429075038e01d40fa86f1233d003603980b4801715b405680bb03462c0a003ccb700b9000e00a8964800301ac02780810182170c00080a51ecd000600380031f2200940058001009602041f18003093a3e1a005c003000e0204012804b07de002c00d4003810203040488002801700a47c884ff00b9001e014800710cd0006000800b000700940258081009a030402386550cba001c53386ad1426000a005cf670003006c012804b0102013406080470cbe195432e8007000200a4051809109f2002c6288a1904b201ec21e8035006600841b58835059a00c43ce809903a6003c8e982f91e5a23cc151837f01f60544218400b8052009402380a309f2020406080910036012c026865d013a001c000809f0016005c7c88dd909fe02cc12288350396097417d83290019005e012804b010201340608b2d004a027c025857f00ad002e01480250096020402689a30eca03042bf809f001613a47c8400b817a26ca003c0070016028c0528a468017002c01280470cba012c01480c3002d002e012804b0052002a003c0250052011c025865d000e002e6928051017d001e04e8299052e001c05180a5054e009c68e909b0036014400540bd8a32191c3d3887910161dc423683751e0e0e74076409f817a01ac04080a5014603044d5804d005213e404f8a5d16c22d5c45f805309fe342a04fc9ab013e0154522409f81020134599408180520174035809f0406006a035cd0100d60204028804700e602fa061c04d017d03060288080817f07dc02e40bd804a012a05dc6150055002e0ff800b1b9d025600a895e809318540044013812a0122006c013001902560098094800b0994002406d80da001205cc1ef000902d606080048163004c0ea40af802604aa055c0f7000902a60a18004814f004c48d40a58026060a051c013034102861cb8004813f004c5f3409d80261f5a04dc1c1000902660098316812f004c27b409180262e4a044c4350009021e82e8004810b186c00240839b020012040c8ab000901fe31d800480f318e400240738ce60012038c637000901ae314800480d3004c46c40658026237a031c01311b501862cf800480a3168c002404f80260afa026c5a50009012e3208004808f18fc002404386120012020c1e5000900de02e878b0009008e002802300ba00dc315803f800a217430a8878807b00544ae4039802a2492011c0370c8e008c19480388077005444c403980260d3c12d4023800a006c18480370046005425488988047004c00283090c56096c32384a911461f3c45f803911fa169431d884b0cba195446482cf064206bc65e81950232008a01cc61503ea31fa01bc0370952001400d8309117900de02e80050f1600aa017c01304b500ae00a893e8037001400d880100d10096315800480370014009801b0c5225dc31f865d00563b940178919004900be03f82248057001400d88ab1ba6082c7c182091efe08d47c6401b803600bc0158dd2805f00bc0828f60805f006c3f8808880373e0c103820b1ba6006c7c58f7f183e3d82015c209207e3dfa014c819000900960098bb28033004c11280a9057e321a00ac013000a096c00c80251f920c2402e81eb002a039c634871b117e3ecc0fb888b10022ccc8c68b2c802b0014009825b1f9201740f581f7000a3f2402e8309111620044d189a510f60052012c019004a017413180130c2a096c073871d22c62402012c005003200944518905012623f40218615120a191c0fa8e54801307d4004402583f6001400c8043002604bc12d81e70c2a319401289ab1312191c02040258026185412d834b021e1c746358b328033004c002825b12fe009445e80e500321c8451a868f00c6098c30d8c8f147d0096009800504b63f24184805d03d60d2c3918c6903e628f44458a548033004c12d8019147a3cbc11c401992fe00640fa858911210066002801304b6039438e81e703f6169463d80c6802b004c12d8a45135600748714013a04a0012008c6d9119100366778eeb1575002601d8c7e800b05640028127002200240a7817704e602d400281270c2a0dc400840058c2a193416580050ca61c3c16d8011009a0182002c005026e00540854005801a00440098019000a084c107806f004900160068005024d009602e89c502d5006600680110026187a006c011004a0064015800d009a04340fa821503190096012810902fe1854008804d0f4e00bc3c2810d0126067c01b81a31caa174c13081f519b600a201bc615002201343d387b70b3a4464042402f8296054c0578140804b05fc012402980ba11cc09a402597a20662008c02902121924008813704b6042c0b58025007e053c086804f033e2f4472a83430afe07d429c805c805304243248137004a00fc0a7801102162f4405a87a8804b096c093817d0246) (ReplayFast.packedGroup 4 0x3459c8647012a0044002861500de002457e40038006004430a8001000a15fc0658b3300a611b41018036800700f400280110126000a006c0190022008400d800d1666191c00b912300fd003600a8023000e0094013803b00de1fd4243800c804f16f400380771132152c452809a804b001c0fd4023804627ec0088005042a0094008870d05b217941cd40258d1e323a011c0010afe191c8978010802f005c0004021802201540024011800a291400c80210022013c0008061009a22f445d8075005628fc26e81a301422e3a008c011147900860008011147a01342de8019117601dc015809b04aa011408b4011800215fc3098fb51481003e0288000800f01340004005935600042bf8aeb0195000600c8041004224140008021009e00140178b5f04020042000c647004200bc0038b5f0b7a003c8b1871d00361b6472a83471192023c1948651059a42d4000835100b202a4041812900f9003e0108900800f008445e800700ca059c0344007800e008c2df8025016e008445e8ca7025a319424c80671191001e020802116be22f40b088c9004e001c48a800f023d001e3238653232a001c02f4027916a059c45c40238042228c45e8023004e245447b8052804f191c45f88fc804b008401d40238036021a010c025010e098a00fc0730059)) (q (ReplayFast.packedGroup 2 0x184008800d0012018c48b800b002a23d400f806f119215b418a4015801a000c00080610012245c323801100920012005c00d122e191c00880010afe185445b800b09ba02aa004c0030022001403a80bf000201842bf800d012a13740508009009e27d408982150596369453e81a500d90026001800100c2) (q (ReplayFast.packedGroup 1 0x25426e8011007e11b4044400584c600340048019000e001432380f312210026006800716c20014008801d0f0a124a003c0070007006405f80030002) (ReplayFast.packedGroup 0 0x1800f0012003400280010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32102 : (runProg 6 (evenMask 217) (s32102,get4 s32102 0) p32102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h43 h44 h46 h54 h55 h56 h64 h80 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4170 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5291 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z6132 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z6892,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z182,Z4688,Z182,Z182⟩,⟨Z1105,Z5559,Z1105,Z1105⟩,⟨Z2069,Z6352,Z2069,Z2069⟩,⟨Z3320,Z7156,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4864 u42 42) u106 106) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1392 91),(R (R Z5715 u42 42) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2461 44),(R Z6544 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3528,(R (R Z7442 u24 24) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z612,(R (R Z5081 u84 84) u90 90),Z612,Z612⟩,⟨(R Z1738 u42 42),(R Z5972 u80 80),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u56 Z2667 56),(R Z6754 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3823,(R Z7746 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4288 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R Z5346 u90 90),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),Z6184,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6927,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z247,(R Z4755 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5598 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u43 Z2198 43) 44),Z6392,(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3373,(R Z7197 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R Z4908 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2535 121),Z6602,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7513 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z649,(R (R (R Z5150 u42 42) u84 84) u106 106),Z649,Z649⟩,⟨Z1788,Z6008,Z1788,Z1788⟩,⟨Z2695,Z6793,Z2695,Z2695⟩,⟨Z3866,Z7821,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z961 91),(R (R (R (R Z5378 u42 42) u90 90) u106 106) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1973,Z6238,Z1973,Z1973⟩,⟨(R Z3121 u108 108),Z7020,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z298,(R Z4793 u90 90),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),Z5641,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),(R Z6448 u55 55),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3422,(R (R Z7247 u24 24) u55 55),Z3422,Z3422⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4944 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1591 91),Z5817,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2607,(R Z6672 u55 55),Z2607,Z2607⟩,⟨Z3665,(R (R Z7587 u24 24) u55 55),Z3665,Z3665⟩⟩,⟨⟨Z705,(R Z5185 u84 84),Z705,Z705⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6830 u24 24),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3982⟩⟩,⟨⟨⟨Z88,(R (R Z4564 u42 42) u106 106),Z88,Z88⟩,⟨Z1047,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z6304 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R Z7070 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4838,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2396 u106 106),(R Z6504 u24 24),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3472,(R (R Z7297 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1689 65),(R Z5856 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6724,Z2647,Z2647⟩,⟨Z3756,(R (R Z7692 u24 24) u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z751 71),Z5245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1848,Z6102,Z1848,Z1848⟩,⟨(R u57 Z2941 57),Z6861,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z853 65),Z5296,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z6146,Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z6896,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4708 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1112,(R Z5565 u127 127),Z1112,Z1112⟩,⟨Z2078,(R Z6360 u24 24),Z2078,Z2078⟩,⟨Z3326,(R Z7171 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R Z4879 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1430 91),(R Z5734 u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,(R Z6558 u28 28),Z2488,Z2488⟩,⟨Z3564,(R Z7456 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z621,(R (R (R Z5105 u42 42) u84 84) u106 106),Z621,Z621⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R u56 Z2673 56),Z6759,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3829,(R Z7760 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4312 u90 90) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5353 u42 42) u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1952,Z6200,Z1952,Z1952⟩,⟨(R u121 Z3046 121),(R Z6939 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4768 u90 90),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5610 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z6404,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),(R Z4914 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R (R Z5772 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z6628 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R Z7521 u24 24) u55 55),Z3633,Z3633⟩⟩,⟨⟨Z653,(R (R (R Z5155 u42 42) u84 84) u106 106),Z653,Z653⟩,⟨(R Z1813 u107 107),Z6020,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6797,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3875,Z7840,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5393 u90 90) u117 117),Z980,Z980⟩,⟨Z1977,(R Z6252 u24 24),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4816 u42 42) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1235,(R (R Z5653 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3428,(R Z7255 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u91 Z522 91),Z4967,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5827 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2612,(R Z6688 u55 55),Z2612,Z2612⟩,⟨Z3677,(R Z7591 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1829 44),(R Z6060 u24 24),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6836 u24 24),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z5517 u117 117),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R (R Z6311 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3230,(R Z7077 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z330 71),Z4844,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1375 91),(R Z5692 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u43 Z2407 43),(R Z6512 u24 24),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z575,Z5034,Z575,Z575⟩,⟨(R u65 Z1698 65),(R Z5868 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6734,Z2655,Z2655⟩,⟨Z3776,(R Z7698 u24 24),Z3776,Z3776⟩⟩,⟨⟨Z771,(R Z5254 u117 117),Z771,Z771⟩,⟨Z1856,(R Z6110 u80 80),Z1856,Z1856⟩,⟨(R u57 Z2946 57),Z6875,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4232,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5303 u117 117),Z864,Z864⟩,⟨(R Z1921 u117 117),Z6162,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6906 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5582 u117 117),Z1121,Z1121⟩,⟨(R Z2082 u120 120),Z6370,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,(R Z7178 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),Z4889,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨(R Z2504 u80 80),(R (R Z6565 u28 28) u55 55),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3589,(R Z7469 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z631,(R Z5120 u84 84),Z631,Z631⟩,⟨(R Z1759 u106 106),(R Z5986 u24 24),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2679 56),Z6765,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3841,(R (R Z7767 u28 28) u55 55),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4382 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z5361 u90 90),Z924,Z924⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R u44 Z3079 44),(R Z6985 u24 24),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z290,(R (R Z4774 u42 42) u106 106),Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5615 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2259 44),(R Z6412 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3386,(R (R Z7238 u24 24) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z462 u42 42),Z4924,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1574 u27 27),(R (R Z5777 u42 42) u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2582 u54 54),Z6642,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3642,Z7550,Z3642,Z3642⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5172 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1817 u107 107),Z6030,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,(R Z6807 u24 24),Z2738,Z2738⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4486,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5399 u90 90) u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1990 7),Z6272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7054,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4826,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5661,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2346,Z6474,Z2346,Z2346⟩,⟨Z3445,Z7270,Z3445,Z3445⟩⟩,⟨⟨Z546,(R Z4987 u117 117),Z546,Z546⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5839 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2634 u55 55),(R Z6710 u55 55),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3692,(R (R Z7596 u28 28) u55 55),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z722 7),Z5223,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1833 44),Z6074,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R Z6842 u28 28),(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64)⟩,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5531 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2042 56),(R Z6324 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7096 u24 24),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4849 u42 42) u106 106),Z334,Z334⟩,⟨(R u91 Z1381 91),Z5700,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6526 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3509,(R (R Z7400 u24 24) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5053 u117 117) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1704 65),Z5926,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6740,Z2659,Z2659⟩,⟨Z3786,(R Z7713 u24 24),Z3786,Z3786⟩⟩,⟨⟨Z780,(R (R Z5269 u42 42) u106 106),Z780,Z780⟩,⟨(R Z1865 u108 108),Z6116,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2950 121),Z6884,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,(R (R Z5336 u90 90) u117 117),Z879,Z879⟩,⟨Z1925,(R Z6174 u80 80),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6918,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4741 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5588 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z6378,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R (R Z7191 u24 24) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R Z4899 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,(R (R Z5762 u42 42) u106 106),Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z641,(R Z5132 u84 84),Z641,Z641⟩,⟨(R Z1763 u106 106),Z5996,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2684 56),(R (R Z6783 u28 28) u80 80),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3860,Z7788,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,Z4396,Z35,Z35⟩,⟨(R Z942 u27 27),(R (R (R Z5374 u42 42) u90 90) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1968,Z6226,Z1968,Z1968⟩,⟨Z3115,Z7004,Z3115,Z3115⟩⟩,⟨⟨Z294,(R Z4783 u127 127),Z294,Z294⟩,⟨Z1210,(R Z5631 u127 127),Z1210,Z1210⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨Z3413,(R Z7242 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R Z487 u90 90),Z4931,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1582,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1582,Z1582⟩,⟨Z2596,(R Z6652 u55 55),Z2596,Z2596⟩,⟨Z3649,(R Z7568 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5177 u84 84) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1821,Z6038,Z1821,Z1821⟩,⟨(R Z2744 u54 54),(R Z6818 u24 24),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R (R Z5407 u90 90) u127 127),Z1034,Z1034⟩,⟨(R u71 Z2010 71),(R Z6292 u55 55),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3198 126),Z7061,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4832,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5666 u42 42) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),(R (R Z6494 u24 24) u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z7284,Z3456,Z3456⟩⟩,⟨⟨Z551,(R (R Z5013 u42 42) u106 106),Z551,Z551⟩,⟨Z1659,(R Z5848 u117 117),Z1659,Z1659⟩,⟨Z2643,Z6715,Z2643,Z2643⟩,⟨Z3733,(R Z7659 u55 55),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),Z5235,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨(R u57 Z2935 57),(R (R Z6847 u28 28) u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4670 u127 127),Z163,Z163⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5541 u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2057,(R Z6340 u80 80),Z2057,Z2057⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7126 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4860 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1388 91),(R (R Z5710 u42 42) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6532 u24 24) u55 55),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3521,(R (R Z7413 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5071 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1724,Z5958,Z1724,Z1724⟩,⟨Z2663,(R Z6747 u55 55),Z2663,Z2663⟩,⟨Z3805,(R (R Z7726 u24 24) u55 55),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5275 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u108 108),(R Z6126 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2954 121),Z6888,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4172 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5292,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z6136,Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6893,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z185,(R Z4690 u127 127),Z185,Z185⟩,⟨Z1106,Z5560,Z1106,Z1106⟩,⟨Z2071,Z6356,Z2071,Z2071⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4866 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1393 91),(R (R (R Z5716 u42 42) u106 106) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2463,(R Z6548 u28 28),Z2463,Z2463⟩,⟨Z3531,(R (R Z7446 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z615,(R (R Z5082 u84 84) u90 90),Z615,Z615⟩,⟨Z1739,Z5974,Z1739,Z1739⟩,⟨Z2670,Z6756,Z2670,Z2670⟩,⟨Z3826,(R Z7749 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4306 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5348 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6188,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z6932 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z267,(R (R (R Z4758 u42 42) u84 84) u106 106),Z267,Z267⟩,⟨(R u7 Z1146 7),Z5602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2207 43),Z6394,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3375,(R Z7200 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R Z4910 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u94 94),(R (R Z5768 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2541 121),Z6604,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7515 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z650,(R (R (R Z5151 u42 42) u84 84) u106 106),Z650,Z650⟩,⟨Z1792,Z6010,Z1792,Z1792⟩,⟨Z2700,Z6794,Z2700,Z2700⟩,⟨Z3868,Z7824,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4420 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5380 u42 42) u90 90) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z6240,Z1974,Z1974⟩,⟨(R Z3123 u108 108),(R Z7038 u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4795 u90 90) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R Z5648 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2320 u46 46),(R Z6450 u24 24),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,(R Z7250 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4945 u90 90),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1603 u127 127),(R Z5819 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2608,Z6680,Z2608,Z2608⟩,⟨Z3670,(R Z7588 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5192 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1826 44),Z6052,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6831 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4566 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5417 u90 90) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R (R Z6306 u24 24) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R (R Z7071 u24 24) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4839 u42 42) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1370 91),Z5680,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2401,(R Z6506 u24 24),Z2401,Z2401⟩,⟨Z3475,(R Z7298 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z5019 u42 42) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1692 65),(R (R Z5859 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6731,Z2649,Z2649⟩,⟨Z3763,(R (R Z7694 u24 24) u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z754 u80 80),Z5247,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1850,Z6104,Z1850,Z1850⟩,⟨(R u57 Z2942 57),Z6864,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4186 u84 84) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5297 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z6148,Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4714 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,(R Z5568 u117 117),Z1114,Z1114⟩,⟨(R Z2079 u120 120),(R Z6362 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3328,(R Z7172 u55 55),Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4882 u127 127),Z387,Z387⟩,⟨Z1439,Z5736,Z1439,Z1439⟩,⟨(R Z2501 u108 108),(R Z6559 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3566,(R Z7458 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z623,(R Z5107 u84 84),Z623,Z623⟩,⟨Z1751,Z5982,Z1751,Z1751⟩,⟨Z2675,Z6761,Z2675,Z2675⟩,⟨Z3830,(R Z7761 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4372,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z5355 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1954,Z6202,Z1954,Z1954⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6948 u24 24),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z287,Z4770,Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5611 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R u43 Z2250 43) 44),(R Z6406 u24 24),(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨Z3382,(R Z7227 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z436,(R Z4915 u84 84),Z436,Z436⟩,⟨Z1557,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1557,Z1557⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3635,(R Z7529 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z654,(R (R (R (R Z5156 u42 42) u84 84) u106 106) u127 127),Z654,Z654⟩,⟨Z1814,Z6022,Z1814,Z1814⟩,⟨(R Z2716 u84 84),Z6799,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3876,(R Z7842 u55 55),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5395 u90 90),Z986,Z986⟩,⟨(R u7 Z1981 7),(R Z6256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7048,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z5655,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3430,Z7258,Z3430,Z3430⟩⟩,⟨⟨(R u91 Z525 91),Z4968,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5833 u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6702,Z2613,Z2613⟩,⟨Z3689,(R Z7592 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),(R Z5201 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,(R Z6062 u28 28),Z1830,Z1830⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6837 u24 24),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4624,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z5521,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2024,(R (R Z6312 u28 28) u80 80),Z2024,Z2024⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7080 u80 80),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4845 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1376 91),Z5693,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u43 Z2413 43),(R Z6514 u24 24),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3503,Z7378,Z3503,Z3503⟩⟩,⟨⟨Z580,(R Z5035 u127 127),Z580,Z580⟩,⟨(R u65 Z1700 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6735,Z2656,Z2656⟩,⟨Z3778,(R Z7700 u24 24),Z3778,Z3778⟩⟩,⟨⟨Z774,(R Z5257 u127 127),Z774,Z774⟩,⟨Z1857,(R Z6111 u80 80),Z1857,Z1857⟩,⟨(R u57 Z2947 57),Z6876,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4236,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,(R (R Z5309 u117 117) u127 127),Z866,Z866⟩,⟨(R Z1922 u117 117),Z6164,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4733 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5583 u117 117) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6372,Z2083,Z2083⟩,⟨Z3351,Z7179,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z402 1),(R Z4890 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1464,(R Z5748 u117 117),Z1464,Z1464⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6566 u28 28) u55 55),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3591,(R Z7472 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z632,(R Z5121 u84 84),Z632,Z632⟩,⟨(R Z1760 u106 106),(R Z5988 u24 24),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,(R Z6769 u28 28),Z2681,Z2681⟩,⟨Z3854,(R (R Z7768 u28 28) u55 55),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4384 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R (R Z5362 u90 90) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1963,Z6216,Z1963,Z1963⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6987 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z291,Z4777,Z291,Z291⟩,⟨(R u71 Z1172 71),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2260 44),Z6416,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3388,(R Z7239 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4927 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1579 u27 27),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2585 u54 54),Z6644,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3644,Z7555,Z3644,Z3644⟩⟩,⟨⟨Z683,(R Z5173 u84 84),Z683,Z683⟩,⟨Z1818,Z6031,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u55 55),(R Z6808 u28 28),(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4490,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5401 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6276,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7055,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4827,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5662 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,Z6476,Z2347,Z2347⟩,⟨Z3446,Z7273,Z3446,Z3446⟩⟩,⟨⟨Z547,(R (R Z4992 u42 42) u106 106),Z547,Z547⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5843 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2635 u55 55),(R Z6712 u55 55),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3696,Z7613,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),Z5227,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,Z6076,Z1834,Z1834⟩,⟨(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R Z6843 u28 28),(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64)⟩,Z4026⟩⟩,⟨⟨⟨Z141,Z4656,Z141,Z141⟩,⟨Z1076,Z5534,Z1076,Z1076⟩,⟨(R u56 Z2044 56),(R Z6328 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4852,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1384 91),(R (R Z5704 u117 117) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2449 u107 107),(R Z6528 u24 24),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,(R Z7404 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5060 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1706,Z5934,Z1706,Z1706⟩,⟨Z2660,Z6741,Z2660,Z2660⟩,⟨Z3789,(R Z7715 u24 24),Z3789,Z3789⟩⟩,⟨⟨Z783,(R (R Z5270 u42 42) u106 106),Z783,Z783⟩,⟨(R Z1866 u108 108),Z6118,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2951 121),Z6885,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R Z5338 u90 90),Z882,Z882⟩,⟨Z1928,(R Z6176 u80 80),Z1928,Z1928⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4744,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z5593,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6380,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3357,(R (R Z7192 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4900 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R (R Z5763 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u57 Z2512 57),Z6584,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7500 u55 55),Z3614,Z3614⟩⟩,⟨⟨Z644,(R Z5136 u84 84),Z644,Z644⟩,⟨(R Z1764 u106 106),Z5998,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2685 56),(R Z6786 u80 80),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3861,Z7798,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4400,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5375 u42 42) u90 90) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1969,(R Z6232 u55 55),Z1969,Z1969⟩,⟨(R Z3118 u108 108),Z7009,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z295,(R Z4787 u90 90),Z295,Z295⟩,⟨Z1222,Z5632,Z1222,Z1222⟩,⟨Z2313,Z6430,Z2313,Z2313⟩,⟨Z3415,(R Z7243 u24 24),Z3415,Z3415⟩⟩,⟨⟨(R Z488 u106 106),(R Z4939 u90 90),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1584 91),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2599,Z6656,Z2599,Z2599⟩,⟨Z3651,(R (R Z7578 u24 24) u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5178 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6822,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4510 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z5408 u90 90) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R Z6294 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),(R Z7067 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5667 u42 42) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),(R (R Z6496 u24 24) u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z7292 u55 55),Z3469,Z3469⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z5014 u42 42) u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u1 Z1663 1),(R (R Z5849 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z6716 u80 80),Z2644,Z2644⟩,⟨Z3735,Z7668,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),Z5240,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1838 44),Z6092,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2936 57),Z6856,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4056⟩⟩,⟨⟨⟨Z164,(R Z4678 u117 117),Z164,Z164⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5544 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,(R Z6341 u80 80),Z2058,Z2058⟩,⟨Z3317,(R Z7135 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4861 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1389 91),(R (R Z5711 u42 42) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6536 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3522,(R Z7416 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z599,(R (R Z5072 u84 84) u127 127),Z599,Z599⟩,⟨(R Z1734 u42 42),Z5964,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2664,Z6748,Z2664,Z2664⟩,⟨Z3806,(R Z7730 u24 24),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),(R Z6127 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4152 u42 42) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4176 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5293,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6138,Z1888,Z1888⟩,⟨(R u121 Z2960 121),Z6894,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4692 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,Z5561,Z1108,Z1108⟩,⟨Z2074,(R Z6358 u24 24),Z2074,Z2074⟩,⟨Z3322,(R Z7162 u55 55),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1426 91),Z5727,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2472 44),(R Z6550 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3534,(R (R Z7451 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z618,(R (R Z5086 u84 84) u90 90),Z618,Z618⟩,⟨Z1741,Z5976,Z1741,Z1741⟩,⟨(R u56 Z2671 56),Z6757,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3827,(R Z7752 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4308 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5350 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6190 u24 24),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6934 u80 80),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z268,(R Z4761 u84 84),Z268,Z268⟩,⟨(R u71 Z1158 71),Z5603,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 (R u43 Z2247 43) 44),(R Z6398 u55 55),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨Z3376,(R Z7204 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4911 u42 42) u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u94 94),(R (R Z5769 u42 42) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2542 121),Z6612,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7516 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z651,(R (R (R Z5152 u42 42) u84 84) u106 106),Z651,Z651⟩,⟨Z1794,Z6012,Z1794,Z1794⟩,⟨Z2706,(R Z6795 u24 24),Z2706,Z2706⟩,⟨Z3873,Z7825,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4430 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R (R (R Z5381 u42 42) u90 90) u106 106) u127 127),Z973,Z973⟩,⟨Z1975,Z6244,Z1975,Z1975⟩,⟨Z3124,Z7039,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z306 7),Z4814,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5649 u117 117) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2334,(R Z6452 u24 24),Z2334,Z2334⟩,⟨Z3425,(R Z7251 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z493,(R Z4946 u90 90),Z493,Z493⟩,⟨Z1606,Z5821,Z1606,Z1606⟩,⟨Z2610,Z6682,Z2610,Z2610⟩,⟨Z3671,(R Z7589 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z710 7),(R Z5195 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1827 44),Z6056,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6832 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4582 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5509,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R (R Z6308 u24 24) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4841,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1372 91),(R Z5686 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u43 Z2402 43),(R Z6508 u24 24),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3495,(R Z7300 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u44 Z564 44),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1694 65),(R Z5862 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6732,Z2651,Z2651⟩,⟨Z3769,(R (R Z7695 u24 24) u28 28),Z3769,Z3769⟩⟩,⟨⟨Z769,(R (R Z5248 u42 42) u106 106),Z769,Z769⟩,⟨Z1851,Z6107,Z1851,Z1851⟩,⟨(R u57 Z2944 57),Z6866,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4188 u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6152,Z1919,Z1919⟩,⟨(R u121 Z2964 121),Z6899,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4716 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1115,Z5570,Z1115,Z1115⟩,⟨(R Z2080 u120 120),(R Z6364 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3333,(R Z7173 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R Z4885 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5737 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6560 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3568,(R Z7461 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z625,(R Z5113 u84 84),Z625,Z625⟩,⟨Z1754,Z5984,Z1754,Z1754⟩,⟨(R u56 Z2677 56),Z6762,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3833,(R (R Z7762 u28 28) u55 55),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5358 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6957,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z288,Z4771,Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5612 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R Z6408 u24 24),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨Z3384,Z7231,Z3384,Z3384⟩⟩,⟨⟨Z440,(R Z4916 u84 84),Z440,Z440⟩,⟨Z1568,(R (R Z5774 u42 42) u106 106),Z1568,Z1568⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3637,(R (R Z7530 u28 28) u55 55),Z3637,Z3637⟩⟩,⟨⟨Z657,(R Z5165 u84 84),Z657,Z657⟩,⟨(R Z1815 u107 107),Z6024,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6805 u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4473 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z5396 u90 90) u127 127),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u7 Z1984 7),Z6260,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7051,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4819,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5658,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2344,Z6468,Z2344,Z2344⟩,⟨Z3441,Z7260,Z3441,Z3441⟩⟩,⟨⟨(R u91 Z531 91),Z4971,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1637,(R (R Z5834 u117 117) u127 127),Z1637,Z1637⟩,⟨Z2623,(R Z6705 u55 55),Z2623,Z2623⟩,⟨Z3690,(R Z7594 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z719 7),(R Z5206 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z6064 u28 28),Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6838 u24 24) u55 55),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5522 u42 42) u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2030,(R Z6316 u80 80),Z2030,Z2030⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7084 u24 24),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4847,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1377 91),Z5696,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2429,(R Z6516 u24 24),Z2429,Z2429⟩,⟨Z3505,Z7381,Z3505,Z3505⟩⟩,⟨⟨Z586,(R Z5038 u117 117),Z586,Z586⟩,⟨(R u65 Z1701 65),Z5890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R Z6737 u24 24),Z2657,Z2657⟩,⟨Z3780,(R Z7703 u24 24),Z3780,Z3780⟩⟩,⟨⟨Z777,(R (R Z5258 u42 42) u106 106),Z777,Z777⟩,⟨Z1860,(R Z6112 u80 80),Z1860,Z1860⟩,⟨(R u57 Z2948 57),(R Z6882 u55 55),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4260 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R Z5312 u127 127),Z875,Z875⟩,⟨(R Z1923 u117 117),(R Z6168 u55 55),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6910,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4734,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5586 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6374,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3352,Z7181,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z404 1),(R Z4893 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1470 u30 30),(R Z5752 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6568 u28 28) u55 55),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3610,(R Z7481 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z635,(R Z5125 u84 84),Z635,Z635⟩,⟨Z1761,(R Z5990 u28 28),Z1761,Z1761⟩,⟨Z2682,(R Z6779 u80 80),Z2682,Z2682⟩,⟨Z3858,Z7780,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R (R Z5363 u42 42) u90 90) u106 106),Z940,Z940⟩,⟨Z1965,Z6222,Z1965,Z1965⟩,⟨Z3102,(R Z6990 u24 24),Z3102,Z3102⟩⟩,⟨⟨Z292,Z4778,Z292,Z292⟩,⟨(R u71 Z1174 71),Z5625,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 (R Z2268 u42 42) 44),Z6420,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3390,(R Z7240 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z467,Z4929,Z467,Z467⟩,⟨(R u91 Z1580 91),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2586 u54 54),Z6646,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3645,Z7559,Z3645,Z3645⟩⟩,⟨⟨Z696,(R (R Z5174 u84 84) u117 117),Z696,Z696⟩,⟨Z1819,Z6032,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u55 55),Z6809,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z5402 u90 90) u127 127),Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z6284,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),Z7056,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4828 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R Z5664 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z6484,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,Z7278,Z3447,Z3447⟩⟩,⟨⟨Z548,(R Z5001 u127 127),Z548,Z548⟩,⟨(R (R Z1656 u80 80) u94 94),Z5845,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2640,Z6713,Z2640,Z2640⟩,⟨Z3726,(R Z7632 u55 55),Z3726,Z3726⟩⟩,⟨⟨(R u7 Z725 7),(R Z5231 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1835 44),Z6080,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6845 u28 28),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨Z161,(R Z4658 u117 117),Z161,Z161⟩,⟨Z1082,(R Z5538 u117 117),Z1082,Z1082⟩,⟨(R u56 Z2047 56),(R Z6332 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R Z7107 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1386 91),(R Z5707 u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6529 u24 24) u55 55),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3517,(R Z7409 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5063 u42 42) u84 84) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1712,(R Z5950 u55 55),Z1712,Z1712⟩,⟨Z2661,Z6743,Z2661,Z2661⟩,⟨Z3801,(R Z7716 u24 24),Z3801,Z3801⟩⟩,⟨⟨Z811,(R (R Z5272 u42 42) u106 106),Z811,Z811⟩,⟨Z1867,Z6122,Z1867,Z1867⟩,⟨(R u121 Z2952 121),(R Z6886 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4276 u42 42) u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5340 u90 90),Z887,Z887⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R Z6922 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4751 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5594 u117 117),Z1129,Z1129⟩,⟨(R u44 (R u43 Z2194 43) 44),Z6382,(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨Z3359,(R Z7193 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R Z4904 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7501 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z646,(R Z5146 u84 84),Z646,Z646⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨Z2686,(R Z6788 u80 80),Z2686,Z2686⟩,⟨Z3862,Z7800,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4404,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z954 91),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1971,(R Z6234 u80 80),Z1971,Z1971⟩,⟨Z3119,Z7017,Z3119,Z3119⟩⟩,⟨⟨Z296,(R (R (R Z4789 u42 42) u90 90) u106 106),Z296,Z296⟩,⟨(R Z1229 u84 84),(R Z5634 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u46 46),Z6432,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3417,(R Z7245 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4940 u90 90),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2602,Z6664,Z2602,Z2602⟩,⟨Z3661,(R Z7581 u24 24),Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),(R Z5181 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u44 Z1823 44),(R Z6042 u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u126 Z2816 126),(R Z6828 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5411 u90 90) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z6296 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3201 126),(R Z7068 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4834 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5668 u42 42) u106 106) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6500 u24 24),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R Z7293 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z5015 u42 42) u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1666 1),(R Z5852 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6718,Z2645,Z2645⟩,⟨Z3738,Z7671,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z748 71),Z5241,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1845,Z6094,Z1845,Z1845⟩,⟨(R u57 Z2939 57),Z6858,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z166,(R Z4680 u117 117),Z166,Z166⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5546 u42 42) u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2061,(R Z6342 u80 80),Z2061,Z2061⟩,⟨Z3318,Z7145,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4862 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1390 91),(R (R Z5712 u42 42) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩,⟨Z3524,(R Z7427 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z606,(R (R Z5075 u84 84) u90 90),Z606,Z606⟩,⟨Z1735,Z5968,Z1735,Z1735⟩,⟨Z2665,(R Z6749 u80 80),Z2665,Z2665⟩,⟨Z3808,(R (R Z7732 u24 24) u55 55),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z840 65),(R Z5288 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6128 u24 24),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6890 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5294 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z6144,Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z189,Z4704,Z189,Z189⟩,⟨Z1109,(R Z5562 u117 117),Z1109,Z1109⟩,⟨(R Z2077 u120 120),(R Z6359 u24 24),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3324,(R Z7166 u55 55),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z367 71),Z4876,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1427 91),(R Z5731 u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2482,(R Z6552 u28 28),Z2482,Z2482⟩,⟨Z3563,(R Z7454 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z620,(R (R (R Z5087 u84 84) u90 90) u127 127),Z620,Z620⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨(R u56 Z2672 56),Z6758,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3828,(R (R Z7753 u28 28) u55 55),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4310 u90 90) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5352 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,(R Z6192 u24 24),Z1951,Z1951⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z6936 u28 28) u80 80),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z269,(R Z4762 u84 84),Z269,Z269⟩,⟨(R u71 Z1161 71),Z5606,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 (R u43 Z2248 43) 44),(R Z6400 u55 55),(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨Z3378,Z7213,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z430 65),(R Z4913 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R (R (R Z5770 u42 42) u106 106) u117 117),Z1499,Z1499⟩,⟨(R u121 Z2547 121),Z6622,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7520 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z652,(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),Z652,Z652⟩,⟨Z1797,Z6018,Z1797,Z1797⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6796 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3874,(R Z7826 u55 55),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4432 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R Z5391 u90 90),Z974,Z974⟩,⟨Z1976,Z6248,Z1976,Z1976⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7042 u24 24),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4815,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5652 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,(R Z6456 u28 28),Z2336,Z2336⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4948 u90 90) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5822 u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6684,Z2611,Z2611⟩,⟨Z3675,(R Z7590 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z713 7),(R Z5196 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,(R Z6058 u24 24),Z1828,Z1828⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6834 u24 24),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4584 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5513,Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R (R Z6310 u28 28) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7075 u80 80),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4842,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1373 91),Z5691,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2404,(R Z6510 u24 24),Z2404,Z2404⟩,⟨Z3498,(R Z7309 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z574,(R Z5032 u117 117),Z574,Z574⟩,⟨(R u65 Z1695 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R Z6733 u80 80),Z2652,Z2652⟩,⟨Z3775,(R (R (R Z7696 u24 24) u28 28) u55 55),Z3775,Z3775⟩⟩,⟨⟨Z770,Z5253,Z770,Z770⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨(R u57 Z2945 57),(R Z6868 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4206,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z5302 u127 127),Z859,Z859⟩,⟨(R Z1920 u117 117),Z6160,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2965,(R Z6900 u55 55),Z2965,Z2965⟩⟩,⟨⟨Z194,(R (R Z4718 u117 117) u127 127),Z194,Z194⟩,⟨Z1118,Z5575,Z1118,Z1118⟩,⟨(R Z2081 u120 120),Z6368,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3335,(R Z7177 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4888 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6562 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3570,(R Z7466 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z628,(R (R (R Z5117 u42 42) u84 84) u106 106),Z628,Z628⟩,⟨Z1757,(R Z5985 u24 24),Z1757,Z1757⟩,⟨(R u56 Z2678 56),(R Z6764 u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3835,(R Z7766 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4376,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5359 u90 90) u117 117),Z917,Z917⟩,⟨Z1961,Z6208,Z1961,Z1961⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z289,Z4772,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 (R u43 Z2252 43) 44),(R Z6410 u28 28),(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨Z3385,Z7233,Z3385,Z3385⟩⟩,⟨⟨Z452,(R Z4921 u90 90),Z452,Z452⟩,⟨Z1569,(R (R (R Z5775 u42 42) u106 106) u117 117),Z1569,Z1569⟩,⟨(R Z2581 u54 54),Z6636,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3641,Z7547,Z3641,Z3641⟩⟩,⟨⟨Z663,(R Z5166 u84 84),Z663,Z663⟩,⟨(R Z1816 u107 107),(R Z6028 u55 55),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6806,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4474 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z993 u24 24),(R Z5397 u90 90),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u7 Z1986 7),Z6268,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7053 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4822 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5659 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3443,Z7265,Z3443,Z3443⟩⟩,⟨⟨(R Z541 u107 107),(R Z4975 u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1650,(R Z5837 u127 127),Z1650,Z1650⟩,⟨Z2629,(R Z6708 u55 55),Z2629,Z2629⟩,⟨Z3691,(R Z7595 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5207 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1832 44),Z6068,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R Z6841 u28 28),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩,(R (R Z4012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5528 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2041,(R Z6322 u80 80),Z2041,Z2041⟩,⟨(R Z3234 u64 64),Z7093,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4848 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1379 91),(R Z5698 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2431,(R Z6524 u24 24),Z2431,Z2431⟩,⟨Z3508,Z7383,Z3508,Z3508⟩⟩,⟨⟨(R Z593 u80 80),(R Z5043 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5910 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6738 u28 28),Z2658,Z2658⟩,⟨Z3783,(R Z7705 u24 24),Z3783,Z3783⟩⟩,⟨⟨Z779,Z5266,Z779,Z779⟩,⟨Z1863,Z6114,Z1863,Z1863⟩,⟨(R u121 Z2949 121),(R Z6883 u55 55),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4264 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z5328 u90 90),Z877,Z877⟩,⟨Z1924,Z6172,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6912,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4735 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),Z5587,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z6376,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7183,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z405 1),(R Z4897 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1472 u30 30),(R (R Z5761 u42 42) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,⟨Z3611,(R Z7490 u24 24),Z3611,Z3611⟩⟩,⟨⟨Z637,(R (R (R Z5128 u42 42) u84 84) u106 106),Z637,Z637⟩,⟨(R Z1762 u106 106),(R Z5992 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2683 56),(R (R Z6782 u24 24) u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3859,Z7782,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R Z5371 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1966,Z6224,Z1966,Z1966⟩,⟨Z3106,(R Z6999 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z293,Z4779,Z293,Z293⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨Z3412,(R Z7241 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z477,Z4930,Z477,Z477⟩,⟨Z1581,(R (R Z5781 u42 42) u106 106),Z1581,Z1581⟩,⟨Z2590,Z6648,Z2590,Z2590⟩,⟨Z3647,(R Z7566 u55 55),Z3647,Z3647⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5176 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u44 Z1820 44),Z6036,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z6817 u55 55),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4498 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5406 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6288,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),(R Z7058 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,(R (R Z5665 u42 42) u106 106),Z1296,Z1296⟩,⟨(R u126 Z2382 126),(R Z6492 u55 55),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,Z7280,Z3449,Z3449⟩⟩,⟨⟨(R u44 Z550 44),Z5005,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5846 u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2642,Z6714,Z2642,Z2642⟩,⟨Z3729,(R Z7641 u24 24),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z742 71),Z5233,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1836 44),Z6082,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2933 57),(R Z6846 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4042⟩⟩,⟨⟨⟨Z162,Z4666,Z162,Z162⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5540,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2052,(R Z6338 u80 80),Z2052,Z2052⟩,⟨(R u126 Z3306 126),(R Z7121 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4858 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1387 91),(R (R Z5709 u42 42) u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2451 u127 127),(R (R Z6530 u24 24) u55 55),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,(R (R Z7412 u24 24) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5066 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1713,Z5956,Z1713,Z1713⟩,⟨Z2662,Z6746,Z2662,Z2662⟩,⟨Z3803,(R (R Z7717 u24 24) u55 55),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u108 108),Z6124,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2953 121),Z6887,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4286 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z5342 u42 42) u90 90) u106 106),Z897,Z897⟩,⟨Z1937,Z6180,Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4752 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5597 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 (R u43 Z2196 43) 44),Z6390,(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨Z3372,(R Z7195 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4905 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u94 94),(R (R Z5766 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2530,(R Z6600 u55 55),Z2530,Z2530⟩,⟨Z3616,(R (R Z7512 u24 24) u28 28),Z3616,Z3616⟩⟩,⟨⟨Z647,(R (R (R Z5149 u42 42) u84 84) u106 106),Z647,Z647⟩,⟨(R u43 Z1773 43),Z6004,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2694,(R Z6791 u80 80),Z2694,Z2694⟩,⟨Z3864,Z7810,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4408 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1972,(R Z6236 u80 80),Z1972,Z1972⟩,⟨(R Z3120 u108 108),Z7019,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z297,(R Z4792 u90 90),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5637 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),Z6440,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3420,(R Z7246 u24 24),Z3420,Z3420⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4942 u42 42) u90 90) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1590 91),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2605,Z6666,Z2605,Z2605⟩,⟨Z3663,(R Z7586 u24 24),Z3663,Z3663⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5182 u84 84) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1824,(R Z6044 u80 80),Z1824,Z1824⟩,⟨(R u126 Z2818 126),(R (R Z6829 u24 24) u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4562 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R (R Z5413 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6300 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),(R Z7069 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4837 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5670 u42 42) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2394 126),(R Z6502 u24 24),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z7295 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z557,(R (R Z5016 u42 42) u106 106),Z557,Z557⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z6720 u24 24),Z2646,Z2646⟩,⟨Z3739,Z7673,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z749 71),(R Z5243 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1847,(R Z6100 u55 55),Z1847,Z1847⟩,⟨(R u57 Z2940 57),Z6860,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨Z178,Z4686,Z178,Z178⟩,⟨Z1103,(R (R Z5549 u42 42) u106 106),Z1103,Z1103⟩,⟨Z2067,(R (R Z6348 u55 55) u80 80),Z2067,Z2067⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4863 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1391 91),(R (R (R Z5713 u42 42) u106 106) u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2459 44),(R Z6542 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3527,(R (R Z7437 u24 24) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z609,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z609,Z609⟩,⟨(R Z1736 u42 42),(R Z5970 u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,(R Z6753 u24 24),Z2666,Z2666⟩,⟨Z3809,(R Z7743 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z843 65),Z5290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z6130 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4166 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32102 ok32102)
