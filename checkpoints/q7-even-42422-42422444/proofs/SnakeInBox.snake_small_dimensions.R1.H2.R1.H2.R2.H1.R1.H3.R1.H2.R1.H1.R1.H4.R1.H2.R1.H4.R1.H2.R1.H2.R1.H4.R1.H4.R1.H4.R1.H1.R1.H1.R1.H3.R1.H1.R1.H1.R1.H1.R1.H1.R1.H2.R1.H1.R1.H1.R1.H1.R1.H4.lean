import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116994971498381370) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 9150593965840568942644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 972852292208951304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856913489) (lf 828759099599880230) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221195) (lf 109962706092076) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1116998268758081600) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 7453277316283856453644) (lf 13893198023) (lf 13893198023)) (node (lf 15973728446) (lf 118759604551760) (lf 15973728446) (lf 15973728446))) (node (node (lf 9731940489) (lf 116561923440716) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 9150621013826612281444) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930389) (lf 891794095449096212) (lf 136904298930389) (lf 136904298930389)) (lf 3309873)) (node (node (lf 87971467526284) (lf 94565113970732) (lf 87971467526284) (lf 87971467526284)) (node (lf 96111964126363120197550110) (lf 909801896485797896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906676963) (lf 6125057710773940551712) (lf 15906676963) (lf 15906676963)) (lf 16107266160))) (node (node (node (lf 1204359) (lf 1117002668079775816) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 954873077803057206) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 666609716033650700) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 8191264187117543702566) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 119858847760436) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 1080973869248757832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843385361) (lf 5903633724897170210836) (lf 62127843385361) (lf 62127843385361)) (node (lf 3293449) (lf 8781560015069509140550) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 125358956118106) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 1103492971191943216) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826911) (lf 828753600967917590) (lf 1826911) (lf 1826911)) (lf 3293521)) (node (node (lf 10805829783) (lf 8486511174787770613804) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 8191093033839028895752) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 792721500716531744) (lf 135805189808295) (lf 135805189808295)) (lf 1080949681804935196))) (node (node (node (lf 2483200005) (lf 1117015860944044039) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 1008926169741606966) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 909804095509053452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 7453376411968333201450) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 16107044918) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 9150666036628746534988) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 6125039689778361270292) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 117110136348821) (lf 16643981418) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 630578719991365640) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690018337) (lf 82470352060438) (lf 53332690018337) (lf 53332690018337)) (lf 3219847)) (node (node (lf 106113677893777) (lf 7379562419573154644020) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 7305676339897124077576) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605860044900) (lf 1071944679627227168) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 98965375074356))) (node (node (node (lf 1122439) (lf 98966515908636) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 9150539925943575281722) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480331) (lf 7969732107153134878732) (lf 15906480331) (lf 15906480331)) (node (lf 8121139304) (lf 8191264192615101841456) (lf 8121139304) (lf 8121139304))) (node (node (lf 1695879) (lf 119859653066816) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 8412724223781565628506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973270551) (lf 7453232284685629177876) (lf 5973270551) (lf 5973270551)) (lf 3227941)) (node (node (lf 32437673615379) (lf 8855392004271011168284) (lf 32437673615379) (lf 32437673615379)) (node (lf 34088820293658) (lf 6124994647185017716744) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778806339) (lf 792726996127137818) (lf 6778806339) (lf 6778806339)) (lf 13422878792)) (node (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 15369609349) (lf 999900281473581064) (lf 15369609349) (lf 15369609349)) (node (lf 62129856929895) (lf 792723701350400036) (lf 62129856929895) (lf 62129856929895)) (lf 119856096297014)))) (node (node (node (node (lf 548869) (lf 981890281211904064) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1116991671688314932) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 999873891047030792) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129789796432) (lf 909828290939273254) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1400971) (lf 123156845821996) (lf 1400971) (lf 1400971)) (node (lf 24741830492172) (lf 981894677043822664) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714439) (lf 972878683977744396) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 122058139566174) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 126457528238156) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1117019159479009382) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 909808495569223700) (lf 136354476007636) (lf 136354476007636)) (lf 3277119)) (node (node (lf 87971467526284) (lf 9150449846254446313516) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953575583) (lf 6125039683181291503624) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 738678306798600224) (lf 1892455) (lf 1892455)) (lf 774704907143184412))) (node (node (node (lf 1335435) (lf 112159515033676) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1080973869248479286) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 8781316788803793485836) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 828759099868315690) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112710479093893) (lf 12080463924) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 954875278302806092) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 675621314945531924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244301) (lf 972886378143219782) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509587) (lf 125359358771296) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557179412) (lf 134703731245130) (lf 3557179412) (lf 3557179412)) (node (lf 6376087631) (lf 7453277321781414592534) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 14966579351) (lf 8486529189186280128556) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 6494001586253917896712) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108012517094375590) (lf 101165808025632) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 864785695783780396))) (node (node (node (lf 1122437) (lf 125351439925259) (lf 1122437) (lf 1122437)) (node (lf 828759099600830600) (lf 1026943867054456886) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 6125039685380314759180) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 8191264189316566958122) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 112162668904506) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150566961834990714964) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 7305631310497920057364) (lf 48933972369429) (lf 48933972369429)) (lf 3162395)) (node (node (lf 954862087519248530) (lf 7379472334386467536924) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65425170161687) (lf 666607513386516488) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332622901280) (lf 855771894291628058) (lf 53332622901280) (lf 53332622901280)) (lf 10470088732)) (node (node (lf 864779649745649808) (lf 8412580087702768582708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369576643) (lf 765686710423339016) (lf 15369576643) (lf 15369576643)) (node (lf 60480320979018) (lf 747687703466000420) (lf 60480320979018) (lf 60480320979018)) (lf 981883684142137396))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8265042170506912530496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756131049612) (lf 7453232280287582666764) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905708437688) (lf 891817192172601406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7600842271574581133446) (lf 12885770304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 9150612001129799385178) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 7453250299084138692628) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752216242) (lf 7305586267904576503816) (lf 12752216242) (lf 12752216242)) (node (lf 7181459491) (lf 101166881308698) (lf 7181459491) (lf 7181459491)) (lf 14228185172)) (node (node (lf 12013854883) (lf 8043735278220454035508) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649868420) (lf 7453340364479616499720) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 110620845065368920025317422) (lf 7453376408669798318116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9329000502)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 918839882200645686) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278150) (lf 6051198665889813790732) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192107185) (lf 101166210678822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 24740957888517) (lf 131952938975276) (lf 24740957888517) (lf 24740957888517)) (node (lf 95119232770189) (lf 9150593976835685220424) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 891789699013197836) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260675) (lf 891817186803892286) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 119860995244116) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1103492968507588616) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 999880488116797460) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 4228128799) (lf 900814490588217388) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 720650714149552136) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 7453232291282698944544) (lf 61029808136231) (lf 61029808136231)) (lf 864776899690758172))) (node (node (node (lf 1597603) (lf 1008922871206674439) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1117004865827602486) (lf 127005338427555) (lf 127005338427555)) (node (lf 119310502125705) (lf 7453160222693544607756) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007219) (lf 7969786166841337839658) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 13422362678) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 8486511192379956658252) (lf 3154468903) (lf 3154468903)) (node (lf 696403) (lf 101165002080276) (lf 696403) (lf 696403)) (node (lf 3162383) (lf 111057654382666) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122309) (lf 136354475212896) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973740181) (lf 5903588682303826657288) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025195679) (lf 7453340372176197894166) (lf 123710025195679) (lf 123710025195679)) (lf 3342697)) (node (node (lf 53330676293649) (lf 954862082686631988) (lf 53330676293649) (lf 53330676293649)) (node (lf 441397848425676867) (lf 7453232278088559411208) (lf 441397848425676867) (lf 441397848425676867)) (node (lf 57731273498697) (lf 891800694129475616) (lf 57731273498697) (lf 57731273498697)) (lf 981879286095626284))) (node (node (node (lf 11074183301) (lf 1117018059967332363) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275464) (lf 1117015860944044086) (lf 101166882275464) (lf 101166882275464)) (node (lf 981897982156300426) (lf 7453205258689818394636) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974951) (lf 909828291610361904) (lf 974951) (lf 974951))) (node (node (lf 1302673) (lf 125356808634426) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8855446078252865290324) (lf 1450033) (lf 1450033)) (node (lf 14564368595) (lf 8781370836397368541204) (lf 14564368595) (lf 14564368595)) (lf 3293467)) (node (node (lf 1237015) (lf 900805692213346332) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 828743704423596040) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101313240) (lf 972865486348091418) (lf 15101313240) (lf 15101313240)) (lf 12080701492)) (node (node (lf 1008911880453079184) (lf 8043681235024925491252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295867593) (lf 7453277314084833198088) (lf 14295867593) (lf 14295867593)) (node (lf 16175177957) (lf 7453250307880231714852) (lf 16175177957) (lf 16175177957)) (lf 1035926879670681652))) (node (node (node (lf 1188989884648439812) (lf 126454307012636) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6862972516324592599178) (lf 8265096213702441074752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 7305676342096147333132) (lf 6376005711) (lf 6376005711)) (node (lf 1999084) (lf 909835988728627270) (lf 1999084) (lf 1999084))) (node (node (lf 3288473613) (lf 116561655005256) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 8486529217773582450784) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288969) (lf 7453277320681902964756) (lf 6510288969) (lf 6510288969)) (lf 3195179)) (node (node (lf 18143888236565) (lf 8264952087519248678956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 720650709317664776) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 909831583300042778) (lf 15504007363) (lf 15504007363)) (lf 15033524320)) (node (node (lf 8338730055520019054755) (lf 9150539922645040398388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 7969885227341442498568) (lf 1630279) (lf 1630279)) (node (lf 132507192058063) (lf 8191264186018032074788) (lf 132507192058063) (lf 132507192058063)) (lf 900822189384204346)))) (node (node (node (node (lf 1204357) (lf 1008916276754251848) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 105560230330422) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 828743704692031500) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175186096) (lf 891803991053746214) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000833945388945089052676) (lf 105565196386356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 9150611991234194735176) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 909804097522712588) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 909835981749305414) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 14227947604) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 134703730999322) (lf 12148170915) (lf 12148170915)) (node (lf 14899962066) (lf 909809593067192342) (lf 14899962066) (lf 14899962066)) (lf 3342667)) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 6375596059) (lf 6375596059)) (node (lf 35738289045536) (lf 7010501413119470108680) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 7453250305681208459296) (lf 127008828350631) (lf 127008828350631)) (lf 981870490002604060))) (node (node (node (lf 1409359877) (lf 116557561544788) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 1035944469373550646) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 792710503452590092) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 101166478917674) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 15033172022) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 9150611993433217990732) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 81369229377556) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 8781623067663315697738) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 136354743648356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319124) (lf 6493884492663606050824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070879) (lf 909809593470238742) (lf 14967070879) (lf 14967070879)) (lf 3309935)) (node (node (lf 10625756967207516225552) (lf 1080962874132054068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1859779) (lf 8781397851398063046664) (lf 1859779) (lf 1859779)) (node (lf 66528037642341) (lf 909815092638990368) (lf 66528037642341) (lf 66528037642341)) (lf 94565113888779))) (node (node (node (lf 73735) (lf 131950724382826) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 131948912394294) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 828752500785184780) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 7453376415266868084784) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 136351925076026) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 9150621005030519259220) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109332) (lf 7453223277486374420500) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244321)) (node (node (lf 10134634630) (lf 1080949679992520732) (lf 10134634630) (lf 10134634630)) (node (lf 1531963) (lf 666607517010395144) (lf 1531963) (lf 1531963)) (node (lf 15101264032) (lf 909817289648668698) (lf 15101264032) (lf 15101264032)) (lf 1138742)) (node (node (lf 2885984291) (lf 8855337974269622157364) (lf 2885984291) (lf 2885984291)) (node (lf 14295834757) (lf 8781442887394336833544) (lf 14295834757) (lf 14295834757)) (node (lf 15906676909) (lf 7010555471708161441828) (lf 15906676909) (lf 15906676909)) (lf 105562444922934))) (node (node (node (lf 13490069641) (lf 98967589650476) (lf 13490069641) (lf 13490069641)) (node (lf 837765199679471754) (lf 9150593972437638709312) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731147) (lf 8781415867995595816972) (lf 7449731147) (lf 7449731147)) (node (lf 16040845503) (lf 111063023091786) (lf 16040845503) (lf 16040845503))) (node (node (lf 5435957257) (lf 126457259802696) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 1117015860944126048) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 101165002522644) (lf 66526963769429) (lf 66526963769429)) (lf 3326251)) (node (node (lf 17594132414476) (lf 864785690750533676) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356211759) (lf 792708304429334536) (lf 35738356211759) (lf 35738356211759)) (node (lf 6980149346) (lf 972888576092618778) (lf 6980149346) (lf 6980149346)) (lf 15435874315)) (node (node (lf 29140078338053) (lf 9150566944242804670516) (lf 29140078338053) (lf 29140078338053)) (node (lf 6912811079) (lf 909801896888844296) (lf 6912811079) (lf 6912811079)) (node (lf 16040911055) (lf 972867686445547556) (lf 16040911055) (lf 16040911055)) (lf 1026922976333217803))))) (node (node (node (node (node (lf 90117) (lf 900825487919087680) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 9150611980239078457396) (lf 11611185315) (lf 11611185315)) (node (lf 113812943986883) (lf 999873890375827464) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856913457) (lf 7453277330577507614758) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352267) (lf 112161729380396) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150666030031676768320) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7969786150348663422988) (lf 14966972619) (lf 14966972619)) (node (lf 135255903944894) (lf 12348883024) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10805715085) (lf 119860458373196) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 1080989262411546724) (lf 16174686353) (lf 16174686353)) (node (lf 136903762026697) (lf 891794097059708948) (lf 136903762026697) (lf 136903762026697)) (lf 3326257)) (node (node (lf 10738704532) (lf 1116987273641377836) (lf 10738704532) (lf 10738704532)) (node (lf 11732417495893935505438) (lf 74772159610888) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789605) (lf 7305649331493499338784) (lf 15369789605) (lf 15369789605)) (lf 16644104312))) (node (node (node (lf 1335431) (lf 954875280517398604) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 1026930672914726966) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 7969660049559096819724) (lf 57730333810761) (lf 57730333810761)) (node (lf 811091) (lf 909818391173873702) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1117002666804592712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487368) (lf 6272568606372032331796) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3326217) (lf 972886377069412422) (lf 3326217) (lf 3326217))) (node (node (lf 945853788350218387) (lf 14630600794) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1482805) (lf 134703731900490) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 7453232285785140805654) (lf 6510338139) (lf 6510338139)) (lf 3342673)) (node (node (lf 12819112095) (lf 1008900881645305900) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 738665112659066888) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 792721502327144480) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116978478823964700))) (node (node (node (lf 9463472261) (lf 1117015861950873696) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 119853881704502) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 76971182866444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 891806191687614506) (lf 2007269) (lf 2007269))) (node (node (lf 385031) (lf 16643981366) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8265123246295321624660) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 6272613642368306118676) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 117110136283269) (lf 136355548954736) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680279) (lf 8190984947447971807240) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332689952801) (lf 972859989864153110) (lf 53332689952801) (lf 53332689952801)) (lf 1105931)) (node (node (lf 123705863938193) (lf 7822284277342989189172) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 7453250292487068925960) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044872) (lf 828753601907441700) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 864790093830291508))) (node (node (node (lf 1237127) (lf 10469425180) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 8412724206189379584058) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 738667311682322444) (lf 13758980237) (lf 13758980237)) (node (lf 8121139288) (lf 909823888732012592) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 8486511200076538052698) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375923735) (lf 6494019607249497178132) (lf 6375923735) (lf 6375923735)) (lf 3162407)) (node (node (lf 50031738740763) (lf 8412724189696705167388) (lf 50031738740763) (lf 50031738740763)) (node (lf 32438948806682) (lf 6272568599774962565128) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181492323) (lf 101166478606362) (lf 7181492323) (lf 7181492323)) (lf 13422911560)) (node (node (lf 12013838499) (lf 918833287144243252) (lf 12013838499) (lf 12013838499)) (node (lf 15369674885) (lf 101164197412872) (lf 15369674885) (lf 15369674885)) (node (lf 62129856929871) (lf 909828290805055524) (lf 62129856929871) (lf 62129856929871)) (lf 123154631229494)))) (node (node (node (node (lf 286731) (lf 1026926274868150283) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 9150666023434607001652) (lf 125906229436579) (lf 125906229436579)) (node (lf 927851487757353094) (lf 5534689831825006821388) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129789796400) (lf 101166210482214) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1663115) (lf 125355869110316) (lf 1663115) (lf 1663115)) (node (lf 26391299260428) (lf 9150566955237920948296) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040845519) (lf 101164465848332) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 130854232637544) (lf 3219847) (lf 3219847))) (node (node (lf 11879587985) (lf 13691076684) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 9150666050922397696102) (lf 3691421747) (lf 3691421747)) (node (lf 136354006204616) (lf 8781559987581718446100) (lf 136354006204616) (lf 136354006204616)) (lf 3350935)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 7305631303900850290696) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 6272640670563140157472) (lf 61029942616135) (lf 61029942616135)) (lf 810733704162213916))) (node (node (node (lf 1597579) (lf 1080976068271767563) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1117002666804314166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 468422745127460934) (lf 675616911664529420) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 2023669) (lf 7010555475006696325162) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 131953475846196) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 8855392030659290234956) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 738671705165348884) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260685) (lf 999907975907491910) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 5460866824533992112136) (lf 29140413874196) (lf 29140413874196)) (node (lf 12913153249393756454942) (lf 909828289865531414) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342687)) (node (node (lf 14966841503) (lf 9150611975841031946284) (lf 14966841503) (lf 14966841503)) (node (lf 106115221553312) (lf 828753600028393480) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108016365720617126) (lf 7453340377673756033056) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 900814492534374444))) (node (node (node (lf 10000375941) (lf 1080989262411497483) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 1035951066443415606) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416439491) (lf 6272613637970259607564) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147495) (lf 909820590197129258) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 116560715481146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8412724220483030745172) (lf 12819226791) (lf 12819226791)) (node (lf 5906276434) (lf 7453205263087864905748) (lf 5906276434) (lf 5906276434)) (lf 3195163)) (node (node (lf 954862087049461892) (lf 9150359765465805717532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 531458844581576742) (lf 5903624711100845686792) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332622835744) (lf 891800691847462938) (lf 53332622835744) (lf 53332622835744)) (lf 10470121500)) (node (node (lf 1008894837821505680) (lf 864790091615698996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295867587) (lf 8781415865796572561416) (lf 14295867587) (lf 14295867587)) (node (lf 60480320978986) (lf 828755800930730020) (lf 60480320978986) (lf 60480320978986)) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 119857237147676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218878664867) (lf 9150485886046581620800) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 6494019602851450667020) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 909831590682116158) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 9150621008329054142554) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 765693307493105684) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 85232590957989897477251082) (lf 9150666010240467468316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12752216234) (lf 7453160220494521352200) (lf 12752216234) (lf 12752216234)) (node (lf 15504023779) (lf 909823886718533658) (lf 15504023779) (lf 15504023779)) (lf 14228217940)) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276696379524) (lf 855758701360300040) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 13503521126143666798638) (lf 891802891542118436) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 131950724382774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284206678088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 954868679756480566) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 6124985642184786214924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175186156) (lf 1071957877524906022) (lf 16175186156) (lf 16175186156))) (node (node (lf 42333143932933) (lf 136350985551916) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125925) (lf 8486529204579442917448) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 909804095912099852) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293443) (lf 909831583702794302) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 1103463281961631756) (lf 3959840803) (lf 3959840803)) (node (lf 51683154083914) (lf 1071938082557460500) (lf 51683154083914) (lf 51683154083914)) (lf 3293511)) (node (node (lf 6375612447) (lf 8043735273822407524396) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 6125057697579801018376) (lf 35738356162593) (lf 35738356162593)) (node (lf 4353927054535982596166) (lf 747685504442744864) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 900805696709787676))) (node (node (node (lf 7158066364012550996100) (lf 1008922873824018516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 981901273039798326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 738667307118837772) (lf 14564270217) (lf 14564270217)) (node (lf 2023651) (lf 792726999885283370) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 13690830902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9150593979034708475980) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 855765297221812244) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 1071967769371213898) (lf 3211535) (lf 3211535))) (node (node (lf 10182836931262867980292) (lf 126459138850916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 6051162634893771505672) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321423) (lf 7453376400973216923670) (lf 15101321423) (lf 15101321423)) (lf 3162479)) (node (node (lf 10625612834976808796176) (lf 981883680853508148) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630403) (lf 747672310303211528) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 8781541979780278698016) (lf 66528037642343) (lf 66528037642343)) (lf 1026915279751708683))) (node (node (node (lf 1220741) (lf 1117018061242564708) (lf 1220741) (lf 1220741)) (node (lf 101166882259080) (lf 1035953265466703926) (lf 101166882259080) (lf 101166882259080)) (node (lf 981896882577490058) (lf 720652911562194956) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 126456320278586) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 9150593983432754987092) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 6272631656766815633428) (lf 119311307530389) (lf 119311307530389)) (lf 3326235)) (node (node (lf 10256632915856606773254) (lf 954848888547098652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 7010429355525432049672) (lf 16711622837) (lf 16711622837)) (node (lf 123709958062240) (lf 765702099425329178) (lf 123709958062240) (lf 123709958062240)) (lf 12080021515)) (node (node (lf 1008911880453062800) (lf 8265042163909842763828) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369609417) (lf 792708306576998408) (lf 15369609417) (lf 15369609417)) (node (lf 16175177933) (lf 765702101975515172) (lf 16175177933) (lf 16175177933)) (lf 98965375500340))) (node (node (node (lf 1188989885118226438) (lf 10469851164) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 783720904639398026) (lf 954868681233039424) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 7453250294686092181516) (lf 7449747535) (lf 7449747535)) (node (lf 16577847519) (lf 108863999836230) (lf 16577847519) (lf 16577847519))) (node (node (lf 5435957261) (lf 119860189937736) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 1026943867457142880) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 792714903646765076) (lf 8120967257) (lf 8120967257)) (lf 3244331)) (node (node (lf 18143888236557) (lf 8412526040109193527340) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 738665108095582216) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 108857020432410) (lf 15504007331) (lf 15504007331)) (lf 15301927012)) (node (node (lf 1351717) (lf 8265123228703135580212) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 8191246156226359771144) (lf 56629748359235) (lf 56629748359235)) (node (lf 132507192058031) (lf 909817291662245924) (lf 132507192058031) (lf 132507192058031)) (lf 918836583665713163)))) (node (node (node (node (lf 1335429) (lf 109960223342664) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1080969471201902646) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 7010429357724455305228) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175169712) (lf 891803992664358950) (lf 16175169712) (lf 16175169712))) (node (node (lf 81000834017446539126980612) (lf 109963242962996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1035937872572366920) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 8781559983183671934988) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 7969903275824812474438) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1103492970118201376) (lf 12148170899) (lf 12148170899)) (node (lf 14899962058) (lf 7453205264187376533526) (lf 14899962058) (lf 14899962058)) (lf 3178833)) (node (node (lf 4228112407) (lf 8265123224305089069100) (lf 4228112407) (lf 4228112407)) (node (lf 4362469408) (lf 7305649318299359805448) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941383) (lf 765699902952259616) (lf 135805726941383) (lf 135805726941383)) (lf 1026906486276390940))) (node (node (node (lf 2483101701) (lf 1117009265149542484) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 116555346772022) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 101164465209356) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 972878685991010346) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 15301640246) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8855473095452583051340) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 972858889278275604) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 1071967769371410506) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7010393326728413020168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008928926708908190) (lf 7969903249436533407766) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342703)) (node (node (lf 106113677910173) (lf 1116991671687888948) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 6494019600652427411464) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 8781559994178788212768) (lf 62129454227529) (lf 62129454227529)) (lf 94567328989228))) (node (node (node (lf 188423) (lf 136348770959466) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 136347495776310) (lf 58827831877675) (lf 58827831877675)) (node (lf 5369339978) (lf 7010501415318493364236) (lf 5369339978) (lf 5369339978)) (node (lf 2023655) (lf 891809488611885104) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 109964048269376) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 1080980466318524500) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376071239) (lf 738671709728833556) (lf 6376071239) (lf 6376071239)) (lf 3277089)) (node (node (lf 10604437638) (lf 9150422815860589019164) (lf 10604437638) (lf 10604437638)) (node (lf 34638576050203) (lf 666607518621007880) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 765703198936973338) (lf 1859683) (lf 1859683)) (lf 12483387450)) (node (node (lf 2886000675) (lf 9150485879449511854132) (lf 2886000675) (lf 2886000675)) (node (lf 15369576581) (lf 891813890416492552) (lf 15369576581) (lf 15369576581)) (node (lf 15906480301) (lf 7305703376888051138596) (lf 15906480301) (lf 15906480301)) (lf 109960491499574))) (node (node (node (lf 900799099506311300) (lf 11543167020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 8855464081656258527296) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 828759097855049740) (lf 6375989319) (lf 6375989319)) (node (lf 16510730462) (lf 972888582535184458) (lf 16510730462) (lf 16510730462))) (node (node (lf 3288604689) (lf 13422641224) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 9150666047623862812768) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 999900282278887444) (lf 66526426865737) (lf 66526426865737)) (lf 3178801)) (node (node (lf 15944663597068) (lf 900814488306368556) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356211743) (lf 101164196773896) (lf 35738356211743) (lf 35738356211743)) (node (lf 57181383442468) (lf 999910174259494938) (lf 57181383442468) (lf 57181383442468)) (lf 15436177510)) (node (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181955) (lf 8191264170624869285896) (lf 5302181955) (lf 5302181955)) (node (lf 16040911023) (lf 6494019617145101828134) (lf 16040911023) (lf 16040911023)) (lf 1026922978950807610))))) (node (node (node (node (node (lf 155653) (lf 918839882200645643) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 9150620987438333214772) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 74773770665992) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856716849) (lf 855785095410728998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 116559775957036) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 8265096218100487585864) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714443) (lf 792710507210866700) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 118759604682840) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 123158993305676) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 1117018059967381604) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930377) (lf 909808493958610964) (lf 136904298930377) (lf 136904298930377)) (lf 3162431)) (node (node (lf 10738704524) (lf 7379535393577343860780) (lf 10738704524) (lf 10738704524)) (node (lf 12953575611) (lf 74773770223624) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 7453223284083444187168) (lf 15906676901) (lf 15906676901)) (lf 16643981323))) (node (node (node (lf 1597575) (lf 1026932871938015243) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1035937872303685686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 8191020978444014092300) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 125356405981236) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 9150666034429723279432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553310987325458780586000) (lf 7010438369321756573716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 999907975236288582) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 134703731048522) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034767) (lf 6494019608349008805910) (lf 53332690034767) (lf 53332690034767)) (lf 3244383)) (node (node (lf 14966595743) (lf 8855446056262632734764) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272048) (lf 8781388844198808289288) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 891813892027105312) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 810742500255236140))) (node (node (node (lf 10000343173) (lf 1117015860944044043) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 1080983764853276726) (lf 12416491657) (lf 12416491657)) (node (lf 113813212455107) (lf 972854491231764492) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007253) (lf 909820588586516522) (lf 2007253) (lf 2007253))) (node (node (lf 385055) (lf 105565599039546) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8412697198885266473044) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 828750302298767380) (lf 981901281160872082) (lf 981901281160872082)) (lf 3277079)) (node (node (lf 810733704834072708) (lf 774704901438930972) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239992635415) (lf 8781280757807751200776) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287299617) (lf 738678302235164698) (lf 53332287299617) (lf 53332287299617)) (lf 9328574471)) (node (node (lf 123708011454621) (lf 8043645206227906461748) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758963907) (lf 765686708812726280) (lf 13758963907) (lf 13758963907)) (node (lf 13282196226605860028488) (lf 7305658340891777351716) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 900818890849321012))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 8486511182484352008250) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 6272640659568023879692) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775325369) (lf 8781560002974881234992) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695903) (lf 125357211287616) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333661712) (lf 9150593986731289870426) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7986536471) (lf 828755799856988180) (lf 7986536471) (lf 7986536471)) (lf 3211559)) (node (node (lf 50031738707987) (lf 8486529180390187106332) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 6493929528659879837704) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024067) (lf 855777391849848858) (lf 6913024067) (lf 6913024067)) (lf 13691314252)) (node (node (lf 15235063971) (lf 8855355988668131672116) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964864194) (lf 1071957875511640072) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 62129856929839) (lf 972878685588357156) (lf 62129856929839) (lf 62129856929839)) (lf 125353654517814)))) (node (node (node (node (lf 548875) (lf 1026926277485690944) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 900822184887795766) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 666609712409772044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129789599792) (lf 972878685722574886) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8412724213885960978504) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 7453340366678639755276) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3227907) (lf 7453376422963449479230) (lf 3227907) (lf 3227907))) (node (node (lf 792721505079361672) (lf 131955086458956) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959857203) (lf 1117024657037197418) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 81370840432660) (lf 136354476007624) (lf 136354476007624)) (lf 3162439)) (node (node (lf 2214846491) (lf 8043681230626878980140) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 7453205256490795139080) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103)) (lf 85771235541020))) (node (node (node (lf 1335443) (lf 1117004867103031372) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 954875276826345526) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 6124994649384040972300) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 7305703380186586021930) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 136351522422836) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 9150539935839179931724) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461164236816) (lf 765693303332225044) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3293453) (lf 972888576092667978) (lf 3293453) (lf 3293453))) (node (node (lf 46731190509573) (lf 15033253984) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557064724) (lf 5534653800828964536328) (lf 3557064724) (lf 3557064724)) (node (lf 123710025195727) (lf 972878684648833046) (lf 123710025195727) (lf 123710025195727)) (lf 3228009)) (node (node (lf 1318945) (lf 1116987273641803820) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 7010510420318724866056) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 7453376406470775062560) (lf 62129454243941) (lf 62129454243941)) (lf 918828887084204043))) (node (node (node (lf 11074117765) (lf 1117018059967332359) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 123152416636982) (lf 96768164659336) (lf 96768164659336)) (node (lf 8043708269824413548682) (lf 7010483400919983849484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991351) (lf 8781559999676346351658) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 119859250413626) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 8486511196778003169364) (lf 16040452263) (lf 16040452263)) (node (lf 48384216547348) (lf 720657309608706068) (lf 48384216547348) (lf 48384216547348)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 7822230220953321111580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 531458844581576726) (lf 6124985639985762959368) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332220182560) (lf 909815090625380378) (lf 53332220182560) (lf 53332220182560)) (lf 11543830572)) (node (node (lf 1008911880453079196) (lf 8855301945472603127860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369609411) (lf 7010555456314998652936) (lf 15369609411) (lf 15369609411)) (node (lf 60480320782378) (lf 7010528450110397169700) (lf 60480320782378) (lf 60480320782378)) (lf 1008905281906409524))) (node (node (node (lf 9740205138888510980100) (lf 123155772080156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 9150503900445091135552) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 828755799320117260) (lf 5436465227) (lf 5436465227)) (node (lf 1121531563521802424) (lf 972881985465417790) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 136352327729216) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1117012562409242714) (lf 12953460911) (lf 12953460911)) (node (lf 5973385289) (lf 828759098391920660) (lf 5973385289) (lf 5973385289)) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 7379508371979579588652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550815914) (lf 675614716265152520) (lf 12550815914) (lf 12550815914)) (node (lf 15369789635) (lf 111063023042586) (lf 15369789635) (lf 15369789635)) (lf 14630871130)) (node (node (lf 12013887651) (lf 954862084163272756) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964814980) (lf 7453376393276635529224) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 13503521126143398363182) (lf 891802893152731172) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136348770959414)))) (node (node (node (node (lf 1106053) (lf 981894678989979720) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 981890277923356726) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 6272559594774731063308) (lf 1646665) (lf 1646665)) (node (lf 132507124990128) (lf 7453340380972290916390) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 42334217805837) (lf 12080037940) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 1026930673317609544) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 7969903243938975268876) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 8191264200311683235902) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 1103492969312894996) (lf 3959840787) (lf 3959840787)) (node (lf 51683154083866) (lf 765694402843852822) (lf 51683154083866) (lf 51683154083866)) (lf 3162443)) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 2080595991) (lf 2080595991)) (node (lf 4362584112) (lf 6272631650169745866760) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526599) (lf 747685506053357600) (lf 131407143526599) (lf 131407143526599)) (lf 918820095219302428))) (node (node (node (lf 1089541) (lf 1008922871206674443) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 1008922871206674486) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303624) (lf 747674506507796492) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023635) (lf 8781442906086034505770) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 14227767350) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 8486529206778466173004) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 891794094777647124) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 8191327257303536304202) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046450943836164) (lf 15301689444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973625493) (lf 6124949611188743929864) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321375) (lf 891795194960723990) (lf 15101321375) (lf 15101321375)) (lf 3244399)) (node (node (lf 10625756950164884652048) (lf 1008905279020384308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663171) (lf 7969741112153366380552) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 909815091028377632) (lf 62129454243913) (lf 62129454243913)) (lf 1026915282369413164))) (node (node (node (lf 1351813) (lf 126453166194790) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 125351439925302) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 7969714092754625363980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974903) (lf 101166881767472) (lf 974903) (lf 974903))) (node (node (lf 1695889) (lf 12483117114) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 9150611997831264501844) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 6493992585651732906004) (lf 14295916693) (lf 14295916693)) (lf 3178785)) (node (node (lf 86871553228934) (lf 1026906483658768412) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 7305577260705321746440) (lf 16711688377) (lf 16711688377)) (node (lf 15101313184) (lf 792723697592205338) (lf 15101313184) (lf 15101313184)) (lf 12080734260)) (node (node (lf 1335331) (lf 8412616116499787612212) (lf 1335331) (lf 1335331)) (node (lf 13758963845) (lf 8191147077034557440008) (lf 13758963845) (lf 13758963845)) (node (lf 16175177901) (lf 7969759141945038684196) (lf 16175177901) (lf 16175177901)) (lf 1080962875944468532))) (node (node (node (lf 9731907717) (lf 131951865233436) (lf 9731907717) (lf 9731907717)) (node (lf 837765199746654346) (lf 9150539929242110165056) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 7969759128750899150860) (lf 5302214727) (lf 5302214727)) (node (lf 16577847487) (lf 108864000032838) (lf 16577847487) (lf 16577847487))) (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 9150612004428334268512) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 855785094202769428) (lf 8120901705) (lf 8120901705)) (lf 3260715)) (node (node (lf 15944730714125) (lf 810742498040643628) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 747672307484540936) (lf 35738356244527) (lf 35738356244527)) (node (lf 1035953273856082082) (lf 108858631045146) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 15301959780)) (node (node (lf 29140078338083) (lf 8486484157588052852788) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302198343) (lf 891787499989942280) (lf 5302198343) (lf 5302198343)) (node (lf 16175194319) (lf 8781559996377811468324) (lf 16175194319) (lf 16175194319)) (lf 918836587893719098)))) (node (node (node (node (lf 1597573) (lf 1080973871060746312) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 1116998268757737526) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 7305577262904345001996) (lf 57730333745223) (lf 57730333745223)) (node (lf 974947) (lf 909818389563260966) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 112162266251316) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 8855473093253559795784) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 972854492306014220) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 8191264204709729747014) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 134702523793446) (lf 12550824099) (lf 12550824099)) (node (lf 14698561738) (lf 720658409120333846) (lf 14698561738) (lf 14698561738)) (lf 3211601)) (node (node (lf 6375596055) (lf 9150566939844758159404) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 7453223270889304653832) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 7305703374689027883040) (lf 135805726941351) (lf 135805726941351)) (lf 1035913685531148316))) (node (node (node (lf 1409392645) (lf 1080983766665396314) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 1080980466318344246) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 855760899175301132) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 101166479114282) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 15435874358) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 9150621000632472748108) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1071938082556821524) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 118754235842640) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 136354877866086) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 7305541231908302716936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843297) (lf 8191264178321450680342) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 123705863954589) (lf 7379535397975390371892) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 828755799051681800) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 87967910199328) (lf 66527500738633) (lf 66527500738633)) (lf 1080958477897957420))) (node (node (node (lf 319495) (lf 1117024658312331376) (lf 319495) (lf 319495)) (node (lf 58827026554915) (lf 1117024657037197366) (lf 58827026554915) (lf 58827026554915)) (node (lf 5167988748) (lf 7305649320498383061004) (lf 5167988748) (lf 5167988748)) (node (lf 2039929) (lf 891809490222497840) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 112163071557696) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1117009263874359380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7986733145) (lf 6272640663966070390804) (lf 7986733145) (lf 7986733145)) (lf 3293473)) (node (node (lf 32437673631771) (lf 9150449837458353291292) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 675614712641273864) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 101166210138138) (lf 6913040483) (lf 6913040483)) (lf 12886007872)) (node (node (lf 6644129827) (lf 7822338320538517733428) (lf 6644129827) (lf 6644129827)) (node (lf 15369674957) (lf 909828288926007304) (lf 15369674957) (lf 15369674957)) (node (lf 1080994217999302828) (lf 7453277329477995986980) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 112159514787894))) (node (node (node (lf 1138699) (lf 102266124582956) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 9150611986836148224064) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 7010555458514021908492) (lf 7449731143) (lf 7449731143)) (node (lf 16510730430) (lf 999910180299456586) (lf 16510730430) (lf 16510730430))) (node (node (lf 5436088337) (lf 131954818023496) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 1035953265735155812) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 101165002719252) (lf 66526963769417) (lf 66526963769417)) (lf 3211569)) (node (node (lf 17594132365324) (lf 954857684640120876) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638576148527) (lf 855758700152045576) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778798116) (lf 111057654333466) (lf 6778798116) (lf 6778798116)) (lf 1138794)) (node (node (lf 55528894275589) (lf 1008905279691817012) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151012419) (lf 909801898499457032) (lf 56630151012419) (lf 56630151012419)) (node (lf 1080995317645164718) (lf 828755801064947750) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102263910383674))))) (node (node (node (node (node (lf 286725) (lf 918839886428602432) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 1080962874132480052) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 972852293282758664) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454063665) (lf 891813892429758502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155211) (lf 119858310889516) (lf 1155211) (lf 1155211)) (node (lf 26391299309580) (lf 8412670170690432434248) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972615) (lf 909828289194442764) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 1071975470918910040) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 125358016593996) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 9150666049822886068324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123159866671304) (lf 8191264177221939052564) (lf 123159866671304) (lf 123159866671304)) (lf 3211583)) (node (node (lf 10537304204) (lf 8855301941074556616748) (lf 10537304204) (lf 10537304204)) (node (lf 12953575599) (lf 6051252706886319079432) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 738678305187987488) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 16644137080))) (node (node (node (lf 1204363) (lf 112157300195339) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 109958276907062) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 666609717644263436) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 91266445082662) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 126455917625396) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 8265096220299510841420) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 7453160227091591118868) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 108858631127110) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465171) (lf 136354072559706) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179428) (lf 1103503968053215306) (lf 3557179428) (lf 3557179428)) (node (lf 6510338127) (lf 7453250300183650320406) (lf 6510338127) (lf 6510338127)) (lf 3277151)) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272032) (lf 6272640657369000624136) (lf 106115624272032) (lf 106115624272032)) (node (lf 1071983720075411622) (lf 909828290536620064) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 94567328563244))) (node (node (node (lf 11074084997) (lf 1117015862219309152) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 1117012562409111606) (lf 12416589961) (lf 12416589961)) (node (lf 120410416455883) (lf 6051252709085342334988) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007221) (lf 7969903260431649685546) (lf 2007221) (lf 2007221))) (node (node (lf 647199) (lf 109963645616186) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8855419056655101018196) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 7010483405318030360596) (lf 1744981) (lf 1744981)) (lf 3293463)) (node (node (lf 954848892909928580) (lf 7084324429206577840156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 5534689829625983565832) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332622901328) (lf 765699900402040858) (lf 53332622901328) (lf 53332622901328)) (lf 136348770959367)) (node (node (lf 123708011454609) (lf 8265006135112823734324) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295834819) (lf 8191120055436793167880) (lf 14295834819) (lf 14295834819)) (node (lf 61030076604459) (lf 7453232293481722200100) (lf 61030076604459) (lf 61030076604459)) (lf 918833289358835764))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 9150666026733141884986) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480269) (lf 828753600296828940) (lf 15906480269) (lf 15906480269)) (node (lf 136905708437720) (lf 96764003221552) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 8486529214475047567450) (lf 11879702701) (lf 11879702701)) (node (lf 531476438579724310) (lf 7010528441314304147476) (lf 531476438579724310) (lf 531476438579724310)) (lf 3227943)) (node (node (lf 85231410240267290920763402) (lf 9150611967044938924060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 7010438362724686807048) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181459523) (lf 909820588183601178) (lf 7181459523) (lf 7181459523)) (lf 13691347020)) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 954875284611940484) (lf 7305766411889671651336) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 62129856897071) (lf 7453340379872779288612) (lf 62129856897071) (lf 62129856897071)) (lf 126452897726518)))) (node (node (node (node (lf 286739) (lf 105562445267008) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 900825483422728246) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 5903624713299868942348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129386946608) (lf 999900283486847014) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 24740957921293) (lf 11543593004) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 1008916274808094792) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 7453376395475658784780) (lf 53331750412365) (lf 53331750412365)) (node (lf 3252619) (lf 891817185193279550) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 136353133035596) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1103490769484300296) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 972858890352525332) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 2214846487) (lf 8265042159511796252716) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 720650712538939400) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 7305658338692754096160) (lf 57731273252903) (lf 57731273252903)) (lf 837755301926486044))) (node (node (node (lf 1597587) (lf 981901276328181844) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1008918473160097846) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 6272568601973985820684) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 7453277332776530870314) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 12482723894) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 9150566957436944203852) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 792714901499101204) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 999910174259544138) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 630578716367486984) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101321435) (lf 101165136936982) (lf 15101321435) (lf 15101321435)) (lf 3309929)) (node (node (lf 53330676293661) (lf 918833285130797108) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 7305658325498614562824) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 891800692518862880) (lf 66527500755045) (lf 66527500755045)) (lf 954857688331354156))) (node (node (node (lf 1155205) (lf 1117018060974129252) (lf 1155205) (lf 1155205)) (node (lf 101166211170440) (lf 1080987063388209206) (lf 101166211170440) (lf 101166211170440)) (node (lf 927853687049044106) (lf 7305631306099873546252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 93465468338218) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1008922871877861460) (lf 16040583343) (lf 16040583343)) (node (lf 5704925204) (lf 7969714097152671875092) (lf 5704925204) (lf 5704925204)) (lf 3277083)) (node (node (lf 954862087519248516) (lf 9150395794262824747036) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 6272559592575707807752) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179297) (lf 87966299193370) (lf 123710025179297) (lf 123710025179297)) (lf 11543863340)) (node (node (lf 8265006124671624773776) (lf 7527172400960118521908) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369674947) (lf 7305703361494888349704) (lf 15369674947) (lf 15369674947)) (node (lf 58830449360938) (lf 7305676355290286866468) (lf 58830449360938) (lf 58830449360938)) (lf 1026919680415924276))) (node (node (node (lf 9740205138888510980100) (lf 125354795368476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 8043735284817523802176) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 7010528436916257636364) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 104465953521726) (lf 2007277) (lf 2007277))) (node (node (lf 2214731789) (lf 112163608428616) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 9150666044325327929434) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 7010555462912068419604) (lf 8120901717) (lf 8120901717)) (lf 3162411)) (node (node (lf 1286173) (lf 8043591158634331406380) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 675614717875765256) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789603) (lf 12348882970) (lf 15369789603) (lf 15369789603)) (lf 15033491552)) (node (node (lf 15235113123) (lf 8855392017465150701620) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964864132) (lf 891787498379329544) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 16175194343) (lf 909817290051633188) (lf 16175194343) (lf 16175194343)) (lf 864793392365174842)))) (node (node (node (node (lf 1138821) (lf 981894679258415176) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 1026926274868150326) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 6493920523659648335884) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507124990128) (lf 7453376409769309945894) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 80999653353768227677749252) (lf 102266661453876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8855464086054305038408) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 8191264172823892541452) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326211) (lf 909831585313407038) (lf 3326211) (lf 3326211))) (node (node (lf 5570256915) (lf 126458065109076) (lf 5570256915) (lf 5570256915)) (node (lf 12550840499) (lf 1103492969447112726) (lf 12550840499) (lf 12550840499)) (node (lf 50033282596890) (lf 101165136298006) (lf 50033282596890) (lf 50033282596890)) (lf 3195211)) (node (node (lf 4228112411) (lf 954857686116761644) (lf 4228112411) (lf 4228112411)) (node (lf 4362584096) (lf 6493992579054663139336) (lf 4362584096) (lf 4362584096)) (node (lf 131407143526567) (lf 7305676353091263610912) (lf 131407143526567) (lf 131407143526567)) (lf 954848892238331932))) (node (node (node (lf 872488965) (lf 116557293109332) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 1026937269984591926) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 765688905285713932) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 909828291207708714) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 14630469686) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 8855464088253328293964) (lf 4228243495) (lf 4228243495)) (node (lf 745555) (lf 909808493555564564) (lf 745555) (lf 745555)) (node (lf 3260687) (lf 972888577166475338) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626131) (lf 131956697071716) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319140) (lf 6272523563778688778248) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070927) (lf 891795196571336726) (lf 14967070927) (lf 14967070927)) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 98963160481844) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1728707) (lf 8191102041038283653128) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 8191264183819008819232) (lf 66527500755017) (lf 66527500755017)) (lf 1035922481624170540))) (node (node (node (lf 1105927) (lf 1117019160754192486) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 1117018059967332406) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 720652913172807692) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 7453340386469849055280) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 131953878499386) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 1035944469642133588) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368533) (lf 828752501322055700) (lf 14564368533) (lf 14564368533)) (lf 3211553)) (node (node (lf 86871553228934) (lf 85769020948508) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261812) (lf 7453151213295266594824) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709958062240) (lf 101166075904026) (lf 123709958062240) (lf 123709958062240)) (lf 1105974)) (node (node (lf 2617548835) (lf 900818888634728500) (lf 2617548835) (lf 2617548835)) (node (lf 15369674953) (lf 792708308187611144) (lf 15369674953) (lf 15369674953)) (node (lf 15906676941) (lf 765702103586127908) (lf 15906676941) (lf 15906676941)) (lf 1116991672963498036))) (node (node (node (lf 13490004101) (lf 136349911810076) (lf 13490004101) (lf 13490004101)) (node (lf 837764100167843978) (lf 9150566950839874437184) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 765688909446594572) (lf 6375989323) (lf 6375989323)) (node (lf 16577716415) (lf 1071965575314260038) (lf 16577716415) (lf 16577716415))) (node (node (lf 3288473609) (lf 125357748158536) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 1035951066711900256) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332425) (lf 909828289731313684) (lf 53332287332425) (lf 53332287332425)) (lf 3309867)) (node (node (lf 18143888187405) (lf 9150395803058917769260) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 765686706262458376) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 111056043720730) (lf 1876069) (lf 1876069)) (lf 15436144742)) (node (node (lf 55528894275619) (lf 8855419039062914973748) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 8781541966586139164680) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194287) (lf 90166933454884) (lf 16175194287) (lf 16175194287)) (lf 981886982677020730)))) (node (node (node (node (lf 1138823) (lf 1117002667811340360) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 918844280247222326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 7453151215494289850380) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7969903258232626429990) (lf 974931) (lf 974931))) (node (node (lf 86321394720901) (lf 116560312827956) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062946280693907620) (lf 9150620998433449492552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 675621309711040532) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 909835983359918150) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1103492970520854566) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244874) (lf 7453223278585886048278) (lf 122060489244874) (lf 122060489244874)) (lf 3244369)) (node (node (lf 6375858207) (lf 8412724198492798189612) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 738665111048454152) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 7453277327278972731424) (lf 131407143297191) (lf 131407143297191)) (lf 85771235967004))) (node (node (node (lf 2483134469) (lf 1117012563684425818) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 1117009263874179126) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 891789696731136012) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108019663920054450) (lf 7453340383171314171946) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 385035) (lf 868406) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1117004865827848268) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 6051252713483388846100) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 122052770775120) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 16107044970) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296204436) (lf 7453115184498247565320) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690018385) (lf 909809595080851478) (lf 53332690018385) (lf 53332690018385)) (lf 3187075)) (node (node (lf 123708011454623) (lf 837768493851426868) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 7010528434717234380808) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642313) (lf 972865487422292000) (lf 66528037642313) (lf 66528037642313)) (lf 1116987274916986924))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 9150449853951027707962) (lf 58827831894059) (lf 58827831894059)) (node (lf 5369339916) (lf 7453223273088327909388) (lf 5369339916) (lf 5369339916)) (node (lf 66528373178456) (lf 909823887121399856) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1433735) (lf 116561118134336) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 9150666041026793046100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376071191) (lf 828753600833699860) (lf 6376071191) (lf 6376071191)) (lf 3195173)) (node (node (lf 50031738724379) (lf 900805694495195164) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293674) (lf 6051207670890045292552) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181475939) (lf 909818389160312858) (lf 7181475939) (lf 7181475939)) (lf 12886040640)) (node (node (lf 11208532131) (lf 8043699249423435006004) (lf 11208532131) (lf 11208532131)) (node (lf 14295867525) (lf 101164197216264) (lf 14295867525) (lf 14295867525)) (node (lf 1957999) (lf 7969786163542802956324) (lf 1957999) (lf 1957999)) (lf 116557561364534))) (node (node (node (lf 106507) (lf 105564659515436) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 9150620994035402981440) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 7305703363693911605260) (lf 7449862223) (lf 7449862223)) (node (lf 16510599358) (lf 111063023288394) (lf 16510599358) (lf 16510599358))) (node (node (lf 5436219409) (lf 136352864600136) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8855473108646722584676) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493385) (lf 7453340371076686266388) (lf 123709622493385) (lf 123709622493385)) (lf 3244337)) (node (node (lf 88521223348365) (lf 1008900880973873196) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148511) (lf 891787497707880456) (lf 34638576148511) (lf 34638576148511)) (node (lf 6980149284) (lf 118754235842586) (lf 6980149284) (lf 6980149284)) (lf 16107233392)) (node (node (lf 10773132750418740527108) (lf 8855446060660679245876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912860231) (lf 8781559980984648679432) (lf 6912860231) (lf 6912860231)) (node (lf 1974385) (lf 7453250308979743342630) (lf 1974385) (lf 1974385)) (lf 1080966174479351866))))))
set_option maxRecDepth 524288 in
private def p31689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349c618835b1e7a09fc7c78266a0ab41546af83471a31415604081971f72414e7018dff1a4631a4156835b022a09fc0b682671f9b3f343674fb98102017415b83471a522dac6938c3101ee0d6c0ed803704d23ee43794fdf9e7a05b47ef86eaa0a33824827c3471a5541360cd8f4c8e331c2c38c504b8e7e1b22824c07f01e20a0c01f8096a08f1cf43a086e10dce1bf41008227208b16b416f50438222054a820c02f07d940fe0d08154a07b06840744fab9f5609a276dc0891db540ee14180f11e7540e602e8226a06f03fc23880caa06b091414f46b78d6e032a7f4c05d1fd140ce02e83471ed940c625b8edca013004c80486a8a05f075c112502d85de03a2815c3471e7940a63868698a04f05bc0e44fcf9f9e06e2812c00700d53db67b680caa0470ac479e47178e821c5a810c089057a03a2228c08b08a1407e02c80cb0d621cfc34c806f000e3cfa17ec2fd01d140761d181c888ab022c22a501b80ca0afc0745019868e3d3280bc269001e059a80ac6550c51404e01b809aa0233e84379500f81ee11d4347500d88da01641d7841b0801402e38d84a68d771aec06550098e7a1a32803c373036540162a18ee2a0073e8438f468f88420164347434984fa0b721a1c349068618a2800c6b101953cfe79f82269fd70d1c7f54fff81ee3d327fec3b309ae0f9a7fac0591fe93fee7d086fe88170ecc2054ff981ea3fde02c80729feb00ec0354ff381ea0aac7a64ff180b23d927f7c39305c53fb62a184aa9fd70adc7a6c0591eee1ca43758225001e001c7a64f7780b21a843638f769edb3db411447098e6e1c227f4c115032a020c1ad834702ce3f5c7b786cc9eaf004c0658f570d113f9e39486f69fcb04647f1c0630352055a7f0c1191f613f7e39486d09fbb1acc0654f5986b6032c7ac81669dc7032c2558ee30d611af601c805901ea05c403686bd02653f6e7d181b29fb33e843544fd7822a054a131c35b04c53f5625b85230a292ad6573843b15693f4e04182629fa3032c29281b69f9f3dbc36c4fcd8e6e1bd27e5c7230e161aba7e4c0971f8f1bdc39486ac9f8b021c08282971f293f0e4548fc1923204bc4394f3781963cdc0364fbf9ede1bca7dec6b901953c1e18683288ddf1bbc78382dc9f77076c7c8cf911e793ee639e869d00d53ede0e283a89f6b16bc3304f6782063d9a35ec6bd0e821a6a7d9c1010d293cd606880d71e693ec603181a702a93ebe1cf810703913eb61328fab81963d5c3784fa98e7e1bba7d3c39105c53e9639e86e69f471b647d0c73d0d393e6602e8f989f3f0c341934f9d8de23dc416f4f9b808a3bea7ccc03900d51a9e3a086a69e733ce416f4f978d621bbc065816304d13e5602680ae9f27020c02e81db1f023e461328f8f8dca3e363a086f09edb3db43734f8b838a0eaa7c4c05d1f013da6078828305bd1a560438043015d1a1e37186eb0d0e1a5434c87131ed11c4635a80ca8d1f032c35886b50d0e1a3c34c87111ed33da40374f878e7a1c427c2c6e31f013e0e37587290e253e060ed82269eff069c7bec06302b53dee0bf81c89ef303a401381569eef01ac00281529eeb025c16e8f738d4e3dc63a086fc9ed73dac0654f6f8e7a1b0a7b6c73d0d693dae35b8ef902a51c0634a87009ed300242004f67810e05fc79a46c18e7e1b02345c05b0d153d960358f6381963cde79b86989ec31cdc3674f499e921b8a7afc19502a53d7639f86e29eb71d04365470d8e7e1c327acc6cb1eaf1d043594f558daa06d27a9c1b301963cdc36a468b822a032c35886b30d0e1a2c36a86cb036a148c0b44f51823205527a7c6c50e6e1ba27a6c15300d63d2e3608f498e7e1a627a3c6d71e8b1d0435e4275811209d277ac08b1de93d0e34a86ea9e83157c2e44f3f8dd6032c34a86b884eb0b1c13a4f3d83b6089279dc2dd1e73032c37d8f378e7e1ac279ac04b015d3cce27a88809577085455d4f318bde19f2797c5bf0cbd07a60f481eb0c7d3cb632b86698c820d5433446678c82140c3334f2b89621332794c6410cd13c9e0d783969e4b195c33e4f238c82199a790c1c50ab13c7e1b4836b063a09ca178c30505e203a278ec02d005e15d278dc0a30386061278cc2c704e13c5e16282729e2b13b4789c4b109953c4600c802f07cd3c3e1b4836d0112078416382729e1b0e141b44f0b8666046c0a24ee187763b8255ec08b09020eec22a4abb8c8e0d3c19b4ab7956e2aec2d685b915792aee56085af15752ade55c8ab70b662ad2600cf0b180210645f84f0b9dfe301420e8bee9e130b7c3718f078e7e1bea782c0d101aa14ea781c487035214ea382c73f0e093c0606a80e503953bfe211841717e93bf6033840a9df70184083807a9df31cdc36241e5862e0cda070c0db01c200ca0f1c1e303ca18fa77bc0670902102a77ac48308a93bce19a81449de3041c777c1a103913bb624580e89dd704742624ee9834a14ea336c6590cd93b9e08381d380c210cc03d41cd83a603440e64ee58c82195c3354ee38e7e1c6a770c08b0902113276fc21d041600ca76ec43b0a253b6e16482749db3079c1384ed78c5e3b562ed86709da710ec28b4ed18b3e3b12767c64f0cc53b3625e84bf00653b2e3318621064d3b2616c860e9d8f0c441b9835e9d8b079c16282329d87148c760c4b70a2529a627984f514d129ae53c84f114d5) (ReplayFast.packedGroup 6 0x3fc07d8db49ee30ab416e82df07263bce6dc86071b693b0613286f10dee1d0439486fd0d5a0b7404b8391204d1bae13f827d18bd1ba603181a102b51b3e041819706b63f7c0b346c3820e3bc434a80b10bb640d41d242e1855a37fc6af819706b60b846c8839301f60d6c15686c31c111b2e2a18e208d8b020c36d86d70e6e1d0437a86cb202d1b0e04182451b8e076413e86ef04d11ae67b886f085c3020c03181a102aa00b40138019021e047c08c8ce105c231a4078827f007a05d4205cfc904cd0b86031810700f62c7c17086951daa02c2170c10701062c7c0b781670d9e1cdc37a826904ce076413d8dc70166091419c83d3043d01ce03982e11c2a395c71f840b1ae11ad613e82451bcd102e040840a8927379c1228e6a881739ac20580ff1d25102e0ed82ab048a379c74b827d04ca1bc43a08e930dfa181c16f42e185c235ac7018e2f1a5202041ad82b703b609a437983498e7a1b0c1fa42e1855a0b841a4840b1ace349c6398081032e0d1c2498dd1048a38da249c0f100ba075c141803f044a1bac37187290e7e1ae435686fb0196026c16f84911c89102e156808303b6102c68c8c3106b609a437986f10e7a1d0437086e70dfa34ac13f80f103b601741228d1f007e3e0416f82010b5a34fa205c34703b6020c02e82ad0816310413f8f9088170d1c0ed808300ba0ab41ad905a86930ab46ff8d5f1a4631a4041819706b6016c08a80f104fe099c37886f70e821ca435986fd0da2059c0b781731b22041c16e83910392069471090371c390b8617083491ace349c1a383f50d8a1cdc37482ad1c6e0174122902f1ba10d2615683491a320d1c0ed808300ba3cf4373873d0de6099413e8d59048a35b21a4c1db01060174156835b04d21bcc37886f70e7a1d0439486e70dfa1b441a480ff205634e21a4c35b032e01741568f3d20a20d1c20582451a36347c1c9834888174134080869504f634fc16f86071a710fd60cb805d068e3f5a170cd5f05c20e0e07f8e1c85c3348c08a81971bfe0d6c04182ad05c205bc0b386cf0e6e1bd413481d91b8e091470442e182020ab434a8f9504f61bc43a086fd05be388c0a6c6071c3901ce17083831c2a395c6b88e3f17d234c473583f5032a03dc0ed8081055601742058cff029a102c67f80f700ba05bc0bf8dab082601cc74984271d2d104e0ca80f70d3a1cf436c8ec30369102e08a80f703b60204155805d00723e6434c873f0d0a1b8c7cb8013044e11ac1d683fd1d1a019c20543f5832a03dc0ed8081055601741fa8dab092605bc0b88cff029b053413286f30de21cf43a0869d0d661bf48298072829b03dc0ed82ab00ba021c13d827d1bce013405780b7019e035419a8e931d821cf435a80cb08de3a340a6840b80ba102c20986990b121cfc7c2414d806200bc10f83dd0299102e039841508153b0602e869d0dce01cc1138415083616242088e8c895340dc23885430d621cfc36a871b03720b642544493822a0654040805d02d21b34365873d0e821a7435986d700e6032c0da84931d250fd608a819501ee076c04082ab00ba3b047c982650b121bcc37886f70e7a1d04394869d0d661b447cc8ff500d601cc065816919fe379c01a841507ea11ac0b78ef31d1a0084017840c9d83040c07b8081010e09ec13e8f671bce33fc0268f99015e1a640b7873f0d9205a21c1c2e11f72380c6ff8bb11abe348c156808306b6065c08a8fbb02da059c7608d910726409437887410e0e0e0a812c0f700b2020c1568269000e38740358e230d3a181c39e86ff1fdd07760ee86289d8305bc04182ad02063e5476086f10e821acc82b4f958106021c134826703b209ec7ca8dc69f7703dc02c835b01060ab436686cf0e7a1cdc34e86f51f753ffe02c806a9f7740941344fb985c2017415b8fb9068e34646948b6b1a4e02040cb835b03b609a437986f10dee1cf43a087290d3a1acc37e87070da23eec69e8fff1a3641561c983829fff065c08181a51ffe0e440e4904d810205bc0bf81670226329a7ffc0f7056e0b7413d8f671f32329a7ddd0371a713ee615b8fb9170235ac68c80f720993ee615b805d010241740cb82b71ffe38ba7c7c1a50a9e072a170d0551f1e3eec7dc8e031bfe2ec46af8c69055a020c1ad805901ee065c01b827f04ce1bcc37886f70e7a1d04394869d0d661bf435680cb2026025c0b781731b22415c71082e1072207342a78e1f1c3a109403642e1855a0b842488e1ca0af03dc02c82ad20ad3ee61a38fb91a313eee82a8fbb20aa02040cb90591c0637fc5d88d2318d20ab41ad805904fe099c379873d0d863f5a82cc1970102017415b905917a238bc6948c8106b6076c08a80ed006e09a437986f10e7a1d0434686e70d66004c11580cb20c30eb41fe858908d6396482fc0670825416615b805d0102416482ec35b03b6416e13486f30e7a1b9c79e5059856e065c7ffcfff1a4d415e29480caa0ab385472b8d711c7e2fa46988c8d00ba0aac04081db01ee065401b827f04ca1bcc378873d0e821a7435986fd00de414e06582df092a3a4a7c7d0551f1e3eee6af8d6b1882359c02e82b700fe09fc7dd4f8fa0aa02040cb9053032e020415b8f8f1c5e34a41ad81db022a05b47efcfcd04d13e3e15b81971f1e04547ef8fff9ffe2f0a7efc2b700ba065c040835b1fbd3e3e15b805d0102)) (q (ReplayFast.packedGroup 6 0x3b9e02e8f6c9db30214807468780be1a1a367c2b30d9d098e04182629da311c47f64a6b855a3fba35ec1130d7929a65348a6a8e83063c821473f831e3fca39ec07f20251cee1588f928e73109477f407180b201c2036c05900d9059e0408166844b0174112409b80fe026a132c08304c905a6040816882db02040b6440180be100204bc07f012d110e042844282d702040b5422b80ba08aa114c05d0451054e02d815288830214220409980fe026204ec07f01391cde24e845a84d3020c13442678106099a346c73d0d191cb639e872c8dc31cf437046bf8e7a1afa399c73f20011a1639f86848e631cfc39947158e7e1c52385c70b0e751cbe38587308e571c2c39547238e161c8a394c7290e711c9e394872e8dbf1cdc39346db8e6e1b6a344c7410d111a5e3a086de80271a5c00946938d26004a348c69100251a3634680128d131a2400946858d0a004a035c0f500b201aa1c0c35b032e0acc1c04ec580ba408a74ac11500b63d7a1b7c18d06dd395e0d18fae8e0f196433346f781123c5a378c0891e3119b6320866c8ddf0144785444d8116113205bc087016d02ce04380b28b0f190c2c3433b8c8e0cea19ec64706791b8e0328ed0889f022c22744538116114a119c065046509e6044827884e302241384273811209ca364c0891db109de044827689b3191426c440d80ce103203dc06100f502c604380b0815f021c05740b5810e02d20abc06302ad0ce63238338867f191c19f43378c8e0cda335c6410cd5103e033840e8823019c20846c38cb23c8a0f2c64703c91ad61dd8ef68d670124773440b80ca3b120adc17f044d01ce71284731c3901be039806f1c2a395c3748dab1ae238fc0ad8be902b21a7467f42e18dde09920acc0fb031a076c04082ab00ba044c0b880391f321a6439f86850d921b8c009815906dd056e72b86e91b5635c40c68e3f03b60204155805d1efa06a474a815b0d661d0437882650d6a39aa0add0371d2505660b48f811e7a159425c835d0ca618a2065c5d70ce101be039815b00de032c6b58e031c5e32040408197056e0d6c0ed82690dee1ca436882e10d2a1b0a065c2ad0dd2032c6af8c411ace353403f827f03b63f42065c197081605640658bc280d73f6c0354159855a018c0ed8fc902b1102e04082ad1bfe2ec46c88c6906b603dc0b9803704fe102a373cb5702ea2cfa36bc1a102ab018c7a8406f80e601bc6b58e031c5e02040cb835b056e076c13486f70e521b440aa86c39b3e0dbc34e8cf086df0204089817102cd055603181a102aa0064087811f02320dbc36b406f82b601cc0378d671bfe2f0c0cb86e9019736641c980cb0d6333a434ec11907e7018c0ac40cb81ee05c47ed8f9880df056c03986c300c640940378b811a9a032c8158cb681970e4c0c880f700ba020c1568f990d321a7439f873d0d621b6437f80cb03723fbc24b8d7680df018c037902b0e0d01be156808303b60d6c13486f10e821acc379873d0dce1a74346819700ba044c3678171171a03dc01c80cb1f02004c037846b0b120eb41f98415081a36b2383c2ad0106076c1ad82690de21d04383819720aa332a812c2ad00c62ec46af8d9101ee065c1ad8393204a3384815c11902b140960b886c503653e5e07b8f98937f19c42eb834f043d1b5e081808706b61b3c0b780b1015e176c33886470c8a2c547e089be8d871ba403942278206021c0588ed5015d056e03982271ad6380c7178081032e0d6c15b81db04d21bdc39486d102b6320417086951b3e03bc0b98f97050237741228e508d2b018c81f42e18102043c08c816702ea33c20adce2f056e02040ed835b04d21bc43a086b3032e0b846cf805d00c6397c07e80cb08e239840d4815a85c3010c043806303421b0c0aa816f021e1b3a113c073055a0b8436b8d67032e1ba46cc8393044e38dc6398d67010201740318695023205540d482451c92374480b903a8d2b31cc674803d1b32359c0b980fb01023dd414182451ba1089e6cc83931ace065c1568e37008604046cc80fb1ace020402e806300f609146e88e4b03ae089c08c81550352392434a816f202e032c79f86b10b1e1cfc72086d5086206dc2a08e46a02f11c4722469580860404043869501623f7e2ed829e844f010c03182451ba2075c080807b1b3203ec6b3808119d2044c020822704f6060c34a422780ba0b7479d86ff0e7a1a343738013044e0ff47ebc42f1c813dc602e86f3208e1bc236bc2ad0106076c37486d71ee231046a6827f1fa3099437887410dfa3e127b8c1db055a3dc46438da701e209fc0b98f969f93043c08c86cf1f773eec0b98171183d3eee628817519953dc60ed8f7104fe09f47dcc24518bd3dc6156808306b609a437887410dfa1bcc39e86e11f0a31440788f9702ea3dc40228cca9f2f020c1ad82690dee1ca435686cf000a025a7c2c2ad1f093dc60b78c5102ea332c08c814506460cd46c2803f03fd1b5e36b8d6d03b6020c15682451ab209f47b882648daf076c041805d055a065c1ad82690de21bdc3a087290d661b5c3688f970d9e05ac0878fb9055a018c6d380fb072606dc0aa80cb0352149473e4fb98de21d0436b86b30106017415680631ee2055413e8245035236146f880fb07263f427cbc10102de1a5413d8f709f23369c0b88cf69f0b03ec1c982dc9ee31bc43a086fd1ee2) (ReplayFast.packedGroup 6 0x7747cc81dd05b60534037822701a603dc0ed82a920ee332a83ccfff006e321a83bc1a301ee0aa41cf900f0d323ffc7fb803720df324c2138c98a01f076c7d48fd184d2325e1ac838e844f077416d814d00de325c1134ccb990e09fc01b900e992f076c0d18ccb01ee0aa464381a300ba020c1cf8fe1039230c40b78195022a32647e68ff70d32412c7ae873302d23e24294858d192e19e464d4fcd884e324a779c0f703b60aa439d82651f3a1bcc2da90009d83162482f8c8e844f05340ed82db00de068c66581dd044e321a665c0f70552020c13f80371d81089e0d1839f030e07220eec22705b605340378ccb1b4e01740ee46ef8b12417a0eecfe11a3604540ca906b1b0a0cd407b82a901063bcc06980d11b6a07740b786ef0d32412c39981690a5211cc83746ef9fee109c6dc41dd81ee1bf4377827b06da07747e84ef396363bcc3384f7782ce3f341344ef39de63dda83ac35902cd41ce19a86fd20e30a6c3384ccb844e0b6c83580f7029a076c02e82a9010601bc66581131f2e00e434c869b1f523d14134905d02ba1ccc6da847308e241be6dd86791b6d089e16d814d044e01ba836c1e3043d41a67d0806ca0cb12242084227a0d2089c8364b239f2619c2113c04d20d6076c1548b2302b6089c67b816f20c941b68348de320d703dc154827d202141a608181a3073e07240b7817f20b63e0c833c6710c8e19041ab505b83b60aa482d827d19b241960898f970072418e34c869b1f523d14134905d9f3e04ca82dc0f703b60aa4808826519b21bcc7d08f968d2734146f781130d2541666498fef1bdd415e2378daca0ab0b3c33d50439cfe163c7384eb39d62163c2c68e99209a3aca170c53d03a10b6e17080f105b62cfc8218245190d410e14e904285b70b8407f8db500de0b6c12680eb17ba2c441cf90249fdb039c1c742db81fe0b6c13e8def048a39e216dc06f1fda0b6a81fcb230ce13fb612280ff1cf10b6e1258fed05b6223c14f85d5127d3fb61cf88e885c305340ed808300de0dc41708fed1f33314413f8f989fdb076c02e82a9010640fc59f827f0e7609942c48fe70d5a3fb436b8b6b032a3ef41ff846b17da414e1d9905e9fdb2cfc3738fed16ad40fe1b8903f20860914643827f03b6020c7cc504d859e411e24480e8a0871bac447503f83b6020c1b8827b1f313fb601e809685c305340378fed05c22e3481f904704fa223a81fc1db04f61cec7ce903f053e176449a85ad1b713f7e080804b1fbe02c2170c1db0106068c0818f6702fe09ec170839103913fb60a68fed20862e327cec2a91f3a0992821cccb0226410a823d03f1b09410e81f86931b0940fe1228da68d27076c154827d0e761a4c132503583063eca7f6c14d00de3fb45ee8b57073e40d413e8b9d1622040c8125035873e044c0ed82a904ca1cec58881030d262e74812cf830ce11a4e0ed82a90de61b847f3805d010601047b886929fdb3fb4037814d04fa40d40818de3164639fc8128f770ce140ee7628f4f1d2940de16780e8a06b010c081827b0166115c13e81a303b60aa41cf82451be6074403d853d082a37bc30384ad0e3e1c747d28f8d1f1209a42c683591bea40be167838e9fdb01bc7f6814ca057409473f469380821a4c10085650af140963038e78a04734243038d049fdb076c04182e107070dc41cb41dd87220e3a0a6c3831b2203ec037814d17620774634827f02e600dc7f641dd83ba3822800cfa11fed3f46154808305ba0b8437f80071fa107761b8900119c23f8469180fb03ba09ec13e8dc7066a1bf40b784131fee3874809c4271c453dd61d983ea882704540c686992096104c0b446fd8096053c0a280b7005a0f7410f41dd8096016407d818d0552020c80981dd000e09943798f8d1f421bf47ee8ff705be125470e41dd8552063407d8f75022a3ffc34c904b1f5205a40b382650caa12dc1ae81dca0270aa407d90111b8e0cd40b7814f20263fdc26b8e1f0852388a809c2a9031a03ec7ba86991f52099c32a835d069540460ec803b201f09948088ffea003016407d818d0552020c0b8811300723ffc34c869b0d3e412c3998f450db605a409a81b509663fce2928512829b0e0c0a64fef807e07647d7c0971f8e09920a6cd9101f6382415482451b8e388c13e81d904ca3e3437e814d05bd0e0e03783831c120dc46348faf1b8e03c413f81a305520e7c1228bb1006e3fbc0698e1d1c460e3c1ac842704ce40440364fef806e03c413f81c902de3fb604b8fdb8d523f467d08ffe9f5f03c413f81ad010607647ccc39705c10ee61dc83b70c7d3e4e026829b08ce02ca7c1c29b1eee223c16c88e89f0306643994f77809a0a6c05985d3127d3dd67bb8e951fce3be4132869f000e3ffa7afcfff1e963a521c1ce0907062ec407b806f163e3d7c7ba815b19c13dd61cf8103034607240b78f751efa348a7bac039022606547ff86990d361b047a2815302663db618583269ebf03dc154803b04fa076413286f31f1a3e8437086fd00da080416f85bb1c450e0e70482a9048a371c711827d03b205341328f8d0dfa0e0c16f4f5182ea3c2a77fc2ab01e200fc1418efe9e7f3d8c7cb4f3d8936116a78cc4b309953c5e20a850c82b7012c0ad4f0b82261b3a114c2291f061002254c0ff09511a2e0cc868a85c30aa41704eff80fe3dd277bc05d1e7d))) (q (q (ReplayFast.packedGroup 6 0x6342514b218a8a06d2251c08109461a647fb84271cc5128e158805d1eba1ccc7c4846b08de16248298e5882b735ac7178b210d26056c6948cf10072128a720cef90d21128e0408195073e040c0d180871cbe03e4158805d1ffe1a64807873301be3e62113c06900de089c6ff8bc300ba0aac07b84a319d239147f08d271ace065404086fd0e661a647fb84271c95128e72280f71ace0204155805d094636640c68f970d321ccc37ec47308e2393433c8e48894703dc6b3808105560174043810309461a4c69381951e7d1a4e0d18f7c89473f5c23780671c81089e34984a300d201bc1138b811aee3e9c6be42278d26040c7c184a300de1bf41134df5a01e1a6258cc3b31df91bf658c8fe1009603ac8358e6520163e9c37e816f014634fc77984131fee105420d8ffd1d3d342e1d983e68dfb09ec025818d01d601741548083016e115c25486fd1be219e46858df48dfb0cd437e500b9fc2399413d906b009603ac5928def1a720cd437e816f0146104c7fb84150ce2161410f8eb980620fa258ccb191d723e9e07580d101a60aa421386071fee1a647d386a09f0707746a64ef381f63bcc8058427084a3ada779c0fb1d623ab420984291fed39960c680fb03b60174154808304ca1cec77986f31f1a16247d08fdd1fee11ac1fb841508223a6258cc1591a091a4e251806900de0dc4732869316322e048128cb71fc234640c7906b1ab241cc0b78f831af940960ed82a91f2e1a647ae8fa9044a09a466cc31106c11a4e73284a300de089c349804b009a3362779c2a9010609947ce86f31f1a3e847ee84951fed3366835905b02e23362349c6931de62ca48358b231be53bce7f0818d01f641ac779827b015e05bc7c18def1a3e109c805c4131fed3e0e07d83351f063fdc2138b2516453e0e07d869f0db606cc1c883571f063c2632086708d271a4c75cc1591a111a4e0d686931de5399625181db055201a403781dd16322e046a681a3073e07240ad816f196e3df401c8d19022241ac8318f969cc30aac2c686031e1240e2251c14d1abd01a603780691c06397c043806102023e646b580811c5e0ac40ed805d008601ec20a8e630946367c0c680fd1cca09ec05984571dee1ccc75c871b035612942a18e609f3311c47cc81ab1cc1399615881db00ba099439d8f8d1d723f740d584711cc1128e08080431cc601ec20a8e2f0562076c6b58061010e068c1cf8e5703a205fc0b7853d1efa33c46948113032a3ddc1ac8eb90e763e2413d86ed01661c8c22b8f99094618048178e649f3311ac23980e9059e399275cc58d0b1e39948268e5880d301bc0348dff1d7239127aac7331ea93ae607f8d6701020aac02e804302020184043807b048a10547258dd10c0e3ae413d80af0166115c7cc8d99031a3f7c7ebd0171fae06ac7244fdf8e66402a7ebc46b08e603a41678e4c9f3305bc0eb860701fe359c15581a3073e07447b3853d1efa33a42568d2702261c7c38e8721032a3e947ad870102ce089476382e29d73075c15582df0dfe3e9481c858f1fad01a60348d5f1aee076c07f82451afa35643038fde80d301a41134eb383b6010c03d80611d6609ec12580af0166021c1e283d107a63ae40a5802d043d3ae609b820500653ace07d902b1f39125e02181dd01f606340d6814d03b601741548083092e3ef47f3869304c9125e0ee806f010e018436e8171008605340ed81ad031a125c349c27b1f31125e07d82a904ca3e7437a86db1cf20b6e24b81b4844f07740a6806f044e0b6c06980d102022fe407d818d03b6017415480830d263ef43998fe70e021b54132826904f609f41ac8b9d071e0cd41c886fd05c605bc30281b717fe150c81a42db80de05340ee822705b6021c0c681db00ba3acc683cd0717f13ace588804b01f60aa40418fbd0e663f9c36a826504f609f40578b9d02de06cc1c890249a0f11ac238846f08e62fec5f68bff0356019c81b42db9fc2012c1228eb902de091403d80fb1d661054043818d03b6017416d8d069d67076c1548005022a347c69f827d1ee20992683c0fb0552020c7de87331fce1b5438d8265036609ec13e82d9016637bc22b84a685b701840ed82a908d6341c132827d1bde11c42398df105b637d2683c06101f606340ed82a90de61bd47d28f610db63e240b481b50a1e149468384311d6611bc24b8de91fbf09f47ce4eb39d6606ac7574eb99fbe3eca75ac18d0dea3e347b086db1fba05a40da846b0a1e149429e8bfb035614ea685c4730c0a3ef439485ea9a0f341c0d58eaf0a8a3ad2683c53d08d603a41678d0708e6151475c4d078a763aba36ec46b1a0a11c42398d071a160b6e0d59036844f06340ed82a9044e04045ab8bf902e2044c7bb835901a2034c07d818d00ba0aa4041838f072206cc36a86dd0e66181423882daa06b19e45fd46dd81a2034c15486dd0daa3e9e3808fa7201d408e82a838e99973dfc5b5422783b60aa4113826504fa09ec0d68ccb173a01347ccc183015d332e0d69034844f0aa402e80fb010606347c68fdd044e2fe4349c47108e60b6e5fd867917fd089e0ed82a90de63e947c480fb031a01740418043048a089c7ce827b04fa02cc6f98def08ae16342548df50cf237c2113c2a900ba03ec041818d1f1a3f7437a86db204605c40da84970d2507760a681db010601bc1b882db01ee) (ReplayFast.packedGroup 6 0x1bc0b7806b0562076c041805d0e0a2fa459f835b032e021c13486f31f1a3dbc7ee83f508d62dac58fc06320791c1603582b103b6020c02e806900c21c14646835b032e09a43798f8d1ede3f741fa846b18620684074836b0eb51c1615881db1f6609ec13286f31ede0bcc77882471cd60fd46954257832e0654698406f80d601a40378be906b60dac46a406f85860ac40ed805d04ae01bc649425782de095a365c197031a36aa289c16f1f6602bc5c6804b02e22d5a039c06900e60b8607181c884af0b9c7d9407385d20e8c6438fb317b901be0418c8d19360d6c0cb84731f5501ae0348d5f1bfe01bc5d8806b18d201cc36582e11b221c140c680ed006e3ffc34c869b0d3e412c35386db012e06d412b816702d6045c70e85430a250b860348d5f00de2ec40358c6900e61b2c16080ed006e042c1d081a30e0a03247ff869b0d461a9c391809704f60c1c2ff8e1d20260b84255470580d237fc037806b18d201cc6af8bb10d9603b464c8dc704823822365c16f02e636440858e6484cf0ad4388407380de2ec40358c6901da37fc6af8e151d6a357c6ff806f176201ac63480ed006e01a47ff81731b22042c0ba8ce102de38540cb835b056603b402c80810d321a8c7d487050e661c8c133827b012a01cc1c083070bfe388c70e842708e212b4710853d034a073a1c0c39107460e0436b905080e70b0c039406b80d20414043806f1762357c6ff8b1f1c06364407a8eb31d6a3854160806b00762c8c6e3406b81ea063402c808100d63ffc1c886990d3e3e8482586db036a1b2c691811502ce05a429183591c423bb60d5838e8d97018c0d380e908d61c4415a8e2502b61b2c70e4ec180b23fcc3994eb59cfe1a647ff8005000e1b3a73fc35b0566412c7d48e7f001e09a2759c10502de05c4670804b015e0a6458f86709c07380c7044e7187420b04082804d052e02cc1838e518ba619c2701ce7100de2ec40348e5102fe338401c8eb30d32380a759cd5f02260e8c6ff904b1cfe385416081a30d26348c1c7819520e939fe1ad819702cd39c60b78e5180d204146af8dff00de394470a8e65874239660d181c89ca32ec47e28dc700760414159835b1f2a1bcc7d08e039ffe03e470e4d9f8baa0a8a037c06f1c1135f60d5815a9ad73ecc694c2990ce133c60a3814f02360cda640c545094901be123806980d201bc72846ad88f63bda248c589081901be034806f1c6d104e1dc83ea85b700dc0b9806a83bb121c82f415b859e3bb20a6c487082101be0348d6d029a076c155806f04fe09947f386ad01e2020c02e806903ba06340b98fbd013a39e42488f9c80df01a40378d6c82b33fdc80184a480df01a464381dd029a01a4037815b17ba056420982da89533e8c0da4413882639e47d38e7e88270564025818d01f6020c155805d1cf2399413d80af016605bc22b841309523fdc73e8415083639c4375c3b3092f121c77e415982b233da16dcfe11a55056e16d8069029a056c0ee42db820201a424b415b82023aca034c06f00d2056c7018d6b1c5e320404082db1b3e06340778d7d17a200dc3758cf11fc239646944e6381de1a7c36d8395036535f66408e03056235ac6cf817301de32641228ddc99330a047f742db9c5e35ac64082db17a203b401b86eb19e23f8469481951cc51bae0ba8113006e03b40ed82b11ffe1a6434d8fa91e8a0994134828120b90b6e71782b11902091472b8ddd02de0a047f780f31cbd056e034806f029a0aac0ad80fb05b6359c62081db04fe09943798fa10dd62e0439fc0371ffd1bae07d8d6703b60aac620827f04ca09146ac803f1ee235f216dc2db0dd631cc01b8173031a03ec1b8806b1ffe1a6434d904b1e8a32646748fe11a4e045439f8ec702cd3266089836f02661bf6186835e8dd70aac0ed86eb006e1bf2375c159183e3f848358c5f066a03ec6188159183e41ac62f8e65193209ec375816f08263f347fb46eb80a205140a7802d09ae087c64a83d7085223ea1ffc1db00ba3ffc34c8f5d0e661a147c4846b075a0ffc76042db81f60b6c6398bc302e60914375803f1ba11bae15582451c9637440eb8283012e1aa435686e11f4a1c04100904520710b6e0ed82ab00ba1bac77982db167e2dac01e8fe116ad0b6e07d82db1fc230c413f81731fde091468f42db81f606b416d46eb83b60aac02e86eb022a020407d8b3f04fe05cc75a82648dd7076c07d82ab048a1bac7ce8f3f02e63fbc82c86071be53cfe6498c5f04fa3e743038c9885b73eec79f82db007a3ee216dc1ad1f76063404080fb183e341413f82651f3a1bd47c686db05b63f7279fc27d1fde010460f4ef383b603ec15586fd167e3ee40ed82ab04fa09947b88c988dfb03ec0b9827f1f5d056e0a682ab00d201bc0ad8d67188235340ed827f01e209943798fe71f421ab437e8b81006e01b439e8f9d093635da37ec2451cae35640b78fee82b70534034806f03ba31cc0ad8d9889470fac113c5d708d1056e0ad8bc3034603c415582271efa349a113c0371ffe1a64040805d032a1ccc37e8e4482b703c415582451cae37440b781d7050600fc04b86a90d5a1b847d28701040240e416f85ad1c9505366af814d1bfd01a60378069044e380c6b58e2f17a2056c6cf84a31cbd398e0408e59822a0ac40ed805d1ffe1a647ae87330d0a41847c444a381ea)) (q (ReplayFast.packedGroup 6 0x2c6c59385658a4e06d225acff51fee0ec40828de3096a2ca459144b5884e39e21d8c2411be6109c6f7437f85820ac41d081a31bea3fd47ff837f0072378c7388fc502fe2c521bfcff503460e84082808705821c147fb846b01d2019c1208de9084237ca08bc06f00d601a408b8d71076212d42b2837f0d31159639f8c40896b01bc08b806900d60ec462082b103b60fdc13282811ab209046b643b19ae20ec40c88d4d06fe1a647fa8fff1ab200e47e2817f196d0dfe15881db1eba3ea4762837f04d10ec66b883b11a9a35b415881db096a159434c869f1eba3ea436d8ec5200e09a22b2cff50482356225ac105056205bc7e28d592022123e13d83fb809e02ba1d8cd71056240643748d1886bb01b47ec8098869b317c0b98d8484af0fec643415d834240720a8cc311ea2329a08bc06f00d60ac40ed808300ba01a412b815106ba065c3658117191a00dc7ff86990d363d747d48f451f1209a40ae81610dae1a1467f8565026a12d41d8858f1d2d045e0cb86cb0562076c08b8f6719fe00e41a68ffe86bb01a4035806f04ae0ac40ed808300ba0d741fb826906b6323401b8fff0d321a6c34f8f5d0e661a9c36d8f8907fa33fc36b8dab02e602640da848f1d250ff682583fc87ef0ac4041805d0de63e347d08fa51fba3ffc7fb8f8908d600dc20a83f70b121044647435d80d201ac0378257193639ac64d815119320ac40ed8ff5069b1a647ae8fa91d8a3e24134865306ba0d3225cc2b103b6020c02e8113007205c47ff86990d3e412c34286db02d206d425c8ec099370ac40ed808300ba0d6c75a826902de1bcc7c68fc51f423e947ee8ff51fee3e24235841507ee16242088de887fb044c0ba868502d215941fe84b907612c5e0ed8c870dae0fee7a88cf684af0ac40ed82571a620d6c75a826902de1bcc7d08ff51ffe347c01b8b1684af0ac412b8f4d068e39ac08a83fb193309046f343fb85623d341a381db0106017401d8ff50d323d7439986851f1211ac1d683fb0b12417c7464b179f8a30c208bc27b052e40446f3406f80d601a4037811700e51a962388d76822f0ac40ed811701a20424082810b167e2e340b9818d0d4a2dac5ee8fe10dda2d5c1ac81131eed1a960c682c10562076c08a8f7706b20e3c1ce8bdc822f045c6658bdd05621a9459f873b171a05cc64c824117391cee1ce81a30dc3409c38446a5873a04540ca82c10562076c04186a5171a1b847bb8359071e06ac5fd868b08e22fe2370c39d0d4a021c0ca82b103b6020c02e851304f609947c68d071fb91a960ca82c103461c140438d06822f045c35282b1048e1b840b98da68d4b0ac41d082470d4a3bc40b786e19932090c6f146a583460e84158902719321c2437041178d4a045c39d46ed834e0b041ce838e822f1a946af8061034e0b0404380e908d60ac408b818d033236dc0ad84871b7636d46d685911f121bb438585e90c0236e208bc1a705820ac40ed805d022e05540c1473b9abe091c0438c9700c20b04158808300ba1cec64d8d1b162e06ac69e8ce10d6e1b6c0da85431cf133860d58ce11a79326e1238087192e018416082b10106369c58b81ab1cfa33843454b178562020c02e80e908d61c141c88f528e77091c64b82c10562076c02e816f0a26045c13d81ab0e7605bc021807b19362c5c6b54c9b9cfa410c26f84311cf5325e0c681951a351a9635283a105822ffe0d1838f0d2a047c1b647058562076c041805d1f7a3f9c7e846a58d4a05bc382870983460e8416082b103b6065408a86c5992e3dda352c1a30582395c69582b103b601740ca8c87022f018404180871f6603a413d846b1f5901be03582b103b6020c02e806900de0424082810b17022fa45c68b3f0d962fe41ad81730d8a3ddc1348e7f036a00147c686a51fba123c04c406f80d201bc039cb81048e35b2037c06b0562076c041805d00d201bc03986cb09261c245f48b8d06b61b3c3628269022e06d437a8f8d1ec23f747f9816a8e130ac464c8243048e378a370c2431a3d124e04682b103b605bc0b98fbb171a36ac022835b04d21bcc7b786e107ea346c7e48243028a3614191803f050207fa039c1db070201cc5f48f511fd22d5c36b8b6a80e70ac464c84930562076c1ad86cf04d2043c3798fa50d2a01ca1c0c08d0562076c0b781750a4a2fa4373835b04d21bcc37a8f6f0e120fd41c08eef16d5149669182b103b60d6c13486f30dea3e9438480731de20e8c1c08cf680e7091c8288ec480df01ac15881db01060174034806f00e61b2c64d8be9167e2e341ad8fe9010e1b141348b6b036a1bd47c680630a7a3d847ee816b08d6143c2928bfb03523c0c0748bed058611f45ff4c9b80d601a469181db0d9e3fa408783f30e0b091c695407380de01ac15881db00d201cc5f48b3f06b61b3c7f4826902262dac37a8b5703421c240bf8381039101ce037806b03b601cc64686cf1fd2043c34a8c3080e701bc0358069048e01cc64d870480e701a4123806f00d601cc64dc17f18d339ac0ed86cf022633da037c06900d601bc6348c9b16222cfc69485129937326c6afc247190d326e365816f0562076c041805d1f6609ec1328f8d1fba326c691c2471cd5326e030808708d603a40ed82b102de3ecc13d82650de63e9464d81a9048e39f4670c4711cf1326e7628247209d324e1798fb298d3) (q (ReplayFast.packedGroup 6 0x1b1627786628d63085419b46ad8c9a16e432f46a585921a4e0f082728a4b021404185248d0b0d3c19f459b8c92198a2cac2f30749159633b83688a4b157c2e745138966145a25cc05d0e263e1c7a18711001640e2249c08508f21cca23dc087020603a21ffc3b3085a3bf21fec04f01610fd61da8454877f0ebc21083b1880240a40364381808602c21a4c19b068e054a16dc27d03b23e72134c03b00d9095e287853a82c30584238847b1d310586757846f1d3905762ca859b0c7d0546322867082330664356406f877e0ef431f406b81060acc7ac406980de01ac0348bc301f2391208bc4210b1e01c405ccf49207101ce1a383f51e9e0892034c069022e01ae037807301f235dc037807301da03d405d80eb00d601a405c8c510232054464681a307423f843708c3082a3076c1ad82690de63dbc1fa86d71861046660f8113023232340d183a1058200e4807869920de01c208cc1db06b61b3c134816f0de63dbc1fa815102ba095a05cc06f00e603e407a80eb00d202e408c81611b69046605c806f00e603e407a806b017601a46da81db1ece09ec14c82650de63e9476286d70232414473541198746419a05cc06f00e601ac034811901f203d46da80b9017603ac1d081a30d260b6c81382c10346044c1d081db0d890c961dc83e685b7068c1d086e1194d0466037807301f203d46da806f00e603e405d80eb00d601a40ed8e931a0a0d6c08982690d9e1bcc0b78f6f07ea34e40ae8e7880e701a408c807282c30e84192411980de03ac035806902320b6c0b08349167e03bc5c68bdd1fc21cec5b54349848e321c0798e78864b068c7bd42db82c20b6c3738b3f01de2e343848cca85b7091c16d8c8701de369a16dc24707420b6c0c38ef085b7068c1d080eb204e1c24695416182c203ac16d8b8d01fa2fe216dc1a307421a4c3708b6a82c305841238da701fa39e20b0c16102de1c241d082c1048e2ffc6954161848e3ecc14c903e8233046416d806b00de02ec03481610d3a0c920b0c2471cd6076c05d835b0d9e09a408786f31f4a3b141f9904e82330b6c092806b00de02ec07580690692124c08c8d5f167d0466034806b00de03ac05d82db024a0d241c08bdd017603ac0b7804b016204941a4849302de058408c814707a201ea1c0c0eb0a260a641238b110ce10d260b7852506922f7216dc06b00d201bc07580bb05b631a403581db00d201bc07580bb05b6091c5f48f0b16ad0d260ae8247064b076c5f48b6b06b60fd47df826885b70b6c7c882db17ba05bc1c081611de2324c58b8c8c82c3076c0b08c871f6609ec13286f31cd60d2469542db85b6091c5ab817117190b6e0b7815d048e05865f48b6b068e40ea037c06b00d201bc0b082db064a38da1a2c5f50cf50c961ce82c106e2359c168832519d23f846938195022a0d1463980371ffe1a6482583b102ce0d64731838f034636621d8c39d02de05cc6cc810b1cb10d166748fe11a4e04540ca839d05820414120804b1ba2075c01d8ff51ebe1a6434d869f068a412c34b86db0762059c0b48359071e06ac0d18e491b320fde29181b4876305bc057827b065207fa192cd6700723ffc34c904b064a31cc0ba83fd1a4e3d7c1a283f6864b00e47ff869b1e8a1a648258d67022609046e883b102660c941fb8d2707fb1a4c3768d9906b20dba1fbc0391ffe1a64825811306e206541af8166876304141ce816f02e239646cc42db80de38dc037806b02c201a46b38e3f05b631cc01b8fff032e017404082b70d321ccc7ae90191a4e09046e881d720720ff435842db9c7e0b6c6b3437f9e92089216dc105010e0adc0cb90191a4e018c040805d0482374472581d71fea1a647ae8733207211ac2c68e4d058603a40d490171c91058603780691786045e1238e3680df01ac034806f022e05846b682c105620e741208d591fea0b6c34c818b201d0b6e16082b1010601747fa86990e66403c35281ab1af5058616d8199031a0ac40ed808300ba0ec41bf8c511b6e00dc7ff86991eba3ea47c482690b1205843428679075a36ec2c881dd1b590dfe1d8837f05b6062c16082b107420fda1d8c37f05b606540cc818b05820ac41d883ff0742403c34c8ff70972041404382c1084e106c69f86dd0aca2ca473845659be2121c6f444b99bde2c9473843ff820a021c0cc818d018e062c16082b1192e36dc03186dd02b6121c6dd8db51b5a164420d86871f110ec60c6818b05820ac47fa8699201e0e846d3437f85b6062c16082b1073a403c34c8ff507623fda16dc37f07fe0b6a25ac699069b11c439942db869a0dc41688c871b4e0e5416d43ff86fe0d3416082b10742068c1fbd00f0d3241e21a6c1db05620fdc134835905820e7437684b50482076c15883f704ca0ffc041805d09721a6434f8733201e1b6c0d58d85069a15946f843ff8562020c01d8281186204541ff44b99fea3ffc01b8c5e896b0e74160848f83460e3a1bfc37f0562017404184b50d321ccc0ed8fa904ca09ec13483590d3e1b6c2478da70d9612e467b46cb8582041402580af02de06cc1c88307071e06ac36546dd80c6069c074448f896a1a6415881db1f52099413d826906b21a7c36d805d01061ccc8258105010e0b041ce8307071e03740d586cb0dba1c140b7848e8e0b044c0b484b90a5236da365c04b1e6a02cc0b785d30ce2) (ReplayFast.packedGroup 6 0x57c663885a82f31d64188808f0926022c04481790f7e0c54651883f087220b46fa885a8873216c3df825b194620fc322808706be0d8c1b8815f0f46061c33883a50282175c16887d710a607ec1424315811e05e43df87590622124c41d83150a261e5442d825b06be0dc43cc88570cb619f42ef85cb0abe214c42e8847011210e41e9849f10411e6632985630c511e5663c83148e8b174c23447418cb63cc2289c08b095e12cc28e883e887f0a0c63643158926023c3ac81790f7e211c188843f10ba0c0424983a5062a216a21fc82d0112127442d843984b638e218ac37106bd0c4e2ae862884b3022c28d4179892604b632b8f28825319647944091893a151a047c4931b6e1d3c6a98d610f2a1e343f18799011e32b43f0408f8fbe1d14043807d0112057c25985130a2a023c3ee8095087230dc615817b02f2096409681291c821d02047c47702be1d14043807d011231e43f587e904b610fc61b8d1506c6023c048819d0c4a0c5418985cb0d1217947ee479999461f840af80891ab6358a3cac74f1aa636dc2498d611bf61e5418880870f32057c1b18c3b1a2e09fc14083611ad2355c1a382351ab91e6666e8dfa8f2b328c3cc81510c9e124c04580890f361e546fa879e8f3731e42eb87a10f3638d62dc86609bf71d3c6a984931ac237ec71a825b0622021c013801701120d8c6368175028e339271acc9f107137ee64f87969beb096c21d8e369ac320a43b84d558ba219c26a9cd531ac235526ecc1fb1f3d359621d8ec29ac31d2c0438187024a050478387549aab1d646d5876a9aa733bc69287df19461f840af8fd49a4b193c279866299df13e4673c64d0cc51f0610a858689270d543c384930eb61f043a74c9f8c9e1b1263cc5d31c2931ae0928df48f830bcc61c808701120a8414e85d90f0207cc1a78c6b0c9e3e7c3e04c6b8cc231962dc8774987b084414e4c39810e022417d8d46985f0c2c19449bf810e061a249c4930eb520a60438dfe89270d543c38db7010e02241a788291b320e8c1cf8e21137e124c6a949bf8f8237c478344939b320e8c1cf8e2101b2022c043807d011200a44df8c39092630f41418c2f068e319261ecd25068e37ea249c233047e124a61cc087011238ac1418c6e892716240cb837d092631cc6178c6b18ee2cdc02d8ed901ee31c42cf8c790c0630e2249c589050600fc6928bbb1c6638bc02d80ed077e38b42cf8e35092630e434c85bf00d930e623c8c358bda1ca47de49bf869e3e7c3aa4829869e09ec6db8087004e005c01481451c7e0e8c1cf874b193e096c6ad8ce7187a30e46508d550c8a08dc4df8c35012a20a2673c027002e0514043815f06b6339c60d827f19dd356e12d87e8993f0e7c1d18759004e005c0a280870112354c0af8dd919ce30541418c9e99cf328466ecca30ed9327e64f8ce719a60d1c11b8cdc9aa730dc68a8d611aca0d1c1418d5b046e354a71fc74b069e009c00b81451896388612d877c995f32fc0b98c10987b021c606827f050232bc1208caa986b30ac61a834718793766043808918d605d46714c7d850209f463e4c39810e0a0413e8c3898b7316c13f8dd89c2b022c04384689c07157c2bd4cc384b6312a656c08b0a5e146a625c089195a312c0b981751985312e6568087011230540b88c4a9bff07140c24df589f2187a6f9c43b0b9137c60438ca5824a061a651c08b1a91327e6518c9f073e3292650c74b0eaa04bc3b54c9f993e302c0b98ca09947328c1ad8c9e9bdf096c21d8dd09bcf04941944de38abe096c21d85ce9b33021c0c24d55810e02246198d5304fe35526a4c4bb0a39351e2ea82a0998f096c1b14cad810e022461b8d4702ee32b21dfc475077d32ce10682a2989b021c6598d99198e05d46264cb3996635226e3c6470ce11cf601b806d1fb21cf26ddc373072d36de01380d702ad36ae27c8ece988705dc0b88c429b4f12cc2664cb3996605dc61e4d9982e205cc60d4c5582ea31526c8c04f01650d7e12d835e9b0b07b40f7863e9af718fc0f7836c9aef020c1548fbc9ae30adc0cf8710851f041414780b29adb042c6b5c1a301d1359e23086709abf042c0d280e89ab30af414681e104e134fe0d182c107420e3a023c04700f52a762de85b915392a5e2d985b70b5e2a5a69ec55f0af934e6205824c9a6301542094d2b99d20db2694c2d90729349e13e8fd285b7171c16d4d23806e116404c4d1f8a22110268dc27f1a351be638586f89a37025c7e38fd29a33167c1194d07832a04540b34c97807e325a682c2c1071d33fe80184a699d3022416380e899c3044408a8c0c999701540194ca783b20a047e946b985520b7435c8fd299370aa40ec827d04c9326623e858b0801325e22c828301363dcc16f4b6b89022daa649c299191f04140594c8d815a0622643c5b507f23a9a634c4b109d61332628c55d0af530c61a9833897ff0d54772414f841a0cda0a4c14f003205225b5c3bb08190fbe2e8861a87cb0f9400e83ee965312ec26c4b27862e0db2592c0ad030d2c8e10a833e963713a42a84b1789de133258ac1c5074d2c4618483288e7f15bc019473b86020eaa30fc4cd0c3e198a384c56f0ada00ca17ec4bb0a3d0bae17582fc8e0b17dc2fa86f38dce1552376c5f701d11b9e0e181bd01d11b8608581c88dbb13a433146cf835a1552365c1410679))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3e32c866886bb03b41ae4e738c7616a2731c31706d1354613e8f848d0f121416485fc87630ec4343422b83b608aa62ac5b90b662bf225ac4b518aa354271cc5bb0b6a16fc5804c0191fe16cc47c4b559532300254fc36d051a3c3a39cca99180a1ce46034a999d462d5254bc5ad0b7616e454f4a9395322a5c549415b80c204040ad4e19884a1514255438182020e026bac4bb0a31311631f83b90eef15cc01946f783ce1bda3b9c1df04651d5e15680ff0e9b181c771465f810204540ca8f5689cb192c330441f861618a202bc5911c7100960318061004a015c3a68b6c80af015c0128063083610846a04025883e1054012853d0a1a009429e805709c61d22012c41f0eae015c20a8025002a1dbc27286650a02398c3bb44e5882a107c3c1850b188a107c274805707ba13943b985bd0cbd311602b8415004a00541f487770cb6395a5edc6e520711d9607d8bd68e873f4c7f38d768b57131431f44b582ee05c462244a9875e402202bc76500ce39cc02b8f350ec9037659483e680af16ac3b284a91aea0374067806700ca015c5ed81110e863a3c1cf8d4b0392153c0b784b5084e386472d8ea5055603dc7cb819d0d32412c399852902d235ca25ac06700ca015c70d8ea71cba3aac15580f91f2e067425a4e8f97b6019c0328e8f1c363a9c72e8e91055603e47984e8f80ce01942138e191cb63a3c15580f71e612f6e033806317b53a5e16c839a9aeb3a5c6ba86709d2f0e8c20a80df019e009400a8eaf060e176c2ec83e89ce309042c34d75882a3bca254c7650952019c6d78067084e36c25edcd35084e34da254c4a917b61d942138d750b5603d401c8e711d2d2f6e29e8bda9d2f019c0318d36895335d43b285ab00c6019c69a818f022203d401c8415083e3ffc254869b0a7a3d1409a84c70a0d35d62d5806702e235cc2d58765084e05c40338d749ce3063c2544bf1831e03d42544bdb8a863a5a3bfc1770efd2c3e04181db0d111dfe07780988ecb01840338bef0eca1ce45f8476589d22f6c738850100c2019c5f78b0f082a19c4760876509363abc3bf4ec18f0619342e98f2f0efd39c60308067161e10547604d018c6a13625edc06100ce2f6c0308067082a03740678e7917e214343a48bef1a0239c45c544a989523ffa777c6991ffd3ad6141809a97bf096c763475780c23ad43ab8eef17bd1d5e75a841b0ead3ad6030806717b639ce75a8e729a03150c3b7441f80ce01846808739083e3cd45f7441f883a107c6024d019a023d3479a4d0180ce018468045ab9e2e3d242d58ea29e9f076c77b4ca78562329a7a6c42108363af27a4c5ab1e6a3c5a79fc2b11f113cd60338b549e63066c80c4f178b56019c0308c0117ea019c0308c01180e019c0308c01082e3012785c5d50ce13c0e1c78be69de7009400a86450c860faa778c64d0cbd3bbe2108e829d6b109c73a45ab9d6a16aa760c671004a00541f585d707cd3ad620a8025002a135c1f583e70bae3b02065c64301953a8e20d84211d6934066008c068c4318841944b5596aa10942138ea896ab3a8c2148ea68b57019c03085ab0ea32d5468084271a0516ae3a8841b0b551d46030875116b13b162b585869d83008400a8dc702953ad620f8ebc8b57108468645a78b5618cc2d34d4b81ba033c0e84c3f987e352c0ba8c4e987f05dc0b88c3e9d2f3ad421384251d2e10543a480670a1a3aa275ac4f100ce3a5c0308bf1082a1d242864eb383ae392274bc7491d2d3abe01280150ba617441f44e9780c2106420d84171e2e301a735c3af08812dc65b88b4b165605cc5a44b719cd62cc40ba8b709cd705dc0b88b2e8ebb07ec2bf475780ce01845ed841917c51d46033806116b610645aa43b18022001c1d8474d80ce018c0308b6f08322da23a4cd15025a39ac74b84151e5a13a406e80cf0ede07443ae850709321d941a987510eae0c2c2a481af0e9a1d2274ec30b0f313a5e68a84e90ed31d842818f130ed13a4e2ec86709cff3fd434c82230e6539f60338061086939e63b784f10ec139ae7358d149ce30d540e84e6b89d2151c3b7474d86520c9c09283dd0ee607ec646874c9ccb0b441264e639cae0faa72cc38507511dde3bb83f90ec1395e03380651c9b15ac2d44e4b9e4a195c1ce8f289c930aac77b46878d0e40e2722c6390c7a07c2720c11b030538fe0eb8e39857240e271bc4a51a3741a438f46d18086040403d440d89121032355c0e501aa0742007c46308a100161ad827f0d56059c002800f1a351aae3688f611fce1aac1318007012d37ee288816c9a370aa468d4df580b606747de43c3878618fa115c2b1045535a626b84349ac7079c1394d61838e15526adc4850786113a6abc15f198d354e452886f025e245268bc0631ef1218e43d809510c5345632b8f2299bb17bc636c65b0cf530ee2af85789857068c67448478b6220ee2ae857888bf025422f47e3863604ec19e47e18bc2158c2e447dd87920f6c01947a3803241023cdc04f016d1e566fe8e090b8e384a289c513011d152e04380890bb2086c1514513810e022417984a3841a0a7218ac20d067d02e605c806c82f314842a5408f8eb605e4047874f10521d2c249831502be3b940438c3b012a140428287670873022c043802b002e128a18accad0ed9023e0bc8759011e0c54656883e862b1efc41487a30622) (ReplayFast.packedGroup 6 0x40da508ca8f15220f7486383d70a1a28446a5812514d213cc6964a6d86d20dac04490d694d304943108e6c942314341918a6914220d5c5418a6d093a3a0286fc08906d539e606f8e570bf9352e1c284d90c6a432433e818309163ba2548c3e3079e0e4454886571a2a42e426b90c3137e060c6a590da95230f8c1eb83cf07ba2a3c1c890dd152239e486b84f31cda0da41c890de95230c8c1c883570a1a4374673881f21ae436c01683f3152239b60928d2d8652189c1858a30952334b41c884d9095e28c45488e6d21bf0e3450a4a9186e20d1c1b386f71c192a3e1ee83d7218e2a3c54890d919cd437606680d703a2366286dd0d7211d436627a88f495232a4457250d7863a0c7c0194a8f951e2be2869c36b06d2022431b90d29fe73fcc8644a47870a0e9a50cc49f1d9128462798a10942b060c0c3810303a128467678a151422359450c4a31948e28c452d90d58a463b72869c38521a33c7c867c36b219b0b2433e50cb891619f27a3c1351e8e06d2864c3850cfd2a3e7dc8a8ea18f190c6aa50c587ba1ee2861c643063a15bc31f4a9195f62acc54890c188763cf285fc2371e5142f624e85230a8d3ee63268fb8a177174478450b98c6a134479150b78b52169485ac4891df942ce07181ab1e3d42c61858ca586560a240468ca4a15f0c2c856c329073604940d68182a157060c854c12518d1429e2758f1282fb02540be50a58bbe182a826c2d90c192b5e4cb8a7315522b5c16c849d0b66183a415c805209a20aa851c65b18894286019831d1889427e141832c9f7f07ec7df4b03876a114a550caa10b7216fc54a4aa1960616f45504a438786290a84ec63b0ade423a84dc04b015d293657989a3934607ec7b68a4ca13314042a8509783f634f284ac1fb0af9424e52383c3133942462b9863ea11f0db41b4908d858e09ca845c6451ca1422659483b5210f014c1f450858ade081c2c346218c42198a841c5d102a108262b782090b0d42060928b10a0ff13a426c5055a0aa265a814d029072941f630c85a7047a10d281ec2d12079260676781fb130141ee2e98612a0df121422850678ba63c22808d06720de0fd42e99010a0df419c228845301ce0d14018863720de1754139836ca0f3192c33144f789ee3c62835c62904aa41aa83bc17508b941ce0fd8e02a0df419c8088450a0d70c241b650698c6e18ec2d150678c5e174c830506389c6309282ed05d146d41864058827890a209a82ec30b1aa60ca282dc3010c3141661c685190c6a19fa39fc4e91a290f862c383e10e7d41560fd8f6d1475414618083a4a09f1cb4388504d9ffa111c40285190c7a0da4163846307c209cc0c28fad004630aa822ca510786269a821c30301d14106695903f860618627d6c0a31f5940f60d6839aa05b0c0c816503b835e228a81bc6570cf513262648328a06b195c817c5051e4540ae02680b6a0530b4430c43c383f63db21e0c3c1078520ae41588491d463eb2813c4af09993d267a48272905700b4017882aa04b025422e501d8616402a80bcf2713d5404e09783290c4e133a6d5cdab136d40462428612a01f0dc41ca500b83e60c9a804c253200f0e041524cbd997a33440b98c289ffb130c28c4ff38c6e3c327f7c4b1099d3fa61dd8481089d3f9e18584b70c513f660d1836a9faf0db4318867085f70bec30d4fd5835e24a27e8c2f300f609327e6c08b1d9a13641da813900653f262dc85bd13b121ce0d788729f8f143426c4fc58b7216ec5514fbf8b7615fa7dcc4f50cc513f627e8ece903f009440f4faf824a3c1a52ccecf14b13eb60a581869f5700bc7d3c01d02953e760e881849e930af47a44f7983de3de27ccc5230a9105f60d7817c8abb15742d685789ea70bcc7a94f978a0e3b927cac6590b452d5632b83448e732d5439c4f91825e219258bc4b1162d3e2607181d09f0713cc6734f7b89d6132a58bc12f162d3de60f085868c5f146431786709eef13bc6734f6f825e13327b3c12f185d327e64f8a4c95e316dc5784f59825e21b27a9c21105493d462dd8c3a9e9b06bc24f854c950f13c45434f498592185279ac1e7058a09e2798c6570cfd3cbe0d78a829e2f0bdc30d4ef385ea0a9271bc4f91159386607c8e36800b0ab4002406b832e01aa63ec0f91c3113962d784e498b731f462d4d7180ba35c2771c0f5036901ce15b807282b7021c0ad4eb5807e3ad2587c05d161d37ee0cc8dfa953b16bc54e4d6d858235b2768c5d30c35098e15982629d8303f47684a6b81f629aa3bfc03d0efd31462d68c509a330b3468c4eaf869e2c8a364c2c50d913a8e3a9884901653a4613982c9057a1862425c2470c31212600d801d105709cc073844e904f19ec31a8518904b16441d8480b88a2113c1e08518900b146431e836c8ea7034c06a82730062113a1afc35f0ea51fe624582c901d11fce24187b9876a113a3d9c5630b9d0d7e1af808500fe11723d6c4ff0aa117360e285548a4b3c8c2d18363890e0ffa1afc08500fe020c1b185d90ba2175c413882b0f5a17343f085cf0bbe1de4312865b0cfa0a1c1b882d9100a0d7c3f943638a4a01fc04188250bb6174c3d9884b10920a1c16c880b0102021404185cd0fc2173c2ef87790c4a196c33e8363070a1fe2292c7b90a4a176c74847b9810601fc0fd82888a4b14943dc4e918a4a209a3f9c3850fe5)) (q (ReplayFast.packedGroup 6 0x32c39f883513b920de27888f09067240c27c8ad308a620da3a9c75302ce1cfc27c8805019612c43078539099a049450a4753920613e43a984e91065202e27688f48ea713e484e8643062e398c1b68f0f067a20143a986770c7e12bc09284cc8ea7146c4058ea30ea603947ce48378a1220ce731838d08a60c5c1b686f7211e00c4011909d2182183c29b86770cf234ac2d2807920be10d240dc549035a42aa3f0c3171e1e42a419e460fa0c2146a27cc0cb218e114c31084f902ce183c4fe89f313c227ac4ff84b3219225c44e382d914e1183e864860f13c625d450389cb093a41342ef8d15206e13a451d460f8cae183c4ef896f13ee271424e904d0bbe178481b89f50a4b15ac292460f9aca227227cc317157613e44d384530c1e327c567460f89f2269c18b881508a620dc4198ac3154e2b4421d82150c1e1f8419e8acd026e196c3ee83c9103520de7bb89a689f30c5c55d89a7062e20ac40a84530c86291427c89b3132e20dc5548a73142212748268ad70bbe196c2d285a30c7e08b486d44f988a62b6c27c8a58948b269c2298a4513662442522ca4508a631ac8568900948b269c2298aab158e13e47678a449557114c6358d65155531ae4d389b3862e0854635833c934f20147bc83171366269a53cc48b0a75269e57d89a71b5629e2538ca711db93de67bc8ad3124d436e1de90da9ef33de45698940a15f0b6485750d58cb619f2869c351025942be82683950bbe0dc47924f799ef22b4c48790ad88761cda835c5df20993de656989429b570b648078e6297ff10ec4874ad3862e26ce1a986b092070c5c2eb8f7890933c3c19b482b827a087419e469182963b0a310c3230c421a44415866906aa2ffc31b8f0f211e0db40f38433049d20ae22980cb15a51a460b384530cae1a4468a85071362146441585210e911a460b380cb136634542748691109223844818925110e127416c854714e30e5429083711e6121260658a711092359446e484981963594441890d109222ca569d0c106120ca40928ab39d862a16027818694e33454274890b217a24fa516c5071a29284e31b8f2893cf10ec3f049e585b2182a4dbc01b005a27924d9c1670196114c68a850711720c2c194812507b63b0a4d8c63d0986423c00d89e49057437484e86430c7e430c18f87dc8d2342742e88f790b0e0c2480545cf8bae3c220b3c4530196059c41586210b9e279c4f88a011416127471b854c8b9f114c0b380cb105618842e7884509f22acc41a8690908b34944d845cf88a6173c310c8050c4120d624e854c900b0e1486946218196059c229882b0c4220d485388448a9b15342a381ad0a4206144028ea30a3521164cc8a7515be212451f48358c42032c22981671056269c53c8afb05b242bc528482b906a20ac860863d0fe61472362c483089d18860b380cb08a61b1467784f30c411b1632686c51089212618582d92159211622989128c4318847678a128c4318840928ec30306006c0d6908f072e18f41b8851d10920daa307ca85132a2a9c5388ad1093616fc16c860e906b17447bc83db079218f418e831f01c2113c28e482b9056146a0b3c167106a27e42298f7713d120d62298167106a27c406589e7140212cc86a8a08906b032c0b3883508a621144db8a2d09f23b3c4d94ab39d9e26e251dc5210a8d28b627c8690936f35944ee49af8bbe19ea422c4531b5627b2420cecf136d20d622985cf9eee27aa26ec5f50c25059e22980cb0b9e059c5648ae509d61372264c4c90f311376229816703f33c4c5644167906a26bc275816683eb08b42d44167906a26bc51684b302de0d6455988451082269c76e8a511eda0c2c0fc81f5065213740b34a2d89d62be24d7cf19106b114c5698add1aca2ab22e7c5cf106a33bc2298910906b114c7bb8ac28b9f032c7bb85ce8f67158c83587b29063174476245cf88a6173c4188d651a4a28ea418c5cf08a6349451645cf88a605bc1ac8835106226545678aa7087628d4185864f06520c9c0fc81f502ce188c2e7828108b9059e76e86291da606642b3811302cd1a4676789ae88b710ec24c845a82cf059c7b08690a1c7423c00d8ec2a183352c8474ec38306061c08180b29a97006c01883e694d301241264a118ade15b486d49d786d20dac4eb831d01bd27960a58a9093af007c536481b805a13148614819a1ae0d9a06fc0df21b5183e3078ad0902b00a4847445388a6204e18b87cd82821f2e787833c88a7114c1e783dd14d20f8c50886572172430c76187ca88a729a41f183d7079e0f742298317028226fc19e820b21b60094409881b1032359440a47cb8f9a1f2c86d445387ba0f5c53490c7079e114c5088d4b0a1a438c4f290e51d5a3af44eb8a0913ce10ec4fc49d793ae27926a5c9f313c227f44ff90c113a5275e4eb85bf1a95439624e849f139d3de68478f7906d9438e27884f313b5432632b838521923c94245853b2167035c8594ec3913a2284761843b115126ce4db8d65136543862418485206d431610a833c9cf3038c1c68f1e9cdb13c444d4d4b939e35944e849e593ca27dc6b28a0681bf037c1394d2d89e6228a548ca1506d22a3e0d1818293af281c2df89d694232844534c4bb1aea14dc862851c94230f8c1e790c70c86284432b86710b02345485c863f09ae430c18f89bf0306038486d8ee91cf2) (ReplayFast.packedGroup 6 0x28224d8d05513d921462748de709b118867c183d50c42157c2cd8851130619544d88fe7133926c609583090c7a35d428e88438a6e379c4214851a12e1882421c1870f9b118c3dc46218b360c5c428459b8f9a166c3108167149918862cd888902561f844d887cd108604ac191859b0c8a193433083c30b5e16e45258621096e337472885211dba28ba4d8c7cd0b3626c23bbc5710eed210e2cd83d5208a1f320fac57303e91f363e688431a5a26da3e6c7cd1086166c4db89cd89de244a4dbcce71087166c1ea8a010b360f540958141067a210c4f588150ad1166e7c1859a935f07ec2e5484d8a4226ba2e5c3270c4a15f22cdc3d50b362134428836d04aa26dc2af85cb03f625c44c149b7935a284452d45cb90a2143c095864507aa157c70185cb136e3db44c149b7939a0a14313830b0c0628c472889b690a30f54456484d82560f542cd87e1133a2bb484b89f88fc30da432284bb1aea19dc27b459b8f9a04aa2b4c213040a159c76684d9078e14322b3c205042600ca16bc2cf0596169a095c59b02ce0b5c0958f7715950b5e09581670b3633bc16b437b86960e541108e6485af349451b412b8b360f540b38ad5100a059c1ea87e114062bd44d5812b160904c653e837114ae34a41858b070f322c0466e88450a42174c76e8ab8825729f4428884d14ae13ac2588c6913c60494098812b0ace15a40c1868d035a0e5c2a4839b06f20dec29382d70e211f860b383d50fc22bd24dbca0b078629723a9ce030c1609f4503474395de3944557460f85521d0a2cdc8050b36183c3a98f7707aa2be45008a51103712c42af89e28c1f183c677860f0b3626dc27583d513be206c84949df93f238dc40dc523103526de30784eb0b3626da422c5ef0c25183e2cd83d50c1e21144ef81fb1a4a25f24efc4f31d95183e4cc89f103f63db451f459b8c1e3ddc2cd83d51261183e489859b8c1e0f542cd8f7713be249a2cdc60f07aa247427983170c8e166c419499b9a52224a307c3171e1e0794847802306da1bdc731838d0c8e266c33885d30c1e14dc33c8ce910960c0c126499b8c8e059c4cd89a58bba19c24cdc3171e1e423c011836d0dee398c1c689e119d2028c0c2810702160932310c99b13490f5631083d50e93059c49446218c420f5449646218c4243243a449eb805a423a4d8c3c31481266e52783c313fd26562818d1492e73cc44fa853a8ea71d4c4f5474987aa1d244ca899b061243744b981250652228a4cdc6410cae13dc54884d31a29265618b814115211d2632086570c42157c1ea883306120c5c3a48753064e07ec4cd897f0966278a3a9c995078628d23a4c9f3136a27ac25990148c43201432081670c4212ec6ba8ca30a3a148429b853912e6195c3a4813f0ce213dc86b875308920dac2ee838b0cf2261e81f80e88c4318841918987136118861ea8621114528460fd90b093c70c2c80a49d983f63142335c3530cd527360fd8ca49393157c31449c18da209324c3d0dd210225ce0c18a1501c6068c78f44f79af6423a1eac80507a9116e1ef83cb21ad0f561ea845b0c8219c42e9816709ee25cc4c38891126e07ec7b688c0930f261c44588f7093e42ba4c3c9870b76127c30485df206e13c451d4987910207ec4c385bb1395261e7b688b092e713dc22d86410ce2174c0b3897314f6261c1e18a1a92e713dc1ea816712e623924bac5bb20e525ce43f81fb064e1894185857b0b76283a27bc3d508b6190433885d302ce13dc4b988aa87070e0c2a44973914a22644ba887889ef13dc18b8141186113de4f183d508b6190433885d302ce27244e0889f12e6276427b89f692e722944ba896d0b7625ca4bac9cb0b76226a4b9c975187625ca4e5c2d91a520dc48528f2493930f5432b83530a0e19aa3a9c31d06ca1d4a4e0c9c1139627247a889cc940f157c2e549e388b6195c3208a07097635d4651851d07be148429c84490e92285486b814113c5281e1ea8a2c8c430c5c31049f59e4a122c79849e393c22054847836d06d2006c011802d058e36141c680e909763eb24f0c537088e146a1eac83508b6437468a850313620c7c73c8a1507aa052a4dbc9b1063e114c0d6863d0a3214842a449b1936e423a48cc067208d240e01884c488b7201422d454d88763d0227cc1fb064d116e0b3845b126a116c27c88351232059c47b8903093235944d889210976153428e84e9211126c65628a870a99116e41a845b1152223c1e188be88b720d448c816708b626c4481849913c234f40fd8d1509d2153444349e189323454274854d114126c648c88350abe226c84a888088b726c422d8902870714841c18f30936335944d844f9906a246427c49b19316287c1e189ce89f3131c0b384f91362248427b88f69363277c49189b11141277e2598f7a93bb0ee41f44919900a271448c883502ce345428184f913d2264c56283c31465271668a89b389d23c4a4d8cd3d134f07ec44344f9936213e428c851d211e14dc29c831f089e3e9c50a491992de345428189191aca24024cbc55f12e30c2c25b901492df34542748f189207241c44e8883078622ca41ac353025920ce847836d005a00c42628d848ea73c9416482728c433c3c1a981e489f3006c016869088a7060c0c2804b0295059e22986210ea6059c41989ea82cf1d4c27c862108a620cc0b390bb13de))) (q (q (ReplayFast.packedGroup 6 0x37424f4c5d10b0d10fe714843f1b95278662d8e2b18de0a0c6e649d78116275a4efc1ab06d1276e4ed8e3119060a046ef49db93b609f41418c7493b7318413f8dd493af0ed401949bb88ee05824dbc5c704c926c626185190d8a14724d6c6371cae435a4d5c1391521268e76f8833026e0ce24c9c03900d9260e27990d8909f048431f48438b0e18ec2b6856f067a20de09b803290670c6418d803290270f3c4094815859a08ca409c1410f5513e627c8a148f571f8c19e831900651d260a0833e888b111447647439d9a00cc09c84d88cd713ac41b411b8236047431f44f9834a060a27ac1d10301116e37380e908a702840c2444589de237a06fc4c1089d005600a84e91086037a0b3c4870869037e00a84e90256037c2ac81670aa106f623483f5088a3bd20b3c12b1ca218c40de816681bf005406f845307a23ccc00a80df08a6204c1e8845a88a7037c229801488b713d447e88fb08b6226a276c4ef1109114e277845288b716e483944538c9a38d448d41c389de13d447841678a66070c3a140df82ce224c0b3812b002a13a481a87ab09da221406f874f08b5059e0b380150cd604ac27485510ab242cc299852f03861d0c18484f908a51d0e1b4908f102a0db2335c73f0029037e3a180de84df09bc48e44ed89da22020b3c12b002a13a42ac801509d2059c32b866a82cf06b40b3426f89da23fa0b3c893102609bc323831702ce1d22137c8ed1d2e250a00acce704de04ac00a8833038a156409585011282425c449483384de210c0958015109e20ca421cf21025520ce28088ac84df339c137481f835a15623d5c0250f5520560118ce88fc306f42aa448d81a60b04165898084df213c00a848d04de1f8440a8637063a19bc139836a902b0da43f0c6450256394468a88150c7a0d943d985510a6619e422887e0902b191440a812b09ee19dc2a848158c8a394426a90e284df005432286710bba207c1ef83cb13ad037e095881506ce20cc13783df0796037a419c8430c41207e09580150c8a19c42ee848d109e1d0c1b28d670aa219e441987e186ae38ec4a08e870b8e39ea3a1c38b025620543a186218aa2156429986e6891b123431b87e10256005427f8501103e260c4df86210305260e26b8014891b0da400a848d0fc125d61d9840e891b04ac27f8501103e1b3c24685550a6619e4820448d8716205409586210a9e1b9c32d8675211e40442468031081d1f8600a812b0a0213fc40f86450ce217744ba87e092ef282c2dd89da92eb135c4df845a8fc304ac00a8501109e0d5c27f881f06d2205409586450ce2177427f838b12ee25d40e1854f060e260435982530fc21dca4c0c251008e092a4bbc12b0c8a0e2c27f84d309ee19dc2aa81c31f360c1c78782528fc3196c3f049758d9e06242aa80a30a6634aa428c5b11615213e40980149087008c1394841869e1cea3a9ccdd0bde1d0429986190716410a00acce7002907e62b38336802b07e400a8317061218f409587b308a60c9c0fd889288a727e450489bb096e157c80a401582563c243a985dd002a114a419c6371e45114e18b831f08a5005631b8f23063e0c5c40d86370c42005434846218a9e188240dc017029626fa3a9c753062e3c4c4d847538ea618c40958e51062e18f43d990351e3220cc40d88b6906727dc7a889d08f6714bc28c47538c6204ac72883170c6e22147918505113e1ecc4ba87528f670f0c5104753878628f23a1c023211d1c1632c902e8a5b2054095908f1e36008c07484470a5a146a367c38d06d119be1c585f70cf90a26299868083f30a240b3866f03f212dc32b865b0c921c1478c8aad15b210ec3d941f98cae07e2337c66f108212dc382855f0d9e3c6425b89e3147d1c162658adc8d9f19bc42081671e3227c432388328cdf059c0fc81670cde1b3c78989928d9f425c521466f82ce20d478989e88c431c1433d428982ce115c3a182890c56188425b88050cae192433789ad1306107e2af841e8cdf195c3158e510cb604ac367836885131d0c420889303f6059c0958369211e0db478d8833071a008c12a8ce90cde0a24299808d0cf6121423447438e861d4c421862b0cae196c7288a0912ee28142b48a0a90871d0c3a988411e3227c2420c1670c8220ca3f0c67b0aaa17e4373475382561d4c0e28385069e0e9a3a9c8410fc11b3e1b886770d9e1d4a420c65b0cae04ac3238e511e1e0da419e83710cee04942aa81ad0ea6369c4cc4753872e1d4c54147e18c8e059c4194753950215a453f474382ce1d0c4fc86410e93195c419474388ae059c32388330c43195c32d8aed0e8626742cdcaeb0ad316b42f0875287ab0e2c866836682cf04ac40a852f06d2423c82c851b0716008c8308f1b13c203a2095c59b0e92166c1ea816702562c14279816707aa166c0958b051d9e2952098c30b10a23b3a095cf83100a18840b3859b07aa26ac2b48a03025618dc5748853096e04c486846218b360f540b389ab0ad204ac5748a03096e04c41b4412b82ce166c1ea8a03025612ec3f085190a3a0c2442145698b360f540b383170256050419e89eb109e214c2b4459b8c42166c18b8841134627f2420c6211082425c44448418b360c5c451862187aa188442084f3128121062cd8621108226dc1848981064d26de420862107aa26bc4d648418c42166c18b83d51082) (ReplayFast.packedGroup 6 0x16ec2e4885b036219e412c883f0b12021c23a83af08021c3c38986a71e86098c79f843b155214445a18bb7046e08ec5d08a5d17a92aa60438b75165e08dc11d8b7314ba2de2131c08b01122ddc5e38511173506c604380890b4e08dc11d829d0f7e06c413185c7105b2cdc5ca82831775098e5a28bd905062e920d8c08b010e022459f8aa9178501ce03981b117ee098c33c882c97cf0d6c5f34bf796fe022c6444b9b8a3620fa416cb7f01122f0400f802b002e2f9c536835b1001098e0448bc101162fb45fb85c710b506c632c8f290cb202245e080871d1e0d4c0d8823b046e2f3c14e8b9b04fa1d3a0d8c58916fe02245e080d901ae005c0148baf0b52076c79f863b0dca3e340d88b9b043e09ec1b682631e0506c60448bc103b62dfc0438b3d01b2035c1408ca704c60d64781407381b200a43bd882d025a3a8c3ba85b106aa08cc5d7858d17ee02245e081db0562035c013815716d22dfc0438b3d01162fb4066876300e61d7c7508be703a21dc433c8b8b17e606c40b984770d153a8e3ba85ad0f0120b60458bed10a616b442e885b0116021c3a2802b002e20b41f6843b194620fa750c02b002e31e46e884349913146c644883e87c3175c1f04e9f806200bc1904e878cb6424273fc4c10a3939f608280b0861f083414f4127861e049c1944e7b926212744874e79820e011a734c3851ccb30e40474e57877a24aa729c2ab207138ee2388e189c6b116470c4e3191fa16e447b41178072045a714c8ad03f624e2712ca310c25377e505853a948f384469783471cdd28ce1a79050945b0e144fa8f311e4a28cc523476f86e60e5239fc11b00650ef63b78913096224b41de892f145a24a467784cb0e7e24c24c3c52120611dbe1de892f145a24a44c389310b721dba4c3c3bd125e28b4494870711ea16ec51689290edf30ec496462d80363ae21dec8450baa0ef4316863b0c721d0466e81ab0bde196c82d85f309ee0e3a1dec74119ba06ac2f7865b0ede24c468a8f95108a13a424385d30a763fa41de8efd0cce38a21dec3bd0a391dbe5168929125a1dbc47a85bd18751dbe3a08cdd035617bc32d87710ede168c2d284070596261a516cddf07ba244c1e98e25145a24c2712c4ef1d9e22e26efce31126238946ef4e319bbe345438384e91c533c4c4894ddf948624bc482856b11ea126c70188891bbe16fc49885251d1e177c82688e29bbf15ac7018889120a290c49788f50936377c4988e8f1d92238a6efc905148624bc47a849b0cba143447a8ddf1d79389645c864f0cc613bc1eb89129c4708442ec82a49c0708446f2c5d90b0d149629290369463122c5184ddf882a260a6eec35704953756321867108ce17646c84dd187da13fc1f44dcd80b2016c02f8b6895eb03dc3038af498df31bc7fa4dcb8222063c7a34a0980862822526c5d914991586141801100121b9434b82010ac215e26d5c11d0a31369e734858f1c0912e62c784b88453163c15b8228904b11f44124d7b81da01b2692c19101fa1aea688c5fd091619fa686c2c904f1340e2808f2299df16e461d4ccf999e388c74f85911d75333e6678e170b163892667c58f0b1a3a8265accb5183932ee6118cbb02e6333a65accc902e632d24f5c43b13d532a61e785dc994b00ac1f44097806e025a64fc11502d12f862888be099132fcc2888bec9907343420d8d029903120c2284a7b831e29ea63acc7519512fc601b8bf098eb34442718d0298df3fec16e4c6b86a23b92630c58f0761317e1d784750801316e01b806c961f00645874c3183523df25edc70114d51ae60ec827d0d712c861588ace961f00bc1f44b0b806200bc19083b89603063c7e7815295f3020c154827d1e752bd615482e295db012403d84330ab12bae07e8b2095b728540d0818295af041c0e843f39efa0fcc068801900f512e625c8401001a004477b4ad3882e3202568c51d0fe61462567cb0f17b52b362f785a29597015410f4ac786a608545098336958b17cc1c74ac38906113237ec2550df92abe02a89d69557345427483829553095414089ea8e3316442c68e7488830ebc23a805f010a065435d8fdd0e323e3435384411fa6057c04e478380b23cda3b4c039022605c407a8169140201b23b0c113031a05a22a0c54103263b8a012c0250ec239f43c184e9004a1da23c1c4e919ce1e0a553c0f700d92a1e31b86350aca146253dc0f503663e8c0364a7389d2339a1a5c31106e60d2a538c6450c7e134c19e49bb8a4226ea0adc1ab02b529760788eb4841317641044a5b80ba39fa52cc2ab1ee1295e02d8f6a8d17020434545258cb2149252ad09f07350ba617c82e901d129460298f11028d15c62b88efc949f195c33d82cf1e6129361088ec49497011403d4a458cb617ec33e4a438ba22112520c05307cd28ee29a85548aff07cc2bf4a35838e0e22376c5f50dd928ce1d28a318586357a1c4c389070e03a2517c1c70751288629785548f8315ac3e04a1b809e014c0c04a119ca637946448eff1c19282e045851c89eb021c06680d709e917ce17785f30c31282608080b2940b3bec0c44a03838a1cea500cf5b0d3527fe2ce863e93fb07140c449aba1ae26aa409c3e3102526ae4d5803293f3034c7c449a380a6052a2b7c56f13d1087610e89a293ef096c14249f384fa0e524f6c08906d927ae62f8ddd04fe)) (q (ReplayFast.packedGroup 6 0x1cc2b58e0300fa024c06c80cd060e20c411a877a81270e1486f407d8ad601f4701808e80fb15ac06c80d7071e380c06c80cd0e820c1a039c0050c86033406c8073003e01f46aa830680fb007c387811880e700142ec801f01b6036406b808701123d4c70182f70c7618cc2fe836d071e19f200fc005003e024c1bd807d070a0dec0d880cd002e01cc06c802904661fb43eb901d1bb9098661f8cb480fb00140e9801f01260dec130835901b200a411980d7011601f4013808902ae216422087b70b2a0b4c5e78bd117762de45d48b6508ea0ac40ed81951ded0b4e6e680050aee022c03e808905a609fc16c843d16ee2f0c5b185c1032a11d482745958116021c03e8089166e2cfc59e8b2f16722cd459681db08ea06547244441810e16542208b3d0b1e2cd22cacbcf0b1e2ea2220cdcd01b60364045807d011210f42c5858f174e2ec45ba8b61177209fc1548475032a17f42ff8f38887b3734045808917da2f045bf8baf16d20ac40ed827f032a04543dd8fd30c1e1bd421e8f6102d90dee0438e230cbd098606c8029012608cc00f81b1070a1f643e1830b20160932049c01f000a024c3bd81d30cbe0dec32f838510221ea4096823704c10dee044823f06da284c1c28810812700142b5801f06e2196c2d185a90bde074c049823f025a217469487be8127001400f80d901ae0e442b5865b0b4617bc2d481d3071e06c41b88089012604b411b836d061209843d3865506f50986043808904bf20b412f8b3304fa2ce212fc27f05022e5a049c08701121fb43eb885d0f7e0b645dd8b3905023db200fc0050116021c03e80890fb6165400f87470fda216c40890df1b6e200440e837316fa2efc59d8be9179a2d9c12f825b04c203c423a83af032a045422086b71eae10ec7b0809302d1007e0028595003e00ac01380170052195c68a812d1e4a200c2b585a9046e2b1c53683210fd5200e79280db01b2200a40ec08917822f9c5bf480387de17f23f5c64301b2022c0438027002e00a412682330b2e3b1431f85d709a2206c0a58ca10ece2d5c595845916b11656066801700e616523f2c2450b0d1f6e043808921be30f4047459590b61fb406c801f0056005c0448029023220440e987bf0b2a08cc11c883110ba29b416c880106e6096c715459582321fb42ca88570ef715ac32d85a88b2b2044044859506e60dac40041d3810e022461e411984520462002c1d30009165604380891b4e09142ca41d383a61e1a387c38505e6023a32fc0d901ae023c1c74595853a27843df44f78c6e39ca0e9c0cd002e01ce0e98d14800b001403980d9005208cc04580890b2a197c5d884f71772162c42a45958b2a197e2c7877a8b2b009c06b80d9005208cc2ca815716c1165606c80290466022c5d88475010e2cd45ba8089174e017c06d80d700fa04540ca84e3176e19e45d682b306b613845da85950a76143c0b68f610d6e03cc5d945958a9e2ecc5c480f302e601aa27bcba70b8e2ee2249c1730369098e33383ec8233437c2ca808e800b1624039808902321d0427b800510a6216c42e85bb0926098c2ca836b011d098e13188528927216c42985890452098e40890df1002017c045808700fa02243f68db706e62cec5f48b7d16ce2efc23a83af022a0984200870f0d1200fc69e4229811208a2002c089025a0014114c36b0925001609687410cb602241b580d7004e055c1918589011601f40448005047609043ad822916ee2f0c5df8263174e2e540cb847503ae0adc77b42298116021c1148b3b17d22df45b38bad17320ebc08a82b103b600fc567422981160d6c5ba8b8116ba11d41d783470fca1fac2dd8228800b162442c865f000a2f345bc835b0eb500162c488590cbe035c0138157019a021c00b883f0fb61c1438381d1029606046508b4716922d2c5958b53032a00123edc81d0fe21f6c401860706e62faa41fc02b002e105420c883f1a060faa41fc0d7019a021c0e88beb16822e0c5c78197000b05cc002465f80be022c03e808916ee2f0c5df8bbb08ea0ebc0cb82ad0e223e1c2008419178913de3a084f7025a0d4c3aa44f790a6216c3eb8e630a2621742dd85891022398c400805f0116021c03e80890fda36dc1b98b3b17d22df45b38bbf08ea0ebc08a825b04c210043df870f041a1a2401f8b9882330464096885b011602245de8bdd09ee171c5f244f78232022c5ee8b7b025a19e412c8be1107d06c60448b26823301cc0d88119070a124a08cc6410cb6036406b8087004e02245548119071e197c11b823b053a055c5a186791f2a18e431d84f696872d0c0ec8ba109c62d7a5a1c08916c6138c5e34aa98cbe08ec42cc08710b22ce407f8b4090b303c40798bd28cbf196c42c4263810e022459b80f31789046608c83af08ea017c06b8087004e02241318b77166e2aa433c85a7179608dc5ca823b007e055c5dd8b63055e197a554c08904c6035c0138bc702ae138c5b142638cb6098c42cc5a90c762aa23dec7bd10b2096c3ff4aa981b2035c044836d071d098e0438089046e08ec14e826316722e5c140874e84c7021c3a7827f04fa2cca08cc08b010e022459f8bc304c6046411b8b9d04760a0414e874e823302240458bc31702162403e8bb10b4e0ac40ed867902322fea131c08b010e2cfc0798bf8836301cc429885b0abe06c42ef85ef10ba) (q (ReplayFast.packedGroup 6 0x3fc20d882518261d3c3aac23718311d3e60b8c270b16106c302846f01fe304401d806d0d421a8c39387230b863e0c255474b88de30823a3c60118411cf60508188861f175417b830e8e1f1dcc1294625910a217c097887883d700c40f589e907d917262378545082e12aa2cac5330689153602a83ec899f03b439e44b5887e0a8a1fbc1951ec21b6c1fb8168888303e42128d1b095508a6024807a844f0c04129417b828226fa049c6390c6a2b3200fc08b01120d9c31e851c800b00140438093045212d42a6801f02f6089c3e487d50fa61d1c2d981810fa21e2c2b58c4b1c06096c3d24227803e153425a8093000a021c0138017044e1d1c41e85bf102e06141eb8146844f153400f8215067a18f40e9ca0b0ed905ee00f8093099e06c43fb8d99087a1e3c31287ee803f024c01380170a1e007c1138d990289007e00f854d096a024c0028087004e005c0d887ff0ffa16fc3f883d30fea06141eb843b0f1e051c0e9401f8a1e05ec00f82278126021c0c084b50452089c220401f8126021c0bd81810a9a152c21e801f0f3e1e243c88bdf0f19007e06c817b087a035c1ac854d0126152c00284b50b2a16cc2e487c1071e175c2878c4b03a631343af801f06e61fa22e4c08703021e7442a8cc30f6d05ee25a8093010e05ec2e481850f4117260bd854d0452024c0028087004e005c2df870f010e17240c2878a8b9305041eb879282f704942a68027002e05bc0af8145028e152c1ee817b0ece02543a7454d896a15322cac08703021e843de8c4a896b024c6cc84b5099f08a43aa44b5812612d43a381b1087a133c2e485948c4b024c0d8843d0b931d6c3a380d901ae0e3c62683730eb1165625a8ca30f2e3ddc00244cf887a1e4462581b10fde1654267825b101d133e42087a8896b31e425a84cf036216543a787670eea1db43be8de30eb5165604380890baa32ca267cc790452024c0138017099d12d663c82290126009c00b84b5099f051422044b598f2152c3b6874b0e9e06c425a8e210eb512d60d887670116021c044809518e630dc21d815f0ff9007e0d8801f0ee111063e4878b0f8e1f4c21d81d2873712d465d42298646024c0028027002e08a4651839b02de05140e9844107ba0f443ba85bd0ec511063b6876708761df20e9c08b010e3eec0e98d4d02ee31021cdc0931b321d2a1ccc4ff0ab108a60498323002e009c0a580870302328419486270616133c3ef41d38116021c7dd8cb68127024c3c081d3000a16e42df877507a61d8a113c0050faa16e42df87cf07a61f120e9c093044e1dac0d680050116021c01380170882074c3ea87c90f8e16e42df85b30f9e1f143e8856b0fa6380c21d87a5045207140a2878b07ae02546508c1e84531f0c16c839883a7035c06681d3039237c404981d30ed606b43af87810eda1d9c3be843b06520e6c31286030b91074e22081c50b2a074c1138093000a32841eb87810b7e1d8a0e9c017004e089c22081c5028a1dac0458089045232c46728cf703a60e841b58cf506b61fdc3fa843b0ff9074e0438c19011633dc0448ce519da074c13f87bb0f621dc621d88828b2b024c2a6c78118ca0012220c0050882319404987808883035c06681d10882021c2ec8f528883035c06681cb0256035c066808f03a1024e06b80cd012607440e58c39011e30e4095439987361f0a049c2270882024c63c80d7019a0724863843f0b2a0b443b581ad002e0224761812507320dac2a6877b0ee21e923bdc08b01120e6c404880d0f521fbc40781fb1bdd0e66220837101260b440d683990ebd165604380891b3d10fe00b80290b29024e8638227002e00a421f8093043d10fe2208227000a19741ab843e8ee300143b887c30f9e0e5c2d783710e821f423b8c329061a0cb40fd87fa8a9b1f1c78387f4887f31e486384410ee20494113876b035a18642ef843f0112021c14e808b10122034403880f0f521f0c0fd89ea887f10fc3e787d30f9215343e3443f8112021c14e843f0f761ec4441854d0f6910fe21f877b04fa0a0463d477b94aa31623b8c0d7019a11044df81c88883431c11380cd004e005c0448029072230e40e2821f028a0c04732835913da437c31e839f04a601ec2208ca10d7313fc26c444199f2335c6768ce501fe1ae2113c227218e1dac06b80cd087a07244df8141044e31e43b887750ef620bc41188390882378c3d7477b8ed610f406b80cd039226fc092876d0966133a113c005044e1dd42dc8780844f10f43af876b087a03343b8854b01b20c1c0458087044e022c044874f0f021df43b6876705b2096c21d8e2e8ee306c43ad476b81ae03343b58cad039508a61cf82288ed732b406b8027194603340e8843d10351d1e6518087004e005c387c185028d001600287868deb06c4047459585ee087a002c59500091706140827f19a9165606d83ff1a29144e2ea884488830bdc049443d8362144a002c005106a1e1a1bdc3530251024e04380891a8d001600287870126366479680d7019a074401386571a06206a049cf2d01ae03340e48017004e05141bd8ca1010e3454281874b01261d8a1bdcd15002e009c0a280870e96098421087630a0614143b58c690ee10b4e6578caa8233311c6a28175197d024e210826080fb036c06b8ca30a0214ea039c5d71c29007e12d87f708761fd2002c005003e) (ReplayFast.packedGroup 6 0x30946078c1b090e35b23acc47305761c42256c4150a8a0de461386070e6a12b21f9c00d181e122421883f30b1210421f9c2ab01f6075c81c8f4306c630942388df5010a1d62111c0f500d906e615a89b682db06e4595816d082a0fcc1118c1c837305b461083f3183a039421287ba82db30841bc81b908e230940b68789165505b661081b908da307c1f98c1d02da308c3eac4310d6905b60b68c13184206e42388c250356306c0d48c0b068e06946078ce106f215143f68b00837306e460d81a70356302c61287d509be308a3eac7df16560fcc60e84310447039406887ee837330841bc82230fbe2cac3b687d5181e05b4609805d03160adc35b86db0fd2302c0d48c250a861fb40dc47ef9dfa007403d47ed87261e5a3f4c16d182630841bc876d03160adc81947df8eda1f546078c2106f2088c0b68c1303161e2480f8c25056e0aac2a18ff70d3e1b6c1ca81b88fb31c8c25247d598420de4111816d1826062c00681a31656303460d8081056e407a1bcc0f901fa0de236fc00d181d088e2c483f3183a088c595842f07e630740728410844716241f98c1d01ca088c36f8410844705b460982b70446306c3ef87e88dbf1b7c6118c270fb2000c3ea46df87e610b460e43f398421fb460581a1181e03f42378c0d0102062c0b68c1300ba069c60d82b70e661c6c0d48c250a860fcc595841b094a115c35b86df01ca14ac287851108a2307a1f9c7ed18160fcc3f68c0b0352309421984db18451fb6610846f02da304c0c587ed181e03f42718c250356306c6068ce1056e0d1c0408a568fdb069483147eb882230723efcf4b1fed1f660b68c130f1230942148ff71f4235c460d81a709be302a3eac16d182601740c5876d1ec91f166c282788f1305b4609818b035206ac60587559fd6306a294c4270fa905b63ed816d08ff03ec07b8379981e0034595416d81c6306411f8237165630443f586a10e020de460d816d181606846078d511f0a305413d8d6282db306411f837918360ab459587eb0d421c043e28c251f42016411b8c110fbe412c360847f0eaa30a4607816d05ba138c13e8c1d0dc630521bcc1a70fda302c60e847f18521e2468c416d831606840d187d9181630346708c1b06f20dcc040816d0a521c423f6c1a70356418c60547df8d321fac3ef42e3855e0b8a3f5cc270fb6039407b8ff7085210843e947d983421f623f4c1a70fb31f6460547d588e21e0a3e2c1ab034a1f1223fc7d508fd1f7e3db8b2a88ff1edc3b6847e8f8b1d54607447f9656306c15d8755181e06946068c2508fe1f7c01d8c11046a1f1407b8c168fbf0694612847f0576016c0c58f6501ee1f6e3eb8c168fab06ac61280e50fa91d563eb87548fb33a54606475581c6305c5958c1b07260ab407a8755182231bc13d827d1ac630523ebc23b18310b8e30182e28f8b02040c587c51fe11f5627184df0fa71eec60e47d18e66001c777478983ce30540ef8c110052008c3e8859f023e1e2460e47d180621f1c3e7c7bf18391f262cf87c78912417a3e2c03b0f511f0e24e81b906f20e523dec10b163d1ede11f8c18801b1acc6118049184e041c03d842f1842003460e479f882a104216fc2c5182a020c15f8c17059a30a402d82a701fe11cc3028c34823f020c2cf8c1d00be309c07580d501a2034c066811f1656041c3d28c21181e305c2378607055209f43cf8f38823f167c60e8c2701d600ec210806d0d321a8408f8701182e0aa413e82df0c0e308208fcc21023e11bc2398c1d0b3e30a208fc10b181e03ac068808316261edc60e87bd05660ad460d8c290b2e167408f87c198161efe27186791849047e0ab811f109d1ef602c879f0e651ede0858c0f1842035401d8c27084e1d5c2c486990d463d7439187b71826167c6148c270c0231f43ddc3ff18451ede0ec82b120711ed627182388f6311c480247af9fee2caa3d4cc19046e30423d3c76718211e96030810901d11e861dc8cca8f3f0634606479d8b1e309a3c9c19918191e3e01d87568f1335f4831475781f201b2006c005020e1e24030846f00be1e3c0068011075e307c3c984850f3a163c60982cd01d2062c0d281a3184a306c29f87570f2d1e76083806108de138426d8c0b184a068468b8a311afa30341668c171836065c60980ff1c911e3e3c78793985200243cb478f820e1e24237878f0802163c27084db1826302c61282cd0342122c68b478f800a041c3c4806108de1c4c7c38f430e3e1e743c98c170f1e1e423cecf870e3e1e24237848b184a14fc3c88797982e1e4e1238c188f2303fc30384aa8f1f14fc61281a501d20a9c16482cd182a304c0ed878d8b1e40e23c5c009184d1e2620d841716561acc611468785921214343844f00623c2c13946f984fa0b7a132c2b504ca1be42f447818176129a3bec365153d1dee0418f4e8eeb11cc61047718c0616343b5876d810230323b5c2ab00ba3bdc79c81d503b609ec8468c148ecf091460c40b98006002c05c475f810a11b480f475b88da1d6635a8c1e8e6b115c7f446fba032302a11cc157181500262c58419055e1814237800908021c4c39485ec80131814157858b08de002439a85ec801300440048605055e03fc37d82df04f6162c20c8fa11f4a01b481c8b2b182608e4608827d0dee305237dc58b055e181423786fb0e6217b23a7cc17055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c1a38c1b18320904608803b00da1a6402b87bf185108d6011823500ce01942d38c1d00c61f0211ac00b16560194609806305f2306c15b80be80470e74614800500162cac0b683f30046304c2d38431204203a460a82f90582020c79f8c1b1f4a3d7434c8ff700162cac2148c2306c61dd46b88c2480470fcc1ce8c29000a05b480d8023183a08d460882f90959008e2358021090e10242038c21184a0de401a802301c10de60058b2b1842109c30083790eae1a8435187270e46170c255865d0a7a14fc2868c2287e70fcc36f44ad80162cac01d802102da0efc60f84830f6a30921f9c39d1852002c595816d057210c48108c1505f23cfc7ae8699095a307423e83f2895b1e7c00587ae88630ae40058b2b08d60be41f98c1d090e12046108c25183e109c3c9875e87e710841d8439d800a002c595816d05863084074837908d61224242848b183a307c612900d010a1c4c7c38f43077e00ec6088235182635c479f8c1b182a1df46ac4239876600ca060c2af0e21002e3cb800b184100361a3823880171b1c010816d04720aac23f8c27001a303c0c7800b183a11bc20c84b880170e740068c0f031e0aac02e8c270c0e11fc00580c1184610c43ad8fbd0e0229ac60d8c190ee2091461483f318210306005800d181e063c155805d184e181c23f800500c2108c3d88c250dd601e4060847308da30a460f8d7d095a306c5ed872081830aac02e874c80170aac61380850182002c60f83bb0902166461184230f221c7c7d286ef2071166604287d5183d0e763b6800d181e063c3b3800d181e15146118543184a11fc6138c1103ae0e741b18c1c873b11bc2c78e4885b730a4245839d1849079e60b860708fe12242408c29183e08cc0ef81e718220b6c60a4349884e0214157846b0f0600d41d980e0844b121c82940579eba1c3402b80111931030e23f9000817f302c0cd86fa804330341128c290186304c0ae8c0b032a02040108c1d017e043c17c8c2108de138c52b834918490e760ae84e31815089617c8021183a11f40618c1302ba302c0ca808100b602fc7de8f43044a305c34680570fa22caa112c15d1816030c6098c190042307423e8195017e020402d8fbd1e8616441208e3f1821030e01680c3044a11fc60b822b857e08ca112c0c3044a057460581950102008460e80bf045630a460c823f184e2cac2c5868e8457030c0168814844b008460e802d08fa205461440c3984e008460e874b05f216240ae8c0b032a02040108c1d017e306411f868f165500860ae8c0b00b6030c1158225182630340ca80bf0102309c2cf8c29045e16842c48021004e05b43a3867b0bda121c38580e901d61aea112c15d18161cac0ae8c0b044a0d1c60d80bf0456162406187a902da30642cc8c17073a0e3c61083790ef6305460680811dee075c3be8c108b331e9c59580c30456162405f802f08fe16642448efd082a02e480f459988fe030c0ae8c0b044a0d1c60d859918511ea616082c7182e305423f877a8f4f1b1c11580c302ba302c0068c0f031e30841bc85891832091c1228c1718221db475946c78f6e304a061c22502ba302c610847308e230a461280c318260d261a38679183508ae017905f02ba302c2438c25005e137c207842d184508960ae8c0b005e08942438c2509be308c115842d081d08ae1128487184a0574605846b033a30841bc80bf0902307c042805b1f7a1ca42448c290b12309c30085ec844b00bc77e841506923be434f842f16560894609822b182e11fc7fb40c388e6030a115c22b0eea030a112c42f16560d2477c869f0d8e3d0c20a80bf0f4e089460b80bd0455089620a80bf044a01b23d3caa7044b001c112434982ba302c1a4872b832a30321a4c15d1816043c0a9422b82ba302c087872b05860afc16082bd1852304c60d8c15184e16341158f430d8e0d22395c15d181602fc0878021004e05b407487a501d6042c6108b2b181e063c0a98a571df2000c34f806d084e309a36fc7d71825030e0618c288d1b11fc2c88eb30f4d16663b88c268b2f0d646fd42f986f23082146c58d184d05760b68f7c823f16642d0863e818700bc3e440bf817e030c61482af0fb5030e05f82a7005a08cc2fc80bf054e0084013802d02da03a40618279182a0aa460b815d023e1ea20aec3030bf9030e01382a7004202fc0178019005a2c4c86b80c3046604862cb89fe818700bc01380210032435c05f82a7005a048460582330b3e30743df8368817f02ec153810f005e00640108027005a05b460982b9056e0aac1588c291836305c60a8c21017e35b43d28c0f1656030c1ac90d7181a09cc54f82eb182219e42fe803b184a19d42a1815d0986115460f8ff5140237ea0aec589019202ec589863f02ba3074613841b077e386460f84571ab5030e60982ab182e05b401382a7017e0adc60d802101d20ac460a802d0de20be41c740bf98260ae46148485183e122460e83af0916309461082b1182a0aac60b80c9018a030c05f82a7021e00b41398279051a0d646088c0d03ae14446fd86cd0da61a34395803b0a562cac2a186de8f13064c3d84023805a05b411c8589004608b4609402380460de40ea802902da0ae43c48083010a305460f82bd03c2120460887a5165640e47ae86991fe91e2615c847306f2075477b40238052008c0ce818f0336) (ReplayFast.packedGroup 6 0x1eae45a84ef118517062e080088f5319f4518867e8f4f260c47f479f869e280a3cec63d097a12fc2b386ca8f2f035407281c88ee3057c3b8479394ba3dcc7b4478f802e32923c5c1a305bd0e061c0829c8efb1934330420f80463a12101c203041e00ca3bdc1e90642047a3bcc911025e22823bac91d10ee04bc456477186e6336215bcfc912ed0ace15b82b31bf9189e313892c8edb24bc47581af10e91dae57d8f2f12d51da631b86310c7a1f123b3c0e501ce036c86b838e8ec3437c78f4493831a124a3afc18d0ed1172607e85c88893112473f475b81ee3fda00ac57700291d5e23a8e6a8eab109c3c742f980c20be23a7c5db1b8d1d3601b8d7a8e9705c43b0423982fe08e23a3c38b219d1cae0788c968e1f0c5c424426f838609ba385c53920b11bee35a84688df31c3c12846ef82060ff2249c0ef0925025e13f80968dc7013c1da846307d11b7e09f81390eed189e43988e88c3b198430e857886c3189c1b046c79daa04aa35dc49f0c1221342a3468f85fe07041d543458a6e0d12346c6591d8a08dc7264689a0a610d2335c50109b117ae32c856b1d8a42fc85b45618c863a4a0ffc2cd04a1049e256840b06cd01760eb805d050600fc03f86e50ac21a9c34b86892092049c0ff459d9c4a186a2ccc66b1016244a2bfc4d7076114a602984d71e22052a195c30d065512b6165823283b7076c59043f587ea19fa23fc2f1075104862ce812103d20c82218c2ff075510a60c781b4881f1844338440d9d1e0ddc2d344098cb614cc2fc867a87eb0e9c1d28a310cf90fce24183f48763014c7d583ea873b01bc77e4379803600b40a3437785963bb2170c0d305c10d6e01680311a960f841f5434d827a04dc3bb434980a6104a17dc871122e04bc45342f9820e30aa172c65b0cfd0b7e811867e85bb360462482811b150b6e23b8d1e858b01440268186839f033406b81ce851b17540a8426584361eaa11cc103044b012c0584023804638e411285bd0b6e2bfa112ce39160e15dc71c885083cf06ac3a0419f893a18220b6c5d505f5057617a824c819f39bc71e835b1add031e2ed82a480c7018c6428c6304fa31da062c0c5126213ac48e40c589e62732061c2b10ef5030631b81410afe0cf205fc1430173015401040a98432050c19e400b8796002a033c2cf1ad5019607d80c080c7018c71982811bc1018e141827f1bad00d607e834c80472a4c54e8a971549003602789d6801702a453640098012304c3eb800b006a008a004cc19001a0adc60d82b91852002461082ab02ba302c0058b2b006a303c06480c501d6018c608803b1fea1a7c35186db0e46309c2138679184a30342a18ec11ebe1f0c70c4063801a0aac1208c16806b0034004810b182e0ab460d82af1852057460587cf001a0aa460a82af18520aac3718c1280470434004400d801a031c0ae8c0b001203ac0058b2b0eea308461484710046309460986790ea9008e3a58c1d08e211cc6128c290b3e0892010c31706790036006806318261db40118c17001203ac0058b2b00b23d9401a803b0041018e3b6800d001203ac06a800b1656016439987111eca1a647d280071fee40e420a83f90b121faa011c15d181600240858c0f031e308407580d500162cac02c87330d323fdc011841b0fa5008660881df0012034c06780cd00162cac01082330b1200cc4eb83b3183e307476c8c26804710947fb4009801200360ae872b181500260618c15011201940318c1d00ce008c0048c130556002c595847f00b205b41d9800d0e22021460f848101d20b2461480bf0b1202e40cdc4150d6902fe0048c13051a1de2006c063183a02fc77e80bf184201940318c1d00460024609847f091212046148c1f0c0a02142078589001a1dac60d40c3984201940318c1d0046002460982ab00162cac23f805901061dec6bb87110b121ca41d980bf16d6103460f8c290b8e18142f540bf80162cac01184150185003603280230012304c155847f004205b40068ee680cb30840328c250046002460982ab08fe002c595815d017e306c0318c1d00ce11cc2368c29183e022c6be406588e23082031cc210046002460982ab00162cac23f841b08de1e741d8400980460b440058b2b00120b346148c2100c61d3c60e406380ca00241668c29004630841658c1b058a3054153847f00162cac613842703ce08bc6088b6b00c5019600482cd1852008c61082c5182a020c1658c1b054e0364032847f00162cac010816d082a079c60881df0f163074613819f184a08942c481571816066c16f419f80162cac010819f0a5200d411c41e78106016401d827d03b201b434c86a11f521c0464d8fd304ca0b741bb85e30e65018e0ef800b165600241628c15059a30a406c80650042307c2e3805500660ecc60e84210b1608bc54d40099842019401182d102da309c00280e900c6079c60e800905b5018e0058b2b184e008c23f802102da0b9460e859f090e12046148c25183e08b40ab806306910b962c4846b00162cac21380230c0e11fc0b680091852122c2428c25183e40343898f870e021c7c3c88ec10a7a303c0e8839115ea0b9460a827b0ded099615486f8846b171c1324063833a302a011cc17184e1b7c011800502da16342c78c29183a015e16189188047002c595802300c601940338c0b05f2304c60e8421046a)) (q (ReplayFast.packedGroup 6 0x191430e884911ed002e0a0800b03111876426848d8c8a26921eac3d511f90afe7b68c2f03e6049415f43d587aa1e9c47b86ad11fd0f56246805b109a19ac47b86df09d22134335881d109a0f5441189970fd10f5630e86350c7a27b41ea86208c3b136430e8125185e28aa36fc6ad15462a2c4cb8a2a8cd712ec3d9448d80b6213444d83170ff1116e7cf81fb1101016e335845b00b6231c44d8f07024a1232341c64509b204fc33acb0b07d119ae02d85a98cae340c426445b80b6213432281410ce2116c246c4f90cae3cc454782de88b70504280866b100212f402a89f307d1016e418805a872720bc47f405b80b61e9c15b42c989e6274a15fcc8d207a031a15bcef111fd07fe1168e4481ef3b6c13a8682819f07a411984ad059a1a0a060c851045a42da04fc24f0496042403d405b909a191447b80c1091a14cc04f8125027204fc067867500b6008c15b865b0dbe19f407b85a916220e7207bc645045a2144090406b9d3e0e7202dc84d0182027c0678675091a14d409c8157027e14cc0b783571cde34bc6b7805b11b6045416480d3148a01ec0a68be31cea07fc745847d0726102c15f8e3d1caa03dc0354393948e384438c8a2483ff0b0c0ff42c98a7a05bc37380e91b520e4c72a87a5020a2f8c5f88c8a819f00143be8820813f123442680c10a7a05bc26383571862027c31a865b09b2008c2a78da90fc203f4741409f909a030433a8357091a033c618845b0cfa027c52282cd0592008c5238e3d141a289c12d897a819f022400280cf0fe1027e33a867d0182213424683571862116c29a85330a7a05bc26386e701d203ac3f0802313ba18e425f84bd031242dc04f822d00652776074864509b22c2c1b181f51596277409080191e3637424eec24b0f4a093a3f0ccfd1a5e36a46e5889b116201047b6445b8a6a14cc22d89bf13ba18d433e82cd0592280233ac7e1091a14d41bb838f01a619d2500c64513ba18e431e84bd0306061c2a79071014e07c43a147e181820d5a28ac6e70305116e4df845a891b030424682e50d02008c83283571d1239d42718d2f1b6e14547be448d8fc2030424649e18da20a64126448d86ae123228ac0e30a291236246838e8ceb0b044c040c191ee21340a0817b0cea278442682e50cfe008c0604675909a19d40bd814113c31e744eec4d90a9e060a10cc6451daa08644ee4675909a1914338817b0282280433a8c6d13c21772500c14113ff191433889f388ce061a33ac675059e145416f49e1841a0cf431b867b05be0b3c07285fc86ab0d544f042898a6a0a2451786ec860b0de419e4289860a0bc4376828893d70e14731475399ba14d43a947b5820a02d2012c0250f691fd601287f489870094261479d804a1e723d4c0250f51080e01282028ecf00943b349e1804a28b236fc0250dbd0fd601283f48b3b00942ce49d7804a40b2132c02504c90d6e012835a8de700943794777804a1dda1a6c0250699002e012800a801b009400647a1804a1e824e6c025155d019e01280668e1300943844819804a2062174c02505d10e260128388938b009451a46ed804a1bb24dbc0251461210e0128842935700944d54977804a275a10ec02504391d0e01287428ea700943a94833804a20ca409c0251025116e012845a8acf00942b3492d804a435a48cc0252145240e01290a087c300941f048e9804a3f3243ac02518891f7601287dc90e70094615485d804a357a42dc02519d121660128d2a90af00946b642eb804a0baa23dc02508f51b9e01286e690ab00946be42f1804a0bc2429c0251dbd03a601280e8806700940194851804a3b32426c84d11e1213e61788b0909b27147bb88fe8c43009431048499daa005206fc52f0f66037c28d48458a5e173241fcf83151918ae0d78aaa8a2b009407286f288ff30bc511436198f200942e986710c5616540e285cd0a6a0bc423f86790c2d0b1e0af8cdd0e8214841b883610a2909e613c8d0d058e19f241ec6471ca120e63208ed4906f0bcc06348319c6223fa417c5b911f920b629985cc854716e43be40ad8bb602b41514823945216e4515416586221e620b1c16302ca3d5a40eca8b19de2a22229c025081219c40e28453143606141c48c930751206e0168902902f226c0fd88f6828b0c7c18b8144902b1404407c52f0aa12036297867a83f300940fc480b804a04f441b473f85721cfa189c4b7062520262748ece9003050440086ca900f00ec53d4803867a200631e84d88fff340c2808d008ffb17f433d47fb8bb205423fcc20d0d951fde1b989f31d8d031e05680c688a7070422947f587120fd23f7c2c70ed11fb6188830d13690b4e6188f7f1e61046608c82d28fd71fac0ba817319991fae004817118a51fa65508b051f8a2c3208cc11902ee05c461947e7876610bc06a8efc8fbf03fc07e8d9c8bdb11cc15786050bd9026e2368459094a3f2c04d47db8baa186a3ebc40520d11f5625b8a6e898718fc26184c100651f4e239860509551f4608583a1060d16466e08db10b223652306c49d0c1a177c68a903709d2148404847cf8ab206942a847c98a1a42223e1c4d70291180e3018bd70c0a3012301c6010c062f4a3e0c06d0e9a00e400447bf89de246a3ddc485089d1ede26181228f6b02243fc47b181023e0239fc0ed1049018603080450e7d1ebe43a812f1155) (ReplayFast.packedGroup 6 0xf7427d85b70b7a030411883dd14a6202422944fb8b6e16f40608a5309fa16a20e1cfb9038603041a5c65d100d070e0e18fb91135070e1a581c3108a04c431c8f6d03e627a21a5c34b0b5e3ee40e18a9514460c2c3cc845f895e04c21a5cfb9018223e2163c5b70b7a030449942878b6e108c438890908be22320e1c1c3050e08c606085b7046213ec48b42879d9e030483c8a24846316dc0608ecf1e2628e2060c0c1149a20fa110c5f101d103067dc8685001603041108215105d08861638fb90d0a030400580051162193c33184e907c60f3c3a1889b0cb604c410b84d504621872060c0c11f720014342800b0ad619141f183cf135a196c10b863f045a2142060c2871f72002c060864d0cb6085c11088c70696236a143cfb9000a1a14424800b07ba0304513897b1452283c4a88a1f109a0b6404a8371050e0f8c1e7825504b62064506484d92f628a46948a0e905f0014409439f82820f3c40084d9097e214a163c8450c9e3ee4163866281831a147dc800b105e0302164c521073d030606086851f722114327800b0ad6001432d84090cc613a42a883cf0a6a3bf42d185fb01d2071c2ac40c1908a193c3318fb90d0a002c2b583e3079e0b2406081309093290c41f48459f7222c241fcfb9001520c62ed81508183001431a80c0905f00147578abb10530f3c18c838290471b441294821942e25547938a48903b0fd43fa89c508611a160e18ce68b07190c2c18684902f14cc0e480790d11201e60088fc8fe3035418347e9a00e09323e3c7c703ba19ea3f0c11b028d1e7602680510311085e2b58e4d076642da103c217040e00ca132c38304c914c629885548dbb1b7426c4763884210645ac471984de198a36fc871035e24aa342c4d10c7d1a0e36290108cd73c7408d466189de245a2e6c5af13f626846ec8a648b5316f4578459d956a2bf22b8cd750906352228bc8510c7d134e6a981fb0c4912a60028d6101d1123e32284bb0c7d1236136829e8707050c1c1447f876642d222dc5a70b4a121c2b84453800a174c2a8859d0ab10f5602a8a6887871b9c2ac43a98be2101c2d3439f886e0bf21c9c48b058603a21c2c4f3125d0e0e09d803286d713bc48a415d80f205721b0c77709850d562588f6e85eb071c21842e9862e0d3c0a742c789e623d213bc17b0f3906ee0a0817b0f3a1362005c1bb0cae19a400541399b0a09da005c00b058e06ec32b884d1a0604ac46d88f51a2a13a409c8866858f002c0dd88f7118e20d422d889a856f175478b42a38a760b7a0ddc8ff03760a8c402800b80160a3442642a391620a8c32787a70cc50a8e47b82a3118e2134322800b1ca20adc33588f2856f1914785864d056e0b1c18884b705d2057c66388fa85d327244af42c7943e378c51342b79292262c14d899085472134322800b03763c2c47b8361108a0864151845b12da273c4e88de311510a8e4c289bd0786283214dc43b096e057c28b41bb91fe06ec46d41c1851a04aa0ddc1bb03820a8c005884d11ea0a34095829b10cd0a8e41f81c191ee002c0dd864d0ec61d4c7da88f8837706ec005884d118e070414688808383226c40b8f9e837706ec0e0800b11b623dc47a829b9e4e13941b8874111f107060dd884d11ee002c32688c70cc216bc33588f9058e23ca0ddc84d10ce1d8c0a08ce70f3a41fa005c8fd0016038447b8e8f0aba23e209fcd110cf9002e0058d1501c323f447b82a311fd002e46d884d01c21404274800b11ea04e60d7838281c313a447b8393056d002e0058866814f048c1ef803281430b9c17a80e880b7123c340400b80b60284426800b014e191407085590d8d0386426805b0142038424640f7809e324a070c0f7014f0e140e081bb1fe63c341b58637004a19f2005c05b01420e1486f835500b602841c2884d0c8a03843638849038a002c05389d513fa049423f40e1909a191433885dd0142016c07080f785e63962070c05b038a1432050c05b1e5a0282067c3a10f51028642680a113fe135414d81850536213402d80a113fe04e4067813f0c8a3b5422b867102de3e6c070865b011e1a7428687a7004625d46a18d7f180e3aa464e83cb08c23734040811501da00dc0198eb70132075425440e1909a191402d80a113fe04fc0a08ed520da0a6c09c80cf0ce20e440b7850d0f4e0f2c230851d01ee3ba407380e1091607a433e839f0fa2284207bc1ad01ee19fc1c387d113b626347cc898e8537213405086450533119c33840cf838a0614053c82901461734299853501d20e241768fb68143213424680a100b621343228671072205bc053813f019e196c34e850d0f4e008c75e8d430c5a23a475b8299193a1164477429984721b4414d8dbf180e201c6fc40cf909a029c26a884d019e02842868682814f02844268299030e033c4268645014e19d214cc6351f8d033e4268141030e213402d81410c8a19c414d86848143213432286710bba016c790884d00b602842e688290a6614d433b82e91f6d0286322867107aa04fc2698dff10520714050829b0532114c1d483891fa214cc06743d5838a060a10cc1c50282060a02dc84d0c8a016c2d486c702a217742d4884d00b60f5432b82191136054436f8125109d1b7e0c38a1503060a547ec4219862e050410c80208b5316a41ea46ad8cae340a30ec9bf0c410f5602d83d5109a))) (q (q (ReplayFast.packedGroup 6 0x15c66a48571089d16de31e87b28b670ee42d7c05307d913ce32d84f28b53083441184a28b3b17e43fa456d8bde186228bc3d10a1913ce3bb851689df084c029833e86930e0c2b3833e81730c5c3238413069202e2276c3df106512fe6bf8d0f1b7e1af460344a989d21564062448f871a277c17244798f1619fa1ecc34f0c7a12fc25e81f886d70f641e3838310a21ae2185c0930ef9088608d8ec2826304c4247412f845a0c2a060d0270c7d024e060812f01260f5c673865d0f55024e04985b9117604be3278663012604bc25480930182088409785b907a224d427f880f0aa214842dc89212062241a110c12f08f23b3a097c12f07ae0302097c12f0cba0314767412f81820884097836b0126193c1eb866309d2293432e84ed1e42111440f8e9686d703041eb836a870b102406f4221844203041eb8215000a117c19e813710560dac00283c90c86246426484c486d7024c2d986611d9d088606083d7000a117c10a86431d9e08842b583db067a051c32d811a8443024c2d986608127024c1c2809311820304049836b09de0884273864d0ad913be06083d706d5139e27f81ba899314bc259c40918da17ec379445f8632117a098ceaf157604f4098430f8f3a0a5e14b8c8e84430c3c049822101820f5c3df8ece891f3abc55d837908bf0c6c3ee43f1869e0b1a1d1c777091d088604988c101820dac279809309fe19341d1893f126e23ac2af880f0f5a15643e789250a4206b40e484b7072e01e41a1822109cd0e8e049812f09e614f41a783a2870b0e142f943a3800a24dc49785af12760b1e32d8409103904c61e48832825f0304098812f07ae16da098c12f026216e44524131825e024c455412f858e0fc42dc85b3025e0304049865d07ae31544b28a5307a230bc0988ab7095e12ec573859d20ee3b4a163c3f10b7204bc16380c109fe0f6432e800507ae22ec0988f6d096621440f9842f045a093c1268357074615621f8c093018204bc32683d708be0c3a185c26d03e104be097830b0b660fc451c82fb185d0fc62d988bd1ece21c2185c0931236024c326812f061e24ec185893e861f024c460430b86161324331422187e210d2097c5a909de05241878a4d01820f4c1ed80b7025e22d461780c1061e0f4c52683db016e05242d4812f09d20b1c7e1862512021544812843b0a5e1de2097c12f001230bc11045a9861e293406083d307b602dc2d48ecf1e26254a2d4c1490b523b3c11080088b5304bc2e6436b81261efc673430f8b5216e46a9830f0b5216e41b5430f8c3e024c767830e858f17dc06083d7058d17de2fb84a909e517de27985b91d9e22ea2f9c0931d9e23022f8cecf1129173676788b48b6f3ddc44f44ef89de21a22d4c0930b5216dc7bb89ee8b6f3b3c2db84ef12c116de7b3891a8b5326e451e8b1712b115b6455845f861624fc49b855f08bd13ce6738093070911e604984788967001431a81f510a112a62dc84f3125111e61b585b90f7d0c3e51e85b9146d08d623c823485df10d420283ec85970bdc2ea830f081608343f44093856e024a144c51d0a3618f44ef40938512030425982cb0126422c0a08ab28597001427f86210bee0bbc30c4093818212cc14483d7012604ac67384f305950a26259809301820a242b683d7095115b63d684ff073214d440b44fd80f21e6c08644a981263e0c49485af12550fbe1ab86f885971734494428986020fbc4028093018212cc14482cb060214ec1e88f8309521fb427e84bb0f72147229dc5f50c3113f627e85af13422ac45718de315ed13f64b1899f15e6355c57044b3800a12cc2e884dd058e186c4eb85351636339a188c311198d12ce0498ce706d616bc3304289800a0c0430c85f70bea0a22254ca630b5e2992144c289095206fc2aa42898cf20a221d4c34f09f50ca62598edc859721041a78a33034608c403c81ca84630c0412982510ee60b2c1d240938182001404983a90cb608c4095866f09fe1882118c329046113ee0a084d386720f0e1ec83c710650ea604982c70182001467384e90be60f0c2f8840720f90d2e19b833f027a20ca182c80b10660ce2163c65d018a339a049c09301820ca4163823119ba1d040d585ef207e0c5c42c861904760ea2163c70f046333743a081ab1589088643188b280a3014401941c386320c12049ca430126070c00285ef0e8208c41b88f832052271a0e1c0930182070c163864f0cc6088469642c784423e0c4da409383860b1c1a580c1000a024a1a5c34b0182070c1108f8310d90b1e163834b83860304002834b0bde416c049c231012604c222fc45f0c510d2e0e1800506521d041188371104203044d7897906960e5a049c74119ba06ac04984bb08a7101c29d434b835a06bc1cc897e865317bc82d42218602001427f83990f9e17cc30c81c70441070e0028f77038625342f7874106e2416c11890171385070e7bb905d1eee070c7b688b4838707ec0e1897c858f25544ab9097128908c63a08cdd03561d4c56241c38616134c19440c1818208c40e1834a846316fc0e185b7018224ea0e1c0050182070c11882c70ba2421410a89e90c7215b447c864b08a60e0c36e44538cba1c62163c00b046303040e18453000a08c416385d1042a210c4f4863b1055114e2ea830f041a0bdc205828793820a92118c23101820a1c67342318462) (ReplayFast.packedGroup 6 0x794191c30120a214ec1c442ff869e033c32d8061041a085421e80230c8e0bcc11881e485df0e240748769074e069434040cf869e01841028213042a10f401188350c8e0fd4067803307060c14419850905e60ce43f0811d1e3a10d4203811f07120bfc12840cf869e10f41fa8061041a08140118647005e033c34787f5078a1e846c8833303120e8429d8061041a085432e40cf80460f141a78061042600bc1a88147004620d4284843d041a081417980c5042a105419180b7019e142417787ae873f24c41cdd0a71239033e06784bf0736024c43b4351878e008a179c0790486204c1c483a484e32b246f98aac83f30dac01141e585e619c2030c34f0046191c19f8337087a18dc31d831903f201840f283011466092c25685ef0fad0796323834f067e0cdc31b863b063210f40fc8061004601e422f863d03ca09c41fa83870fea0eac409817f1b8e0ba4179c3c50bb909c6323834f067e0cdc31b863b063210f40fc8061004601e4794845f0c7a079411e82ed05e609c41a8807707520fd43fa8fe10a120314742839f089614dc28f439f8126100c2358415076a0f146c88ab7073e10147898ade880b101421d899d0b362ba2202cb090aba2c121cfce1f1c8e35e464a8e9b1a763ab4158819501e612e203bc34f066e0cfc21e81f9004601dc1e18cf086a3101440441f9869e07e4129430f928230ec49c41f985fe0bb41a783370c6e10f401181f90fea16742039068808f011c03d8045067d0ba63e2829c80d3110c0344219a0ca1ce20fcc337049e0c6411940e19b7a106c6d84073805e0faa011c023069e01cc403833e80470d3c0398023027a3e6c218807a80e7008c03980e103f20d4410c8507038a089e784821d88ce061210cc17b0db907e601180e106a207e410c8f8b038a0cfc18789fc8433008c09e80e103f20d447c581c51e12324c0c241f981c20d4403981f90a0d038610c807398d6008c174834f01c20f34039821c81c30e7c02a802305d20d3c25e83eb0766089c07044bd82f60504276439f80460ba41a7833f026e0e7c03983e0873f0d3c277802310021e9c1f542e9804612f41cf826f069e13bc3f482e8897b06ec1f242e999ce23fa113c023044e0864174835103f1089e01190c7097a0504400822709b112f6863883d07c90ba63cf85068433008c28582190a19008e1a78022844f12f402a908b07d1083e47e88ef093a23d2011c20f00461e7417f81070755082e405892f093624120fccf291dca18dc26b83388047083c1748023066e0cfc37a83190286371c1c183cb1052089c2ee402380460ba40fc86f50602082c12842c78fda2eaa105ca33040a0b1c25641f985d2083c02a86f504160ba437a820f00aa16640fc865d8bba371a2ccc4d706721bd441986dd1952371a0e5c5991285008e174820f00460cdc0f2833f0632023c0a1838309ae0ecc41487ee8047083c011865d0a1a08541098205108228cc0d181cb019a0e0c3d3c3b30fdd197632e80238f4e205c86983d9042a008c603800b12ea2a623d3c20f102e19b410a8213040a10f41c183b301c31ce407043d987b21e9a105c20b079e0e0a174c2e9041d205e869850c90273c041d5438390660e0a405c499093e24321ecc98307b1202611e84f6900f090c73c83aa8b1b201c2c6858f1ced201e703858b1c251fb6703873b8836382a107c20f0e761fb4420834f1f360cfa3f6c73b041e0d3c113473b841e1fb41228e790e751fb61a787ed041e0c0410a82510c32167c3f7c7390015167e2cf90648fdb083c28583510cbb04a4118420f841e1974137850b01260d3c74247e987ce0ecc39c47dd805e00740a347d599e20cfa3e9c317211d1f463238125066203023e7ce4f0562389a3dfc039006e00223d7c251095a0e923d6c237216d1e76023807b02860cfa36ec4d709db0f2c36e43d989e224c20fcc3d909b20f2c09d84ed03f101760eb805d1ca51e2e2eb815087070e0c19c477d829a419481b420f841e13a4635826e8b3316ec49c420f869e083a251cf7f186219fa107c59921a6083c21e83f0841f142c107821509463aba3b9c5b5126516661a78f9711fe1df47cb85990a0e1dca3becf9712851dce498849f1d011da616185fc8437086c251833e8ea715e431184ca8dc3049479542bd8ab21f3c37040c7897615c41da851c815b031c05682bd0f89145e28b8b288e8733742f7845a8e330b3433e44b58baa022404384b505410d9631b8d0d06ca19f237cc4b10fa91bce2978c6c891b0c74136836c840700c417b82030baa123236ec4ed06711af61e788328d0b3bd4808466f9f22237a330c7af1235152e2a585d90b0e18ec41588428c9f117c19b464da07621822e6c2150b9909962a583cf04120f8c132464b90de3f5447244c9995a13221d4c17b07510d6e07f87d2812f03b404b41eb80520d6a0efc1df03d50d2e07e834a87c30f341f044fb82f613ea1cfc17b073d190e16087d08c4300bc4d8436586ca1fba1fbc11507ed187e0eb8a588c3b1084630435b80360d6a01ac193006907ae00d81ea8bef198449e45f38206375215cc2b910490d2e2378ad2843b08741a545a98d3a2b6a251c05319e10ba61a7831502860ba417984a31e6a16a22e6c17b102508be11782e7049116e62ed80a51de507c611681f08947053c10682490da201ec25180d30ed1)) (q (ReplayFast.packedGroup 6 0x21dc4618771124d016e323805b02cb3b54023405b8046011c18586471ca2016a0afcf2b1239016e1e288ec808f016c0af8046812b059c3444047906a011c02d8095062a08343a482ca8263293c2fe40d9819a01ea04ac095026208540f980d90616011c02d893902ca13ec062825282cb011c18583d90a1a06ec129413181b20c2c02d80470e920e7a093c02321b9036632380470ce20c2c01180d9042a084c2ee8ec302820ccc09283e504ca059427485510a661a2412186190ce616ca06cc05b008e191c19f8337027a18dc18c81c3024e0364125840f1a7e19f206cc05b008e0cdc31b8647067e04f418c81c30ce2177404f80d908bd049e33881851412324c124411d89f60c12023c04700b6057a04ac05b0259011e41a811d00b60c2c0118095008e04c4093820d03c904c6185805b0046049c10d855c824f04940be4047823a011c2b880310276050c4bb8d48823b20d4023830b012a0e7c02d8ca31652134c2864095824e011e02d8047025a0c2c21e404780b604b41858047012a016c08e83790262083411587d4823b0c2c04a805b062a04c2023c05b06260c2c08e820d029e0c5418c81430f0e0dac023411d80b60c4c08e809580b6008c10a8329012a0bd42e8856f14a2186c17982bc812b0ca402d8b23024a0c2c563821500b60a6c3c380950c9e09ba194cac700b60c2c194878710521ac2194c215158e016c185833b0f0e033a023c319008d0c961a085548457011411543138a023b92170cc3105bd02567958ac915ba2ab44f38ad880b70d4c02d809502820b2e1858279824a112a132ca210a5e12e423c42318a5e008c51084790c6a2b420b2c1651e5608c20b2ca1d14fe297c37c8165150108c651f8add13322f7c530409580b60d4c1858095041a0cf418d8231046705ec1cf423180b60254106833d063218dc31e80210a960d4c18580230c8e0adc33885b70386061c0c189e108f2139c29082310466250c2fb85ad065108e6011830b07e108ce789891c82f70d4c0bd8304812b2acc02dc30b06a6016c1cf80c70129049e0118342812b0d4c185843d00b709e4119805b0fba16ba02dc27906620254106802300b606c4246812705f2135c2ac405b84f20254165820d06a60c2c011878700b60e6418583530466002c49e88471271016e1708797047217f402d853510ba03a414e81071a7108ce185809505960d4c13c8331041a008c32385d90412380c132863300a60c940e1823302ba0da41128371054a0b441ca88ec84f30254106835306160cf413c85b7073e2ca465183c30a1909e61a98095041a0c2c19e863b1c060c2449c88c3127a249c3298312846709e41c081c3049a0b9c09f838f01ca14d43fe41c3846612b438c4095897e13b419883350386008c2768335066212fc0d8836d08160be4092830b06a60254847862d073205f217cc36d0f2e0da442b82f9049913b618884bf86160d4c04a8023023a083c1a1ca210f2e037a1a0c54f08f1025686384bf09de0de434e833106a60c2c27680231286224c46188ed121e24f448e894110ee0fc416c856309621e6404a8127072a0d0c1a08c2c89df0c2c1a984ef0abb250c49e855d127113be1a9830b0046085401083f0897f191c4d2830b06a612fc0a1813b0662049401186470aca06c438484d509ae18fc277817d82fa23b22b2c30b06a614ee01183f082fb224c487887702fa24c21e2c3c5128513be2b28550897f191c25f89a485372c34560896b15de0a6c53344eda0561ed47d980b5016e0934069801b046512fe10a8021218a18dc06780d981b2197c09f44bd8bc2067a25cc6350f65112e7f7891c87072a0c53e838314fd0ee67f183b884eb3b6c13a867c887b24c4218c90f124e35944a042318f6615840c184790a4208c42fb883b065110167898a7484630ca461d823086532b5455c8ae906522c12107c8ed126221dc1078f2688070e3c09f43f5834619fa1f8c8d91126230c4768bdf12810f16107899a87733ec433f420f91b20dcc461420b8416083a1d5c5c119a50ea61dc85aa82f705ec0a083c70786159c19e43a7861623621c4cc8316b507be1b681ef211d070e0e1908e87072a042b489888703091c1c043518b4e08fc21a412f8ae604ba1a7c76b072d0ce61bc908e864702841264311862e1f2a183c9431a5223b20e5c1cb10ed0c1628681ba85ff163c0ed42f5842a27a431d833a85e710cc11540cf87c61af2023c22b013e033c02342ef923a3c6449342ed94122812129cd3d046108ae129822b049d08c67898adc83f3083478741e585ee175480441cb926206bc4764147828e072a0afc317029e1c3a0a3c5bf0b7a24da08ec30b0261033e069823280ef039c3f8406181c60344183402f8dbe239a011c34f087a018417a8023162a20b41c44023869e10f403082f506460fc441a864713d6008c03b8205041a0854109856703f220cc19c811d0f6600bc32480cf0a6615442748663128221dc49388d91126230c0af83108263250449388d91272243c6f18892805f3c743f04023869e008c21e806105ea0c8c018802f003a07e40a38131062a0f1432e40cf87120e9417682ee80c310f40118835069e0184102820d042a084c067865b03ca0e0c18280c50a120bcc1188e850126250c4498939127a15a44a041e5869e01841068215087a008c32382ff0d1e) (q (ReplayFast.packedGroup 6 0x1a8c39182bd8f22384204dcbab006e382c238829b1c69000603f8e0b1c1e11c414d80d3057a00d402c80011756042470082c51c12026c164c27b050609fc6e186931bf90b1602c8bab00f21ad215ec29b1c1603ac34c871b094a116470486b5085e316c5d5429b9c16035420a829b1c1a105c58c8e06853703541ff8e0b1c0e10647084297831a357213cc1731ab909de2678a5d04f609fc6e186a51bf909c63a68baa84df244c0d7886884d7195c81b8eed0cf9099e32086c684cb07e40e84207879a081c1f0425b82ea00f4089808100be11f415786b71fba3d8435381690132143c22b844c84a7135c4d1424983f20734095838e8473229445385ad115508ce26883ea84631934555414f829e0eaa117c72f0616170a041c08304cd0386070822f084210645c7422f9b5e109c5c541db822201040ed422b802e00ac1f3421b8c0232642c5871306161c9c2e142158ad619643d6421386c61a32107c41b0f81036600b80d881c303845c841a78cae30c40d38f30841b00841ab406b80d63bf2102c89304b623620d3c1a705c1080e01c83be83ff03fc79c8fdf04f6115c50441e39036078a02dd07100b507e60d181a51e6101be03787c683e33c941bb903683df16c40314073803201ca0f2c0d301a20e3c4b941c985823c920d8ce29112505f60168019043d05ee73d8942826304c481b41678fd6353c3f58c43197105962a382c90e6d058e1408e2c82bf1dcc47b415d8e7e33220a7c0090b820a0c67141439da20f9209cc139006505068018ff6827b121c244868082770aac39541398052080a09bc08102c5008e011877a814f0f2c053412180420482097c02120d9047607e8788819f3a7c1e0409b81e6026a05fc81b03d102e65ff892681530434376405b858a3b0a026c04d052d011e32d8c6d0cfa168c0d58452808b0e1c5224021906a011c32d8023062e06c43238021008a0d3409e86cf00b60da4261838b040a04bc095852d0709016e3238023008e196c18b8021036201141a6813702820ea2022c021008a011c32d80a90172142405f8047149a196c054805a817f011c32d8021008a02a41bc87d3004502e6023865b01520de43ee8023036214bc7fe8053006502a601183170362011c05f813b0745016e0118317029e0834023865b0c8e02e42d985b906d20e3442c85f9080e0d42022c023062e00840228379008e191c32d87dd1dd618fc847856b0e9e16ca022c647008e008c0d883170042050c09d84f309aa3a1a010c023062e07e40104023808e0dec18580450046031448e86e10616016c0ae89408047011402d811d0616016c0678ca30152011449c8047004608340a787e3063235241a48437128211243e48f410bbe1f5a011c0cf008a008c050c517018d008e32380cf0976011c32d813900460c2c6518045024a04ec0a180a1106611240be40cf8616011402d80cf1282057c092815d867e07cc10a81279a7a24e2067c04500b604740b340a1808e1ddc32d864709e618fc10281fe808b011c02d830b047208340a78315149a0c2409280450e9224e44a0855f123a12c479586290caa1eaa022c0470472033c185805b029e008c18a863d041a102432d86470faa1e1c0258045045e0ba416880a10a6a0b941b8839503dd033e185805b0472053c011804702ba293418c893912861e1c1b581e4818330ec4a040a9819e1ac202dc0230616059402d830b0152030418d8232818302a402d80470cb60c2c323817b041a1fe419e80c5123a049409e8137024e1ddc060417b8152016c023865b0046191c0e485a921ba05ec19e87b7040a084c1b0417b8616016c05481c902f6008c062891d21ba011c32d834d0fa105ee01185a902821edc0bd41c9861602a402d80470cb6072406281f11272083c19e81f304a5083e185891d018a1b820f8c0470c8e15ac415822107510726185805b008e196c32382770b9a1b2c31f893903e6156c2be40a980b6011c32d80230812072431d8331137e060c28a84790bf602a20f7c44508090726185805b039208343fc82790679072602d81c906622aca0e4c05b0046011c0ae86470ce217742e6856b0cb620ac11082310751016e011830b041e0c2c011805b02cb1d3c1f840a98cb643541bb85a480b70c2c054805b008e008c1f88319065e059449c83650cb607bc0f885350ab2072408586ef053907c623c855283df16dc204863b0cb613a41ff89410b46157c2ef8f1304e1079600585bb061d05960548319065e008c185804702ba016c1f885b706ca1024198863d0cb6200c35c832500161e3c290853501420a741fe80d3071e43542ef8165028e250c3048c3b09362afa0b2cab9160a40c457440a98616008c107830b004602a410683f082bb33743a08535158902a618580a90e9e14ea054c04700b6191c32d833d0b66191c023802306160fc4204865b0fc602a43c3877709e629c4018822d03e21544135853501d2057485b405b808e0c2c0118a4d07e1011e41a80470c8e3944023874f00b605940f2830b008e005449c416583de191c0b241ef83de016c18b83390622016a0f7c023061607940f7838304360dc44cd834e8437398c02d41ef80b60c5c0f78205211d07be02d83170362008c0f7836d08160be473185590aaa19dc538415f818a057a0f2c0cb008d06ee4eb861a82cf008c18588ed11b2) (ReplayFast.packedGroup 6 0x2eac07c81588097012c08a807f00a6135c1d98f751482175c37d411589ae000401b822521361d3c0a4404b8002000c01b804b175614f4703807f1c160b1c23780f909ae045422b84a5023a1c7a08ac0f9006e000c29e800107fa290463383b50e9a382435184590fb101fe00184ff006e0142025ca4b09fe014201bc03718ce05fc6c68d5d031a05bc001853d1c1603f40da86d91f42012c03f8bab058e3fe203fc04b1c0e00dc633817f0006000404d8e0d0aae13840db404b806e319c025800100fe027603d8baa80ff00dc633817f1b1a35740c680030a7a05bc70580fd036a1b647d0807f1ff1025622b8463013a129203fce0b084e384201bc0030a7a04545d580371b1a025403f40979bfa025c70040958ab215541b182c6806f04540b780031aba02545d5853d1c1600dc70841e1832a1b0482587331d2a341c153837d06b20e3c7024037832a00dc076842706ba1d3422b84590d321a8c704904b0e46327c287845120de11ac709860109550456000809b1c1a07846c68f9b085e381c36b811483c3000c000809b103d01ee217807a82d73fa4704415988ae118c704846d02b101fe03f874c812b1b5c69040038006383404a8ee5018901960008065055a384c42a8e04823b40045d540038006025670584d71c1a02540aa88f5023a381c1d98e0b09ae383404a853f092e383a0aac4231c21047626b8109823a383204ace11000a135c7068e0b000205ac2178ee5012a101c08485450a7e363470781a503a2196c3fa4109861624c204ace0d0d1202540728e0f02aa04220b5c4d702d506de7f28d208367383c703817389b638320b5ce0d1c0e047627084db1a423f94707411589c23482084c4df1a41041620e8e1081ff136c703408187222eac07c8b1d0ce2013c0008f9308ce370c6c88c93052a380457c8dfc80b738446c683911c0e11bc02f8e0101fe181c02d8e130b1a0b8c117870280b705fc1258e0101fe337c6ae811302de2c741d2805b02b6115c70781990101040e3748d2082031a5469040cd88e611c470989b71c1d02060408e111c02092c30381ff094e0ab4154871d1c0a37f47ad81e1052241d4378409f8002026e2198049013e090c4c040518042052201ac75f1ab9000e09685088003000c04d80cd01aa000406980351b1a2174700805117560a6c16484ce813b11b4704409b8002382c22b811c806b01445d58037006a383414d8e0b0a8a088c03fc69f0db60412028c0510fce381a028c10118ce01fc0838d8d0212380401a8e0d0002382c075805108ae11647048c810a1e35740b9818d013605a408781151fc6348204dc46f00be15143698f6120961c8c35b86d50b920b540db40519c16041c6c6810118ce00d470680d106961c74353877f19be13840aa8d20806b01440838d8d0212380404e8c671c16026c70380eb01aa0124219803508ae116470483b507ce357426b818d19be096c15e8e12806b01440848e01013a319c705809b1c0e11bc14d80eb0206370c52e86af0e4600d4253410380a210cc0848e010536382c00585851c22181c30d88fc80a302746338e0b0136381c237800101aa034c0668bab0206363442e8e0100a2115c000809d18ce382c08ec4590fe63822081cc6717560a6c0d68271021a1b3436c82d10e9a1a64081810589263572081c07f1c1611bc02f80eb0a7a3c142878d5d02e606340d9816b0e660dd41ca409d853604040818bab1b1a3fe470580010136040c6c681051c021a6435087310e0202747088a6b1c0a19e4709858d0bd902760828e01006a382a001c00318cd026e1b1800080a30a6c70580eb1c221d343038cfe800300047058e0f0a863634083810b04a1000670780011c0e000c63380511b1a041c04e809b1c1102760838bab006e382c238829b1c32035422b87b880a301fc02f8e0b08e20a6c075819300a2047438882711756042401a8e0080a30144705847105962eac0848e01055237f4162871d0e2e1a9c04e8e09075e116416d8d5c813b03ac06982bd14ba370c349827b04f2027215ec45705790b2e0288e0b08e20a6c07582710e3e129422b84591c120af61da87ba80a3382c238829b01d6384c0288e0102122eac15e8e0908b21294138871e857b384c0288e01021636340c981091756382c238829b01d60354138871f0e4a129429584570a1e1142138c29b0579014602f8e0b08e20a6c07582af06b61c6c3d88d5c806b181c7084003820a040412840019c1e00040018e09077600d463381051c020abc70984630f7500d67078e0b08e20a6c01a86a90d5e3e8439182c51c02042413840359c1e00040018e090776033401a8bab0212041c7008d8d055e0aa47098dfd0f76115c55e8a5d0efe370c66f8dab03c2014201ace0b08e20b2c700810b00690b2e14d82c50e3e0af67d0874c806b03546c680350d3e1b6c1ff8e0d04f2150201ac29b0e99000e70584710536000c38f8fa1006a3804082810904e2319a01ac29b006a319c3a687e7175500d614d81010eb62eaa001c29b1c1603ac252845918ce041415e8e008003382c7078471053600046338101020a040c70082bd17563634705829b01d6016438f871b1f4200d4001806c858b0a6c15e8e0a8003383c06a80011a42137c1ff8e0c8003382c7078471053603ac06a80d3019a00046c681070f7a2eac700803700da))))) (q (q (q (ReplayFast.packedGroup 6 0x383439d80371b1a153c0d2800319be00e40068e091c0e0ebc23a8e0b01f201b434c86a30e1a1c543918c5f0eae110c25385e10a1e29e4709403d9a42382c22b800d1c12381c01b8d8d08b2319c377816f1aba00f407c8bab0d661384706403d832a000c66f800d1c12381c23a805f006e363404284e309c2383c70681a50d662eac163803900da02040f08698806f00f4633804b006e016403240378086382c2a180fd001a382423b8193010a000c66f804d006e3d52026c04b00a6013423f8e13055e01fc700404d809600f46338e07009a1b44163404d9f42382c07e800319be01344c98baa80a7010c705854301fa064c0018cdf0db2014a03fc03d18ce013c58e82b51bfa0a64147404b812a381c20a803d18ce010c70585430326000c66f8001085e2eac025807f010502560218173082a00f463380431c16150c07e8193000210cc08e86d90e3e02540da408382de0ff2032c6d11755013602184db013e3832025c03904463e8c7714043801a3824021846d1c15010e0218e0d0096105470786eb0131012e0418e13009a38140c880431c1a383c0068e09010a000c66f800100ca2eac01c80f50446026c34f82b30db6009402585451c15019670780831c2600040268e0500ca02cc05882b3004a06a469080431c1a138404b40b39c1e017c04bc0971c0d02c60268e05008638340018cdf006e06440068e09010a1ccc36a8aeb1c15020e041803d18cd026e02c809a8133041470340838086383c04c80831c1502660268e05057606440068e09010a000c66f80991756016401c80f501373d8c1114099809a381415d80431c1a383c04b8e0700be382c0c8800d1c12021400080fd0a8a34947aa8723012b05bc04a83fc812f10bc375406581fa382a026c0431c1a383c0068e090006337c0008e0b007a03f42a28c67010e21547098065175600e4212822308821a643518605009e3ea43918e01012a02cc147804d04f637f46e181d9037101960218e0d1c160004707803d18ce021c42a8e13010615140328e07001a38241d78e110c0232647c3871f0b910196000808710aa384c0d5848700ca03a415382c11c020d6c30287210e5217a41d9842f0921020e7068415082e1bac7034065801a00040ad81ab10b61e52021ce0f0002010c1b18e0701361cec5d540438006337c707809f175600e407a806d0d461c8c34c904b0d823e840068e0906c6381c23a805f010a382c01e8c67009e01946908111031e054c399804303563574702837d06dd0196707803d18ce013c70583631c0e000c66f809f175600e407a806d0d321a8c3918fa103520a5c021c087001a382423a83af0e1a100402f808500021ccc153806501d238042458e130106179c6fe8043094d015e00280010c0e180470083931c25010e22b828e806b000c66f810f02220402006c00319be003402b8c66801b0ed40018cdf0002118c02780b102de00d45d580390086105470580f900da1a6c7a2800d07da131c0ac8134801b00042318d91041200343e6846309063ff45814043809e00042318d91076a0f9c3fd86e2806b000404d8003012e319c01a8043019a118c2178098819b03340d94035819a383c21b80351c1503363f9809718ce119458e8670806b2eac07c8034812f000c66f80579aba05d4007403d8006337c0bb800e806b383470480351c12120407f40359c1a382c29f8bab084a11c40018cdf007201b43518723094a115c228850f006a1ad407f40359756383470584250006337c01c806d09be348401a86a30e4614fc238843500ae384201ac00319be068401a8d8c801f000c66f81591c16000c66f803d001e383406683b50206025c5d5835d0e9a115c34d8f45026a131c06e824f00aa10d41f340dd8006337c01e8e0b001e38340668103012e2eac39a835c812f033408a809681330ed406e8ee0812f025c22b8e07001e383406683b509b605aa04bce0b1c0e11bc0078e0d019a040c079800319be00f404c86a90d5e1afc39180970269040e20b819b1c0d03360078e0d1c1603cc0018cdf007a382422c80990d521afc09a81550006337c01e8e0b1c1a382422c80f301321abc391846d012f13ac252400f9c1603cc0018cdf007a027c5d5800f1c123f6c691400f813e2eac2748e0b01e6000c66f803d011a033470382c7041e0d7434c869b0d46412c7a28723026a05a46c681090206000c079808d019a381c10786a30e4611bc1da808b012e003a084c457019a381c1da849d021205ae3628e0e82d3000c66f8f190e9635720acc1131ab9045621786b4812f143c04b8d5c8207383c271810282133b0427181031b19033621686b4812f000c66f817502261a6434d904b0d4e05a40018cdf02ea00040cc81971c1e3814241887310ae025a04ec46707c901ee024807a80af001400084ab0f22180470080571c25012e0018cdf03520694690804b1b19014e6ae81710369012e214803782e23572001c0031c0e012c084400f89062b0c007845718ce03cc252400380a6000404e8e0b006e319c001845708b205aa001c04b1c1a10943a686a30e461a7c36d869b0d4e03b4001853d094a11cc2368e131c12022c13b8d5d1c02124c0668d8c806f012c7068e0b022a2eac07c8425028200da08ac053000201ea01bc0371c160004112804b1c1a000c29e80f9084a025203fc415085e) (ReplayFast.packedGroup 6 0x27e85388ca812f174478483a6810720e4033809700ce0adc78a88850106211c446406780ce23ea04cc3951f3e0b440f986fd053d019e0338641001602646aa88fc8133002c03380990bbe178429288f8813322c40108035203a019c0058657013e02644408a4d0412070a04cc09911b6019c0058d1509d20084055855b0c46161c2eb8529014a1ffc26588f0813f019c005809f110202ac2b1808511f102ae00580cb1162026446d8021006a0294001897111e502962ff820b2099027e04f809911b617fc0338657001629342ec828705ce403c09f409f80ce002c04c88db0c820b64749888081333cb4033404b80961a0a04ac3b70465024e2b58de48047168401140858cb2085a028d02b0f6a0932006c1fb05b20a2c19681771d2d000e2978095000619146b382fc80070c2c3d980031dae0252001c099012a115c0288093001a008400186f30bf614bc4078409195a14f4042870b01d2288423d81070eea142c67d8b5119f210543df8e3a810b12bc028800d0042021404a852f0006203c2748cdd0196027c3ba80ab014a3dbc4cc40ab899a27c2052c0a5065607ec7b78ad4814b3dbc530409f92b625744b5894f12d2259c4a582d903f627da04cc00d004202141ab4095870a000a049c52f1b560084129880e80a31324001400d8006102406f8003101e14bc66e86f3102a141465684090bf6024c07480951442196c006847b0b6e19041ce8051004207d47fe8ed5040e09cc0058d310132026e031814f1aa616ec33040999116025e4478f51112102560858a20812707e4298400380062882033c30b11fd014640a8050800732b4297800300ce024c2a8881516aa141479888570285024e04c8093034600840428067195a17d416786ed10ae041c1f7406780ce024e297809280cf0254297806701a603540838131012d019e656852f0132026c0334095995a025469f8857013e2a1c406409f8a5e026e242851a812b042c297867f0d0218d428f84850129000e297851b0006026625c880c8007431c24280030bf9025e010808507dd0256656852f00ce024a001c4b900050216656852f010a28844e28093897219fa042c52f104e146a040c09312790116022855880ff01fc15b850314e625042818a7300420f5c0d8812680ff29cc281894307ae24e403f80810a420bf421b89411e82177c2f08c6d1279020603f8a730a060f5c27f84e9010224c42a3817b0a2e0494010803503620cb2040ca730a0613fc498894309d220c4048890e80ff29cc281892714e6140c27f89310a4613a42a383d102f501364618021185e00d2025c0250d09010e4698e9d115d00e60108034806f2c2c8434035807200d4026804b007a00dc1eb8707114a08e403f403d806a226c01e85cf114900f601a804d0b7601fa01ac081114a0c2c4568035115601fc11c85bb007a1c1c44d40358102229418588ad1e5a010c4518895113222a401a855f04620a340e0857d10f21fdc44b40818102431c45540818bfe0c2c4568657010a0f5c68180811136082c3be8c87114d02061eb8080810b0c2c01b88ac810719646814081913619640408d031e2a227a040c56b0cb2020445589e9042e08dc09440819146020444e8e6d1136126468a8507115235940b288a081030f342eb85ea80ff01fc18588ad010213a42808753113d02061858d15115901fe18588ad0cae3c8c451830b115a195c27480350a061aec44d404380fe229c356803d807a010c2f788aa80ff211c44d903509ca22b203dc0b9128101b602a858680cb3e7c46c405f8ac6164a02dce5b1cbe33cc1018bd2804b00942e98fd6804b174c0128f4903da18bc2e986130cf20da2012c5d300be016c14482f700ca0a9414f80a5004a185a032c05b0ba619c4863874f00be0194148846880cb0bdc31884b50ba60a841b380a510aa185202dc05f0ba6111c03286710c620bdc4ef836906da216c052805a80cb017c223808b063e277c1758ed080bf40447fe82590a3e13043a280ab0271016e2e982a1054a09b44e64045838e06fc022840901d10166504818480af1b440c2405381de03c46d1404d9156012e1859067115900f601e88a91ea2226a01ec7070079010e32b803d113e010c406896f1141010e28386c2807b1c1401a4039861622b201ac8a3113e00d401bc0371a2900d671b8034806f26cc44f40358be222b2007c031003a087a006c6e7000714bc40682cf0cfd000601b8d8d007a115c00780351c160034704845918ce1bbc1d9804f00022eac20a800319be00e407c806d0d363d140b78d5d022604d426385f307d900f60008bab006a10540018cdf0072382c07c806d0d461c8c0068e0908da384401e8e0d006e363425284a70a7e383c0d28056807b00d4216800e806b003c1d98efd216a00dc6c680350dd2003c2438e0f00022eac70580f91c2611ac0018cdf0072003470480851a42067401e8e01055e3fc201ec00f090e383c690819d00022eac07c8e1301ca039c02c80371b1a00347048085007a1a647d0904b0eb238141d0838f0b2e357201ec001175603e40018cdf00723ffa000c00f000201ea007c0371b1a1ba40068e091c0e0ebc01b8d8d0002348401e84e309c2383c70681a50a9e3e3c0e8816f001e021c36884151c16384402d821b136e384a007c00f18cd00f65d5803d1a42381c27184e11c1e)) (q (ReplayFast.packedGroup 6 0xf9421c855501e2190c3598095046e167c05f81eb028e102425982730c4a11ec04d409587aa093404a812e82b33c5444241539a2a01ec2ed85610a0a14041f240938cae00840354083898a059201ec29d007a024c0a780831115024e6a9866105f62764312406d8bb215ac049806d02a6342c346410b82b2042a05fc159017d033e0ac80ce83270564335419182b219d201bc159006d06360ac81e280df0564037406b82b201aa0c2c1591ca105fe0ac83a8815b0564056417b82b20882097c159025d008e0ac802282430564090411f82b2047a0bcc1590d0d05de0ac8b0a82eb0564209411b82b2046a0b9c159120505c60ac887482db05640f4416b82b236120b4c15920e105960ac863e80f70564338405582b21b1a00ec01b003a15d2012c15900a9002e0058164801b16d4033400b80ca003445b8d15124613a4032888700162f7c021812b0a0201ea006c00d0ac22482005c021006a0c2c005802510d6345428090131221002e00590c7001a24820b2c12711c1002e48f886b02ca049c47081af1e4e0dc400589251e62127c0bc4165824e21ac1858a7715ca2bbc00584f11e99056e0ac8ed48103163c04041598c8201920aac1d706fe09a20a9c659079e24b410a85830cd9051e1c487630ea1050e6f08247174504e601088a91f8200844548c2f117d04d632b806480271c8c00940bf817e070a093cf2d00c9042e242810a823b432c33f410b8042033c22a410992263d647834107847e0212081cf111a960c82080c11d1fe1031e08e8782818b047452d40c1823a3f7a009c11d002502c602283e4811b04a411d808c81430904794400d804200d400689a70b9502660f38cdc811b195c3a1400d856e0032022c59518f23b4407889d6801b249400585bb1876248a005c045124a0c2c863800b001a195c3338f2309d201ee7898910808b0114032c30b0019011605888f30cae19a447080450072248448888b70962195420f8922808b008401a86571a2a13a40108045008622dc1b98d29110e176404c4045a05e19a4022812500ca13d41e483db125a2a42032c77910d501167958910802b09fc1418dce801b011403d84bb001a10dc28e400d804a24c400a890f001a1cdc4a1400d80ca24e44a08021001a06c469e407b804a24c400a843080cb17440a88044809b16c40334045804a0e7a006c00d02da23b2012c04511260054001807b004a21dc812890e808b0054001807b124e243c00688ed12821e1c03285611272157c0a885d51286013403f8045127a17846f94065804a21dc0108035123a3d9c461404d9e7a019a012c003001a23b40e28015121e01ec0c2808d08b90056012800d11da008401a8065106e224c0658939002a0132032c021006a019461788c280cb2504010877507ba24e42af83d10c8a3b5484581b1020e15ea012c02100ca00d2006c025124e250400689390abe008401a84b713c6230a006c00d218e250a026cdd9008500364a08021006a028449c80c1009a224c0d882d9001a27dc43b8015074d0306050893912820094493890f00f63d042ef85e1127a261c636404d809a00842ed80c102a21dd2060c021026a00d2050c5611282028402182051d8e230a050c89305b217fc01080350722030448780c5060e0a141b8825501420c9a062c5d7128207cc76283d3127a019c2f085b513c903064498941004a249c21d8e97035a3cf447f83d709520bba050c30906cd01960f98126804b028401280c1123a01941d38021006a04e41aa8876804b028401283dd127102860508003018d02860108035000601941d380251272230c2b0810280cb008401a80651f5e000c05040c180060312032c003073d00960128003021500960018021006a01940128043061a379c28b4025804a15dc1e88107018101962bb8021006a042409c8065020206c40928b248273000c0108035025604d615f88c2821300840018391041a0422093cf6d118504260a481cd03960422085c9310736031e49880c7086103fe07f806680a7042c0298c56823b0c2c3c2802106be3c2208ac20d039a36a4088c30b0395016e02d8e66821703d43b241098eea3312083c14700cd041633c907a820704ac3ba8c2e820300d4783804281ff25d439c40f390ae1ea2078c53507ea28ea077c2c3039103b60fc8ad681bf195c15140b990be21fc0d78888816702cc07c80f3166102ce5c780ed18a50296052846d20ad02966d784751b69015602a812e813f127c0334097855207646934043814a019c0218f151195010e0528097119e000c46683a7008614040108551096e00d4290809f11920f74468875d0105027e4668edd11a9025e46a809f012e234a04fc3a7016623442928a430bbe02e43fd809e8173235c05c887c81bb019c24f86088173010c0cf80b911920f4c03340cd83f600d205cc043074e286474788c48167157c05940978ac6025c46880b3808615e204bc0430196232404b84bd11ad02ae870844e8087010c05588d107ae019c05988d30b6a420c46b40b3815623440598a4311ad02ce1d380430cb2340c46780ab11a20f7446483d700ce12642b58e031d1e21f4462906b0a4902ae02183a70156235c2dd80b1932a019a055c3a7014a019c2d888d30cb23a3c2f78cdd03e2116a052c3a7132a010e010803511aa232c25883a71e2613a479186590085) (q (ReplayFast.packedGroup 6 0x69c13280ef082a09ac2fa810b01be01640c580bb0f8e00746e6810f0f46115c041816f0076042408b8013000e03f45c481d7170d001e00380110182129c38f871d0d7e1cb438b806904ba2f245a78b95020607dc099403b8bfe052403290c70056002c093808f03ca00840138657001e3c8c2748507017e0934077826b00b217d406f80bb0f8e00743d18457010605bc0c5810b082a09940d38275007603e4020403b8192030c008800700e21a64386803b017a03d42008dbd0b1e364a01dc03b1376031c05240c99b5e35cc74c80f50a22031a05dc0650cae00840bb401d80ca0524093802b0cae023c01380bf0042431c007824d01de09ac2fa80df03163c8c2838059021610540f28265034e13a413a800b0bfe1f1c262801d02ca0c8400d81d507da115c041816f002602ec0208ff70d3e030c6d78d731a6a0fdc06340c3802602ec7fb86991eba00ec06484751d621e3470e404188ae019409386571e46069c6e681490056023c01380bf0042431c007824d01de09ac2fa80df0316141c085841509d209d400585ff008211bc01d404188ae10542ff80411c36371470b875508da33fa020c457082a17fc02080c908da033c6f440418182129c158871f1c86373c7d0875480273734009401d80ca049c32b8f23034e009c3e38dcd011e0524283802b017e0084863800f049a03bc13585f501be062c02c810b082a07941328275001617fc00e857507da075422b81050027042408b801317162f045d780fd05620302009c01317fa2f0c5c68bb10b1e03f40614013875e04645c48b7517262d3407e81130082004c2534119875e04642c78b9117922e145ad804301fa0ac409b80411745046662f87131f0e3d0c38f87812071045e5e28bb317f22e0c5ac8b9f180a2fbc1d7811300820bfa084c10917f211d45f7410988de11b45f641058bfe052403290c70056002c093808f03ca00840138657001e3c8c2748507017e0934077826b00b217d406f87c7003a0fb422b808302de15d40ea818b0216105413281a704ea02ec01d80c913760294063846f08da37a470b80cf9a6605840aa8347020a3a32063cff70d3e1b6c2a381b4817702ec07c80f5199a36f46d781171b2500ee01d80c70282129a063cdf71ba637246f582b10c3900ee01d8269018e1a8435187270e46129c01a87cf020607ec25b84cb1109020e20a826507f6020c1308b710232059c23780f919fe09a2041c021019e21945558f1904dd003e0c6800f02fa0c842ba808281e3019432b81491e46023c21985068147192c01781ef0171026668a8064811f019432b8667218e009c01090b9030a06443168b0f003a028a045c64b1a7a189a02cc657218e009c010819304a500ae03286570cd2052415b802b030a03c40458ad700b1022e0138065218e195c15b81850116199c01580f10c4200840a4808f068a275c04c824d03be070a04cc021001e1532047c017011e052c27a402b80ca022c32b8667030a431c04c801700560fb204cc0f100ca022c0c282b70cae0d140dd80990c321bb47968149039a13f204cc0f100ca195c1a2861101323c92078c065030a022429c851a819f00d408488ce81570e544a3408b80ca195c0458f2281330bc4682408b80ca022c25d818501121472046c16d0385022e0a485068113195c01080cf0155009e013856c808f373c62e827f1bb5009e02385ef011a0264725865b0cce431c2c48149004217fc0448017004e021c0458005087e052c27a8ca119b634246898ceb00120a040ec823481330b443a08371008e39a41ca80f0808f0c0404685130bde1d0404c8149029e011c31d8573211e34120a7ccdd013214dc4eb408d811a01920a4c00300c9051e24c806682070c2c2e240f186162042065c1350cfd02c625d800a81470c840b2409b8a3e002a039cd75001501163fb8f9e807b431c30c85ef07f226a2001c1531a2a141401e8501000601146c880d30456026c01085290a661452022c003007a345428280210a52026c2a781808007345404d85050a0200f41b1854f0a6614d40a98657000619a4069879b04560f9486380210a52352c0338657008a1e940968245047e085c1398159029e018c17d85b50cc1011686380670cae043409680b10476085a001cd150a0a140401e822b013614cc29a80e9007a345428285011e220f94001865700421d1c03d8581020605fa01ecd150136153c282850102a6000c32b803d01a603bc022836307f62bb405184690bae1d1c0398f25059a0252039c0730cae008433c817707d6006c190817f081a0072051c09b00060fca022cd150136153c113403d9a2a140428284390136153c2998535000603a401e80a3043a06f201ec12d1a2a008428080cb0292141421c809b0a6a14cc07481530cae011407886d1048e091411f807506c607ac0ba827309ee00f2078c06702920d8c0a38d530cc218947df80348197345404d850500ce14040a980030cae431c2eb8363025a19a410980b10da206f2058c0210292051c33082fb0c4a00d42da89cb0cdd026e04d8d150cae19a486390370cfe0dc4527850500ce14040a980030042155407881ad0c861acc06585290162167c05f8147081211ec0c38035072e19ba058c24d0b0a01ea04dcd150cae140428280b1025a293c81b86570cfe345428280670a02054c00180210afe) (ReplayFast.packedGroup 6 0x1640478131005e0474040801f18a2011c0c78bf51c36027c01e803b018a22e2069c001026a08a406980d1026d01c609a8089029201d40d58008805304240388ea500522fca084cebf181200ac75540ab817e156204ec0630171000e00184d90c6a03b2001c3c7001e000c82f81dd02320432001c0030139005e0558016815302a400b40338066005a037c06f002d01b60368016820f046c00b40f7847e005a070c0e1002d033e1228016817b08dc00b409d9ad201560078f9b01fd003e00781490061003e06f8055022a003c0848021076201ec04e818680ab02f402a850709ae02c609c80f680e301040138c02800f001c0314055817a01fc27481ad00aa056c09c83bd00e20444067407180423e6407b81251f56409c0384055816202f402a84e901be06b409c81170a4215241de40b180f6003c00085dc801f02f406f856b00422934007810700fe0f4c1ed803102f61a42007c017149a02f40a481390062003c09580cb027a175c032814901be141c03a80b1003502060408b6e81eb17e424380f48113045c072801280eb049c03a4067824e019a032c08900c900260048064802b0054032409381260192077c0ef00c901b60368064805f049c0174003824e000c0324085810a019205cc127017100460088064827b084c032413b824e09ac032400f824e003c03240138026019209cc1f900c904de093840280c3049c0304133824e189a098c1270c9504b6169806482531834032411d824e1db208dc68d00c9046684c8064822f049c16f407d80fa019208acd0300c9044e292806482232aac032410f824e26aa086c1270d55042e09384f8821340bc03241078e0a0192082c9f500c9040e870806481fb049c86e40f9a172019207bc127142903d681b806481e73e5403240f18e0e0192076cf2300c90386332806481bf196403240cf824e237a066c127071d032609388dc818f049c47240c3824e23aa060c12711c502fe2808064817b1b0c03240bb807e0a0c3728fa50d2e1bfc100801d1ed102de6178f2b116902ce11d801680ef049c03b40af848e005a055c10700c902a6032823b0109026e04d8868814b003475340a3932a0192050c5210095026e09380650292237c3158912800b0014032408f811e24dc026893a811f00740af408b8a4624ba041c189043a03da040cd370056350203ac2df00ea3fb412b4047803e00340234079803e3a9a03ac11d04ad01c600d86c5001501be0a18df7005637b202cc0591b5e36f40138b8e80b301640158041172101665c580291b6100ce3f286330047005c11f806507ae08a406980d10cd202142014017825a0192004cf3113ea005c0718256800b002485c856b0cb20f741e783e307ae29343cd8165149a196410b8005125a1b2411680330ad6046c7478129042a08fc11d80231dfa1d9c09e4023839a0164003885e8013293485c856b0cb2059400483cf07c600144968e8f0cb20f3c1eb8efd042e1aac7208022801319641ee83cf07c600140fa80330ad61964004406991220074445400784be009c00340678c9600743b6405996e2009c1304051834a095a025c0b10135011e215806680831064033403d892a019a01dc4a100cd00ae20d80668053109c03340278842019a00fc3f900cd00762dd806680171464005401b8a3a002a00cc5390015005e000813e802b431c00e4003800603b2009c001026100460018266801f27e41244009803205ea003c047000e31c413e8c7e800f00540b14001800e0adc09a80090c360004123800e80030524095800909ba186c40280110002002426e8613004e004a008c1cf01e50006000800f9e520192000c805041a002430d80010c7639c40108149100a04ac013800f00ce25d4014400f8042052409587c300020c7c1dc80090c360c0c3098503085a003c33c801700221bb200bc0d7003e25ca007c021002e00146508c748013000418e8e91004e18f40468149025617442e981270022019479181cd0036014400782d10c22028433d80091bbe275a004c1cd0042438429b848700161f0c00480670053038432580b9019a022a004cf2506e213a401084150a0604e40048029005e333c21d8f19120100a605982dd0052365c6d685c71b6500a601482fb0b1e1642014cb4b05723342004c0b90c4a02ac0048cc1197a05745a5400f801e02a430c401b80ca3c8c00d843301b1006e0328f29109617d41228247029204ac7d98001063a3a44008831f02ae049c0e685d30ba2009c31e808d0dda01d403c8033028a019c1d680a312ea1ee400d8029189e314c20c8c56805317fc0148d951b1236f46d1813b1b7100a644180291b5e11646d64029883200f468e8d871b2633346cd85b103b5006e031801b0832361c62982811b35006e62780151b39000684780010ba24212000c0290036052409580010c3618642e980b7005600ec03c862c80770434018c127039900ae00b89df0dd900060a4812b004e0c0c180806f005600c411e82471e52044408a81cd000202046d240318062006c31683ed00fe10d2015c01b029204ac057803100961d1200ec0310036098c31640178cf619fc1c686ec80271a2410c806680230e340718760801f005c0148021049a431c10f4007856e03c403286571e4613a40108027218e00ac047800f04ea02fc0a4812703ca002c2ff824d0a0e)))) (q (q (ReplayFast.packedGroup 5 0x2c00b800f00220e34004400f8146004c001805901c2000400580f9002e0f741f183cf2186082c007802901160064017801f0149006600b80fd021d003e0098001002e01f4087800e8023000400980e101f20234005801904ae035400d8011001d006e26b800302a2020c0c48f9304990066051800100260384251808f010200a4008820b09c63a9a008c0010146000c0478021006a016400b815b002202e43ae81308027028c07f400b8032002c00940198016040c025400f80fe05340018059023a00bc00f800d04163a9a005c0f9003601ec23087f2800703e400c8003017e135c007810b0015003e00180bf021a003c0288012800703e4001401981f20064001c4d90006015200cc0bf0061005e00e8149004600643c5801707ae000402180c0804705241de8017804e04d40108037003a0f5c03581490062008c00b81131c9a0f7452680a91db602f402c80050f360272011c149004e00c409a8021006e00741eb806b000200cc0118058806700740a48027004204d401b83d700d6000408e803b005e027c03c4019803a00dc00081351c0608442ec820900e2022431c81c30066074c00c8322807700040138149023a00741eb800d000a00ba013c01d07ae00040a483dd0076082c013403b8076007400087fb07ba0f5c0a4803d0087082c444892f1cae0034764403d807600743fd83dd007a22cc021888317be242a01ec03b003a00043fd816f00720f5c01e88c100860114448403d828e0264274803d00860dcc3b78dbb0a8e336407d82d50a4e1a2a01ec87b05b204a201dc149000200741ee809909d2030406480c3217a024403280a0804f007401087fb07ba04d42518099006e0f5c0358d351a82009c5b683e309ae0bb200ec021003a00d201bc0e701ca0334082401d8146008409a8177003a01241f480370946026406c803d01ee134426b81f50076029a00ec135014600dc01e809909ae134400780010292016402183bd008e074c03080cb0cfa291408280190bbe03a400e80dd023a24dc39e8dd91121007602c80010292019c39e80690126007449a88bb17be031a030c2d7027619e40394047806e0084051803d0002003c04c84d7026a128c0a483bd00860164268817700ea035c071813b0bbe011c05e8121161e018403380ad00d2024c00e809f209a031a049cdd9126d018606e8937187624fa023c00f007642dc091877707aa286c16880670c16047201ec0f5012500ee31d8e9f216d00de051803b007a008409a803702ee2a141f4403d800204d40ad80f907be034c097808d049a03bc03081368077026409684e9014625d40008149026a03e404680d30062) (ReplayFast.packedGroup 4 0x56c1ef80ed01e20f2c0008b1901b6035403b892d0452047c04a4005801203c400280f51631001600680010016002406f80f1022a1624001801706b2001404386d10f36013c1fe806d00b209ec0b48b0f1cfa1ddc07586e30262019c099815701e602046e685df031e082c5038f411d4e37dc02d81d908ea183a002c0010016002406f80f1022a000c0028561161e1e3c00780590262019c61d8132800b004c0028011001203c437b8084802703e400480df004a161408340058022002c00480df01e204540018085000a02cc03180f701720162008c0010bba01ea007c00901be03e40248171001203dc27b400d8012037c26b80ec8017002406f80ed0006135c0c14009800602ac00480af0012028c06786d1001e10440058011005e1944006801f1bda324472e828301720adc099811d0bc2017a008c0090146033c368800f0822000c00980191b0e36846d78c5301ee004200cc0090146033c368800f0822000c00b83590082313c6c18d9d0fbe00fc141860701ee363c30f82ab03ae025c3c9872b1cc2365c22b8dad02f236ca009c0090146033c368800f0822000c6d88da31b12315c07b8d95003e0172008cd930556075c05d878c801b0034026811d218e04c2007c0a300120354114400b8146002400180568013028c4ba801301c2)) (q (ReplayFast.packedGroup 3 0x3c400180590072047400688310ac20ff409880670266014c0088255001e281c0fe86030bca178c080401180120004068800b002e003441883fd06da0a7405e84f6801f002406f81150016001400180f100b204cc2b0813100f609541498a071bee1814037400d800a000c00480f101be0454000805901a2038c00580f907f6004c05c800702d609ca002c00101a20024078822880030024078800101b2002400280f9001a037c00b83cb07be05cc016892d1efa029a000c00f01f2001400480df07ba056c012800100160454078800300b204c401c8067017207ec6fb8ded00562e8a007c0f9000a002406f83dd002e) (q (ReplayFast.packedGroup 2 0x13a40008f130005000604c84e9000a04940008021016e00d2002c1490162060a001c09b00030024078800101ca2c640008009002e000c05984f7091d000e0068ed1001a1f6c00480f1218e001400080d10016037c08a800301f202d402c8015004a02e47488006801b0014000818b01a2002c00480df022a) (ReplayFast.packedGroup 0 0x132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31689 : (runProg 6 (evenMask 217) (s31689,get4 s31689 0) p31689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h98 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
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
  have good : Claims4 f s31689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4416,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5401,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R Z6874 u104 104),Z1788,Z1788⟩,⟨Z2884,(R Z7578 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4772 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5648 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6986,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7759 u28 28) u104 104),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4849 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5855,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2280,(R Z7153 u104 104),Z2280,Z2280⟩,Z3550⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R Z5218 u91 91) u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1574,(R Z6773 u77 77),Z1574,Z1574⟩,⟨(R u98 Z2592 98),Z7398,(R u98 Z2592 98),(R u98 Z2592 98)⟩,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5444 u91 91),Z917,Z917⟩,⟨Z1828,(R Z6896 u104 104),Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z7620,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,(R (R Z4791 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1126 u94 94),(R Z5702 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2049,Z7038,Z2049,Z2049⟩,⟨Z3357,Z7822,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4877 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),Z6510,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2401,(R Z7217 u28 28),Z2401,Z2401⟩,Z3694⟩,⟨⟨(R u71 Z736 71),Z5293,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z6803,Z1640,Z1640⟩,⟨Z2659,(R Z7439 u104 104),Z2659,Z2659⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),(R Z5481 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,(R Z6926 u77 77),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7667,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5750,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z7069,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨Z485,(R (R (R Z4899 u12 12) u76 76) u117 117),Z485,Z485⟩,⟨Z1352,(R Z6726 u104 104),Z1352,Z1352⟩,⟨Z2461,(R (R Z7285 u104 104) u116 116),Z2461,Z2461⟩,Z3868⟩,⟨⟨Z798,Z5340,Z798,Z798⟩,⟨(R u65 Z1703 65),Z6822,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2688 u20 20),(R Z7488 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4735 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z5549,Z1041,Z1041⟩,⟨(R u98 Z1956 98),Z6955,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7720,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4830 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1206,Z5817,Z1206,Z1206⟩,⟨(R u43 Z2198 43),Z7101,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3491⟩,⟨⟨Z611,Z5018,Z611,Z611⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6751,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),(R Z7332 u77 77),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5366,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1757 98),(R Z6845 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2826,(R Z7520 u116 116),Z2826,Z2826⟩,(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4440,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5413 u117 117),Z897,Z897⟩,⟨Z1803,(R Z6881 u116 116),Z1803,Z1803⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7591 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4777 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5683 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R Z6997 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R (R Z7766 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4854 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5864 u117 117),Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7161 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3610⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5245,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u127 Z1589 127),Z6780,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2613,(R Z7409 u116 116),Z2613,Z2613⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4540 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5451 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,Z6900,Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7633 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z291,(R (R (R Z4795 u12 12) u76 76) u117 117),Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5713 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R Z7051 u116 116),Z2054,Z2054⟩,⟨Z3375,(R Z7828 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z447,(R (R Z4883 u12 12) u76 76),Z447,Z447⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6666 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2412 43),Z7242,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),Z5298,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6807,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R (R Z7451 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4204⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4679 u117 117),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1017 84),(R Z5488 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,Z6933,Z1902,Z1902⟩,⟨Z3018,Z7675,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4815 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5766,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,Z7075,Z2140,Z2140⟩,Z3441⟩,⟨⟨(R Z489 u76 76),Z4925,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1360,(R Z6732 u77 77),Z1360,Z1360⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7298 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z5346,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 Z1741 98),(R Z6827 u116 116),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7496 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4284⟩⟩,⟨⟨⟨Z141,(R (R Z4741 u12 12) u76 76),Z141,Z141⟩,⟨Z1049,Z5591,Z1049,Z1049⟩,⟨(R (R Z1974 u104 104) u110 110),Z6965,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7734 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z5826,Z1210,Z1210⟩,⟨Z2242,Z7112,Z2242,Z2242⟩,Z3503⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z6757,(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R u57 Z2525 57),(R (R Z7343 u28 28) u77 77),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5374,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1761 98),Z6850,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2848,Z7546,Z2848,Z2848⟩,(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4464,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R Z5432 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u107 107),Z6887,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2908,(R (R Z7595 u28 28) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z264,(R (R Z4781 u12 12) u76 76),Z264,Z264⟩,⟨Z1108,Z5691,Z1108,Z1108⟩,⟨Z2033,(R Z7020 u116 116),Z2033,Z2033⟩,⟨Z3323,(R Z7780 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4860 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z7170 u116 116),Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u7 Z713 7),(R Z5254 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z6791 u116 116),Z1606,Z1606⟩,⟨Z2632,Z7417,Z2632,Z2632⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4561,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,(R Z5462 u91 91),Z956,Z956⟩,⟨Z1853,Z6911,Z1853,Z1853⟩,⟨(R u121 Z2953 121),Z7639,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,(R (R (R Z4801 u12 12) u76 76) u91 91),Z295,Z295⟩,⟨(R u7 Z1141 7),Z5733,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7058 u28 28) u77 77),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3382,(R (R Z7835 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z460,(R (R Z4887 u12 12) u76 76),Z460,Z460⟩,⟨Z1317,Z6716,Z1317,Z1317⟩,⟨Z2431,Z7259,Z2431,Z2431⟩,Z3800⟩,⟨⟨Z778,(R Z5317 u91 91),Z778,Z778⟩,⟨(R (R Z1680 u34 34) u161 161),Z6812,(R (R Z1680 u34 34) u161 161),(R (R Z1680 u34 34) u161 161)⟩,⟨Z2669,(R Z7472 u116 116),Z2669,Z2669⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4687,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5492 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1921 u117 117),Z6940,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7691 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4820 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5771,Z1182,Z1182⟩,⟨(R u98 Z2164 98),Z7081,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3447⟩,⟨⟨Z493,(R Z4954 u91 91),Z493,Z493⟩,⟨Z1433,(R Z6738 u28 28),Z1433,Z1433⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7303 u77 77),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z5355,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1749 98),Z6833,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u126 Z2809 126),Z7506,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4296⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4746 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1070,Z5610,Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6975,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7748 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4839 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,Z5838,Z1217,Z1217⟩,⟨(R u43 Z2247 43),Z7122,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3519⟩,⟨⟨Z653,Z5201,Z653,Z653⟩,⟨Z1553,(R Z6764 u77 77),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z7364 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z859,Z5380,Z859,Z859⟩,⟨Z1765,Z6865,Z1765,Z1765⟩,⟨Z2857,Z7554,Z2857,Z2857⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R Z5439 u91 91) u117 117),Z907,Z907⟩,⟨Z1824,(R Z6891 u28 28),Z1824,Z1824⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7613 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4786 u12 12) u76 76),Z269,Z269⟩,⟨Z1118,Z5696,Z1118,Z1118⟩,⟨Z2041,(R Z7025 u116 116),Z2041,Z2041⟩,⟨Z3351,(R Z7818 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z6270 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R Z7182 u77 77),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),Z5275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z6797,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2655,Z7428,Z2655,Z2655⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4576 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R Z5468 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,(R Z6921 u77 77),Z1876,Z1876⟩,⟨(R u121 Z2961 121),(R (R Z7647 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5741,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R (R Z7063 u77 77) u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,Z7839,Z3388,Z3388⟩⟩,⟨⟨Z473,(R (R Z4892 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1337 u94 94),Z6720,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 Z2443 127),(R Z7278 u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3824⟩,⟨⟨(R Z783 u12 12),(R Z5324 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6817,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2677,(R Z7477 u116 116),Z2677,Z2677⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4712 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R (R Z5503 u91 91) u117 117),Z1028,Z1028⟩,⟨Z1928,(R Z6949 u28 28),Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z7712,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4824 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5781,Z1197,Z1197⟩,⟨(R Z2185 u110 110),Z7089,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3471⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4963 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1447,(R Z6743 u104 104),Z1447,Z1447⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7314 u77 77),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z817 1),Z5360,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1753 98),Z6838,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u126 Z2816 126),Z7513,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4768 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1075 u117 117),Z5636,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1993 7),Z6981,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3257 127),(R (R Z7754 u28 28) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4844 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5848 u117 117),Z1222,Z1222⟩,⟨Z2254,(R (R Z7132 u28 28) u104 104),Z2254,Z2254⟩,Z3525⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5209 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1558,(R Z6768 u77 77),Z1558,Z1558⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7384 u77 77),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z881,Z5395,Z881,Z881⟩,⟨(R u43 Z1773 43),(R Z6869 u104 104),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u127 Z2868 127),(R Z7562 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4424,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),Z5406,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1792,(R Z6875 u104 104),Z1792,Z1792⟩,⟨Z2885,Z7582,Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4773 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5650,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6988,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4851 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),(R Z5857 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2282,(R Z7156 u116 116),Z2282,Z2282⟩,Z3551⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5220 u91 91),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R Z1577 u63 63),(R (R Z6774 u77 77) u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u98 Z2596 98),Z7404,(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4516,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5448 u91 91),Z935,Z935⟩,⟨Z1835,Z6897,Z1835,Z1835⟩,⟨(R u57 Z2945 57),(R Z7621 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4792 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5703 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2051,Z7041,Z2051,Z2051⟩,⟨Z3359,(R Z7823 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1288,(R Z6546 u28 28),Z1288,Z1288⟩,⟨(R u43 Z2402 43),Z7221,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3696⟩,⟨⟨(R u71 Z739 71),(R Z5294 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z6804 u116 116),Z1649,Z1649⟩,⟨(R Z2660 u116 116),(R Z7442 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R (R Z5484 u91 91) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,(R (R Z6927 u77 77) u104 104),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7671 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5761,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z7070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨Z486,(R (R Z4901 u12 12) u76 76),Z486,Z486⟩,⟨Z1353,Z6728,Z1353,Z1353⟩,⟨Z2463,(R Z7288 u116 116),Z2463,Z2463⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z799,Z5342,Z799,Z799⟩,⟨(R u65 Z1704 65),Z6823,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2691 u20 20),(R Z7491 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z5566,Z1044,Z1044⟩,⟨(R u98 Z1957 98),(R Z6957 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7721 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4831 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),Z5818,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2207 43),Z7107,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3498⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6752,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R (R Z7333 u28 28) u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5369 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1758 98),(R (R Z6846 u28 28) u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2828,(R Z7525 u28 28),Z2828,Z2828⟩,(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4447,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,Z5415,Z899,Z899⟩,⟨(R Z1813 u107 107),Z6884,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7592 u28 28) u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4778 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5685,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,(R (R Z7768 u28 28) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5866,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7162,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3613⟩,⟨⟨Z705,Z5247,Z705,Z705⟩,⟨(R u127 Z1594 127),Z6786,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2619,Z7411,Z2619,Z2619⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4543,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5452 u91 91),Z943,Z943⟩,⟨(R (R Z1839 u34 34) u164 164),(R Z6901 u77 77),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨(R u121 Z2949 121),Z7634,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R (R Z4796 u12 12) u76 76),Z292,Z292⟩,⟨(R u7 Z1135 7),Z5714,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z7054 u77 77),Z2055,Z2055⟩,⟨Z3376,(R Z7830 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z450,(R (R Z4884 u12 12) u76 76),Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6713,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2425 u63 63),(R Z7251 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),Z5301,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6808 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z7455,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5489 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1908,Z6934,Z1908,Z1908⟩,⟨(R u57 Z3020 57),(R Z7676 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4816 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5768,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7076,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨(R Z490 u76 76),Z4935,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6733,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7300 u77 77),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5348 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u98 Z1743 98),Z6828,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7502 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4743 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1050,Z5596,Z1050,Z1050⟩,⟨Z1977,Z6971,Z1977,Z1977⟩,⟨(R Z3120 u128 128),(R Z7735 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z334,(R (R Z4835 u12 12) u76 76),Z334,Z334⟩,⟨Z1212,Z5830,Z1212,Z1212⟩,⟨(R u43 Z2243 43),(R Z7116 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3505⟩,⟨⟨Z623,Z5054,Z623,Z623⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),Z6758,(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7347 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1762 98),(R Z6851 u104 104),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2849 u63 63),(R Z7547 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5433 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u107 107),Z6888,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7596 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z265,(R (R Z4782 u12 12) u76 76),Z265,Z265⟩,⟨Z1109,Z5693,Z1109,Z1109⟩,⟨Z2035,(R Z7022 u104 104),Z2035,Z2035⟩,⟨Z3325,(R Z7782 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4861 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z6030,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7172 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3649⟩,⟨⟨(R u7 Z714 7),Z5269,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z6793,Z1614,Z1614⟩,⟨(R Z2634 u179 179),(R Z7418 u104 104),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z5465 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u98 Z1859 98),(R Z6918 u77 77),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2955 121),(R Z7641 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R (R Z4802 u12 12) u76 76) u91 91),Z296,Z296⟩,⟨(R u7 Z1143 7),Z5736,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z7059 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R Z7836 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4889 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,Z6717,Z1322,Z1322⟩,⟨(R u127 Z2435 127),Z7272,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3818⟩,⟨⟨(R Z779 u12 12),(R Z5319 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6813 u104 104),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2671,Z7473,Z2671,Z2671⟩,Z4231⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4688,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5494 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1922 u117 117),(R Z6941 u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4821 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,Z5772,Z1184,Z1184⟩,⟨Z2166,Z7083,Z2166,Z2166⟩,Z3449⟩,⟨⟨(R Z514 u12 12),(R Z4956 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1435 84),Z6739,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7308 u77 77),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z5356,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1750 98),(R Z6834 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u126 Z2812 126),(R Z7507 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1072 u117 117),(R Z5613 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z6976,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3254 127),(R (R Z7749 u28 28) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4841 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z5839 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2248 43),(R Z7123 u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3521⟩,⟨⟨Z654,Z5202,Z654,Z654⟩,⟨Z1554,(R Z6765 u77 77),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R (R Z7378 u77 77) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z864,Z5390,Z864,Z864⟩,⟨Z1768,Z6866,Z1768,Z1768⟩,⟨Z2858,(R Z7555 u116 116),Z2858,Z2858⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4498 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R Z5440 u91 91),Z908,Z908⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7616 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4787 u12 12) u76 76),Z270,Z270⟩,⟨Z1121,(R Z5698 u117 117),Z1121,Z1121⟩,⟨Z2042,Z7026,Z2042,Z2042⟩,⟨Z3352,Z7819,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4865 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z7196,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,Z3689⟩,⟨⟨(R u7 Z722 7),Z5285,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6799,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R Z7429 u104 104),Z2656,Z2656⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4584,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R (R Z6922 u28 28) u77 77),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z7648 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5744,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z7064 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R Z7842 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z476,(R (R Z4895 u12 12) u76 76),Z476,Z476⟩,⟨Z1338,Z6722,Z1338,Z1338⟩,⟨(R Z2449 u107 107),Z7279,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3825⟩,⟨⟨Z787,(R Z5325 u91 91),Z787,Z787⟩,⟨(R u65 Z1698 65),Z6818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,Z7478,Z2678,Z2678⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z5504 u91 91) u117 117),Z1032,Z1032⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z6950,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7713 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4826 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,(R Z5783 u117 117),Z1202,Z1202⟩,⟨(R u43 Z2194 43),(R Z7093 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3472⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4977,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1461,(R Z6746 u116 116),Z1461,Z1461⟩,⟨Z2507,(R Z7320 u77 77),Z2507,Z2507⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5361,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1754 98),(R Z6841 u28 28),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u126 Z2818 126),Z7515,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,Z5640,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z6982 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7755 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,Z5850,Z1223,Z1223⟩,⟨Z2256,(R Z7134 u28 28),Z2256,Z2256⟩,Z3545⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5210 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1559,(R (R Z6769 u28 28) u77 77),Z1559,Z1559⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7385 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z882,Z5398,Z882,Z882⟩,⟨(R u43 Z1776 43),Z6871,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u127 Z2869 127),Z7567,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z5410,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R (R Z6876 u104 104) u116 116),Z1794,Z1794⟩,⟨Z2888,(R Z7588 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5665,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z6990 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R (R Z7764 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4852 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R Z5858 u117 117),Z1228,Z1228⟩,⟨Z2285,(R Z7158 u104 104),Z2285,Z2285⟩,Z3606⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5223,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u127 Z1583 127),(R (R Z6777 u77 77) u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u98 Z2605 98),Z7405,(R u98 Z2605 98),(R u98 Z2605 98)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5449 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z6898,Z1836,Z1836⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,(R (R Z4793 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1128 u94 94),Z5705,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2052,Z7044,Z2052,Z2052⟩,⟨Z3372,(R Z7824 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z440,(R (R Z4880 u12 12) u76 76),Z440,Z440⟩,⟨Z1296,(R Z6654 u104 104),Z1296,Z1296⟩,⟨Z2403,Z7227,Z2403,Z2403⟩,Z3753⟩,⟨⟨(R u71 Z740 71),Z5295,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6805,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z7446 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4667,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),(R Z5485 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1898,(R Z6928 u77 77),Z1898,Z1898⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7673 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4813 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5762,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),(R Z7072 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3427⟩,⟨⟨(R Z487 u76 76),(R Z4922 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1355,Z6730,Z1355,Z1355⟩,⟨Z2472,(R Z7293 u77 77),Z2472,Z2472⟩,(R Z3914 u91 91)⟩,⟨⟨Z800,Z5344,Z800,Z800⟩,⟨(R u98 Z1739 98),(R Z6824 u104 104),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2692 u20 20),Z7494,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4268⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4738 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5567,Z1046,Z1046⟩,⟨Z1960,Z6959,Z1960,Z1960⟩,⟨Z3107,Z7722,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4832 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1208 u20 20),Z5821,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2209 43),(R Z7108 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3500⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨Z1484,Z6753,Z1484,Z1484⟩,⟨(R u57 Z2521 57),(R Z7334 u77 77),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1759 98),(R Z6847 u28 28),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2829,(R Z7527 u28 28),Z2829,Z2829⟩,(R Z4348 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4448,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R Z5419 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R Z6885 u77 77),Z1814,Z1814⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7593 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z247,(R (R Z4779 u12 12) u76 76),Z247,Z247⟩,⟨Z1103,Z5687,Z1103,Z1103⟩,⟨(R Z2024 u104 104),Z7003,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3321,Z7776,Z3321,Z3321⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4856 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1242 57),(R Z5869 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7165 u104 104) u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),Z5250,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),Z6787,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5454 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z1846 98),Z6904,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u121 Z2951 121),Z7636,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R (R Z4797 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1137 7),Z5715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2056,(R Z7056 u77 77),Z2056,Z2056⟩,⟨Z3378,(R Z7833 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z458,(R (R (R Z4885 u12 12) u76 76) u117 117),Z458,Z458⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6714,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2429,(R Z7253 u28 28),Z2429,Z2429⟩,Z3795⟩,⟨⟨Z758,(R Z5308 u117 117),Z758,Z758⟩,⟨Z1659,Z6809,Z1659,Z1659⟩,⟨Z2667,Z7468,Z2667,Z2667⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4685,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5490 u91 91) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1919,Z6937,Z1919,Z1919⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7677,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4818 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5769,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7077 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨Z491,Z4942,Z491,Z491⟩,⟨(R (R Z1364 u28 28) u155 155),Z6735,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7301 u77 77),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z5349,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u98 Z1744 98),Z6830,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7503,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4288⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4744 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1054,Z5606,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z6972 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3121 u116 116),(R Z7737 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4836 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5833 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2244 43),(R Z7118 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3506⟩,⟨⟨Z625,Z5196,Z625,Z625⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z6759 u104 104),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R (R Z7356 u28 28) u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5378 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1763 98),Z6863,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2850 u63 63),(R Z7550 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4482,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R Z5435 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,Z6889,Z1818,Z1818⟩,⟨(R (R Z2926 u116 116) u128 128),Z7599,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z267,(R (R (R Z4784 u12 12) u76 76) u91 91),Z267,Z267⟩,⟨Z1112,(R Z5694 u117 117),Z1112,Z1112⟩,⟨Z2036,Z7023,Z2036,Z2036⟩,⟨Z3326,Z7784,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4862 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z6146,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7176 u77 77),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3661⟩,⟨⟨(R u7 Z716 7),Z5270,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6794,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,(R Z7421 u116 116),Z2651,Z2651⟩,Z4080⟩⟩,⟨⟨⟨Z35,Z4563,Z35,Z35⟩,⟨(R u84 Z997 84),(R Z5466 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6919 u77 77),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),Z7642,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R (R Z4803 u12 12) u76 76) u91 91),Z297,Z297⟩,⟨(R u7 Z1145 7),Z5738,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z7061 u77 77),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,Z7837,Z3385,Z3385⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1328,Z6718,Z1328,Z1328⟩,⟨(R u127 Z2437 127),(R Z7273 u104 104),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3821⟩,⟨⟨(R Z780 u12 12),(R Z5320 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6814,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2672,(R Z7474 u104 104),Z2672,Z2672⟩,Z4232⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4696 u117 117),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1023,(R (R Z5495 u91 91) u117 117),Z1023,Z1023⟩,⟨(R Z1923 u117 117),Z6942,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7695 u28 28) u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,Z5777,Z1191,Z1191⟩,⟨(R u98 Z2171 98),Z7084,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3469⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4960 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u84 Z1438 84),Z6741,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7309 u77 77),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z811,Z5357,Z811,Z811⟩,⟨(R u98 Z1751 98),Z6836,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u126 Z2813 126),Z7508,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4304⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4748 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1073 u117 117),Z5615,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),Z6978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3255 127),(R (R Z7752 u28 28) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4842 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z5841,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2250 43),(R Z7128 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3522⟩,⟨⟨Z657,(R Z5204 u117 117),Z657,Z657⟩,⟨Z1555,(R Z6766 u77 77),Z1555,Z1555⟩,⟨(R Z2556 u117 117),(R (R Z7381 u77 77) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z869,Z5392,Z869,Z869⟩,⟨(R u43 Z1770 43),(R Z6867 u116 116),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u127 Z2859 127),Z7556,(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4504,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,(R Z5441 u91 91),Z910,Z910⟩,⟨Z1826,Z6894,Z1826,Z1826⟩,⟨(R u57 Z2939 57),(R Z7618 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,(R (R Z4788 u12 12) u76 76),Z271,Z271⟩,⟨(R Z1123 u94 94),Z5699,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z7032 u116 116),Z2044,Z2044⟩,⟨Z3353,Z7820,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4866 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z6410 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z7197 u104 104),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,Z3690⟩,⟨⟨(R u7 Z723 7),Z5290,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z6800,Z1637,Z1637⟩,⟨Z2657,Z7437,Z2657,Z2657⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4640,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5470 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,(R Z6923 u77 77),Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5745,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z7067 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R (R Z7844 u104 104) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z483,(R (R Z4896 u12 12) u76 76),Z483,Z483⟩,⟨(R Z1339 u94 94),Z6724,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2454,Z7280,Z2454,Z2454⟩,Z3854⟩,⟨⟨Z788,Z5328,Z788,Z788⟩,⟨(R u65 Z1700 65),(R Z6819 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R (R Z7481 u104 104) u116 116),Z2680,Z2680⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1036,(R Z5506 u91 91),Z1036,Z1036⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6952,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3071,(R Z7716 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4827 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z5784 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2195 43),Z7095,(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3473⟩,⟨⟨Z602,Z4989,Z602,Z602⟩,⟨Z1464,(R Z6748 u77 77),Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R (R Z7322 u28 28) u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u1 Z830 1),Z5363,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1755 98),(R Z6842 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2821 u117 117),Z7516,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R Z4770 u12 12) u76 76),Z194,Z194⟩,⟨Z1077,Z5641,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6983,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7756 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4846 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,(R Z5853 u117 117),Z1224,Z1224⟩,⟨Z2259,(R (R Z7135 u28 28) u116 116),Z2259,Z2259⟩,Z3546⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5212 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1564,(R Z6770 u77 77),Z1564,Z1564⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R Z7386 u77 77) u116 116),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z884,(R Z5399 u117 117),Z884,Z884⟩,⟨Z1777,(R Z6872 u116 116),Z1777,Z1777⟩,⟨(R Z2874 u117 117),(R Z7568 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4428,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R Z5412 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,(R Z6879 u116 116),Z1797,Z1797⟩,⟨Z2897,(R Z7590 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4776 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5666,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),(R Z6995 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R Z7765 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4853 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z5860,Z1232,Z1232⟩,⟨(R (R Z2290 u76 76) u107 107),Z7160,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3608⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5244,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u127 Z1588 127),Z6779,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2608 u116 116),(R Z7406 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4539 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5450 u91 91) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R Z6899 u116 116),Z1837,Z1837⟩,⟨(R u57 Z2947 57),(R (R Z7625 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R (R Z4794 u12 12) u76 76),Z290,Z290⟩,⟨Z1129,Z5710,Z1129,Z1129⟩,⟨Z2053,Z7047,Z2053,Z2053⟩,⟨Z3373,(R (R Z7825 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z446,(R (R Z4881 u12 12) u76 76),Z446,Z446⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6662,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2406 43),Z7232,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3754⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6806,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),(R Z7447 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R Z5486 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1899,Z6932,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7674,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4814 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5765,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z7073,Z2136,Z2136⟩,Z3428⟩,⟨⟨(R Z488 u76 76),Z4924,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,Z6731,Z1358,Z1358⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7295 u77 77),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3966⟩,⟨⟨Z804,Z5345,Z804,Z804⟩,⟨(R u98 Z1740 98),Z6826,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2735,Z7495,Z2735,Z2735⟩,Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4739 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,Z5584,Z1047,Z1047⟩,⟨(R u98 Z1969 98),(R Z6961 u28 28),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7725 u104 104) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4833 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),Z5823,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R u43 Z2215 43) u171 171),Z7109,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,Z3501⟩,⟨⟨Z620,Z5045,Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z6755,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z7337 u77 77),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1760 98),Z6849,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2832,Z7533,Z2832,Z2832⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4456 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R Z5431 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u107 107),Z6886,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z261,(R (R (R Z4780 u12 12) u76 76) u117 117),Z261,Z261⟩,⟨Z1105,(R Z5689 u117 117),Z1105,Z1105⟩,⟨Z2032,Z7016,Z2032,Z2032⟩,⟨Z3322,(R Z7777 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z4857 u12 12) u76 76),Z387,Z387⟩,⟨(R u57 Z1245 57),Z6002,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z7168 u116 116),Z2295,Z2295⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5251,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u91 91),(R Z6788 u104 104),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2623,Z7416,Z2623,Z2623⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R Z5457 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u98 Z1848 98),Z6905,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2952 121),Z7637,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R (R (R Z4799 u12 12) u76 76) u91 91),Z294,Z294⟩,⟨(R u7 Z1139 7),Z5730,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z7057 u77 77),Z2083,Z2083⟩,⟨Z3380,(R Z7834 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z459,(R (R Z4886 u12 12) u76 76),Z459,Z459⟩,⟨Z1316,(R Z6715 u77 77),Z1316,Z1316⟩,⟨(R u127 Z2430 127),(R (R Z7255 u28 28) u116 116),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3799⟩,⟨⟨Z774,(R Z5316 u91 91),Z774,Z774⟩,⟨(R u1 Z1672 1),Z6811,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z7469 u104 104),Z2668,Z2668⟩,Z4216⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4686,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5491 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1920 u117 117),Z6939,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z7680 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4819 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5770 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z7078,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨(R Z492 u76 76),Z4950,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1431 84),Z6736,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2487,(R (R Z7302 u77 77) u104 104),Z2487,Z2487⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z808,Z5352,Z808,Z808⟩,⟨(R u98 Z1746 98),Z6832,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7505,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4292⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4745 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1060,Z5609,Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6973,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4838 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z5835,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2245 43),Z7119,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3517⟩,⟨⟨Z652,Z5200,Z652,Z652⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z6762 u116 116),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u121 Z2542 121),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5379,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1764 98),(R Z6864 u104 104),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u127 Z2856 127),(R Z7552 u104 104),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R Z5437 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1823,Z6890,Z1823,Z1823⟩,⟨(R (R Z2928 u104 104) u128 128),Z7612,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4785 u12 12) u76 76),Z268,Z268⟩,⟨Z1114,Z5695,Z1114,Z1114⟩,⟨Z2038,Z7024,Z2038,Z2038⟩,⟨Z3327,(R Z7785 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4863 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),Z6210,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7178 u28 28) u77 77),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R Z5273 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6795,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z7427,Z2652,Z2652⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4574 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z5467 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z6920 u77 77),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z7646 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R (R (R Z4805 u12 12) u76 76) u91 91),Z298,Z298⟩,⟨(R u7 Z1146 7),Z5740,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7062 u77 77),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3386,(R Z7838 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z472,(R (R Z4891 u12 12) u76 76),Z472,Z472⟩,⟨(R Z1336 u94 94),Z6719,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u127 Z2441 127),(R Z7276 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3823⟩,⟨⟨Z782,(R (R Z5323 u91 91) u117 117),Z782,Z782⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6815,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2674,Z7476,Z2674,Z2674⟩,Z4236⟩⟩,⟨⟨⟨Z88,Z4704,Z88,Z88⟩,⟨Z1025,(R Z5497 u91 91),Z1025,Z1025⟩,⟨Z1924,(R Z6944 u116 116),Z1924,Z1924⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7699,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4823 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R Z5779 u117 117),Z1196,Z1196⟩,⟨(R u98 Z2177 98),(R Z7085 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3470⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4962 u91 91) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6742,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7310 u28 28) u77 77),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5359 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1752 98),(R Z6837 u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u126 Z2815 126),(R Z7510 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4308⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4749 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u117 117),Z5630,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),(R Z6980 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3256 127),(R Z7753 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4843 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R Z5843 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2253,(R Z7131 u28 28),Z2253,Z2253⟩,Z3524⟩,⟨⟨Z663,Z5206,Z663,Z663⟩,⟨Z1556,(R Z6767 u77 77),Z1556,Z1556⟩,⟨Z2560,(R (R Z7383 u77 77) u104 104),Z2560,Z2560⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z873,Z5394,Z873,Z873⟩,⟨Z1771,Z6868,Z1771,Z1771⟩,⟨(R u127 Z2860 127),(R (R Z7559 u104 104) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R Z5443 u91 91),Z915,Z915⟩,⟨Z1827,Z6895,Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z7619,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z284,(R (R Z4789 u12 12) u76 76),Z284,Z284⟩,⟨(R Z1124 u94 94),Z5700,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,(R Z7037 u77 77),Z2047,Z2047⟩,⟨Z3355,(R Z7821 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4876 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z6426,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2347 u77 77) u125 125),Z7209,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z3691⟩,⟨⟨(R u7 Z725 7),Z5292,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z6801 u104 104),Z1638,Z1638⟩,⟨Z2658,Z7438,Z2658,Z2658⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5471 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,(R Z6925 u77 77),Z1888,Z1888⟩,⟨(R (R u121 Z2964 121) u125 125),Z7654,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5748 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z7068,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,(R (R Z7846 u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z484,(R (R (R Z4898 u12 12) u76 76) u117 117),Z484,Z484⟩,⟨(R Z1340 u94 94),Z6725,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2459,(R Z7281 u116 116),Z2459,Z2459⟩,Z3866⟩,⟨⟨Z794,(R Z5336 u117 117),Z794,Z794⟩,⟨(R u65 Z1701 65),Z6820,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2683,(R Z7484 u116 116),Z2683,Z2683⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4734 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,Z5519,Z1038,Z1038⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6953,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7718 u104 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4828 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z5786,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2196 43),(R Z7097 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3489⟩,⟨⟨Z609,(R Z4998 u117 117),Z609,Z609⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6750,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),(R Z7326 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z5365,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1756 98),(R (R Z6843 u28 28) u104 104),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2825,Z7518,Z2825,Z2825⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4771 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5645,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6985,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7757 u28 28) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4847 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5854,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2279,Z7139,Z2279,Z2279⟩,Z3547⟩,⟨⟨Z689,(R Z5215 u91 91),Z689,Z689⟩,⟨Z1565,(R Z6772 u77 77),Z1565,Z1565⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R Z7393 u77 77) u116 116),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),Z5400,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u43 Z1782 43),Z6873,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2878,Z7572,Z2878,Z2878⟩,Z4412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31689 ok31689)
