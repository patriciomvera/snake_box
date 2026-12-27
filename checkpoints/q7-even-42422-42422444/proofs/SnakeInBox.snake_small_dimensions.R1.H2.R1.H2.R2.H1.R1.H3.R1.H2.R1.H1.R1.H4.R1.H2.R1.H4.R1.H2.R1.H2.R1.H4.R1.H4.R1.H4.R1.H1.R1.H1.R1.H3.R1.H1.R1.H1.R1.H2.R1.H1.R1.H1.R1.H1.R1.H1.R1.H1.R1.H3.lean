import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008922873824018516) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 1035927976699150390) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 9150621013826612281444) (lf 5033730115) (lf 5033730115)) (node (lf 4353927054535982596134) (lf 7305577262904345001996) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 106507) (lf 7822338307344378200092) (lf 106507) (lf 106507)) (node (lf 11544125602) (lf 954873085050912832) (lf 11544125602) (lf 11544125602)) (node (lf 110514207752328) (lf 1103464382010146836) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056437) (lf 909828291207708714) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 8855392013067104190508) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1035953272043389028) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078771728) (lf 1130534359360454692) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3260675)) (node (node (lf 102265185861787) (lf 1080962874132316212) (lf 102265185861787) (lf 102265185861787)) (node (lf 1531963) (lf 125358553464916) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1130525565012131902) (lf 15101304989) (lf 15101304989)) (lf 3260743))) (node (node (node (lf 1335429) (lf 1106010) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 1035927976967716918) (lf 11611185285) (lf 11611185285)) (node (lf 55530505150531) (lf 1130480481410842632) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642343) (lf 855760900383555596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918820095555379332) (lf 85769021243420) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 1080969471202082880) (lf 97318390243469) (lf 97318390243469)) (node (lf 113263389532354) (lf 1130534358286712852) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 1071961177267748926) (lf 2007253) (lf 2007253))) (node (node (lf 12147925125) (lf 9150620983040286703660) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 8265096220299510841420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48384216547348) (lf 1130500274902138922) (lf 48384216547348) (lf 48384216547348)) (lf 3162383)) (node (node (lf 8117414155484147122316) (lf 9150611980239078457396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 136347495645270) (lf 12685107381) (lf 12685107381)) (node (lf 15034212510) (lf 1103503968053215306) (lf 15034212510) (lf 15034212510)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 16643981319) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 109963645763642) (lf 12282290339) (lf 12282290339)) (node (lf 125908377215173) (lf 1103490769484300296) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503521126143398363182) (lf 828753601236353050) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 136349911810076) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 112163608543308) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 1103503964563554326) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121139304) (lf 882809985938522174) (lf 8121139304) (lf 8121139304))) (node (node (lf 819742003734659206) (lf 8855256909476329340980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 9150611993433217990732) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 1103490772168654896) (lf 52232641470487) (lf 52232641470487)) (lf 3195163)) (node (node (lf 14966579351) (lf 8855274924974350483510) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 136347495776342) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 1103512765488545886) (lf 7181475939) (lf 7181475939)) (lf 85770967367708))) (node (node (node (lf 188423) (lf 8486322014807327686684) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 12482953274) (lf 101166882275492) (lf 101166882275492)) (node (lf 12027736546106338197510) (lf 1103472078054785036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129789599792) (lf 855785095410728998) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456905) (lf 105564659515436) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 125357748158550) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731143) (lf 137999044902938) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 1071961172301643838) (lf 2007229) (lf 2007229))) (node (node (lf 972878684649324680) (lf 8412634130898297126964) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136901614297269) (lf 1117009263874195540) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 138001998348358) (lf 136903762026697) (lf 136903762026697)) (lf 3309867)) (node (node (lf 15101075601) (lf 918834385582129206) (lf 15101075601) (lf 15101075601)) (node (lf 532542) (lf 868442) (lf 532542) (lf 532542)) (node (lf 55531914428452) (lf 828753600028393480) (lf 55531914428452) (lf 55531914428452)) (lf 1116994971229945914)))) (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 1116992771199811638) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644392003) (lf 9150666049822886068324) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 8191020978444014092300) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 8855392004271011168284) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1080973874617516096) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1130494775867523092) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 7231979454286396899370) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1116987273641639980) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 15302459492) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 138001058676774) (lf 6107619411) (lf 6107619411)) (lf 3350935)) (node (node (lf 15944730714125) (lf 1026919677798596660) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 126458065109076) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130525565414785092) (lf 1826911) (lf 1826911)) (lf 3195211))) (node (node (node (lf 1597575) (lf 15033491552) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 12214681654) (lf 15369281669) (lf 15369281669)) (node (lf 55531042021381) (lf 1130488177992351752) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076801099) (lf 8191210134026410508308) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 139275) (lf 9150593952646429409308) (lf 139275) (lf 139275)) (node (lf 846773498580123788) (lf 9150593972437638709312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13826089154) (lf 1130496975025029142) (lf 13826089154) (lf 13826089154)) (node (lf 8121147479) (lf 1071965575314260038) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 9150666019036560490540) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 112156226535500) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (lf 3293455)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 123152416637014) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130534361910591562) (lf 1843297) (lf 1843297)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 7822194192156302082076) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1080973874214862906) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 134699301863432) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085478) (lf 8781650062872800903194) (lf 16108085478) (lf 16108085478))) (node (node (lf 113260302041222) (lf 900819992575393836) (lf 113260302041222) (lf 113260302041222)) (node (lf 35737416605713) (lf 112163608674380) (lf 35737416605713) (lf 35737416605713)) (node (lf 120960038027404) (lf 1130493676758532122) (lf 120960038027404) (lf 120960038027404)) (node (lf 1153058410315284664) (lf 7453376422963449479230) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237129) (lf 9150449850652492824628) (lf 1237129) (lf 1237129)) (node (lf 105015642742935) (lf 9150621000632472748108) (lf 105015642742935) (lf 105015642742935)) (node (lf 4353827965996922093590) (lf 134701986218032) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3326235)) (node (node (lf 15100797085) (lf 8412580088802280210486) (lf 15100797085) (lf 15100797085)) (node (lf 106115691405495) (lf 16643981398) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181459523) (lf 5460866824533992112136) (lf 7181459523) (lf 7181459523)) (lf 1116991672695062580))) (node (node (node (lf 1237127) (lf 9150422815860589019164) (lf 1237127) (lf 1237127)) (node (lf 101166882259080) (lf 8412724206189379584058) (lf 101166882259080) (lf 101166882259080)) (node (lf 127007083520195) (lf 1130496974353940492) (lf 127007083520195) (lf 127007083520195)) (node (lf 140753663541424) (lf 101166210482214) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1812111379) (lf 1008916279237279788) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 136352864600150) (lf 16174686353) (lf 16174686353)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 8781650096957661364312) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029859659795) (lf 954862083089530932) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515703) (lf 116555346821204) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 134704671424600) (lf 15101272265) (lf 15101272265)) (lf 3309873)) (node (node (lf 2885984291) (lf 9150503894947532996662) (lf 2885984291) (lf 2885984291)) (node (lf 12953575613) (lf 1026943867457142880) (lf 12953575613) (lf 12953575613)) (node (lf 134155788370084) (lf 8191210127429340741640) (lf 134155788370084) (lf 134155788370084)) (lf 13422878806)))) (node (node (node (node (lf 286731) (lf 126450683002891) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 1008906379203444790) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 1117019159479009382) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 738667311682322444) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017446539126980612) (lf 1008892084881113116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 112163071557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 138001058529300) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 8781505956480817807402) (lf 2056403) (lf 2056403))) (node (node (lf 10537312403) (lf 11543461932) (lf 10537312403) (lf 10537312403)) (node (lf 29140480991253) (lf 15436677222) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916739) (lf 134701315129382) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 10537361557) (lf 8412724202890844700724) (lf 10537361557) (lf 10537361557)) (node (lf 105016045559979) (lf 9150666041026793046100) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001951) (lf 138001997496390) (lf 53332690001951) (lf 53332690001951)) (lf 3244369))) (node (node (node (lf 873787397950718084) (lf 15301640203) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 900825491073138746) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 1130496974085505032) (lf 117111478853827) (lf 117111478853827)) (node (lf 60480320979018) (lf 909808493958610964) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 385035) (lf 9150611967044938924060) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 138001058545686) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 118759604551760) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 7527091336166825705524) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 1117004865827684428) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 1130522265135022122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227925)) (node (node (lf 1302683) (lf 131953475846196) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 125351439925334) (lf 12684992669) (lf 12684992669)) (node (lf 6510329936) (lf 16442523728) (lf 6510329936) (lf 6510329936)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 8412526031313100505116) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 112162668904506) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 1103503963624030216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040902862) (lf 792723701350400036) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957261) (lf 819749697295401004) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1008922878186094676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 138001058578458) (lf 5436465227) (lf 5436465227)) (node (lf 2056379) (lf 8191264200311683235902) (lf 2056379) (lf 2056379))) (node (node (lf 14564139159) (lf 1008916279774150708) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 9150666036628746534988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1130525564072607792) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 1581213) (lf 1008916279908368438) (lf 1581213) (lf 1581213)) (node (lf 864796144299327646) (lf 15033172058) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (lf 954863182198259723))) (node (node (node (lf 1188959098322862084) (lf 954873082634993692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 1130507969470382092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 1071957877524906022) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1117002670294368300) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 136352864600154) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770998051014) (lf 1130507971080994852) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17248821441)) (node (node (lf 85232590831888008332066826) (lf 954862084163272756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 8486511196778003169364) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 16443179112) (lf 52232909905947) (lf 52232909905947)) (lf 3178821)) (node (node (lf 11208532131) (lf 8412670160794827784246) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 8855473106447699329120) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 5682263784414951669772) (lf 61029942616135) (lf 61029942616135)) (lf 125357748445284)))) (node (node (node (node (lf 548899) (lf 136347495612427) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 8486529194683838267446) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 1117024657037197418) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 765688909446594572) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093893) (lf 1080949679992782876) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299260428) (lf 9150539929242110165056) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 1130514567077117972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 891817192172601406) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 1117024662405972080) (lf 3557064724) (lf 3557064724)) (node (lf 48933972369429) (lf 1130525563401519142) (lf 48933972369429) (lf 48933972369429)) (lf 3195149)) (node (node (lf 121506572230805) (lf 9150593965840568942644) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 125351037190230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393488019486) (lf 138001997692998) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178841))) (node (node (node (lf 2483101701) (lf 15435874315) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 105565599039546) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 138001058430984) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 909828289865531414) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 1080949679992946716) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 9150666030031676768320) (lf 4228243499) (lf 4228243499)) (node (lf 43985633050636) (lf 1130514567211335702) (lf 43985633050636) (lf 43985633050636)) (node (lf 136356019617974) (lf 1071975470918910040) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 84023517546408279781031942) (lf 8264961099116549947444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 531454995955236886) (lf 8412724216084984234060) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 52232775720983) (lf 1130534359763107882) (lf 52232775720983) (lf 52232775720983)) (lf 3277079)) (node (node (lf 10671579287) (lf 837769592020877366) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 126450951569494) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821465) (lf 1103503968992739416) (lf 17248821465) (lf 17248821465)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 7527091322972686172188) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 102260621885498) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167501956) (lf 1103463281961631756) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856716849) (lf 8781505953182282924068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 7527109346167288709164) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333661712) (lf 1080980472224153684) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302214727) (lf 1130514567479771162) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 1071961172301447230) (lf 2105589) (lf 2105589))) (node (node (lf 14563844233) (lf 1117002670831239220) (lf 14563844233) (lf 14563844233)) (node (lf 9076653868811560468630) (lf 1026937269984608340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297300) (lf 1130534360165761072) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326247)) (node (node (lf 15101075613) (lf 1117002670965456950) (lf 15101075613) (lf 15101075613)) (node (lf 105015844192414) (lf 126450951569498) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731139264549) (lf 828744803935240200) (lf 57731139264549) (lf 57731139264549)) (lf 1116992772206690358))) (node (node (node (lf 145136608681990) (lf 1035937875927810076) (lf 145136608681990) (lf 145136608681990)) (node (lf 90068884532267570048622602) (lf 1080966172667363386) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 134699570298892) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 8191246172719034187814) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 123158724952160) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418129) (lf 137999715794980) (lf 62127843418129) (lf 62127843418129)) (lf 3195139)) (node (node (lf 102815008792731) (lf 98962087002164) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581241) (lf 123159530176596) (lf 1581241) (lf 1581241)) (node (lf 51683154083866) (lf 1130512370872401982) (lf 51683154083866) (lf 51683154083866)) (lf 3342661)) (node (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (node (lf 17248559281) (lf 9150666047623862812768) (lf 17248559281) (lf 17248559281)) (node (lf 61029808365607) (lf 6493920523659648335884) (lf 61029808365607) (lf 61029808365607)) (lf 136352864723064))))) (node (node (node (node (node (lf 90117) (lf 1008922871206674443) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1080963973643943990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 954848888681562140) (lf 221195) (lf 221195)) (node (lf 12483657899) (lf 109964048384064) (lf 12483657899) (lf 12483657899)) (node (lf 972888033719779464) (lf 1130485979774369812) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007267) (lf 101166478917674) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465171) (lf 9150539918246993887276) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 125357748207716) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 102265051635858) (lf 1116991671688151092) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576115755) (lf 1035944469642133588) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 138001460822078) (lf 14832804045) (lf 14832804045)) (lf 3293511))) (node (node (node (lf 1597573) (lf 737291) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 8855473083357955145782) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021443) (lf 1130484879457419272) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642341) (lf 8191210129628363997196) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 8412724189696705167388) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 113263389532354) (lf 1130488178931875862) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007221) (lf 1071964475802632260) (lf 2007221) (lf 2007221))) (node (node (lf 14295408773) (lf 126455380754476) (lf 14295408773) (lf 14295408773)) (node (lf 9002839869819446395028) (lf 8855392030659290234956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734747664404) (lf 138001058709546) (lf 46734747664404) (lf 46734747664404)) (lf 3211535)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 737366) (lf 12685107373) (lf 12685107373)) (node (lf 123160269275294) (lf 1130525565817438282) (lf 123160269275294) (lf 123160269275294)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1008916280176803898) (lf 15503515811) (lf 15503515811)) (node (lf 117111478853765) (lf 1130512367248523272) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503516619794991923246) (lf 8191120065332397817882) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 6715425585324827770924) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1008918480139583564) (lf 1450033) (lf 1450033)) (node (lf 120960038027460) (lf 1130525562327777302) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121139288) (lf 8191237178713918963774) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237141) (lf 100067638165556) (lf 1237141) (lf 1237141)) (node (lf 135802102669479) (lf 125358016593996) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 1130512369932877872) (lf 65427317907527) (lf 65427317907527)) (lf 3244315)) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 868438) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6778806339) (lf 1130534363252768862) (lf 6778806339) (lf 6778806339)) (lf 1116978478555529244))) (node (node (node (lf 319495) (lf 819740901202378780) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 102261695660090) (lf 96768164659336) (lf 96768164659336)) (node (lf 12027736550504854511622) (lf 1130493675819008012) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129386946608) (lf 882806693175001126) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1450129) (lf 918844286689706028) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 126457259802710) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449862223) (lf 1130534358689366042) (lf 7449862223) (lf 7449862223)) (node (lf 1810621) (lf 999907975907491910) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 9150503893848021368884) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 14227783764) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 138002266783818) (lf 14564368585) (lf 14564368585)) (lf 3178801)) (node (node (lf 1008911880251736208) (lf 8265060179407863906358) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4362584112) (lf 16107044954) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 6494019600652427411464) (lf 57181383196708) (lf 57181383196708)) (lf 12886007872)))) (node (node (node (node (lf 155655) (lf 14228185172) (lf 155655) (lf 155655)) (node (lf 29140078338053) (lf 12214550582) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 131956697071716) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 666609717644263436) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 9150539909450900865052) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1117002671636545600) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 1130496974890811412) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023635) (lf 7305766430581369323562) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 11543429164) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 126457259835494) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1130507971215212582) (lf 6107586627) (lf 6107586627)) (lf 3178761)) (node (node (lf 1946370068) (lf 98963160776756) (lf 1946370068) (lf 1946370068)) (node (lf 34088820293674) (lf 1080980466318524500) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690034775) (lf 1130534361507938372) (lf 53332690034775) (lf 53332690034775)) (lf 3342667))) (node (node (node (lf 1335443) (lf 1035953267681312868) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 9150666024534118629430) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868503918561476612) (lf 1103472077786349576) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076801067) (lf 7453367392674450538516) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 139271) (lf 123155772080156) (lf 139271) (lf 139271)) (node (lf 846771849111306380) (lf 123158187999296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1103478675795738646) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 111063023091786) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 131952938975276) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 1008918473160179788) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 1130514568553513002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326223)) (node (node (lf 4228112407) (lf 1116991671688314932) (lf 4228112407) (lf 4228112407)) (node (lf 12953559197) (lf 1080987063388209238) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 134704670638160) (lf 53332690018385) (lf 53332690018385)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 1117002671233892410) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 137997836746760) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 828753601907441700) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187857) (lf 7822239236948668891180) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 1117004871196672076) (lf 62126769446957) (lf 62126769446957)) (node (lf 990904631520952460) (lf 1130494776270176282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854497302812229816) (lf 8191246185913173721150) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1515671) (lf 105565196386356) (lf 1515671) (lf 1515671)) (node (lf 135802505322663) (lf 126457528238156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 138000521101360) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 1581215) (lf 105565330604086) (lf 1581215) (lf 1581215)) (node (lf 106115691405471) (lf 1026943867054456922) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 6051162634893771505672) (lf 15504023779) (lf 15504023779)) (lf 12080701492))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 9150593969139103825978) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 1103478675124649996) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175186096) (lf 972878685722574886) (lf 16175186096) (lf 16175186096))) (node (node (lf 5570207763) (lf 1026930677746794540) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607889) (lf 1638486) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 1103478676735262756) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 1071978764487688286) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 8265096207105371308084) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 1117009263874228308) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 138003206307928) (lf 16711950553) (lf 16711950553)) (lf 3244351)) (node (node (lf 2886000675) (lf 112162400469046) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 8855464099248444571744) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 8781505937789120135176) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 13422878810)))) (node (node (node (node (lf 548875) (lf 131948912230411) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 8855446061760190873654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 15435907174) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 828753600296828940) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136398098442) (lf 1026906483659030556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26391299309604) (lf 954868679890862144) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979639883) (lf 1103486372243030036) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 8781650071668893925418) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 8412724198492798189612) (lf 12147925139) (lf 12147925139)) (node (lf 3557179428) (lf 131954818023530) (lf 3557179428) (lf 3557179428)) (node (lf 14295916691) (lf 137999850012710) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 10537361549) (lf 8486511179185817124916) (lf 10537361549) (lf 10537361549)) (node (lf 105015911211163) (lf 131955623329876) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 1103503967784779846) (lf 52232909938767) (lf 52232909938767)) (lf 3293521))) (node (node (node (lf 1089541) (lf 1080990363466727526) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 864793389076840506) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 1103478674856214536) (lf 125907571876035) (lf 125907571876035)) (node (lf 60480320978986) (lf 909808495569223700) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 253959) (lf 125354795368476) (lf 253959) (lf 253959)) (node (lf 4228259887) (lf 9150620994035402981440) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 1130507970141470742) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 130854232637520) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 7822239241346715402292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161687) (lf 13690912844) (lf 65425170161687) (lf 65425170161687)) (node (lf 9003002018649834291348) (lf 1130525563669954602) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391)) (node (node (lf 1302679) (lf 136351522422836) (lf 1302679) (lf 1302679)) (node (lf 7084401006900703232156) (lf 1080989262411497558) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510280784) (lf 16845176912) (lf 6510280784) (lf 6510280784)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 810733701947621404) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 8855392020763685584954) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 1130525561388253192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974385) (lf 972878685588357156) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 8855256905078282829868) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1026937276695609428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 1130507970409906202) (lf 5436465223) (lf 5436465223)) (node (lf 2105595) (lf 909831585313407038) (lf 2105595) (lf 2105595))) (node (node (lf 1220745) (lf 1026930678283665460) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651925142) (lf 131955086458956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 134701986414640) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 1843357) (lf 1026930678417883190) (lf 1843357) (lf 1843357)) (node (lf 105565935583414) (lf 1035953265466703962) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007331) (lf 828739306377019400) (lf 15504007331) (lf 15504007331)) (lf 100064618528822))) (node (node (node (lf 1188959098322862084) (lf 109961632464924) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 1035930175990972474) (lf 58827831894059) (lf 58827831894059)) (node (lf 1035937878814244998) (lf 1130511268005314572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974931) (lf 7231979452087373643814) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 13423181868) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1638490) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1130512369127571492) (lf 62128917192783) (lf 62128917192783)) (lf 1157561459784024256)) (node (node (lf 85232590957989897477251082) (lf 8855392017465150701620) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515701) (lf 1008922871877861460) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 134706147819630) (lf 52232909840411) (lf 52232909840411)) (lf 3195205)) (node (node (lf 11476967587) (lf 8486457137089800208438) (lf 11476967587) (lf 11476967587)) (node (lf 17248559295) (lf 126458870415456) (lf 17248559295) (lf 17248559295)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (lf 126457260073062)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8855464076158700388406) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 16107044970) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 792710507210866700) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 1116978477548617756) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 134700107169812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 909831590682116158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283283) (lf 1026915280154820652) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 16107765872) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 137999850209318) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 10537312397) (lf 123157382692916) (lf 10537312397) (lf 10537312397)) (node (lf 9224218816401005428890) (lf 126450683035734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913148743045081579550) (lf 1130534361642156102) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227993))) (node (node (node (lf 4630585349) (lf 131948912394247) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 918844287629230138) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 1103486371437723656) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856929895) (lf 972878684648833046) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 10469851164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 131954281152576) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 134700241387542) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 122058139566174) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 8412535051706494795828) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 134702523875376) (lf 65426915254343) (lf 65426915254343)) (lf 3293463)) (node (node (lf 12819095707) (lf 837769592289312822) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244511) (lf 1080990361923141718) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564942040) (lf 1130525566756962392) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 7822239228152575868956) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 1026922976333447226) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 1130484879725854732) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 8781650068370359042084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187981) (lf 837764094731173932) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 1117009269243183188) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 137999044706330) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 8781623061066245931070) (lf 2105565) (lf 2105565))) (node (node (lf 1515657) (lf 13423247412) (lf 1515657) (lf 1515657)) (node (lf 106115288719541) (lf 1035944469373567060) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 134702926594110) (lf 123709622493385) (lf 123709622493385)) (lf 3162411)) (node (node (lf 1581201) (lf 13423263798) (lf 1581201) (lf 1581201)) (node (lf 1581121) (lf 1080990361923141722) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789)) (lf 12214255623))) (node (node (node (lf 1122437) (lf 1080973872201596956) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 12483117114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125705) (lf 137998105182220) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 999890383721447462) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 954857684774584364) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1080987069293920352) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292496) (lf 1103503965503078436) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3219847)) (node (node (lf 102814874558611) (lf 1008905279020646452) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 8486529211176512684116) (lf 16711688377) (lf 16711688377)) (node (lf 50033282596890) (lf 1130514569895690302) (lf 50033282596890) (lf 50033282596890)) (lf 3162439)) (node (node (lf 12013854883) (lf 100061598629942) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933595545776) (lf 131956428636256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 65428391780423) (lf 828743704692031500) (lf 65428391780423) (lf 65428391780423)) (lf 1638535))))) (node (node (node (node (node (lf 155653) (lf 1080980466318344199) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 12214517814) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 1117018059967381604) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 666609716033650700) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 8265096193911231774748) (lf 352267) (lf 352267)) (node (lf 102266125508770) (lf 1008916280579457088) (lf 102266125508770) (lf 102266125508770)) (node (lf 118760746303624) (lf 1130488178797658132) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007219) (lf 972878685991010346) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 116559775957036) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 1080989268317175908) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 1130500274633703462) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 102265185853586) (lf 12080300084) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576115739) (lf 8855473099850629562452) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 1130534361105285182) (lf 14832803997) (lf 14832803997)) (lf 3342663))) (node (node (node (lf 1204359) (lf 1117015861950873696) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 126456051843126) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 1103464381204840456) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621357445551800420) (lf 972854491232206860) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 918828892453732493) (lf 8486511165991677591580) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846773498580123812) (lf 105560230543424) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13826097355) (lf 1130493676490096662) (lf 13826097355) (lf 13826097355)) (node (lf 2023543) (lf 972886383511928902) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 1116987273641803820) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 9150539935839179931724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48384216432660) (lf 1130507971483648042) (lf 48384216432660) (lf 48384216432660)) (lf 3244303)) (node (node (lf 2080595991) (lf 8855473082258443518004) (lf 2080595991) (lf 2080595991)) (node (lf 12685107357) (lf 1026943867054456918) (lf 12685107357) (lf 12685107357)) (node (lf 123160269275294) (lf 134703731245130) (lf 123160269275294) (lf 123160269275294)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 6715389547731715719196) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 1026930678686318650) (lf 15503646887) (lf 15503646887)) (node (lf 125907571875973) (lf 1103492968507588616) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192058063) (lf 972878684917268506) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 810742496698466348) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 1026932878649098316) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 137998776467478) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121024600) (lf 882809987549134910) (lf 8121024600) (lf 8121024600))) (node (node (lf 10134659209) (lf 8412553066105004310580) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841255) (lf 1035940071595622476) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 1103492971191943216) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 1302685) (lf 900825490804703286) (lf 1302685) (lf 1302685)) (node (lf 11732417495893667069982) (lf 1117024657037197398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181492323) (lf 134706147213416) (lf 7181492323) (lf 7181492323)) (lf 109963243479092))) (node (node (node (lf 581639) (lf 8855256896282189807644) (lf 581639) (lf 581639)) (node (lf 101166211170440) (lf 1080966172667232314) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821735768159698950) (lf 1130494775330652172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141303419363505) (lf 891813892429758502) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 954873083708735532) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 13422641238) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 1130494776941264932) (lf 13893198023) (lf 13893198023)) (node (lf 1153058959936684220) (lf 8781650087062056714310) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 50029725442067) (lf 112162266251316) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526455) (lf 1008922871206723668) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 16443179088) (lf 16711885013) (lf 16711885013)) (lf 3211569)) (node (node (lf 1335331) (lf 8412634131997808754742) (lf 1335331) (lf 1335331)) (node (lf 532528) (lf 16643981402) (lf 532528) (lf 532528)) (node (lf 125909316706469) (lf 891813890416492552) (lf 125909316706469) (lf 125909316706469)) (lf 112163608911948)))) (node (node (node (node (lf 286727) (lf 123154362794070) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 8412724203990356328502) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 136354743648356) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 8781316788803793485836) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 116558702215196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 13423345728) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 1103478675661520916) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 8191210146121038413866) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 1008900880974168108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6863008549520194945170) (lf 1080990367828803686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586579) (lf 1130512369261789222) (lf 6107586579) (lf 6107586579)) (lf 3211529)) (node (node (lf 1946370060) (lf 1116991671688183860) (lf 1946370060) (lf 1946370060)) (node (lf 34088820293658) (lf 1117009263874359380) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690034719) (lf 1130514570432561222) (lf 53332690034719) (lf 53332690034719)) (lf 3178833))) (node (node (node (lf 1597587) (lf 1080989263955099748) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 131953610063926) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 1130493675550572552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61030076604459) (lf 882786896194338836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 8486529180390187106332) (lf 253969) (lf 253969)) (node (lf 846773498580074636) (lf 1026926275271098432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 1130500273559961622) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 972888582535184458) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 136350985551916) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680279) (lf 1026932871938097228) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406036) (lf 134701583564842) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178773)) (node (node (lf 6375596055) (lf 12080463924) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 15033172054) (lf 12685058221) (lf 12685058221)) (node (lf 53332622901328) (lf 134705073340496) (lf 53332622901328) (lf 53332622901328)) (lf 3342697))) (node (node (node (lf 11074084997) (lf 6715425576528734748700) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 13423296570) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 1103500665089097736) (lf 125908377182341) (lf 125908377182341)) (node (lf 16108085454) (lf 7010510435711887654948) (lf 16108085454) (lf 16108085454))) (node (node (lf 1140957193) (lf 8264961094718503436332) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 13691846732) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960037978252) (lf 1130496975293464602) (lf 120960037978252) (lf 120960037978252)) (node (lf 1121531563521802424) (lf 891817186803892286) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1777815) (lf 954873084245606452) (lf 1777815) (lf 1777815)) (node (lf 135801968320663) (lf 1117004865827848268) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1103500667773452336) (lf 53332287348821) (lf 53332287348821)) (lf 3195173)) (node (node (lf 1843359) (lf 954873084379824182) (lf 1843359) (lf 1843359)) (node (lf 106115691372703) (lf 123152416637018) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 6124949611188743929864) (lf 15369789635) (lf 15369789635)) (lf 109963377696822))) (node (node (node (lf 1630343) (lf 9150449837458353291292) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 123157785346106) (lf 58827026571307) (lf 58827026571307)) (node (lf 127007486173379) (lf 1130500272888872972) (lf 127007486173379) (lf 127007486173379)) (node (lf 140753663541424) (lf 999900283486847014) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1812127763) (lf 1035937877001551916) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863632) (lf 123158724870234) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040714439) (lf 1130500274499485732) (lf 16040714439) (lf 16040714439)) (lf 17248952545)) (node (node (lf 50031738707987) (lf 8412670159695316156468) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 14227816532) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 134705074077790) (lf 16711885001) (lf 16711885001)) (lf 3277119)) (node (node (lf 3422871587) (lf 954863182332723254) (lf 3422871587) (lf 3422871587)) (node (lf 12953575609) (lf 9150612004428334268512) (lf 12953575609) (lf 12953575609)) (node (lf 134155788124324) (lf 8781650052977196253192) (lf 134155788124324) (lf 134155788124324)) (lf 123158724870151)))) (node (node (node (node (lf 286739) (lf 136347495612423) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 9150593966940080570422) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 7453250294686092181516) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 1035913683047989276) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 8265096213702441074752) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979607107) (lf 1130507970007253012) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 972878686393663536) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1008900881645305900) (lf 14295408787) (lf 14295408787)) (node (lf 3557179412) (lf 136352864600170) (lf 3557179412) (lf 3557179412)) (node (lf 116562394103954) (lf 1130522264866586662) (lf 116562394103954) (lf 116562394103954)) (lf 3326217)) (node (node (lf 12684861595) (lf 1008905279691817012) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150620029098) (lf 136353669906516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105784551419033653416149022) (lf 1130525565549002822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342673))) (node (node (node (lf 872488965) (lf 1117019160485757030) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 864793390150582330) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 1130500272620437512) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320782378) (lf 81370840432660) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 385055) (lf 8855473069064303984668) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (node (lf 43985633099844) (lf 1130511268676403222) (lf 43985633099844) (lf 43985633099844)) (node (lf 16712130743) (lf 999917876880851032) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 819754093999734836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 531458844581576742) (lf 1117004865827717196) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48934106587207) (lf 134701583761450) (lf 48934106587207) (lf 48934106587207)) (lf 3211543)) (node (node (lf 1564831) (lf 900822192269770806) (lf 1564831) (lf 1564831)) (node (lf 1564735) (lf 1117018059967332438) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 134706147213392) (lf 15101321433) (lf 15101321433)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 9150539925943575281722) (lf 12416508041) (lf 12416508041)) (node (lf 8412670170696942895236) (lf 134699302060040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856913489) (lf 7305766427282834440228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 9150404810258172526636) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 1035944475950366804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376005711) (lf 1130511268944838682) (lf 6376005711) (lf 6376005711)) (node (lf 2056413) (lf 999903577189777470) (lf 2056413) (lf 2056413))) (node (node (lf 1515669) (lf 1035937877538422836) (lf 1515669) (lf 1515669)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346977364) (lf 138000521297968) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260711)) (node (node (lf 12953297041) (lf 1035937877672640566) (lf 12953297041) (lf 12953297041)) (node (lf 105565935583390) (lf 1117018059967332442) (lf 105565935583390) (lf 105565935583390)) (node (lf 1035953273856082082) (lf 8781280757807751200776) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 100064618561590))) (node (node (node (lf 1188959098322862084) (lf 1008916278163537948) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 8855473085556978401338) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035941177349128326) (lf 1130512367516958732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 855775195645329446) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 918828887755554860) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 1026943873765376096) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 1130514568150859812) (lf 62128917192781) (lf 62128917192781)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 9150539922645040398388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 8855446078252865290324) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 138004682702958) (lf 50033349713947) (lf 50033349713947)) (lf 3227973)) (node (node (lf 12013838499) (lf 954863183674900534) (lf 12013838499) (lf 12013838499)) (node (lf 12953559217) (lf 1117015860944126048) (lf 12953559217) (lf 12953559217)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (lf 13422878826)))) (node (node (node (node (lf 1106053) (lf 704523) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 9150611981338590085174) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 16643981418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 972878683977744396) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552966797) (lf 10469687324) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1008911876090413120) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 137998642053140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 999903583229689918) (lf 2040053) (lf 2040053))) (node (node (lf 12147990677) (lf 9150611975841031946284) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 16644636792) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 12684861581) (lf 8486529193584326639668) (lf 12684861581) (lf 12684861581)) (node (lf 9224227823600260169882) (lf 7114276950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034212558) (lf 134703731048522) (lf 15034212558) (lf 15034212558)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 1117024657037197319) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 954873084648259642) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 1130507969201946632) (lf 125907840344261) (lf 125907840344261)) (node (lf 110620845065368920025317422) (lf 999900282413105174) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 9150666010240467468316) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 137998776270870) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528440295513) (lf 1071978769453793374) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282224791) (lf 8486322028001467220020) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 8486529206778466173004) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 138001058758704) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 14966579355) (lf 8486340043499488362550) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 15435874390) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 134704670769240) (lf 1859683) (lf 1859683)) (lf 3219847))) (node (node (node (lf 1105927) (lf 819740899860201500) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 1080966172667199546) (lf 12416589961) (lf 12416589961)) (node (lf 56630687883331) (lf 1130485979237498892) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129789796432) (lf 828755801064947750) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 11879456909) (lf 864785692495446060) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 14228717652) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 1130522264061280282) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 999903577860980798) (lf 2105533) (lf 2105533))) (node (node (lf 1777801) (lf 7822338320538517733428) (lf 1777801) (lf 1777801)) (node (lf 12416639157) (lf 116555346788436) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930389) (lf 138001461477438) (lf 136904298930389) (lf 136904298930389)) (lf 3195179)) (node (node (lf 1843345) (lf 7822338321638029361206) (lf 1843345) (lf 1843345)) (node (lf 4362584112) (lf 15435874394) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442500) (lf 6272631650169745866760) (lf 57181383442500) (lf 57181383442500)) (lf 12214255627))) (node (node (node (lf 1187977) (lf 1117002669220626460) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (node (lf 118760746303684) (lf 1130525561656688652) (lf 118760746303684) (lf 118760746303684)) (node (lf 64877763379250) (lf 8781650069469870669862) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14161240211) (lf 8265096202707324796972) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1117015866312949856) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540220432) (lf 1130525563267301412) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3227907)) (node (node (lf 837756402579759250) (lf 1026919677798563892) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 8855464092651374805076) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 138001460625470) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 15235080355) (lf 1008906378532274230) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 7010429357724455305228) (lf 65428391780391) (lf 65428391780391)) (lf 116557292945492))))) (node (node (node (node (node (lf 286725) (lf 1080980466318344203) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 1035927976699183158) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644359235) (lf 15301689444) (lf 6644359235) (lf 6644359235)) (node (lf 127008828350631) (lf 7969660049559096819724) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 8412670146501176623132) (lf 614411) (lf 614411)) (node (lf 12483649698) (lf 1035937878343729216) (lf 12483649698) (lf 12483649698)) (node (lf 118760746287240) (lf 1103473178103300116) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056439) (lf 999900283755282474) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465157) (lf 1026915279752052780) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 1117018065336205412) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (lf 3326211)) (node (node (lf 1286173) (lf 1008905279020679220) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 9150621005030519259220) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130512371275055172) (lf 14832738461) (lf 14832738461)) (lf 3162443))) (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 1080963973644107830) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150469) (lf 1130485978969063432) (lf 55530505150469) (lf 55530505150469)) (node (lf 1621361844068098150) (lf 828753600833699860) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 918828892453707908) (lf 1008892085552283676) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792728653582860428) (lf 12885639232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13691871426) (lf 1130494776001740822) (lf 13691871426) (lf 13691871426)) (node (lf 8121147495) (lf 999907981276201030) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 11543593004) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 116561923440716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 1130511270018580522) (lf 119311307530437) (lf 119311307530437)) (lf 3260687)) (node (node (lf 4228112411) (lf 9150620987438333214772) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 1035951066443415638) (lf 12953559221) (lf 12953559221)) (node (lf 14966964382) (lf 138002266128458) (lf 14966964382) (lf 14966964382)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 900814493943431196) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 1035937877941076026) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377247941) (lf 1130514566271811592) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235982) (lf 8191210137324945391642) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 1035940077903855692) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713499443340) (lf 1130534358420930582) (lf 112713499443340) (lf 112713499443340)) (node (lf 1153058410315284696) (lf 8781532989073698357310) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563860629) (lf 837768493851426868) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 8855473095452583051340) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907479) (lf 1130514568956166192) (lf 65427317907479) (lf 65427317907479)) (lf 3293467)) (node (node (lf 12953313437) (lf 7822284278442500816950) (lf 12953313437) (lf 12953313437)) (node (lf 11732412989545260630046) (lf 16107044950) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024035) (lf 138004682096744) (lf 6913024035) (lf 6913024035)) (lf 98965106901044))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (node (lf 101166882275464) (lf 12482986042) (lf 101166882275464) (lf 101166882275464)) (node (lf 113812943986883) (lf 1103475376589717516) (lf 113812943986883) (lf 113812943986883)) (node (lf 17181843694) (lf 909828290939273254) (lf 17181843694) (lf 17181843694))) (node (node (lf 1543675923) (lf 109962706206764) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 131954818023510) (lf 16174817457) (lf 16174817457)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (node (lf 17249018097) (lf 1071975465952673872) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 954862082821095476) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 1026937269984641108) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 16845832272) (lf 136904298930377) (lf 136904298930377)) (lf 3244337)) (node (node (lf 2617548835) (lf 8486421108292781178934) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 8486529217773582450784) (lf 106115691421873) (lf 106115691421873)) (node (lf 134155788370116) (lf 972878683709308936) (lf 134155788370116) (lf 134155788370116)) (lf 116561655423060)))) (node (node (node (node (lf 155659) (lf 126452897726550) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 8486511180285328752694) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1080990361923174502) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 7231862344203410636812) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 85767947468828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9150503900445091135552) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829040083011) (lf 1130500273425743892) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056419) (lf 855777394668585002) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645083369476) (lf 1116987273641672748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 1117019164847833190) (lf 1482805) (lf 1482805)) (node (lf 102157552558725185994768402) (lf 1130514568285077542) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227913)) (node (node (lf 1946320908) (lf 12080332852) (lf 1946320908) (lf 1946320908)) (node (lf 32438948806682) (lf 14227947604) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690001999) (lf 134703462613062) (lf 53332690001999) (lf 53332690001999)) (lf 3211601))) (node (node (node (lf 1597603) (lf 1117018060974129252) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 136351656640566) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342723) (lf 1130494775062216712) (lf 112713432342723) (lf 112713432342723)) (node (lf 58830516477995) (lf 891794097059708948) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253963) (lf 1026906484061798428) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 9150611986836148224064) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 134702523662358) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 999910180299456586) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 900819993112264756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1080976068271849548) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 138000118448170) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195157)) (node (node (lf 6375858207) (lf 9150666023434607001652) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 1035953265466703958) (lf 12685058205) (lf 12685058205)) (node (lf 6510329944) (lf 138003608223824) (lf 6510329944) (lf 6510329944)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 7527082315773431414812) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 918836584605384762) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 1130522262853320712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131957436235982) (lf 765702103586127908) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473613) (lf 8412535047308448284716) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 116561655021652) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1130500273828397082) (lf 1695823) (lf 1695823)) (node (lf 1153058410180837560) (lf 909831583702794302) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14563860617) (lf 109963243077684) (lf 14563860617) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 13691076684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1130522265537675312) (lf 66526426882133) (lf 66526426882133)) (lf 3162407)) (node (node (lf 1286289) (lf 109963377295414) (lf 1286289) (lf 1286289)) (node (lf 105015911309471) (lf 1080987063388209242) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 6272523563778688778248) (lf 15369789603) (lf 15369789603)) (lf 954863182198259719))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 58826892337187) (lf 9150611983537613340730) (lf 58826892337187) (lf 58826892337187)) (node (lf 927851487757353094) (lf 138001058463756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17181843632) (lf 101166210678822) (lf 17181843632) (lf 17181843632))) (node (node (lf 10134659219) (lf 1080973873275338796) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 126457259802714) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 138001058660388) (lf 16040845519) (lf 16040845519)) (lf 17248952513)) (node (node (lf 85231410240267290920763402) (lf 8486457135990288580660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 8412724220483030745172) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554312) (lf 138003608961118) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3350935)) (node (node (lf 6644097059) (lf 8265096208204882935862) (lf 6644097059) (lf 6644097059)) (node (lf 12953575601) (lf 125359358771296) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (lf 123158725189728)))) (node (node (node (node (lf 548883) (lf 136348502523990) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 123157516910646) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 765688907835981836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293049477) (lf 85769021210652) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 8855392024062220468288) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 1130512368053829652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 972874282441506864) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 9150593961442522431532) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 1638506) (lf 29140413874196) (lf 29140413874196)) (node (lf 1744981) (lf 1103503965637296166) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 86322065875085) (lf 8855446060660679245876) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 123151745499222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756454942) (lf 134703462809670) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342675))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 9150449853951027707962) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 134702523547656) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830449360938) (lf 828753600967917590) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 12885770304) (lf 3154468903) (lf 3154468903)) (node (lf 42336164282380) (lf 1130512368188047382) (lf 42336164282380) (lf 42336164282380)) (node (lf 16577781943) (lf 118759604682840) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 819754094268170292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 531458844581576726) (lf 13690945612) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 52232775721031) (lf 138000118644778) (lf 52232775721031) (lf 52232775721031)) (lf 3227927)) (node (node (lf 1826975) (lf 7527109351664846848054) (lf 1826975) (lf 1826975)) (node (lf 35738356244535) (lf 15301640278) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305049) (lf 138004682096720) (lf 15101305049) (lf 15101305049)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 900819991501651996) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 116560715481146) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 1130534357481406472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 855774096133701668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 116561655185492) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 1130512368456482842) (lf 7449747535) (lf 7449747535)) (node (lf 2056381) (lf 104460584615998) (lf 2056381) (lf 2056381))) (node (node (lf 1777813) (lf 1080973873812209716) (lf 1777813) (lf 1777813)) (node (lf 9076653869361651826838) (lf 1008922871206690900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956297302) (lf 1103512762401538096) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3309863)) (node (node (lf 15100780689) (lf 1080973873946427446) (lf 15100780689) (lf 15100780689)) (node (lf 105565935550622) (lf 15301640282) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 666607518621007880) (lf 1876069) (lf 1876069)) (lf 1035927978913873974))) (node (node (node (lf 145136138895364) (lf 1026930676673052700) (lf 145136138895364) (lf 145136138895364)) (node (lf 90068884478223274941366282) (lf 126456320278586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 1130514566540247052) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 8781505954281794551846) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 9150503889449974857772) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1035951073020133472) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 134701180911652) (lf 53331750395921) (lf 53331750395921)) (lf 3187075)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 9150593983432754987092) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083914) (lf 1130511271360757822) (lf 51683154083914) (lf 51683154083914)) (lf 3260741)) (node (node (lf 15235063971) (lf 8855392018564662329398) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 15033253984) (lf 12953526449) (lf 12953526449)) (node (lf 61029808365639) (lf 6272559594774731063308) (lf 61029808365639) (lf 61029808365639)) (lf 131954818211952)))) (node (node (node (node (lf 1204357) (lf 7114276871) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 125356540198966) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 7305766414088694906892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523460) (lf 1026906483659063324) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 1026926274868330560) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 1130525562193559572) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 104465953521726) (lf 2007269) (lf 2007269))) (node (node (lf 14295474325) (lf 125355869110316) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759972) (lf 954875276960628812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48384216547396) (lf 1103478677137915946) (lf 48384216547396) (lf 48384216547396)) (lf 3326221)) (node (node (lf 14832345229) (lf 8855464075059188760628) (lf 14832345229) (lf 14832345229)) (node (lf 12953559227) (lf 131948912263254) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 138002265931850) (lf 123160269275294) (lf 123160269275294)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 1117024658043895920) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 109963645730874) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 1103489669972656136) (lf 112713432342661) (lf 112713432342661)) (node (lf 13503521126143666798638) (lf 101165136936982) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 112163608510540) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849485) (lf 1103500666028621846) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528373178456) (lf 7305793463174249873470) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 100615985488019) (lf 819754095341912116) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8855464088253328293964) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 1130507971886301232) (lf 52232641470535) (lf 52232641470535)) (lf 3162395)) (node (node (lf 12819095703) (lf 837769593363054646) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211743) (lf 131948912394326) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 138003608305758) (lf 6913040483) (lf 6913040483)) (lf 136348502523915))) (node (node (node (lf 73735) (lf 8412535038512355262492) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 1116994970223034426) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027664488512300269574) (lf 1130488178260787212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129789796400) (lf 828759099599880230) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1187977) (lf 9150449846254446313516) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 123158724870230) (lf 16174686381) (lf 16174686381)) (node (lf 6375989319) (lf 1130525562596212762) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 8781650082664010203198) (lf 2007261) (lf 2007261))) (node (node (lf 1777849) (lf 918833285802065972) (lf 1777849) (lf 1777849)) (node (lf 12416639157) (lf 1080980466318360660) (lf 12416639157) (lf 12416639157)) (node (lf 15101272277) (lf 134703463465030) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 1843393) (lf 918834385313693750) (lf 1843393) (lf 1843393)) (node (lf 4362584112) (lf 131948912394330) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442468) (lf 6493992579054663139336) (lf 57181383442468) (lf 57181383442468)) (lf 109963646132282))) (node (node (node (lf 1646729) (lf 13423050780) (lf 1646729) (lf 1646729)) (node (lf 102266125508770) (lf 136351925076026) (lf 102266125508770) (lf 102266125508770)) (node (lf 972888033719779464) (lf 1130534357749841932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 792726999885283370) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 954857686116761644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 15034024032) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 134701181108260) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3252619)) (node (node (lf 86871888846994) (lf 98963160743988) (lf 86871888846994) (lf 86871888846994)) (node (lf 2039993) (lf 9150611997831264501844) (lf 2039993) (lf 2039993)) (node (lf 15101305037) (lf 1103503967247908926) (lf 15101305037) (lf 15101305037)) (lf 3227975)) (node (node (lf 12013887651) (lf 1026920777310191670) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1035953265735155812) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 1008922871206674439))))))
set_option maxRecDepth 524288 in
private def p35072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34840f590271ff60afc03186d10d261a3c34383d507b20d8c1948f8701b60d5411b80c91f321d4c66786ff0e4a02ec0d48d5109d6139c30d8d431a8e17fc3168a7302d62f62814c6d105060a7c1ea83d906c60982813c6d1010602146678d211f0640960158286a047018c36882371f3a0794810c2871a41405e3688329202e0f4a495c6d11256405280ec5f31aa9405e1f68d3c9257179c7e0892b1a953fee26e84e11fa7351c7a38d429f9f18b42018573093924ae6828fd31f5634840f582bf00c60ca411b87530dfe1c94636808101a2135c05d81a312563e6466781a91aa2018c04084d7057e1d4c37f872501a202ec0d187510df61e242d384e709d6351c6a1862d095e100c24c492b834632b47fd81ad1f7e3f3c6a845e79f821b442f38fd3202e40740d183d507b20d8c69e8c6f051a1b4c336892b203f196432b8db2a03b3f0480b85e71fa63eac03586d1036a3ef41ea83d9069234f463783db2036133c26b84e3019207842d18daea037021414680cf001940667a38d94a02f179c7e98fab0da2348c19e9015836a0f62809c4d71a5d404607280ed1f7233327fac071000a04ca16ac2d501751d963de87648bcf3fd412681b50bcd402680480baa01f1ee439b500d8e6e402e3dc8724a0131c9c7fccf3b0265179e06d8ff51fd601ac7e086d107aa0f6406483db06923f742f382891ff10b5639482d520031c143b44ff9899e1b4c3689001015a02d47fc8ffb05a21d8c37b87af200e13ac273866d2012069465e8cb90cb218b453c816b17bd402666d8cd919ae1964316863d0be23382803d00519be06b46515005834a06a46615001a00234f2801c00908c140067ff84cf001a093c7fe400d856a0b447ca8763001a018403286f7195232dc3ad8f4704ee18b465c4fff810602146664ffd81ae034c62545e783e2014c36b86930d221a3c34080a31fee0c8407f82311e6e10dc2f34ff59fd601ac7e086d1036a0f541ec83db067a0d2406d80c91fba3fd46918cb11a7a334415d81a50106133c0308f9501ae359a7fdcccf034a32b27fccccd034a32a27facd3d1fea33ba7fbc19b1f193fd61458d228e671eec3994ff380e23fc605d8f919f221c2a7f7c54502713fb632c8d668e8b1ecc3a24feb8da23fa60fc82869fcf17bc2324fe58da20fac19e83d29fc70ca41ed8fd89fc30ac403186d101763e5439283db0dfe0f4c3a98329046d3ebe7d7874e9fbf06940994fdd83263efa7edc071006e32827ecc2d11e8a08da7ebc7bb0e9d3f563de87409fa71b5c36882a9055a3f460f982869f9f06d4368859d03b20f527e4c4ab1e8e12f46cd8d8b1b6e0ffc7e48dc31f9b139c2d34fcb8f761dea7e4c4d300ca06a405d87210e4a1bdc37f878d0efe13ec2c5845e9f8f1ef43914fc5836a1b447e1c3ef07a93f067de8d749f4f3e9c3944fbf8da206027c3c6930d0e01a403583551f0d3ef636881b51f770fb41ea4fb983763e0a7dbc00500e13ed639c87b30ea93ece09980711f631ccc7d7c7bb0e151cbe3de872e9f5b1b441ea4fab8da20a0a7d4c73b03d63e9e11b8fa58e0a1d5a7d1c5c10c613e863ab80bb0e0a1ca27ccc6d11f313e7e368833f07da0f4a059c0b501663e760f582369f37169c6e14f9981ea06127cbcf8f1b6d3e561688f9381761d8c7c8c7bb0e413e3e06b82d10ec61bdc39080bb09a2134c7c44f8d80a2027a7c5c4df09b63e266cd8f471b513e1e36880c307b13e1636880bf07b12d1e1138b469f071b440c24f8189d6169a7bfc68f0d0e184a7bec6d10ca2031c1ea4f7b8da607f6173866e83f707ec0fe869a8d8f1a742b086c69ee71a8c7b94f7985860f7a7bbc5510d853dd628285209ee70bec1904f718d6a1a7437583670d953dbe34e86e70d913db634e86e70d8d3dae34e836d0d993da679a80309ecf0e9408e869d05fa0ddc1904f658aa2241a7b1c3a106e63d7a7b0c07f09093d7e35082fd024a0c827aec0fb0d353d6e34e86c69eb31b441cb839906120a02175c2eb01910eae1d586e49eaf160c22384c29eab141c286842b00361dc43dd86f49ea71a7c2f34f518a0a147a7a7c01f005a11420fac1f503e63d0a7a6cf431e9707cc1404f4989d63ca278ac4131e293d1e272841309512d1e351836f074e0c7a59fcb3f168e18743118b48968f2d4430f8b46967f2d0459f862116791b3e37486ce9e8b1d3c3dd876287371b441d1839a9e871b441cd4f4187521b9279fc06d08dd000600480050002134c29e845f026a3cf63c08f3b8f661ce279cc3a105fa0c7a79bc0c500613cd60fa81f70d353cce03684e508dd3cc627384a89e5f199c796c4ef01913cae2bf84c89e5306dc2cf4f278dd61b3a792c6b30d990c6e016840f082204bc18d869a8f3f1eec3cf4f238afe1332790c0bd0186078a78fc5670d9d3c7634e86ce9e371b4453d4f1981c60bb278bc77b0f761e3278ac4e509413c4e623857318a5168635182270bd916762d080c70b393c46117821d00613c3e2c386e49e1b12442bb4f0b83f209fa784c4910c693c1e2bf86e49e0b1a6434581b903760d4a781c4910af53c063068ef296eb03f40bf4b5f96be2dd42a78baa96bf15442a98b5e9dff1aac3614efd8a22144c0184efb8d863be633a83129def158c4ab4ef585f20edc1c54ef383f20922778c58b0a1215da777c9cf0aa22742776c2cb0525) (ReplayFast.packedGroup 6 0x338a85fc1f3217d433e1c38d38a19b12a46a347758f721dd2865c76f0f094326368829d0505431e81d80baa18b1c8c05d50c39a420e1c69f50c188663c4285fc6d105360a1285ec05f019a023403990bba0ae1c6a85cc0ed026542de284858b0af142d636890b383760f5259ecbd309222cf2858c08504e942be3ca90ad8ede1c7a855c76121531e8c38e50a781ba0a8441d50a59f8a333a7c8cf9100e5428e39480baa143334c7cc8cb2a13f32c484ecf9919a1426e1798314a1331b4c83a5097850e3492847c3db211e3c6a84ac65914f1424e1b48350a043018c3688f9d046e4084666509187d63342847ca29076e2ada846c4ed0c991a063408f1aa117194c3245089a08e35ea842cd7b09ba36127bec1bb07b11a063408f7ca107196460d46818d02420c8425087807601d2842ca2906d23342841c681076e2adc1bc8cd08d031a041db8ab71f771b447dd46819f320ed43404fbb836207440c046818d021a4c347868714520d4c1ac836b049a091460e85e918261a9c603861f0d813df636b86810d261a1c1c682f905e628a44d6835d06420c7c7be8fb91f320d4a7bec6930d0e1b446698fbb07aa06fc1aa8f7d0496179a7ccc1b91f3141fe368907ea1031b4401a803718e2325483fc0f1032e060a7ddccd106c60dbc49f4f7b83763e6434986870da20b0c19f8fbb07b20f547bd8354a0fb036c7fb507b999a18b466c50798a0e19f2789cf13185141de36984ef20eb19bc32650118da240547de901105861a4c34383550292099a839c6170ca141c615782b11a0541be27785a2a0230b0c19f86d11efa06d41ec8f7b848a3dec3244fef80c234cc6949011035a3fba836c40300353df636883d3048a3df2828c4df09b64142835c0d9206d3ee60788fb8a0d302fc7c64fbb8da23eea833c6490ca2194c26782d4a0b30bcc189475b8f761d6a81ed059207a31a2832cd2b1e8e34a27f0c6d105060a1c14481e51fc1418e05d9061a0163e7282fc7b90ea541760998ca8a0b7034c0678c20a0b30a441468ce8a0af1ee4387505580c63e12829c62d1a1d41466878f471a19413e03080bb201a04e2826c5450b4e346219fc33f0bce1bda825c0d70175412606384a8a08f3d1c6c847658eba1d94169503d8516318a7c2c03700e11bde36886930d0e06d47de835507b10cfe2f3833f0ded207e68785ff1b191bde40f85e70dee3e1481e8d0ea08b1ef438c4f939f260b4a81ec5e71f823d1c68685f11a353e167e0881f0dee17cc7c28f471b4d3e167e08d998bfe17cc6cc4bd986523e7237dcccb19b217fc7a38cd68def06fc7cc881f0bce3f0437b8ccb0be6338237bcfc10dee06fc40f85e717b21bea495c0d71a251bee31686fb1a323e0468685fb0bee18b44954bd99f821bdc316881f0bfa17e4495cbe10aea19f41c48f1a8dff36447c08dae8df715cc5f046f7837e3e647ff881f1f8224ac15a85e70da2340c66680630bfe34a47a38f8117b234ac69984dd035215cc05d87210e461c9437b86fb0dfe1d8c3c487531f0a08dc19483d307b60b5c31d8be09f0b17fc6948f471a5613743698019093a18ec3368be29077014c04f481f837e3e647e0892b056a179c81e8f471f02207c19f8d031a66333469584e3010e2f6403181bf1f0234cc36881a9107602ec7ca872507b61bfc1e98753065208f241dc1bf1f0234cc2b981a9010e018c41d80bb17b3034c0a48c3090770a2404380630e461c9437d86ff0e821e243a9823d04720ca400a80191f0a05c424b81870956022c0528c68867f06fc3688283050e0f6410a833e903f06fc81e8f811f323f0449582b50bce207c41d862d2082332c5ec8d18a083021403181eb202e09dc3a8903f8f7a1d725eccfc10bce24ac81e81bf103e20ec316868f0d0e15cc3098bd8907702140df8f811e8e3e6466c8d0f1b4606a40f584e31fc2034c0a48c46903f02147c08f471f320ad441d86590cae0b3440f8cd91a1e368c0d48063202e138c7d0500ba0161d4a40fc62d1b5e40fc0319041103d40fe26e862d207e1bfc3a990171a3540fe3d8864290773e047cc82b5207e1374316863d0f621bfc3a9883b1a32410e031901690771b4c334883b17be405c820c573199540fe0428f811e8e3e6415a8cd91a1e368c031901709c606a43a986ff0e4a02ec06b8d9ea07b179c343868f0c363f0449586d30cda407c60a503b8e421eec38b503980aa028a81bc049013d40d63688a76a06700d4382807504721c2c00c86f70ef61182801c4dd09c23632384c78501761c2439547058e9e1d5c37b87050e161e0c8014ffd8dfe2f6e39280ba94eb3ff415a86d11ffe33346948d2f1862138432c8bdb14ea05ac818c0bb0e421c9437b86ff0e161dfc801d00300e940be3dc877e867f0cfc130502d8eae1e8c3c1502b80c601946864c0f810a0ad4368902b09ae19646078bdb14ea09c416987630dee1c843a780bb202e05ac665502b9a26364480b84e10eae1c143c1846108063f346cf5029847240860f28286a02f07ac11c492b8bce24ac0a48f9f04cd24ae81080ad12563f042f38d05057e018c65681b5205234840f58fdd202e333c7fcc23701da1d567fc8754a04f100c2a28464a0433f047fd85e71a0a0afc03186d1204e068c0dd8ccf010602ec39286ff0ea635542f9823903ca07ac81050278bce34147e0892b2052)) (q (ReplayFast.packedGroup 6 0x2ec6548d330e461c9439380ed0f7a1ee43d987410e6e1e842a090650a8a04e41db8a608a8303b42b9862902ea166c1c285470a8219f2885cfff03461a0484783292216404c0d981b7195234cc076904f0a8a2f842b99064a2170e1c78d510989c206dc67450899e8e368a7f3cfeb1ffe20ee0db8cd31b0a34946c081b3196603b441d81a3211202ec39287b90efe35ec7f38f47065235e486cc545209d400e8018d9b09b236a286bcd81038232ca86ac721017542a60038074a12f43dc1598d2485ab06cc16a50219ffe333480dc1eb1549406626d8d9e9ff30b7c1414fb39f660afc1608d0a9f67347415e8d849f430a1c0f98f97a1fe3402674d0191b4514fe2a1853f0cf932d6695857317b90f762ff901686630cc4195c32b0cf90f163168a6285ab06dc16a81b10346017c3688ca3194e330c04183c521aa0f746548287005e32d466382bf19d22a9406980cd21ae32b2674c0c7018617bc2ff8475196d32d616a81b1194606dc66180c70da20f746548ca7050643541e280830346017c328864d0bde237455282b105be32b2552cfa104710f7616a81b71986435465383c50362328c04181a3018e017c15b83dd198e19442f782390eae1e8c39480bb11bb035465e43dd85aa329c0db8cc321aa06c465183dd197220ee2b9876b8c5a2f821eec3c50362328c04180c700be3d1c2548cb707fa10342ff8cb5007611843be87bd0df2006c0748c8302aa32c21e2c6d103ca07ac1438ca885ab1a4c343813105aa0f7441d83b5065e0d643b588dd154a033419782bd00be1b448848387078a08dc0f281e7050e33b46748c69214e071c4e543c583460f12552c1a314670cbc7d948dd85aa0f7441d832f02621a4c34383b506b21dac15e805f01a6237451981b71b86020c15e86d1154a34cc1c389c2954b068c06386d1050e0a0c017828909523e5426e8da29467017c15e832f01a623743b580830362068c8848a3309c64362519c6d11f2e433c144828291bb031c328864d0bde194c854823c8ed70af40d881a320420f163a987b90ed60f1241dc1b1222e334c16a9097026206dc88583dd00be3fe46ae883b2036361446e90d301a6445246ec0c70c9a194434786870da2185c7a38d7b0ae628cc55282df050623741388d24a03706c46698083212e04c40d1805f057e138c80d90d3223208e43ab87a30e521e0c05d911d019a35ec638857321922a943168d24a0370afc02f80d301761c8439287bb0f721d8c3a982d7047218ec55b483b8362334c0419097034602fc02f86d1038e0fdc86980d3056244546c284e31f2a0a241418d2520360a2c638883b19e1445615880c70ca219342f78653047242a67a282d687bb04c40d890a9036e0f7437b8cd287bb04c4854910b05aa031c36891171ff20f7415882b7057e445486943dda12e017c88d82390eae1e8c3c1911d1af6136c1ee511d818e3d1c2548d7907fa151426f8464a237031c2f786511b0a44662f98d8287bb020c0d1805f0e5202ec06983dc9ff3425c0d1805f1ff2031c36882b1056e0afc69f91159a4a361488a8282a22f04c437b511585be1932885c6f71b0142a616a81310362068c3498687076a0af419783591416442c88781b721523544069873aa1530cbc36889c301060af402f86d1070e059c6998287050643240f2828918fa08dc0668035011a42a43ab511383d60e1c888c28904e9443e0db8cdea2170cbc50582bd221606c40d1805f0fba28142c9910f01761c943dc87532041443e0d880d519b5442e505910902ce219c0e48a170b162812884c6d113850b5609881b1018e1a4c34386d119961bdc0db83591a16346416a90510ae6343c7a384a91a1a00bc2a282871a060e1c53050518da2282c1db8a6685ab06dc68c905102621bdc68581b11996020c0d180c700be1b448848d1d0c9a194c8858d03050e0a0c01782890952343c2b98aa705c2341406982b305a9442e09886f71a1606c466586d1070e28e409886f71a160ae406391091a3a193432981b71a3241440e3910b1a0a44361fb8d08a21706c46658083034602fc02f80d305aa0a24146828b18ca20ec672510982621bdc68581b119961b448848d03070e072c51c5109836e346409886f71a160b0482881b11996020c0d180c700be1b441438283005e0a242548d0f0ae62a9c68483f71a0a034c7ca510780be43fa7f8d0570ecd01e67f88078a12f1b440f281eb212d11be205846ea20b017c03c51038b521672880cce521ff00e403850fd9a7242fc68050fb8ca2356287cc05f1fe543de15c82af1a7d43d602f8f90a1e7031c26c84dd1b2a370c878c60d0ca141fe01a803718ca41fc64450ef80be421a876c2c11a7143ae369866ea1d30ff423050e7818e017c67a8f470952438467950e59fd6348c1268ce8a1c743842544fe7818e030c6bd8f47095235e401783fd0a8a3f9c12450e187fa151422f50df8a8a298286ecd01049a35d27fac0c70186017c7a384a9196e00bc1fe82490bde11827d9c2bd0e77017c39d87a30eae08dc00a80071f651cee02f87130e763fd286dc4e31f15402e805823ca1b302ec1e287270f661db286bd0c918b9435626d84df19723d1c65b508989b6135426f9088a1a734fc1978caca1a31b447be4fd1a01e1d0a7e3c01b01763f1c37c47618f461d82676c6d119da3f4469050cfa19e) (ReplayFast.packedGroup 6 0x1b446d78c7b0ae615146cf8a3f094a12f4240400d85aa06c4063872b001a335c7a390f121c9003639581b105aa3fac7ff81a3018e017c00681b3036a06dc8738fe701761c8c39387bd0f661d043ae87890f4244a487891291e8e44ac893912501da05d41c3876b1af5449e66391271b0944ae6929065195234cc69c854117c144a665b8d291af2449e076838702e944966598cb90a8e4372891cfe51a4543ee02f90f3801201d278dc6d1065b0e1c533400d8e5600340d882d51fd63ffc0d180c700be06cc0da81b71f9e439c6398fe701761c9c3d9876d21e643ec7a39115222e0e1c8908da30ae23c6c19683c6a2430e1c88cc6d10c51445e6618573197144566e185731f1143ee1288d60a1e706c416a8feb1ffe031c39581b521ce068c02f81b71fce02ec39087bb0f1a193487886531b2a36442b984fd223e3632873d0e705720aec6bc90f11b09439e7f58d251a5243c484350d789a236da818c7b90df93fd684390d69fcf031c7f390db1b2a43cc8444fe7a1e2365426a8d909f9f35e46c08f470ae635ea639d0650ae634ca395c1b105aa3fac7ff81a300be1cac7fa8c7319c6333489082bb017531ce7e78c730e560b547f581b51fce34946c29031196615146bd862d0ae62e7286bcd25057636127e7cc731fea1cac0d882d51fd63ffc0d1805f026206fc86b8d251b0a0aec05d87230f7a1e248188fcf1af540c60d882d51fd63ffc7fa81a300be31cc3958d851a4a0aec05d80c7095240c42068d76a1c732a469990cd8a8a2e8a639cff50e5600340d882d51fd63ffc0d1805f210e02ec39187250e4e1ef43dc87b30e821d743bf87a1224206cc0db906918e643340b79123002a03a4076827519060a24125907d194a0a3c62e50cd836e06cc16a8feb018e017c1c390cd195234cc8718d2aa0d31b445338387195234cc2a2859a98e7061c0d882d51fd63ffc7fa81a300be1cac84380bb224206dc0d987250f721dfc39187bd0eba1d040068167224631cc834824b21f64444144827521ce07a46525111818e02fc36a809f014a008c02a84a9098543ee36890fb21be3172834c6d10112062487d90df190531ce0d182d503623fac7ff800d1fea1cac843805f017644840d981b7224641d439287b90efe1c8c3de875d018e1b541259119222a444488b90e7051241a4639910ba2161322873c1b105aa3fac7ff827504f207a46808cfd0c5a439a88cc0352231448e3688ca921be34ca890c72b0362031c87284a92062103466a511f8956129288ec055013d446e25584faa23306c416a8feb1ffe3fd40d1805f0e56421c7f9432d8c560cb2888cca918ba329483481e92221445e06380bf094a028463b857318f9445616a8feb0e56421c7fa81b11ffe068c02c805120ea31ca885c40d095144262a1867ca0eb017c83a50ff80be00cc03a50fb9986327c63e80ed031205ba876c6d114ce29842b990e98a8a32e2872c2d51fd606c4870c68120f6338a86ec62d093943360d181b3036e32a469985450ae6166a843c2b921d941d605d90318e421eec38590eea027421c66a4ff58e5613842698db68e571cac26f84d3107706dc6d7472b9076031c32686530ca217bc0d882d51fd63ffc0d1805f0e563fd4809846308c215141fe8403095206cc65c50139ffe068c06386d10efe1e043dc87b30e4a1ce405d82b9199a34bc0d984fd195212ac0768545094a04e469583c10ae6299a7fac05f018e068c16a8feb03623ffc32885ef10761cac3268653202614042d48ff50efe1ee439280bb057216746994ff580be1184201859d1fe9404e41d80c70ca217bc0d882d51fd63ffc0d18d2f05720cca395c7910f2a1ee43b7877f0e56118405d83fd08060ae47fdc4a91a5520ee00682d5036220ec6698fe519a120ee06386510bde068c02f8fe7036a06cc65980ed10753f9e0db81b51b013e2e7f28d6e8787415c3c8400d85aa06c40d180c700be003466783c31a7e06fc0e185e7195a354432890f101da17bc6a184df1077151409a8f3d08c50f0e00680c70da60f0c7fd90751ab10f0e16a8feb001a34840d88ccf070e031c36883c31a863d1c6a390f11ab218a63168a7a8a8f0ae41c38017003205d424a827a878706c416a8feb1ffe003469082b90346017c05d87250f721dfc0638d55078611841fe840321990f0e06385ef0be243ea006c0c70da641d4006433380be40c2006c1b105aa3fac7ff805f0bce425c41d833305aa3fac2f390970a8e003426e8628801b06c416a8feb1ffe179c84b81a300be02ec39387b30eda0ccc1e187210f761c2c0d98547001a43fc872400d83620b547f58fff03460e1c34082710019151e0d882d51fd63ffc0d1805f1a7206dc6e18f8b01761c843dd876321ba0a2c168433385aa3fac2f3909703623ffc0d180c700be3f9c1998ce3219e06cc0db8cc71b8603b47c580bb0e461c943de87b90e821dfc0ba85731b523d1c25490e11b350cce02f81b105aa179c7f590971fce3ffc0d180c72216151c316862b0c5202ec39287b90efe0ccc8878cd903663d1c2548ca321c2335a7fac0c700be368c7a384a921d23652314c4e322110cce1c386d114ce06c416a8feb1ffe068c02f80bb0e4a1c9c3dc87b30efe1db41e3832903660ccc196850914c10cce16a8ff519710cb6199832d0cf9151e7ff81a30da2333480981b3036e))) (q (q (ReplayFast.packedGroup 6 0x452e7a386d30cce418a1c2cfeb21b6020c0d4805f210e02ec39287b90efe34e41c28407228f17c469b510981a6033406a8d2f1a96432463d4fc982d20ed47d9868706623d1c347861b21b606a4041805f0da61b4405d87210f761c5c7e4910905060a1c144802f094e12ac8a3816714f629dc31d8a7d0cda43248a19149806a02428a3c4ab0512017c05d87210f761c5c343868f0c361b4c0499143219202743369145917e22ec31d88b6a287319463a91418bfe0cca884c16921b6020c0d483b51f66017c05d87250f721dfc34383311e8e1a3c30d85710da231cc68185ff14ee0e14203c05f224a118c20391089f93020c00686d11a720a0c1438289005e07cc2538d0109563f2401c809118fd44fe0a58d62a27b17c46d350638da229ec347868714fa18ec7c3c61114ed3c5e2fe85f90cf90cc62b98d9f01aa05a46d4857121b606a4041800d00be1b4478b872b1a560aec05d87230e4a1c9c3de87b90f661d7439b87530eda0cc40358f871af60f6419490629f0f367c6d486d30da20e1c06480e30cda351c32c8a7c86630aec00686d11a1e0cc46bd83d9065244e2198cd0f03d60aec0d48083070e09ec1e3862b06613c5e2b98d9f01aa05a46d490db0352020c006805f0da213c422d8f171a560aec05d87250f721d4c7c38fcf07b20ca489c8d0f067a358a89cc05f1f393e1e2b98da91b3e1b4c1c386670da229f432a8da69e2f05a42b98da921b606a4041872b80be1b447f582871a1e07cc15f872a82d33e1c0b48f4709d212942548d9509560ff478b8daea173415c3af4f1789a6035432686510ca617bc27e8f172249362606984d9066505a67c38daf01aa003402f86d102d219343298d891a6642e405a81a7200a36041ec83d51f8a0ca41a483db1aa234647a2c2d71e8a3e7285cc6510bde3e1c6d184d101aa020c006805f0da244e46c083d9217244ec6ca90f11a320adc80d513b89a2017c2018460a27319442f784d101aa020c02f82b901761c8c39287bd0f721d043ae877f0ea6151c8928d9521e2405c68c512580be11826c4c64d001a1b4c3688283050e009c06482e30cdd05a67c38da31b5e03042768d95080644946c081691a663624899d133200944d67ce874f0e0a3ef63dd85ef0ec644c43244d898da200341ea83d91f0e368c20184d101aa3ef4041805f217211842f786490ca636241578d5122570fac6b74d8989a202ec39087230f761ef43c6875d1b1142e61948da309a20354041805f0efe1e043dc87b30e4a1ce405d82b71a32418e1a490b9222d05a600686d107b20ca41ea8daf01aa020c02f8feb050e34640f281f319fa00e403a870b0f761bd400d816920c544967c384ed1b2a100c06084d101aa3ef4041805f034e43ac69982b901761c8439187250f761ef43dc878d0eba1dfc23085ef0c92194c6c4c4fd0956124425684af04f2362463e90ed851240e2875c05f0da23fac1438d1903e60af416a8cfca1cf034c0668c6ca15302ec836c7210f763fee3c684fc9f0f003436a90a920da42a43268ffb0ae600343688d7b07aa43ac17583eb1f0d42a67de8ffb0ae613b42748d8d225643b27fdc00d0daa3fec274906d894a12a401491249ff73fec15c91350ae606a47de808300be445c6cf80ed01aa135405d87210e461c943dd87bd0f721c2c3c687410eba1dfc3a9816f20da193432886530bde44dc6c690f11a1e0cbc0f5823ea0db367c06a80c12152439c13a4ffb8ae606a40418ffb20da13a401484a8a26b01a47de800d0daa41b415c913509d2129425491258192103489284cca26b15cc0d4808300be367c06a84d501761c8439287bb0f721e343bf8753226a193432886530bde44dc6c690f1202e343a89bc4d501aa017c280858b08c544d604185731b3e03540d4805f09aa02ec39187bd0eba1d0439087bb0e160304854827521ce3edc0b750a980be42a2873c1870daa0a24873809f014a015426150e78daa1b442648c7701162942836c5730352020c7fd912f21ce41927fdcd9f09aa3e427dec16b02da3fec8368d811f7a35ba898c65305ad3fee7fd84e9094a1b54254840d099a00a4898512581ba42627fdcffb0ae635ec7de8d629ff715cc3688387224a009c01480c5050e3fea899cf9f1add418e6d7808309a244cc69982b720c544ce6d784d101061b441418fe105b63542836c0830da20e1c6998feb225e0a1c68c8da303ca07cc15e8cfd007236bc02f80d509a22a9405d85ef0e4619443de84ed0df241b46ca5131801a1b4c32680c901ba19ba895d12b1af53e9e7d380baa2573e7c6b151258ae605ac04186d1070e44946398feb050e0794895912f8da244b6143802f09d212a2895c05f1b1a367c68784ed01aa135415e91298ca2449e2f78aa4a24b0e1c0b590e789be15cc041800d0daa3e4427484a50952103426690e581b603227c8c05f0da234ac6cf8feb01aa3e4286fc2871a5d3e461438d0f03e60af4395ccf505ab02ec01c8f90801b06c400680d519b61cac3688a67036a003406a82d5070e35f216ac2d5001a035441dcfeb1a5d1cae395800d01aa411c6cf8573001a035441d4fe79b86151466348dd8da2437a395c1b7036606d400680d505aa3fac46e8d2f0e561b446be8daf070e151452c472b85aa3fac00680d51a5e06d46be83870366003406388dd036e116c06a80cd00de) (ReplayFast.packedGroup 6 0x291a894c06b019143fe0b484e721fd17e622d90731b3e36dc31685f8a24f31ec8648d2ea24334e48648c7ea0e71a3c3439072a1ff09e406a80cd01a605a48148d9f1a9631ec86491211a5d17e622d868f0d0e1b442fc8d1284f305a40068fcd04f133ce254840d0052129406480dd1e4509e60b4800d04f2133c2d3474b8d1e1a1c3288f810c2d09e63a58169001a43fc13c912119e5446e88085a6a213017c893432b834e020c195510380be44a2880c4eb09de366a87fc74b057209e48908083034e017c05d87250f721dfc39087bb0e1643ec89e9124a037207c80d42798e960ae404181a700be02ec39087bb0f1a05a400682791b5213bc32685a30ca6367c831c5a90a0109e63a582b90106069c02f80bb0e461ef43ae87210f761e34385838702d200348318c630956124425790ff04f2169c14480c109de028c63f5063801a169c814c4ef1b6d318e88184fa8e9705a43a5800d1f991d2e0b4800d0666418c81482c1034e05a4041800d00be02ec39287b90efe1d2c7f58d2b18c6446a78bc00d0b4d318e7f58d2f228e44ea3a5d02902d200348848c630e9633ce7c08d8c8e9705a40d3808319e615d43a54cf3801a3e04686474b8582017c05d800d0da20a0c143828903ca07cc7c087250f721d4c39087bb0e960b0402f8cf30072084411c823705e23c5a631c2c1034e0e16041805f01760e1439087bb0e16017c368828703e644021c2c05f0da217fc14381e515490596041805f017605a400686d1217e43241418287051207940b28f811b1a1c8c3de86f90e421eec38b808300be33cc63a803907090596041805f01761c8c3de86f90e421eec38b8c6300723e2c6878c65080605927c5c05f1f15318e39187bd0df21c843dd87170106017c67a8c63080600d40b2c165011944261608083034e017c05d87250f721dfc0068d2b1a06442488dcf811a5144262ff913b1a5d40a60b48333001a40a4831cf81200540a669c8feb076a3ecc0d3808300be02ec39087bb0e163e8602f86d11f413ff639087bb0e16441c87e4fc9865e1cea7cbcf971b1a13446c84f9789b2134c6cf45fd85660af4682457180be1b4468690291a510cce006833189de169a195c0ed04f70cbc827416982d20cc413d8f471b2a0cac2fe83331b0244cc6e1857105761384041805f03d63e2e2ff8aa486670e1c1994a7d8da61b4432c866d14f90cce8a58dc2865705a41988dc304f63d1c6ca84e1010634cc7f58d19057e17fc884832b1b02069c7a383331b2909ee198827b0bfb03546d745f98c360f1e2ff8a7284f70cc46d1827b078e36022b8cd191f16179a1e3c16906620cfc00686d122560f52195c00d00be1b447f58fab1a320a1c1ec83d505120afc0f2832907b608dc3a787bb0ec60b447e28d5084f705a41988dc304f63fac8908d3284f705a41988dc309ba020c0d3805f058202ec39187bd0eba34641958d330c5a0e1c0f5827a86570cc468c81691b86137404181a700be0b0405d8575078e354419586571b7d0f76358867c86570b0405d87250f721d4c3688f9305120a140f28aa5046e17f42fc832a878f1c8c3de86f90e421eec38b83310106017c36890c905060a1c63e828903ca00d41c2d149011a12340b2c16500350cc60b48331070a0f741e3857101aa3ff46be4571870a05a419883dd078e361415d90db0352020c02f80bb0e421c9439487bb0f721e8c3c6877f0f6a15c42f38d3f1f9e35f431fc6591f0e18fa2b8c16921b6020c0d4838506620f741e38d850576017c05d87250f721dfc39087bb0f1a15c47e48f470da229ec8a68f8780be1db431d8f868edb017c3b64571810606a415d857107123e5a7e4cd7d1fca359a7cbcf47229a0ccc2fbc5fb0bee19f27c3c50109fa162c255845f07fa129a1e3c1a901060e1c7a383c701aa36dc7c380d51e8e36442f88db29f0f1a3c34386d11f0d0f1e15c83c68edb449423183fd0b16446c25343c7a1b6017c05d87290f461ed47a386d30da20f1c53d876d0c76199c53e476d8c82194c83143c7a1b6017c05d87270f661db439087bb0e1601ac7a38d9b078e0ca419985ef049207c47cb43dd9f920f74203c0d301aa35f47e28d4a87bb0e140b48fc906623d1c203915721b6020c0d48d850576017c05d87250f721d4c1ee833f1a15455e19f8d78880f05a486d83851f92361434383311e8e1a3c30d86d1080e29dc8a685ff1f8a342a203c08303520aec02f80bb0ae20e242039152a2ab35e41ea83eb1ac1101e203914ca2a7003436891439a16450c1ea44078e4a1ee43bf85ff080d454619483d8a29b3f146bc4fc982d20cc41c28387229a3f228a7c40d01ba13328a6c6d114f61a1c7a3868f0c3629dc31d8a7d0da6199a7e4cd1d0d0e3d1c347861b1e8e366c3688a771b8f17d46e3438582d20e147e48feb1a4a3ff67e285e69f933ff40b483851b0a0cc400686d122123f247d982b5057e0f54682914387d634227e4c6d1050e00bc25384ab05060a243438f470d1e186c86d81a90106017c05d87210f761c5c8a49143097a43247e44d859f8236127fec38506623d1c0b490db0352020c02f8d391a06349415f91091ffa1cdc00686d107b20ca47f78ca91f3e348a8a2c0d31fe53f2636a86d30da21334336809d228a059c53d8a770c7629f21c2c33102d244247e48feb18e615c47f58d39070a)) (q (ReplayFast.packedGroup 6 0x135c268874b1f111176037800d0b4e069c03781650106017c27584ef09ce3ecc05d87210e461eec3de878d0f1211746868d0f1a3a100c53a8c6288bb020c0d3805f01761c8c3de87890eba1c843dd870b09de13ac27381650a8e363422e90fb092d151e04181a700be02ec39187bd0e821c843dd870b02ca349c04181a700be02ec8a08ffc80df0594041805f00de151c6c5872b1b02342c6bc81a900da3d1c6bd8f911f66361405d87210e461eec3de870b0f1243ec2fb4f91801a19343288c890bde349415b8d149b1713542688ce88e57151c0378165001a362c7d9872b1f15294607180c88e57020c0d3805f01761c8c3de87410e421eec38581a702ca020c02f8a510e56349e1c38cc59f6e05d2395cf4700da1c9c3d987a10e461ef43c481a702ca020c0068ffd198a165c57985ab1a4e1cac644849709ea2f8a693d0651a62125c23b84ad1a4d3e2e34786870da2366c30d8bdd14ce2f84410863b070e2f8c6448d289b17059400686d120e61934328806d0bde32246c5832d1a05362e0d38d8781060af468ac05f01761c843dd870b00ea001c5524c898da20a0c3b5c2e30191151e03781650106017c26785471b0235e40d48f4709da35ec7d98d8501761c8439187bb0f7a1c5c3c485f7001232243b58d2499131b44864828318e20a2425780908bef437424b8d25095e43246384547899e01bc0b2808300be069c2a38fb3017632242fb4cc59b4634cc24b90c9095e31f2644c1650da629446448be115e611ac5ee863b0cce2f8a644c7230f7a1e243a081a7099e03040b280831f123ff424b8387095612b425781731b1631fc0c38c0f80aa0282528c7210f761c2c87d45f782ca1a3c34386d11b36186c5338be117ba0e1c31d8d291ff22f8a2a3c1a7099e020c36884e909da363468682bd01761c8439187bb0f7a1c5c3a0875d0f12117424b80090a8e34a4864828318ea0a24048445d857a030404184ab095a12bc6c38c75219201546949113014501be0b2868f0d0e116c03790730c36117468587851b09117622d806f20e63ecc2698083001a017c0d380bb0e4a1ee43bf85f701c6117425480290191117639287b90efe1c8c3de87890d0e116c347861b09a60594041845d224a294440f85ff092e29d686e84af14e7340c8648c6494a31c943dc877f09a60594343845b0d1e186c22e91251b8e347222ec45d17b917de22d845f08c60ff420184a9103e36a2037c45b02ca1a3c343806f1b02342c0d485f71b0a186c3c2c5ff17b917de26981650106017c2748d7b080617dc89d85f51b0517de3be877f0f7a1ee43c48725092e02ec25782b7071331c48648d2480df134c041805f034e01bc7d980bb0e421c943dd87b90e161dfc1c485f7028601cc0048037224a32842ff8c888bef020c0d3805f01761c9c3d987a102ca1b448348fe721d60a1c2a281e51f16329a1c4c7250f721dfc39087bb0e16134c02f838880df069c269808300be1e1403780bb057a34642a28537194e053468a406f8f0a13a4269845b02ca01bc39187250f7a1ee43a0877f04f24494203814d0bed1e1627481a709a6020c02f86d114a202ec15c82bd1f22340c20190c90506117c63282890f0a12bc856914894a3017c39187250f7a1ee43a0877f04f2117a2fbc48515e5101e20385f51a32151465344079b7e15146624279834e05940418017080605d41c38f9082cb09e4203816482d302ec806813482cb05a400681650b4d0e26879845e82d70d241ec416584f205a427584ef02ca35e419f800d0da209e40b484eb22aa059613c816909de05946be833f001a1b4413c81651afa0f541f58d6682cb09e40b484ef1b0a139c3698165071219b40b585e71af634fc316908282d705a427786d3071219b413c8d8502ca0aec27384eb099e020c0b1805f0d1e1a1c368861b14a218b42fb80bb02d629ea528c00d00be351c40f8c0e8bef1c943dc877f0e421eec3c6913b0bfe34142ce865920c50e2613c816909ce29441c48d7b1fca358a1c4c38904f205a42778d85223205921c4c16909ce09e41c48fc51af50e26267808304f205a42778d8502ca0aec02f816b01761c943dc877f071215d42fb913a94a309e40b4816509ce00343688a5114e635ec1ea83eb1ac529ce0b484ef0d0e13ac347861b04f2361400686d10c5a29cc2ff914294a309e40b484ef1b0a059415d84e7099e020c006805f0da205ac05d87250f721dfc3a9915303d617fc89d823f22a235ea0b2c16909de09e40b28a511fd6179c6924a5182d213bc36981650cda09e46c284eb099e058c34786870c361bfc1c2816b206a17fc53e8d04870b0e143c7c2b5057e341237fc05f00de348468185ff14e9059613c81651fd6448c692416584f205a42778d8509ce13ac34786870c3605943c786ff14a243247e28d2494a309e47e28c708dff1b5404484af09921bfa3c7c81f20691bfe3688a5082cb09e40b484cf01060034368816b02ce1bfc2fc8165219234941ea83eb1a45059613c816909de361427384cf18d2059463246ff84f205a42778d8509ce133c6958d0f02cb0afc0b245f9806a12bc04787190f7a1e3c631427982d2003413c80d50bf2162437f45f982d209e406680d518f6034c6a59127070e032c006806f0d1e1a1c368845b21fe168c89490730bf236dc30d84a51a2612f42da85ff08fe) (q (ReplayFast.packedGroup 6 0x19641c38a648dff15c403786d305aa19b413981650dfe13ac53a82d982ca09cc16a806f0da619b42b886ff1e8e3ecc041805f0da20b646c28d7b0cb22f7c7c9862d05120a0c69242d982ca0b5403786d30cda1b4416c828705060794144877b04f234723bdc08300be02ec39287b90ea605947ca82370652414216cc08300be02ec39187bd0e821c843dd870b00de1b4c16a866d02ca0b62387d0cf0e1d1bfe13c8d9a8ae301bc36982d50cda059469f8d590dfe01bc7f58d050582069c0b2808300be1b4414381e5154a2f8431d8be285ab09cc037800d0da215c41ec82d521320cf46b042d580de0b5484c800d0da20f64194808300be13bc2768d0d1b2a0ac40d48fe101764184694457184e601bc0b286d10ae23fac84c84ed1a4d15c603786d30cde09cc3bd864d02ca020c02f86d109de13b453a8d0d1af20af405d87210e4a1eec3dc87630ea615c42f786490ca63e4c16b828920a20a0c1948f9d1a5115c6686805f202e15c23bdc06f05ab350c276909884e701bc0b2868f0d0e1b4c22d82d50cda09cc2f38fc10c3609e43c28d0484e709cc0068f9105aa1dec7f58ff502ca01bc37f82730106017c05d87210e461eec3de878d0f1229646c28d250cb23e2c27e911f1af5296616a877b1fd63fd4041805f01761c8c3de87410e421eec385816500de1b4c33686ff05b30b643c7c3870e1d1dee03786d305aa19b40b2808300be3ecc3bd80bb034e361413c8d3e8ef71c843dd849d8e16441216ac06f213209ce03781650da60b547f582730bce19b437f849d034e29d46c28d2509ce19643b3cd7b0c5a2f7a24ec16500de0b547f582730bce1b4c33686ff1fea020c02f80bb0e421c8c3dd87bd0e161d0424e870f070e09e46c2470f82ca020c02f8cc48dff1b448618a66893b1b4c3368d2105b334e413cc65917c509ce16a800d0da213bc1398a7502d64012139c4e909de0b547f5806f02ca003402f86d104f20f541ec83db06520cf41a482d9093a0abc1c28b9d04e6296224ec06f0106017c05d87250f721dfc39b8db3070a35bc24e90e8870b35442a28cac85b3116c6998d2b1952100c7f785450e7a432c22f427989d201bc041805f0da60b6487b827885b313a416a8feb00de020c02f86d31a4a3484159827885ab01bc0b286d305aa19b41c282d9034e36145f186591a7e017c6828fbd0bfe1c1216cc06f05aa0cfc03782d5070a0b64135806f070a059437f8f1b1a151bfe041805f01761c8c3de87410e421eec385816502c6345403a85ff000a36148678174870b3ecc3c78fc085b301bc0b182d505b2020c02f80bb0e421eec38583851f410b6622d86870d1e186c369866d0dfe34e216ac06f001a017c36884ef05aa02d40d48a751a3235441ea83d907b60ca416c91351a650b663688287050607941448fd885ab13bc0378083001a017c36882d507b20ca416c8d191aa20ac405d90611fed0b6603782d904d61c3c83882b71a091c3e16c800d0da20b541ec832907aa0f6c274806f0106017c05d87250f721dfc3a9870f093a44e4687449d8106017c05d87250f721dfc39187bd0f120594201913b093a17bc83382711a611c3e02f8d470806117c69e85451f3e32b216cc6d1001a0b541ea83db09d201bc041805f1aee0a1c14181e503e60a247fb8ced0562343c672803900ea1c2c38787bb0f721dec3b3913b05b217bc8454ced80de020c02f8d4719da100c01c80750e161eec3bd86f508be006c2a2853701d232b46a78147191d3fde368800d07aa0f6c6bb82830512017c05d87250f721d4c7ca8fbd801a1b441ec8329204634126bbc05f1a42340c15880bb1a2a3ef439042d589d201bc041805f0da235dc7fb828703e640646858d3f19e20ac416a501980de020c02f86d30bfa09e605d82790bde402e33786489aef13a4060806f0106017c87b80bb0e4209e43dd85ef0f1a192432984fd18c612ac6bd8d3f095e12b47c98c7121da35da7fbc0c100de020c02f8d211a4a340c15980bb1a2a1c842f787bb0c921c2c3b1865300ea0b4c01a8037051231a47fb8c8a99e7133c26984d709a2362c7c485a321e233cc6c64ffd9b6e3f962768d909f6f13bc6d74f918b4e29d21e2c6d11b2a34cc6e18f47070e0f146d1406f9f8a01ba6b0c4ed1ac13e2e20190dc9b67117c00b8403027232e2698c6d114cd165e2a281348a833fac04186d114ce2f842cb83870b5641942a08d31029a32a2693cd79065a34a253ac1a703523602037ca7500de3fac6918d5d18c7059478d4a7584a201ba13cc7250f721dfc39187bd0e8244ec89282791af501be7e2806e8e57402c05d45f7856e3e72037c06f1afa01bc0b2800d0bee133c2d384cf0e56436c6e184e109ba42247c5472b899e41cc7a390191b5d17de0378d13034e020c02f806f0bee29d47d980bb0e5601b40068a508e570594006868f0d0e186c7c587850e5529d600690730c9a01b46448d131a5e0af40f591028bef069c03781650106017c36885f71f6602ec39087bb0e16299c1c38d2f217e441c67c472b82ca1b441968ffc8bef069c037808300be13a42768d9f1a26364420182bd01761c943dc877f08c211762fa8db280df01bc22e84cf1e2d117622e8d0b00de00342d38165010613ac27784e71af236146bd85ff080644ec2fb877d0a8f1ef43c4445d80de003422e84cf09a6) (ReplayFast.packedGroup 6 0x1ee43c6877f09f63e1c2c58cc704f6347229fcd390bfe340a175c45b0d0e1a3c30d908701aa017c22e808505d511766818ca9080f0cbc512438381aa133c037868100be338c16084071fd63ffc666907b0c56139c3848cdf01761c8439287270f761ee43d9878d0efe1e847c3914b0b360e0c29f440780de338c160845b01aa133c340868f0d0e186c66585ff08ba41ec273840717b91176037805f219240cc62f440780de338c66585ff08b61a1c347861b05820354267805f0e1213c466f883905d702ec39087250f761ee43c6877f0ed901ce037800d0da2299c1758cd3030a0094528806f2142334c840805f099e13a427784ed1af636046bc840300e50bae037800d0da2101c3a58407001a296422e907305d63e046c5445d8ae21932175c4070c9a19442f7845d14ce01bc006805f0d261a1c839806d1f023224175870902e60d647cc8ccb057a408252cc64d08b641cc2b8c00d05d244a2203c45d00de15c42038cdb1f6e3e648668cbc8ae301bc277870909da133c533805f0f1e021415c80bb0e421eec3858b9c880f01bc27784e908ba101c66c8da31f32433465c4407880e3fac03784ef0e12133c0628a67001a017c36885711f32061401580e5107617bc89d81650f020ae43d98d3319521ce42cb483b8d261a1c124825106a515c62038feb00de13bc38484cf0182299c66682b90ae2059425584ad095e17bc66a8c5f0c92015416f80a2880f01bc277870909d2133c533800d0da2101c687878519b2368c15e80851075101e03784ef0e12133c00686d114b23e640c2802b050e101c15c8a65857a340a203c403010e299c02f816501761c943dc877f080e117a52cc06f09de1c242678a6719960af40b284958bea338222eca6700de0034368845d19a606140128a5100de428466990810d02017c26784e909de13b46bd8d81092a35e222eca6700de00343688a5908ba1d2e66d870f830a0094528445d94ce29640068a6514ce29648398f470e1e193432885ef08ba0ae4042806f001a017c3a587091b1602ec39087bb0f1a2f7c68a8d0e97bf194c533806f0d02124427e470f94ce296432686530ca217bc22e82b9010a01bc02f84d31e2e1c2405d870f0e421c943dd87b90f1a1dfc89b84fd223e368a533c06f001a033406a8c7b1fba336a52cc06f09de1c2427684e9099e117415c8085001a017c36880bb0e421c943dd87b90e161cdc5ce8a6719b63edc7cc818514b232f25cec06f001a017c3688cd7030a03c47c28c9694cf01bc006805f0da21c3c66c8da31f32061465c8a5981ca165a41dcf99030a32e4072832f21b11176006883b08ba3fac6978cf314b22996071912894b301bc6668f9919521b44006818501e2322c01b868100be13a427784ed0f0a34cc3c78495892a01ce2a2807308be1e267e5870a8ef701bc00686d119a61dec692445d907601bc006845d20e61944326806d08b617bc64490651a5e340c04384d1057a3e043848d1488bb20ec03784e909de13b43c4878f0f0a1c2415e845c9077033406a912688bb021c267806f00be02ec39287b90efe1c3c66d8fb708ba3e648138cbc8f1f01bc00686d119ae1dec694478980de00343688ccb0ef6340a3c2c06f001a1b4466c8d2b0ef740940c2470f80de1a0424885708e1306ac0d78cc31f32337a2b8c08700be059405d85ef0e4219243dd86531ff5059602f80870e1244ea037c06f01a603546a58fc502c9150668e8dc71b3505960b2806f01a6033406a86d11a9635f41969126878b3f543be427380be3d120b9d051154d01be037817304e636dc27084dd05b336447a38d9e80df05cc03784cf213105ce0378173067e05cc16c827300de003436883d9078a0abc2a083290106344c1a49099197a3f947db80ed034a43622a0c2d9078a0abc00681730da20f6419483d507b609cc041805f1f3a1d5c3a787a30f761ca43b180bb05ae06a43298fb70c990f160b982d904e6003436883d906520f541ed805f1a5e3fac7d582871a260a240f282b11fb105ce1398d7d18c605cc16c806f078a3fac0b286d31a7219a469b865717c505ce13985710106017c16c806f078a3fac84b80bb0e461ef43ae8741107635f4139806f02ca020c1c3817502e60054074818704ea0a24146828b193a31ec67c909900ae030404f43c584e615c4041805f0a823ecc05d87210e461eec3de870b0e820f143878d7c8ecf414c68e470f84e615c43c746ff80be01c2323c28505123e4a2a0c2730ae2020c02f806f078a43dc05d87250f721d4c39087bb0ec615047f282d902ca344c6be81eb1f3a4424194864720a244c22b8c1a71af915061e2806f21ee09cc041805f1a2635f40f581a708ba2a921e2c2d904e61b446898d2f1afa0af41438283034e0794144877a8667184c5ee42d984e601bc6a5427384e6134c26b84d11b160ccc7c442d5870e0cbc4dd427380de0b5419f806f0da60b5433681650ae209e416a82d91fd63fd4041805f02ca09cc03786d30cda15c42a081a701761c8c3de87410e421eec38581630e1d0b661e2800d1f220b621e2c57100de1b4c16a866d04e6059437f8feb1fea15040d383c48a8336146bc8d250cb23d1c3b343c58106017c05d87270f661e8439187bd0e821c843dd870b1fd601bc36982d50cda09cc0b281630f0a13ac1e285410e1d1e163688d9b1a52))))) (q (q (q (ReplayFast.packedGroup 6 0x332c04384dd07063e04384438381a601bc340805f0da202ec39087250f761ee438587530706328c197872b046e18ec0f286468707034c037838301de4154642438380da01bc02f910700e23324019803b03e600c42058cd485b30544039806f0d020e0c7f582eb1f321c3c3a582eb0da200340c280f1210e116c801805f0f1e0b643b68d2a85b300342d3908700be021c05d87210f761c2c03786810da200340c280f11f7e061c52c82d90bf218b42b8478f85d61b44006818501ca3e6422d900300de1a0402f878f010e02ec39287b90e6e18ac408862d1fce04d2408c05f0b2e34ca315c62b198d1e3e02f8d2b1972368c042854502d111766a38d210c5a35621c1c15100e601bc64b83830e1220e40498a58870701cc0a88fb3192e1b44006818501ca00ac7cc870f173a169c0a88fb300e6325c7cc870f0da200340c2802b01ca2e7422d900300be204405d87250f721cdc3c7815100e63ecc64b8f9910221b44006818501ca1a4c34383590e1e116c801838308ba3eac144883a90231a1c22d868f0c36021c6d48cb91b46207c2a288109077116c343868f0c36017c63d8f950bfe40d41db872a88bb351c8698cad070a021c8274383992e3e6438786d1001a061401580e5173a116c801805f0706117441d808520352e7636882871739325e22d86870d1e186c03786d319c6333c66585ff0cda336c32c8c1482a301cc0a8909899173f2465b4c839a1e3f2465c483980de00342d387088e1f00347ee90e68707100c26c80870bfa1b44006818501ca3e6402f80bb0e421c8c39287bb0f7a1ee438586f90e6e1d4c1c1870f0f1f329c82681348e1f1b44006818501e203947cc805f03d6006c01b8c83065e3e721c1c6d1001a06140788c8b20aa340a0a8c07300de003402f86d1099e13bc2768a670e1205440c2802b01e20a1c3d0870f1b1a325c04383828e1f01cc368800d02a2061401582870f4203c403784ef0e121c3c2f7878e8f4343dc84b8d208f1f1e846978d9f1a9602146c4470f8da6402a16cca6700be05967c28c8a82a301bc277870914ce13b4267805f199e336466d8cdf19ae0acc0438165080602ec2f787210e4a19243dd87b90ca61e343bf850108be16ac2a28cdd19460544668407380de1a04006805f0da201cc16c8cd3214236140c29081005a1c3c04282bb0c5a35ec25484cf09ce299c6c081ad1fe51c3e3bd82d980e6003436a82d90f1e3fac38782eb094a12a48a791288f1f0b64037800d0da21e3c41c8f470952335c016818490731e3c03982d9001a1c3c41c473980be331c69c8d1d03560cbc7d48bde8e4f1b44006818501ca3e64037868100be021c26e862d1a0632a419781330e721ecc39380bb019a318e7ee8c68907701bc38486d1001a06140728f9900be34e46e18bdf010a436c39c87b30e4e20ec05d483980de00343688cd705d601b414182dd01911e3e16c800d0b4e1a1c039868f08b6186c7d982d900de003402f87090f1e1224254802d07fa3e0c67186fb09c2118441c877f0f721c9453380ba8f1f0b64006878f0e1e318a63dc6d1001a06140728f9900de1c246638fe71a3a0cbc827883b819a15c23c7c07300de1c247d982d9001a1c3c06a845b200601bc6718ccb19b217fc0b2470f8da21c3a175c06f21c10b66037868105d61e3c7f5883b1ffa34bc31682d8907703140398c631f321b440068185005620ec347868708b61842631c06f19b51e3e03782eb14b21c24039800d0da23ecc3c78cdb1f32061401580e5050e411c5338b9c94b301bc340800d0da240a42738cdb1b3e0614316802b21bd1e3e34380730d1e116c30d82eb00de36dc66d8d131b5e17fc7cc8cbd0a8a2ef222ec6870d1e116c30d853f08b90bae062807300de003434786870da20bac3c7870918c63fac8438a591f32061401580f1107631ec7a3861098f717bc7f5908700de1c2406a84cf0d02017c278846b18f6021405d87210e521eec3d1870b0f6a330c3168da70caa1902661c0d5193b017c7ed4c7b8da6199c69c8d370caa2c6a631c06f05d61e3c38480731f66318a3c7c06f0d0200348808f8109ce1e3c3168d8c98c70354267800d00be1b4452c8f99030a00ac0728287173a12247a390651a1a32dc042832f20112e76267806f0d02017c5ce808501761c943dc873717be18b4687859b19712f7e02f8cc70b3634725cec4cf00be1e146818ca9010e0cbc05d900d20b9296606a84cf00de1a0402f86d119ae338c7a3907b19b242fc8648283010e332462f8289017600e4257903b01211e8606a84cf00be05943c2876d99321d9e0428383806e3fca175c68700e60e0c7cc8093018a1b44006818500561a3c22d86111075024e368800d030a00ac14380e51f3201bc34086930d0e0d6404984e705d61d2e0d58cc7197218ae3168ca885d7421c06a84cf00de1a0402f82eb0a7e021405d87250f721cdc3b3805f0bfe331c2cdc32f02650bae22d86870d1e186c06a84cf02ca343c13dc4071971024e7cc86930d0e0d6422d868f0c361b44006818500560a1c84380e5005a3efc0c380d5099e01bc340805f0e1213c425384ab05d609ec871808501761c843dd87170f1a13f4698827101262f7431d85719fba31fa175c45b0d0e1a3c30d8dc31a32330c2ff840684f7421c06a806f0d02017c175853f010a02ec39087250f76) (ReplayFast.packedGroup 6 0x423c68483f714690b56368832f196e331c31583c682cb1a1c347861b0da226fc4de862d0a81038605a90e10d261a1c03a83591a4a340c654832f01c2116c7c0815198e6282a070c68f0d0e34a430d853f144902d6349868700ea0d6400680b519a630a403380e104f2332c651832f0162335c0b28cde816b01d40a882d900da13b47c080b505a90b66349868706b202c416a82d905d709746ae42d981621b441c38d31222e0b646878d8d1b460cbc2a289b885b31b4488b85731a32365419789b90a7a05746dd42d58d261a1c1ac800d0da230bc6138c3d1e260b520a8c6930d0e0d640068c311a4a34ac6818ca900ce0384197815104f313b40644151995202c46948d330a8a15cc4fd407582a201d487040b3870e1b4431480b31b8501d60a880750292003434786870da230bc61e8c4718ae0e1c3168a631e263e0430d83c71885054603480e3019200340a8814918510546277800d227e05440a48c5282a3054403a42738c2e19220a8c1490ae60034368832d187902d607080c881670e1c049c5731a6101d60068c3104ba348a039c68f0d0e34a430d853f196901c603882b9056e342a038ca651a4901be614825d19a100360388fc5001a01bc13c8070801b01c40398f7b00de01c41c285e7001a01cc0358fbf0da20f541ec81d5019213bc1a48093195a06b46a8407380e201bc00686d107b20d247f58093200e0bac7e2907680df01c41c1807502a201cc04980ad016a01c4037800d00be1b446658ccf01663eac143828907aa0f640f28fe2816701bc66c8093015a02d4038800d0da20bac66683d507b20f6c19482730166194c3ab864d0c921e8c27685ef0f06336c89d8cd6816313bc839409380e2024c058838504f30b642f340b182a2024c03ac07300e201bc6658ccf056201d419f409394ce01c4049800d1fd609e424a8fbf1f72061c1c28fdd1ef602c40378681191e3484636803704da42f224ac07100de333415790a484f301c4049800d0da20f54035805f04f23efc0c280e503aa03242678495017602140438784892b01c400686d107b20ca402f87250f721cdc0998071001a1b441ec833d00de427a1c2cfc500e109e60388093001a1b441ec833d00de3342049c0710d261a1c04982791f321c3c85a90d107d60d5213cc0d300e201bc852409380e2024c13c83839f321bda13cc6d100e200341ea806f19960ac48488cce8127024c0a8cf990dee01c2049c07300de333c66c8ccb0126134466d409380de33640438071001a017c36880bb1fc21c9466687b90ea62f641ec407380e201bc00686930d0e1b441ea83d907d642741aa407180de003402f86d100e601c46698d3f21423e640c2870f005600b407280931af63d1c25484a71af2133c27484e709561dec1438ff51b0a360404281ad0b2e02ea049c06f00e2428466980730e1e420434080870126342c7f58d250f4218b46c2815121f206b483b8d8082a3133c26c90f11af1024e043806f00e2334c368800d030a03c464a8fbf030e01cc387908120aa1c343de87191afa3f7463884af011d01c6039806f001a01c40498feb0f420b640a88f47091201bc006805f0da61b441c18f891fa6335c83280d3030a021401684a9094e133c27384ab017636443368ce90e42196413c87bb178e1e342c584fe8707003402f86d1092a0e0c7df81850e1e00b407280f10952129c26784e709560e142b88597017602140408c628b2f017c39087250f761ee43c687370b3632f42cb8dae8b37196427e457180be34e43b38ca0870b061c03786811aa232b41c28c8f1a42237401b808504e242f4485809d18d90e0e037800d00be333c6518fff19c6034c27080bb0e421c9439487bb0f721e8c3c6877f0f6a0e0c25483fd08be15142d38cde892b01bc02f8f99199e3ffc67180d309c202ec39087250e521eec3dc87a30e161e343bf87b5070612a42069012870701bc67184e1199e034c36984e719b619b466f863f04f10b662749098812701c4037800d012605467e68708812701cc2fe80711e8e122403780931fa6335c68680d31f32322a049c07300e217f403a800d0d261a1c36881511f3206141ac802d0952024c2738cbd1a2636bc19781658a8a28120a8c5fd00ea1224037805f19c6333c66586fb09c2034c68a8705002208e203acf4700de003402f84e9225e12a4016840d1f0633546678cd71996333401d80d300ea1c2c3dd874f092a405a038c06f0d0205440388feb05d63e643a5815100e23fac17586d1001a061407880730e1e421c02f8165193234ac01b808521ea02ec26790db0b4e368a0b2c15100e23fac17586d1001a061407880730e1e421c02f808702ca02ec26784db09ba3e6a0b2c06f0d023fac02f87210f761c2c16c862d02c90b6639087bb0e163272038c2d902a201cc037800d1f660e0c7cc807103561c247c08cb680e301cc0a882d91f660e0c3878f99190605447d9807305b20e0c7cc86930d0e0d642b8807109ba435a038cfab010e1b44006818501ca1c3c7cc805f01761c8439287bb0f721c2c39b8bdf0b3617e483f80708bf3021c02f80bb0e4a1ee43a987210f761d8c38b828900de1a041698f950c764144552823d0922001c0f3832f0122329414f8c5c8b37017c656859b1a0915c6368800d030a03947cc87270e710e0e037800d19c60bac6678cd919ae)) (q (ReplayFast.packedGroup 6 0x2c40f282751a321a3c34386d30cd2184c16c42758d1e1a1c36982748163003462b80b11b8509ee334861304f6369a13ac6690c2609d216ccdbf04f7195c20342758ae62f8c5f0863b17b908fe006815b18ad08e668080cf052205920f2cd510ae63564682868f0d0e407419941c78516236a0b2cd1d00c63e520a8cf81205502d603186d120520a0c1448f8e8127018c11c407380de1b5c368807305060a1c01381f3055a036c04980c909da1a3c34386d30cde09ca039c0730127031c32686d300de19ba039c073001a01d6623815b1ac501ce03786d700e601d46818387012613bc2d18151016a0a9412d8d0882a334146818d130dae1b5436882a909923194257828d11b1024e68183870126346203ac06f00e60cc403a40bb89a2412a05ac0df03a640da03ac0630bfa069c03a80b5070e07ac0498daf09a2037c0418d5101ae02ec39187bd0e821d7413a8289206e41f40c38c9f01d205ba05acd33016315cc0ad80b280eb1b5c36a86d10552132403a8387016a02c46a58daf051a15cc46d40b58dae0aa43688c6d18fa15cc46d903d04b602ce36b86930d0e1b4c1a883fb02e502c636884af11b2293c14685731aa101d66348d331a5e15cc1c240738bfa069c041800d185e312c6188c3500c6035c268838703d602ec39187bd0e821d7413a8289051a0a2c6108c2d00a641f406d8c23013e03a40c3816e80df0034349868700de01cc6698c291996443c0d9815d06b2328c66e832f0a722812039c0b100e60034623825d1ac501ce03781b70d261a1c05a835900ea01cc22d80b304d6432422d868f0d0e184c16c40b382a20e1c19680b282a3340c654832f02a102ce36889bf137618b488a407580de068c06386510c9a17bc03a8d0f00c60af40d98cb901da0cbc05981eb0eaa08fa059c6d11ff234aa03ac06f018e19343688ff900de06dc3498687016a0d64039845b00de031c061800d0daa01d40b281731e2631cc17583870166130c23c846e82cb031c32681c705c2444203ac6d5078e13240b2838701660bac197807482cb34bc6818c6918e612bc19789e081671b444df89bb092226da039c0730163003416a40738d0e01bc06390730d1e186c34980731a1e36a440f81b3016101ce03781b70d261a1c05a835900de031c83986d1016601cc1c18282816b06cc03740b186b209ea03ad10d02e501ce0398d3280df01d4006806e80eb02c436980b51b0a01d422d8f811f9e35f43338d830caa2f8a03ac07504d602d41c490bf19e200fc6858063016242146bd80831f661b4414381e51af2100c0b28cb301da069400d86f90f7a1c8c05d80d11af905960068c3d00ea1b4419f8286816b020c05886d100ea0a0c14490c9217e09ac34986870da6069c05a845b1f0205940a483591efe199c16c8da71a1e36a46cf84ff8caa101e2f98c1485b31b4c33386d509920f1c16c840705d60cbc5f18d130caa346a203c4ff145218ec51642d99a3a0cbc6db9121222a12bc4f04165801a311c0068c5709ba30bc0318164816b069c04180b11f6601d486486d50d261a3c34390030c3602d41ac84070b12132416c8d0f197236a440f8d9f18ee0cbc5038a2113ce034419584958a123c3216cc6d52192132485f86d105060a241438083034e0b64343868f0c3640ac0f2826b092a14fc2b8825d1a1115c636a84c9065e32f462e8cb7095e17fc5a5453fa19209ac27f857114e614fc68944ff89fe281a2b8c5ff1b2231d429fc4af13d513fe510849113cd12560418cc71b6e448487e8d9b01da1252203c6930d0e020c0d380b506b202c4347861b09fe343c65c8da9103e101a27fc6d100ea0a0c0588083034e1a1c05a869306b20e0e1c182eb0a7d0e0e343868f0c360e0c68e8d0d1a32346c2b985f1140d0e0e1c18a0713f636647f38d9a870715cc6e18d9914490b66801902b070502d634380b1200640ac3688075050e00ac01382830512432485f869305b20e0a058c6d100ea0a1c864800d0daa1a4c34384c9016a13bc27680b119be335c6698cd91852332c66d8c5f067e12bc1ac8ca3065e15144ef40b180ea02d427684ef0daa432426486d1050e09ac00680b1187a35ec6be83891b0235e419f84af0ae632cc2a28b28816b1b44143802719121932058c083016a01d4368828305120a1c86490bf205602c47cb8383067e13fc6878cb91b1a367c63b8da3057a0cbc07685418a8a034482744ff81621a1c34983592056020c86486d1050e07941418289217e0f1c07684ff0ae614fe16d817289ff36bc6ca8cfd18fa1256201803f095e0344048801b20621c6a1e3c6d50992445c65e8c5d070b12bc59b4383801a0594623433f8056009c349868705b309741a8814082cb00346178c4b185a308415e803f095e0344070d0c7012102d60708cd3016a1c22070ca75016b3e040584075801a01d405a90e101c2059416a86930d0e0d64368838705b2343c65c832f13850b661c3845b0d261a1c1ac86d105b20cfc1c18a630c5618b41978d1c8707116c16c85a705d50cfe275832d9e360bae2b99117065e346216cc3870da226ec4df85730c5a446c6e14165801a059416ac2eb1879059634380b50d1e186c07090e10d2601d41ac86d1070e05946878cb91b52207c19789bc82cb038405a90e10d261a1c03a8359070e0594343868f0c361b4416a8d1d0c5a) (q (ReplayFast.packedGroup 6 0x14ac0f1479b8d363cd401885cd04611cc614581e90e6118260418063057a069c7d346038c06182434d47978876130a3cac417082a1a6a3c7c3af063d1e2e7d78092817702ec74d43f98e3a11421fac3f907ea1b923c3c68907111e1617d831e8eff01a40df80c88ef700d425986ff0ef342ec047477387aa0f5c1d28768816b01a405a4753819a1d4a3b7c2bb17b51db61eb876986063d0a3b3c1c31e591d961ff845e8ebb1c7422a475789d63cfa3aac4b3011d1d4e01a86fe8e9f04d43a6cf3b0ae90a8e15186e48e97102c228438d85f20e323a0c54502711cfe28e810c8e73070c2cf4737881608fa398c2af0eca09da0cec19d013d1cae2998fb50a610f6e1c083db07a11ca6392871a8e4f415c8824725a0ae1bfa391c40b08a91c8685c86fe8e3b1044207869a8e331bfc7d885308e2f0bc418943578dce3c721a7c34f0d1a0d5a387d02d08c11c260318aa48e0f142c7aa431b80b20c6a382c0871b111c0e03287048e03035427d432b857a0caa37ec4db204d1bee04090bc8df3134c89246f78102452237ac2b720811b3e34e8f1e80ef017c03b416f810605ba11bc063046d0246040809084ef021413b4171810605c20bac08302e911860328460811b02040464499810e126222fc06508bd1196032846488c70194231423b80c608ea11ec063047904e60308138826b018409a413780c204da099c0610265125e04384968937021c24d408f8102023a366c4f5096915c63dc85708d971ee43cd46c98f721cc2340c7bb21a914fe3dd853e8c8f1eec3d7463f8f761e1a287c76f0a1d18ae3b787b68c531dbc3d645fd8ede1e922fcc76f0f2917de3b787788bdb1e8c3da45eb8f461eaa2f4c7b30f3915063de85408bcf1ef43b9459b8f7a1d32287c7970a1d006e383801a8b2f1c0c00d45758e02006a2b8c6fd0035150637c801a8a7f1bd400d453380c617da298c0ed00c23f7a297c3a11ebd14b62da8f488a571a7436744ff8d3a3c9223ac69d1e4d11ce34f85e886471a8c19143258d460c92238c06b1e0109260358248872f1b441cb446f8d4214b222ec06d08e105060348140880f1a7c2f643f78d3e17aa1e3c6a10a650e76350852e87331a8429543958d4214c2190c6a306410c9e3518326863f1a8c18f43898d3a1b221c2c69d0d990e0e34e86ca86b31b441ce433f8da20e62199c6d107290cc6036847281631224058432d8d663db2175c6a31e710b662098f3285af01ac779400d801a313a16ac00d188d09ee0068c3484eb003461e425d8dda19ba12dc3ad054908fe0368474838f06dc2d341738b6a3ca2070c6db0dc60fea05dce67065e38e2058cfc500dd01d63b7878a80e31eec39f406f838e358c03781c71ab901be03781b11f7e06447ee808702c61a4c3438f99038e0d4c34086d300e21b5c1fd80bb02e6124c24880751fd61e846588061035602c4127903d19de32446378043019e0382058c071038e34f203ac06f02c61a4c3438f99038e0d4c34086d300e21b5c1fd81b11fba1b5403a84c90161071e038806f1f3200340e38c471af6351c65c825504b617f40308d0f19ea0cbc0f382370eae1e8c38e81b11fba3efc63b81870102033c148803f0119071e0ad800d187a02ee04381b11f7e06440c38fdd1f32003461a8c2720b6308461182b300c206ac01e81c7011a1c643de87230176312a0e3c00d05120a347d58c3080e30034038825104a630e20a8c02d08ad01c60378f99001a1a4c34386d106b206c40c2802b04ea01c416a86d103620614015827501c63f740b186811f32071c03a8fbb047e1b542648150838f0fdc12e81c684eb1b44143423f8da20614072802502c61a047cc86d50192132426784ef09da1c240588d2b1972367c63b8da31b1a02142a040b1816205ca03ac075196108e60068c38838f05cc00686d5185e311c613832f092213244f5416581e200c20a8cd6302e618ac24889eb065e340c3168d1c816312444f54075865e3422037c00d00de01d4614825519a101d6037800d00ea01bc7f586d70da602c40a8838702ca095412782a51ac6071c3379077047235d453e8d6684731b446aa845d1ab2352c32a8a78838f0e1c3688d3d1ade15cc46d828b19dd05960a88387016201bc7f5800d02ca08e40e3824d1871071e0068c350dae1b4461682a5038d08e600690771e2505960068c35188e1b4c62b866d02c905460378feb001a30c412a8d22816301bc12980b0816b06cc06440b3805e115a058c00d04a230e203acc3d04aa3572039c13b01fd01be037800d1852056c668406f80de3574006815b187901be006807500e601bc36980b10cda17f40d380830d261a1c05a815109ba08e411f8351016609d48478d091ace124403180d70cb241b405d42759fda2aea11fc00d047e056c617423f80de01cc05886d30cda06dc0a882390d1e1a1c309901f04e9054611f8d74816b1b4c33681b70bfa069c04186d70d1e1a1c1ed83fb016a08e4309901f04f624ac68982d70ed21e8c3948151017509ee0db8275982a3e046cc42398da619b434786871a0a352c30984ff1aa907962ba867c82cb00343688c3118960e1c3169094816b0f6c0db800d18ae356468e8db701be096c26880d71a0208e40b28c7f05120a2c81b8d3903b202d42d140b180e601bc0588da91a8e343c34786870da609ea058c07300de) (ReplayFast.packedGroup 6 0x15ea7c8c5c50c6d3e3e08f83949f17156c2dd4f8986060d427c3c37f1e393e161bf83889f071acc6874f7f87420cca0cec0db03393df634b86169ef7034c3814f6d85fa0e841cb4703800e1c0a39cc4ef0e71015e02b812e9ebf188c3108bfe9eab109465645498a9e14142a44f458afa11ba5a2cc630bbe17045a24f41962218ec58b4f399e860a6c7a64f3592a62b4c084887696932e1c2128b48961f18743118b0e99632c1c6588b008df700d437d47a181b21e82799c69b0e3a3c9e2e980309e4b154c35f4f1f8dde19b278dc401095a125a78bc4e70b450dde1bb838883f701a41a6834703f61a6c20d80309e2707c4124480d8d4e1b02400c80d100215443fe480d8aa6153c4064f0185e219f26bdc5ff1af53bd62c183949de7064c0504eeb8ea2024a757c32918e93a1e75e8eaf0c5a3a1a772c1ad1dc7151409a4e9b835a04ca740c2cb07c939f60d58a329cf702140f585409cf31a541ca4e398b06111c39ecc47072917f614880908b2b16542fe873c9b8f09c477a45998e7a17f42cc4dc3841a0c6216ac2b7208502c605882d49b7f19d418a41ef83de07b433e4d9b8b9611ca6aac6a31b3518663778d548c2b186434486149b77004c2324db7806e1bfa614c583185136ce04e84cc9b3f141c28f4c95992a1bfa3d2c36b1b3d001e00c80070f49179e1788d12885b00ec37f842d0bce1c323dac7b5011d342e35a83671a1536be036806709090d8635a83611b311eae1ff87aa9b533fc4169480f86fe368c6d4806900da01ac75a8ea71c7a39b429e83850d66203c2fa8eba9b53031406185a49b4f369c73d8e790be239f26d3cda71dc617cc7724da78bea17fc7754da38ada1fea6cfc0c300d601a41a786b506aa342c18183d49b370ebc7874c2f985e0c7a6ccc06b00d20bec1aa4d9580da01ac6c8c5cb0c2d36363568c648e071c0c0494d8b8d2a1a641014d89850e0a046c2c3031b070e8c1cb4d81912615444514d7d83ce35ee15f80928e4b1c943c84d79818219426bbc4bd094310342504d75874a3c3a6b7c57302e9359e03081ad2145358e06d8193013d358620d869a8deb07e4140463d81f20502166c5ff010e18b40f5870901261bd43ac82cd0c5618f26aec4e90836128a637c39f18dd356624486309aab1b441cf86e49aa31a9c35f4d4f8de23d026a5c679062d351e2e085dc9a870d7c63b4d3f8bbe19c4360451b8cee146c2f04d3d8b963d4a69cc5bf0bb930d62398f5300b630d269bc0311dfa04542374d338c7617143184d31876202741544d2f886611140184d2b86e601fc0b04151803e0542694c055014d349e281867c9a4b3974733862d1ce1348e10f83269a431bac2b283829a3b1104241478b8f161bfa68dc07f04d1346610682929a271abc2e2867c9a1f0de46854d0d89ea16b2685c6eb071134162b583829a0712447404d01884a147a67ec4911de133e62c384c899eb089c2394cf3823e0682678c10119bd33be2ad839899db1aac3604ce985e20c52672c1010341338e32085ed21451236245848d1f8d33862e085de99bf154c5394cdd892218c266dc1010629336601a87b389b21eca37bc0350dfe42ec37b4cd78aa63bfa66ac55319a7141c2904cd19f6204ca667c271071507fe0ff82010d35333615e81af17b5332e0f38210999304841934cc78b5616620bec1bb072605f2662c0e3198706d40644cbd81c632e60db80c8996f0a6c65ac1f304fd32ce3118b0c9963188430f8b048af3141c2bc4cad8b821782654c4af095a37fa653c2cb07bd329606d8e048f47134c3d184628e6318b43984ca3806a3286257808e993f18341244c9d8c5a126264cc1a501da05ba39fc0450e7d325e07380ed1be132562a0870c82d301840b44c91834a05bc7e88134991f016c0184c8b83d20a3c8584c898ba2321635b869a990703043264c7f855e07a4145827698fb13842f8846098f706e407a8140988713946214c7785f60ebc1904c7583760e4c1e84c73872609fa25cc08b097131c61da826b066531be1e48303066531b62b5852a98d314142a6852098cb16fc33e4c638b7e177a1bdc37b08e9317e1bb8c5d823a0c8262bc21f063d314e09283710641313e2be86e4989715f41cc4c478d2a3d4a621c41308b930f637386e488b3083414b444f889e008c22c4c3980aa12f461ac40d08a130c67ad868908e530be34b83f6985b021c04089b9073930a622383948cd31bbc1738668984f154c3614c2388820f1a610c0e30b7606dc7974bdf8dda1b925ecc69508e63d4c02d840f08a12e7617d832296eb111c1fb4b298a9616ea55dc6230d812a962a7852094fb173c0184a798dba199a53ac07f090d29ce2908a678ce61b0a532c6710bb929660948394949f173c2e68030946b153c77f4a2187461b92503c6a90d85075e0eb81c9019127ee2af85ba93c3152c36149df82560c924dfc54b137b047c23749bb85960a524dcc41f096d26de2a786c29257089c18f48dd876a0f8246dc2f3071d23660438085103d20ee1b7832690731a94361481f8b8218da408c5070af51ef61c98f7c8f77018c3c1902f1f4a2f6c00880928f731b8c26147b7894a12a42068f228f6b41143be47b388061e922cfc4eb03622dd40eb859e8f5f01842a286fd1e7a04e23d6c0d30dfd1eae01d87a588c21e8e3c486fe8f430124050479d88ea)))) (q (q (ReplayFast.packedGroup 6 0x41562b18b16a0a709f47ffcb6901363bf42c183991ffe11ba828c6b51ed5026e2c1844901361332824c0c707ad410e274866a9fff103408a80309f7b402c5038ffe82cb0e64237840d02c93ece244881f1b1b2fbc5db8ef117ad2d76821803094f7007c0118a63a09205fa30dc40d0c3529662c1844914b1251e2b2846e9143154477f461b8aca0e620fdc26b091207ec53181d30c3622844288fbc914312245ae461b928e186c135848910a202741d885871141186e30d81d3225a3fa47a38fb28c3744b47a38be1206e214460e85071fd20ec42c390250d0e1a3c30d8a7b180e304c5e182f31b1940de5f08489206d40d6080909a928f21444a34fb397ee154c36186a70c2a304a531ca6303f5336e2a785531749298e53190351f6602741d8858704d61224450c8a10c6e19e4429816319b5411e33d857aa06b12245f0903503a62fda531c3b104fa298a821c41b1ea52da60148b68a04b1a7437486e4a02f15345da4cdb99b60682809c1631021401e16f82ac9fef24ec66b89909fa707140644fb384fa251c7cac3b114c70274690843714c62da606284a894c7161c21b844b0062262e0bd81110341251e13584891fed25163768666871f107c69041fb83f609ac244838f128a214440f900710a6059c538494584d6122442888a0917f14145cf48a1903e2f5a1c7c1fb071e228445d826b114e29ea450c1fb11420e3a453c16711b5228653188a116d2227e084909a90a73e5431b438f83f60e3c428c201050d18d620d90428403080480b438f84d612247d98635103e0e3c4a2898902ce214231ac9471316214c0b3881083f7227c809826b091207ec5c98b8f204a413456e41fb9fa6227c0fd901304d6122482388bf114e18d431b863b0cf241448268fdd10fd41467ee88b6954b154c57c48bf97c622fc2838109154a2f1a823c26b0912307431b88c10b7a19dc33c8109208d3f4e244889f202626b44d88fd312b6413621e8d3ca097042431b85bd0cee19e4823c3170a46081420f83f6a08710347a9501383f609ac244904320263ef2821c9ad114e2e3a810c4e90c99401e40f88b2a007207c31b88b10ce2309a5aecb7316d23bc45ae4fdf8c461b1225dcdbf0d8107ee44f8f4704d607ec27484bb1fbe3fd480390030912408458d50339de22f1a801d0031359401e21e8fd0a0071ba48194ff58b9640aa7efc6e90db609ac2449007099a02248218ff51fbe3ef440f9002a08726b45c7904b1175401e244841f200e3fd47de881f1166410c5eb5007935a2e3c20f9006a07716fc30e85dca00f2f8482188ba89771a741d186d11e8e1224372857f09763f44135903b200e207c58450438212141c291503b97c240de5fb90359de22f0a810cf410c6907ee44f90210db612a420684cd012a3d1c32684a9083610640168023053e0a74815802901921a74368837f04c20b5c0fd83030d6a0f3c1a950218952103420d889f0c9a1a741d186d11e8e09ac24486e50afe3d4c8159021135a40ce5fb88bb171e406c5e1502b8d661842803c56d08f9227e5b7889ea00b0b7c3364bf58aa22b3a5e6cef116c52dbe2748b6785be19aa5acc98f1de22612453cbe10a0e401244fc2df0952103420d8f53113e0a7c81a489f874612a481d9033005209ac24482ad0112025425f902b206e229c40f889f209a2dba44fc81f113e2d9c7788b58914f2e3c82188a7179a2fd48038ba8a087412c8235037a06e410a815c3a30da21bb43728cc3205541365e588a317da2e94803c507200d227e40f904b113e3bc4449504b8212063a823c8a11de2225a821c98b132a3bc44bf504181ae42a281ec505200d40ee373866ea06b12a42069034a06f207c4c489911de225f261ec69d187940d626686db0cdd40ce254802d206306c40bf502d8dde0b84337502b8d0a360a78fc4e91e3d40a62828aa4a04f154c29250258c6a18ec5c450238d523dda5acc81f16b1408640f8c0b180618ec31a501f83e60fda80ec6a91309406e0848c68a033042466f501783e611ca809cfff201640362a78a06a017207c606500782122a92802d005021222ea802cbc3154a3072801cfff18d204244594fff903e2eda7feceff10bd3fee0848ce89ff304242904ff7935a3fd640f89a29fdf08b41fb4fed887a12027f5c8bd02122e427f3c1b101913f961708f1e9fc7112c2664fe1840a0c627efc81f17dd3f7608483149fb73d4c2de86369fb3042418c4fd39a6626a27e8c223080d3f3e2a9887c9f9b154c5834fc5844611ca7e0c6770c6d3efe1bc82669f7b207c5c04fbb8a0a3c02574c5530a9a2ba27dcc1b103c53ede16f866e9f6725b440f89709f5f14847d5c67b06293ea63558942871f18dc33c85c1071e25127d3ceff12853e862a989b29f3f154c4ac42cd855e0b32666c61f1019331e0318ccc8f5f135466347a381aa1e8a2fec1ad0f5d15263548548807f00fc2fe4e7b80c639ea6b7c1a91add332e01c8cca9967187c659475581a21d52648c0ed19211dee068877a8dfb019437e4cef8afa33ba78dc4d11e353c5e0de8f169b6706f40bf4c5d875e3172690c5871b650df61be8d2082d706fc0b54c53874e314a62fc3af18bd3e7630e8c629f37070c1eb46cf8dd21b3a0c0c6d1030600b40c080c7095206ec0374f7f85fa3dfa6a1c11d1a853e6603f84809f2f17fc3814f958cee) (ReplayFast.packedGroup 6 0x2dbe0f081fb16de074c45d4b6f83f62dbc7a3901b0c6a12a427490c92079407e2e7901ea07b30745fb908b1825406e6039017935a249c60e901717ed07ee0fd81e12036409631a909f0951406e373869d09121d1c6ba90bb116535d63688d748e8f1b9c3b941fb8e8e07ec80d84e91289406e5b484a90f6e008c06d81d7013d1dce80d84a48e8f07ec3768747200a13a43db809d20c11d1e3769025094907ee0f0874703f618d425484e90cd21dca78fc16304d63d0a3b9c6350952406c36e8f4709d2129c86480c709123c7c4608be5182e171431b826b1022058c3b94f1f9e8e3c7c2a5855315fe10f423e4f1f89123e5436186710d4e1aac31b8f1f14493e568448bdc83f71d1c5b481fb094e00bc81e41fba0c20e8c7ca81fb013a086c1554855848a42923a3cb6f03c2122442a90c30e8e2304606892d20160e94106826b0e2e204451781630ed11d1e2838653070243347d1881f21e60aec08285771022138c0d4816f0e8e17b46668640a19b22cc5f783a50aa61b0c33886ab102218dc50f816304d61da2861cbd117ca2f5c48890178aa6404e1068efa90ab21544d1898f13660e9440f90ed1e3f09ac18191268ee71dcc7ac4b6f9e3e2dbc2524f1fa0c207ec33b4d318a9e2eb266ac58b176d19de16f8d3083c3078433b8635095213a485c89ad219a3072594c02f050119de0f08677135a04246038dc3124d19de0c38b6920c2129c017802d0836405c0c3906103c219da451c189096d19de5f08c07135a2d3c2838109084a148a0f0d11b030e228c8308b290dde07848908109091219a431c8fa30c62303433b85c50a42435460141e1830e0784377912119a907861cf857f03c218640638f1f0d0a0fbc7ac833302fe00ac1404cd58912042466a8ce91b86287c5eb9013215133564888cd512312ca62448b29225618d4254909f20361bb4861512b9652061c45190610da2122489790eb181a44c434e909f225544c62448d8ca25f1bb437390c397fa2f94813cef117912ca6451911b021243cc81384e9095218d48978b28a097036c04f5027a2360424451818720c243cc24490c30c6a12a406080c720361b6c36e86ed0212061c825826b0eda007c185809f1e8613340b1841f1022409c5e850c3a25e199a832c3031e8641940bf4b298212430c539857f165144be37690c29147129425384e9005e00b445182810cd213a40638187223d228e253802d094a13a4063911b030e0e8c7f2876d04d6228c33384890dce412c80548a3830e12942748fe5094e00b406383a30eda2514135848920961aec135881f030e228a0f0c4a900461edc0f0809ea25715fc25487b7225e1b9288dd11b225544b633f86830c2144ae244912b13463e8c31c912d0ccd44be011819ca25b1b9c4d9512b8c6a12a484f89b2a25315fc2dd5127a0263d0a892c5531335448631a901b0951446e244911b103e3e8c13586392241448e34686970c2144864c788110cce058c36e86ed1e860c0c876511f94f21db60bf876ca237268c31a84a920361bb45ac476d8eda0cfa88cc5451c110f2633d831686cf0c0c63783c90d6a0d9c37a8350a22f15b41bd511599d22872889c2e90cdd264e2a98992a22318e43354a7d880e11cc2258a7ca21f0c4c33c82ef0c6e18c41358639221b0ccc33583b51ef1442617383faa2071bbc0fe5085a10a1c5a43ac55310e9440634b8f4ca1ff1adc1aa50fd840a11ca56fc54f15bd43ee174866aa1ef08347ec50f58dce43a2879c319062a19ec33a85230bb61b02878c2e9019143b64cd85531f4d439e35b90e6a1d7122485d50e98d6a439e1b58388a1c7091484950e1841a0c4a86fc519062943762a789fea1b7014c05350d9811608347d182990c72435e161866aa1ab152c19650d3841a1c5a868c51d1959433e212881f096e0a3c7aa50cda03640643768bf69ac310646b050c99b361854125866aa18f08146cd50c3a0322fba85fc6db0ccd42f62748a78a1773e8c31c8666a1731b9c33350b5858619ba856c4e9019142a61cf830307920e5a852c6b71f1142861068f54a13f1b9c80d509d81160a5a84bc08b096d425602980a0a1230bc4801508f85be0a92845c55321131a9c3614a1599d22852843c6ed1f6d42161028406a0ef0b7c83b42a987460e6c1998163076a06341f1808905860aa2841c109115d41f63548aa2a07b00b420d9017a02e30d280dc4e90ccd405e6978f53080e106c1168030a00708141894fab80fe098a457cfab0a45228e457826b114641f480b8bec915f30145d8903d115d228e13588a321022fb480d8bb49147400c4515081821229ca83fc5051a0141f62a9854f1752207c5d2507b89d2194283bc22305491db60bf876ca0e70bc4838c5090cf941860fd83a320c206c40da833ea0db282c77f8be4a0d32a9c7788aa2a0cf153c448506586060f3c1994b5989122d644cd49379dfe24da830c3a303f64184832876d067d41960bf802d16de12a2830c3a30da21bbc17082a505523c7c25f82a309521a14016839b20bb0ccc82dc1bb02fd414e16f82a8a04b13a48024a218da228827ffcefd073211bc206811900613ef62068529006205ec0d04fb38d521aac5024b5d84fa2da404d8efd0b063ecc2238395022a2d727d9c5830da20e8c13e826b0912414c7d990251ffe152c7de4fb3a0a609ac7d95053a0a6)) (q (ReplayFast.packedGroup 6 0xe9433b4b298e8e40dc6728a2109122ca47c18bfb1a662fca594c58517fa285c35582f10d860c542a5810118462bfa510cc6f20162ca4253466d8cda1a54510500b888e407c6374ce589122fec6998f470b0a0e9433b8bf320423fd233bc69f0da21bcc37246198d6a0c0c1d283330dea186218bc5650ced0a5e18b8297011233927f2c51d0d893e262b684fe8cc30b2c3304f338b960fda78fc441162d352e2b28c1c99170a4418c4bed881a129a5eac6ab1451298e2a88bc294b3152c33b4a218b06111c1ca8b690d2e173c20d8b59095203c40638a5902fd284635486c093f7081414c474783c227ec3a3476da1a628423a3c165206d19de08f83c68cdb111c7a946378aa22b9230dc6510cd505960f081650e8e160c84f84a90832186a30cc36d1f1105960f089fb02ca26cc30c84a7081a10640f08f330c32129427486771fca0e8c253802d018e0594244876d04d6402c30c84a509d219dc7f280c7094e00b41d1876d081a106c20c81e109120fdc102829b0cda1b6c1ca81011a9618da33bc61903c219dc2538419081a3cca504c20d21ad19de30c8165094e18d42448c0d16aa24b486c88c08c33059430c8999131a122477889828c331864504809d03c2026c2c18b690cee3482504c619074a07840b28a0914c61a6428183a5091228845aecf1f103d298e34c850303c205942448c0d088e407c7a18163144315ec5f24a098b06298c5048c0d0b82288482d90d694430bc45174a0994420c245044a63874a160c2448303141230342e0881f04d624b47a1820d02c6435c8238be4942b1adc2e9869a94130e942c18447203e0e5426681971e8518660f0858302ca2f5430c8b5d14c6414c1ca84cd020202245f646198c3212247d1881f0c7209ac50485110a26447c2544a09991641942c18489072a04045049027142928266748a089917122440f826b1f4618e46459065883e32b482dc20d1259322e2c1839519161b74266866d1f1f014406e809e97ab05940f08bd516ba298c82983a30b060e540808c8b227e44525f6c18f11812f560f0861902ca12248908bd517da3bc45da416582ca1294274866902ca12942748b6702ca129c2068419005a00bc25281e1050244e4799c5851f1d33362e78f5299170c0c83280f11e8529662c18a5900621034266819707292d661408f4294430e9430c858316d2111c31a901f14421334254830301324292510c3a50b06111c31a901f099a12a47a1809902f63cda0b2c16503c244dc5ac416583c228840b24b719dfe287a510d0c30c331a842c1861882cb0594253840d0832129427481e1217e443a0b2cb7103c228840b28c8b0b062da47a3905b0892103425e843b1e6612a42748ccd21da2a1a82dd07d1e8e1b0c2a5847d1519322e1d2858316d21a842448fa3103e18e41358ccd20b62964887841f081a12f421d8f33195a12a4102820d018e322c15588eca0b70e9434c910c8cef3ccc13e867694f71aa45d1416583c2160c0b28b5d20a6443c531c6990a26298c82d839a82cb0594437467b8cf6435a0b2c489103e09ac7d1863903c2160c5b490eb0a9642ec1da8a7914c60cfc1998a7b061205925b8c1e1226e2dc289ac11f0e7936363538fbc96e307842448d8d0b06111c5b88fbd1fff1a9c3548bbc9f7b311c89a4f33874a3ef47ff4c8b8da200ac1848f3306661adc1eb4a218912061c51085c11916129425380c7005a45041d186378eda09ac31b51419916129c01684a5018e103420c802f03c20a048a051438a961afa8a0c1870eda1b8c8874c8b83c244dc0f08a2109123e8c31c8b6719153f6e1da833e991712247ed906909123e8c31c85c10c6e09ac2c184ab030e0e041f083e5076a0b0c5318c8b02c60cfc36e866c94c71a64288851314c60d62887c399072a152c6dfc1011b7d3f6e2448fa30c722aac48c820d14f2443a510c1e11442129425391411fb627ee2be89fa9fb7061c063802d07461db420684891b1a09ac2448fdaa28328840c384a7005e1294140802d227313a488fc0c7223d28860f086a10912160c89c8a210dda2d7489f8d8ca0a70e8c25e9052a27f0e8c83b513d899a41ac240513983c2061c89b84892242363289bc58313f544862c19121088e18d436e84cd09520304063901f013e007c3b650d7862e435c2f0513593c20e62899c10119d144c62e7821908e536fe6df86c2a25f2a4404588e0a2571a9c5a551278b9e086c23950ab85b21852645cfa3103e0aec0c6818b0202041c23783950a96107c2d98cad01a2083464590ab0121446e20f8cac90ab0da442a50ed84861852875cefb041a212a4fdc6ed13f5435e20f8101072940f62b18b1ca04b158c2374bb999d23bfc080854b08dd07860f08b8f207a40945dc50d58dce3e12866c69d0da20c0c35a869aa03f407c14050c3894a13a433450bba1ae0f7a81ec1e11772422c81e8b9496e33d1c2e590c91ea613a421b84a896b72d6c5b8503d83c23d1c31a84a909d243245c486a7207a10f456e508b8c6a129a5dcd08b0dda43ac5dc508b83c22db4244908aa14b031c24f803107ae0c2c199508b979a2de2830c66b0c2a094c242503d8d86152c23e8adc96b715445ad4bb983c22e025d0c2c307c92dbe35386a917711dce2838505174107ee2e08f01119907860fd8b6f03c21b9c34e88bb1aea1dca80dc4251591) (q (ReplayFast.packedGroup 6 0x3e7c3a287e50bce10dc0bc89690d2e19b423990910fa925a610083a510430f5c19945e795ba141c4ed85e716211e967cf816f104210f47a987a51b7d20863f2841f1f3e065c4b48b6d104236fc4c1496995ba367c35a896893071ad47a990cd083e140c4b4851e865b05bc0cb83a50da230f4373858713061acc1968d3d1b360e242b6805b0b961144205824d0c2d260e36883a502de30f42c3898d0cee065c87a898302c62e5c5ee8b6d14162e8c2e286af1f752e5e85b8b3321862d8a5b7c68d071126365b78676914305bc35988a092eb05bc35985cb032e0e9486688a10b4605ec4c685cb219a065c5ec48a18b963e7c4ba474591421d125b7c3a51306058c5f090b717852c9e5938b6d17122e4c5b2c4911a65299e1eb839693f70b2c32f4445888a0fda4f1c28f096d19de1d286771eb2266450b830320c9266687e87168b470c0c35a8b59005e168a4c1cf5920ca11cc17790029143030c1eb8bf48e8b0e9478b844b213d19de0b7819702c61d14375867717ee22840b189828e8b058c0cb874517ee260c450498d9a7a10cc28a49839676430c5e848a196ca2c84781850916ad1d160b783a50da2161c61e874517f63e7c2c38163155620a448c8bd1059636fc4088489114125d66ca8d3c92d3152c7b548a1899211cc04489fa904f24cc45089668fd3139c251416f82de1fa44c6819712d240344bc47e9832e05bc41389750fd2258c4cc85071356260c786482782de065c41389770aa6278c1818fa693c7065c3f4816f21d625da413c19712d640344bd41efa0ca3c5c184830b1a5d05be3f4816f03dd1d7e86f8d1283df07bc5f2473d8486185a0f7cc1d17fa2dbc5aa416f82de07ba2b8c1e90ae21d7c85841ef83de209c2a98a670aa6147c20f86c30cea1a9c5ee85cb0e79209e0cb8b6c83df065c5b2900d172d05be3f48bcd02de154c0f78eff104e28a42488ef11409209e2a98eff13d507be2a981ef0606141c6cf841f104e058c85b8f03178507be18185531b3e107c413816303dd209e1d28fda83df42dc599416f97ee3f044f185071e06020c0c383811656153c6488827142e0bc4355833906260c540f7804302dd2cae77f8a1693c7278c5958efe9f830c0c5fb850716763c0c0b183a520c92cae2a78b2a979b3f043a28197171e12445e64fc1832e2c9a3a2c19716f105be786867d1e0606a42e480e902dd15d624884b5096e16ac1478fc10aed05be0b787450ae943b677f89f8a1d70e948758d9f02c6107c7edcf591fb543ae4088965092226b2871cf591e9a2d64010802f08a20fda86cc1a101b6028a86bc81116aa124460e50c38a0e3c0a85fc021005e1142429c49110a542ee36186730a3d321634f85cb1909429611484069b7f173c2e68dbe859b3ab475c84dd0599365621b8d94a13f0e947ac8f5308e610dc0fa8dbe9b2b365485284729fc71aac35389f29f3f161c04c8fe29eb31a5c2e78b5897eb0e947ac4ae98d4e26a256fc9511f3e25323f7c7ef15d22fd456d47e983a21fa22d1c02b0a2a168a568c66d06651fbe5688adf15f9080610082808fd73cfc30a47e98fd6065c3f2843d074a427c06187ef07ae1fa47ac509f889610dc34f86d10cda36fc01585cf0a2a1a6c35c82191b351fae18187e5087a0e9484f80270fde2d643f4c1630fd242dc3f550a5843236fa84fc44b086e44c46df501f940e3bfc3e942cd9d6a3ae471d8ea51cd63a547428ead035a0b320f0c1e109851fd635586a714491f963f285cd1ea51f962c384c30b0e133404c8b69199a36fa0cbd01f089a110421c8447074a065c17e812b064a08746df87e50fea1fbc3f584911de21fa20cbd01f032e11044ad506d8b0a047c0e79039034141965ac82011e85416e4ac90538aa2253a823c98d0aa225e281bc5c50c7618ca4c1c58b130540ce3268610a04f263c2c58984a03f065c2c28f530d2a173c2e68395023204a409587cb00613c7e33683969b7f0e94336803102f62d62336c309061600c22d1c69f0da20c242e7869a832f065c2d1866d08822bcc78f8441088e107c2c283a50da22c7461e8dbf0b1614247868acc9b7f36fc2238b32862f161418b4f958b1616ba5b7c491204d19b62c291348b47168c336841f088e10e4220844d19ca2dba6dfc4910d9a2c6a672c55115d52dbe2c286bb074a36fc5b7901f10423e54672906ca03f124425b80890342058c36186730af52dbe5b790c71df529662c28a588cdb16143364b6fa2561b0a2d1cf1f1a7a2dbc2d145618ac20dea805c585023e158c1e34fbd8d6e09142e586129b1b152c1e345a38b0a3ef20cbc19708822bfa0cbcbf717a2168c2c283a50da236345fe8bad0a1230f45fd8197167612442bd8d3302c62fcc2e583f7040a3d3417783129feb1adc8714fdb9e9a0fda6c6c5851a7a36345f9473da0060fda0cbc58509960e9478b81970e793c5e7a99101080d3396181869f0da2172c35b869b1dfa091c611c6170c262ca62768f3e8cdb311c88745a3874a19b42738f170b46070c7ac466d861e19b233bc69f1ae919b65948f47206e1d1c24486770cda12942748c228cef1d1c81b8b290cee12246728ef117ca22845054ce58b0a19b42538419081a0e540808ce9140931be1358fda8cdb0e9433646779e8e122433b902118473fd45108d3317ba3bc45de4a21a0662f8a33bca210b0a) (ReplayFast.packedGroup 6 0x2d7614b817917f92c9e0bc8b2717ed2cde10685de964f05e452c8b2703dd1cf62e9873c964f2de45938918954f01fc1324a63942a00c252cc179032e266a4c6c435072923d65038bac82f305e44c68a6316b905e64c68b5d0aa2152c52c8b3702f216145538585074a239c805811f125641b423788f502c6140c7814aa78a96083418c8cad02022a9a468ceff11a12d7652c898d2026281c4854a59931a065c5ae8551118a25fc4c68b5d166e065c14b8b650aeb17042a8905b14b224ac20f895f0aea17825b2c98d16ba065c14b896696bb2cdc0cb8f9513092d4e77f88c2969f1bbc88449678aa23e844b34b47876a3fd247dc5510aa623ea59bc98d1453408c5d1416582ca1e5a49bd047126d25d610683190626040433c89750729263614b898d032e26cc0f78a2902c60a5c85b8bc8954f107c1e34a298b0a0e947a1892d04d611640448cf294430a5c4d9498d852e2f922f3c217044a00c21b0c6b7048a1744234861683c33bfc46b417983de0a5c1b0855302f2405c4c685071442367c2f3841f12ca161c0f08fdf136107860f084c30b1212242bb498d92222c9c4c747d59f4e3bfc59388d682f30d846a1855302f215e677f8a2882f3154c1d2817902c6263477f8a0b13d6367c40885870fa90d86482836112ee083477d84c58aa22d8a1b0cb6d06c2058c85b8b6286c30e941b041ef852e05bc60681d1052e24b414b81ef098a0c0c4d990d3145d131614b8c1d052e2cdc0f783a513662af45f2820d154e32b45aa841f0b0e2c745a381630af220442c484c503c2307a5a3c20d1e863d3413586f505260b0c7d54b37852e2e52593c20d155b370c8688efa9443154c77d8d9f0bb61b1249bd013126d19c633885de931b10947aa898d0a4926ee670865f051625a249fc26b0c7218ca450ceff127d0d9e1068cad0a3a0c6214bc367052e05bc5f74367852e2fdc14b88a106ce26ea450c297074a2284510830313df2f445d68b3b0a1212444f74a21852e26ee7b389ba91430a5c7b383a50b0e26ec18186d1187a2aac5e88919175a228428489ef96ba15ea4ddc919142e434c4cd48a193362fec10684c48ed3434c4f7429783a20a5a363c54d20fd0c5e2c38c3c852f05bc14b831717ae2d0c6038cfd176d0c5e14b87691ece228418b89bb0d8e26b460d820d0dce1c5c8748a288d8f12448678ef114422d8c4c286e7041a1c5c50286b50d8e2baa407c6e721cd0c5e34e83a512ca2ccc5a788f9041a42dc38b8cad02c627ac20f83030d6a0c5c4074aa78922433a4c6c101040a0c923b4c2971ece2634450876911f226ee4938cfd12151da61d282cb13762a9c4d68bc3041a42dc149871702c609ac3b48a28954f124477886cd219e107c18b8b6293772594599820d216e3bb438b816304d61da44f548a19ece2284488498d95222a8c5538cfd156d260e1ba8384898b12241658299011232b420f84c49143263c10687171141231e1bf8384852f231c0b7829702c62edc85b8bd692eb107c2f048c7852e058c463890b216e2442463cf67118e263c85b8984918f083438b88a1216e281435a836d070a15b457548a19416186635a836d070a0f8e2b68af2852f0a5c0b786d1074a161c61e8ab118163a0448f42979ece1b441d28587187a0f8c45083b50c320e5c19f82ef04d6231c1068296928f047c4a348c791ae242c48885090d623c042e0892691431b441d28587187a228418186b506da3d0c7a686f5039e0bb41aa814904bd22861f089cb154e2a8c4508ab687c70e944d8894b118e26141658975034202244dd8c6f07c525d6080811f18d225da4b4c5c10c6524ae21d900a84f301b413c491b92360b2c55648a18b820f76178850907b9203e3688b591e8600ac40748218f2a08fa407c02f0a2a07fa2f3c4251b3d168e2128d4682f33d340bc43619e9a0474192417999e20c920b7c1790d7607bc0b7420186ba0c820f7c2fd032f0dcc62e417982f230744508201135905e60bc8be5040222844c7417982f22ff410088a1133505e60bc819702de0bf45a3419782f2445c2d141798b4608040cb8587087a3e7c0bc816f09862da42f34179874a3c5c7a9840702f605e42e68dbf06c2409c40741978b46065c1d2882110862e5486b816303dd20861008197074a24ac41089769257080428388a112ca409c78648a1874a208617e88a08bcf0e9417e85e71b7e07bc7a9882108e522861ba892a904305ec8604677844e0fda2d1caff1042168c33b816f032e1f9c45048218b462bcc58e8553104122861d282fd20ca05ec2f38dbf1ea611cc21b8f109043367c361841f0d4e1f9669e8b108fab12243d2c41f09851d16397877c8cef065c56e8af3074a065c2d1816f05fa438c0b1867715990d8610e8f1106c20a041eb8f7e8cef430c58b45e7824e08bc19245a384023d9c4ad4201861e0744100432d80aa0682100c677131a0cb410085cb12ea22842d189991415168e2e585a30bce12443668ef1083e0fdc10287171409179e4cc89ea8b472d4c2488a2084030cb44c6867702de065c10085a3164e179c1d285070e8a2d2c51290c302c63d644cc47458f4a0bc43a247a59a261d165168b6513d519866978f528b47065c1d285a302c62e5c2f3cb3717c62f744888aa709ea18ec3304201931a0e943d2874502f2179c21e8f5304021a5c41045e7832e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e412580bb0b0a23fc61140bb861a34f40bb85290a4e02ec6cd824b0432081422684390b96308c34686b70f8a06540a680ff006102ee1868d9b04b2095c11c824b043234f40bb844d0872172c83282e70b0a1a7c3728665202e184c3f590ab00da1a9435b8f37150a04642a590d901ea1b0c1e980ba861b4194173830d14f2074c4c34a79880e3d4c1258257204d261e1869065050605dc5958a79130d2cae226843905ce03140638b5d07aa2cac21c844d1e6e0da409d89ee94f3194453c49ef869e092c23986970d120d4a4c3c44d08720a0c17482e706d20cc44c38b5d13de2cae2e782190482080a4f7c585089a10e434f8d3702ba08e484586e50cca2caa186c1770b0a44d40bb843913de08143e2821904520c342a58a84861b05dc21c833105d227bc11480a304ae092c12c906505060c34293908b1d610c3634f82e713de086412c82570472179435c824b20ca0f4c34d830d01ee422c5b480ba964f41b40188efd1eb927be23985cf04921a540bb8585023e11bc0af815d04c905de4f78b2720ca19bc34f8bd9199a42942038f530b9a30d43478cf30d121a5c1b4898702ee0444018417786d2261c36e86db21b21e6c09d817707aa0d4a61ac20504ba30d2593c9ef080e095c12582e71ea61a2434b9065164e27bc203820503a630d683c8c3494432fd45104cd98a9e2baa305c60b0d3527be0e989ee986b2c7477d8fa693df33643a589ef1fa633644f79065207230d410c828706d21fbc2b78e9511e530d633786d30d3e11cc34b868907f2013c1b4826893df336483282e920720a0c4f7474b9b36172c1228e5304521d2a4f7c9ef0452179412c824b04ae114461a840b0ade1fbc758ceb71d4a3a1470e8de71d5a39ac26c85f5019a0adc38149ef830e1a7c239868f0d2e1a241fc804f13dd33667a78bd920ca1a7c66c8cf307a63ac42f28219186a0c34037869b0d4a1fbc8394eb18d3e366c239868f0d2e1a242e783f9009e09241314cf38dde19ba66ccf4f20ca1a7c174903919e6081411485e50432096412b907908a230d4186823908161c7435c85ef0ade38747568ea51bce3ac40688cd899e7366c3f78cf29ca71adc30b49ef8ade0da43f78e1d13de3a141478e52a0f32b7c38b89d8a0e71b0c58e50658d3e416e52c81649e2319b478847c58f8a1c5c3e6504796d22c72821c51303093c4677e8f110061409e34b8689164d405e33290c89e2f3c5c55e4f1f806205ec78f5013822201ca808c28705553f7e0da8a6699130bec6444a8385de0c82540ca810a9e2a0a13dd01104f5296636883a514b13f6e21c851107293a567428e95051a38727e9cd790cd53f060e183969f770ebc0bd8117034118d631a904309513e7e5ca8d9f17c91d5602087549eff0bf41904f6b84e20a4a7b3c40d006128f6521855314793d6e07381348aeb02fc2ba4f59823a0582793c4eb08b92fd65fa892c9e2f29fc1db8a2e8c373cdc30d4f11950a04640bd814d01fd27664e689d10aa627626e1c6b716ba1a6a05dca2f183a2d545f28491017536fe77f89da9b2b14945ca4cf39622422458e4cf188162e5a648c7ef0d8531be1aa80f90d35306e1388a4c97eb30741388a7e97bf11cc34b831e979b045c0184bc191d2154c4724b9785fe0c040184b698fea1b0a5aec30516b9261e035898692eb19440638f37027625d25aec30700612d4e277866a96573f4c2ce84f0964f0d441aa81bf07a92aee59d849117a12a2e405854d10352a162c28efd006204642374a598b022f7a516c1a1038a0612510ca7f11b626ca504c09d19f127be6f386fb1c3926fe08e832693571a641a849a595162a042a98a84932b16140af846e839f073c7e9498780d2030c4bac3d5069d25c67ff86c092cf13ac242493794222d8a48acf4b1efd243e0e98164921b1b0c485c6ab1459242630f8623134923fe34589bc91a3102c19848bf8a0e22fa462c6a9166519c633886be9143179c18f4827884a2b2a3eac929041a26ba3b6cbc120fe2d323b4c07f0ad2121a2bcc1d902c9159e35986e90ace3d6a2bac0c10b4d05e62e08f0082df187431d89ba82cb05940b7817917dd0a5e77f89fe83f7107c241417982f205940b781efa0462eda0f0c10108dd05e60b78165052e30320b2c1e102ca0bf40bc8995122a0c0c3b6417982ca1a640f78585137e15d40bc41ef8faa15e40f781e102ca0c0c3b488fd119a2434355850703f51da61b387688fab07bc2e081e102ca0c0c17e82ef127225ac3559079130d15e60f7857583c205941818b2a83c3059434c85790b0a26fc0b281e10aea1f5418182ef0626083446847d58aea078414b89250af216140b2869912e915d60f0816505fa0a5c2ba89aa8af307840b2830305fa07bc2bc855312e227d486988fe8af3059418181ef03c215e22bac303114107862ba87d50b0a05e42e0816506060bbc34c8a0903c21544485457582ca0bf418181790aea23142a88b528aeb1f540bc816506060bf414b89370aea3e9a3eac7d502f2059418182ef21c223ec0f047d582f2059418182fd052e259c3ea882691ab152c77f4179852e05e42e08165060627bc46a89090d6241cc48749ef82f207bc2c285c102ca0bbc34c8a0882f3059417e8a2082cb05e45fb8b5d164e296418781790b0a0e942ce89ef175a1aa455d8bfb02ca2bfa5b2c5d11e4d) (ReplayFast.packedGroup 6 0x267a5dac69f0d46254c30f8954975b03540698d48826f039c09b41ed83ce07b41894acf83ce08ea4bfc679062525ee03b88738f122a2a2e1c5c30d3a1a8435187ef10e62b3a04ac09505591dc67e58770912712f422b47b581a22a2c25787b490331a7c34e86a313420424458481583563d6a2e1c69d112601fc4bd869f0d462eb44bf851d0aa63e8440a8819176a041408585e30bba08242e185410e1a01dc62a497f92f61a743508b611ae20da467689ec912701fc2a58893090d225e06a90ee9127074c2d4807f12f6315401b80770e2217a42aa841f12f61a7c4bf88931a8e225a4bfc69f0d4604244be8d4712fd3fc636f86d90b753f0e1b48d709f172b4c30f8ad49e5f081482c4bab96fa2e1630f8b8492f725ec34e8bc896af1b6433384ed090921ce4a7810903a621ca4bdc97b0d3e3f0c2a986a316ae188c66d897d03a604244494b57975626040e98109113125ee7e185530a961b7c36c897b03a607740e685bb1f163cba4bdc69f174a20a44bd861f16ae2e9a7e1c6a116c53f0636f86d918413e5e65e86669843308412e4b578db2199c32281ce90030114400497b8d421a8c448897b02122d5a7c5c6a10d461ff43e081090f8d38fe7378e3f065e3a7a7bfc36f169d265616189949a7f083469f4cbd89de32f27bdc1bd1f81376e02f806100ca376a7b4c02f004e00841d28ad09d7f3afc8834cf58b0a33d2051c04901453d762c283948f0b0d743c24e999d3217d473049ab8d1626aa790c4e11f2d28ee1388a3b09222902788c363048a0982775c583078d03b607681348aeb15d40644ebf9fe20b42739c40309b2118272ac6ab0d52273a229c01f08a517962f28ea488a700b422945f78bee1c7a726ce4d0bea39542ed8ebe9c9b39342ed8e7296f72f9c5bd855318013ae62728413047d35f62f98d7d0eb218a43124709802600643844eb5881a1fa2321c4e30c850ce60308063067139ee73d8eea8e9b0ce419a80610e993ac609283269d5b0d8c1a8835504ce0b943bf4da981a636a437f4ea789a213f2752c05b04613a5632286128f0f0dd41138e95063e1b743c384729d2b1a5c2394d0586e6341271ecb970062044c1904da39dfa34da6c4c3a1064935ee2be86ed1f1519c631186709a6f04942b1839c9a0b089c89885a108e60c8c2088059022600c263bc12b18ed0cd619a8339035604d2644c6a3191133d677e8398999b0e9c6664cf3a0ce22121adc35b1ee533361ad8784932b17044ca85de9917016c7b34c5785623dea61cc1b51f8530d60d685391eb52fde26f87649657134c29e876495171364201845e907303d46d943f3834a04d21f4c3f307d21b923a0c1ad0e8120061ff851d0855031640080c49017081413240c59086368c0348067018a0584400837f1085200640d9023105103160aa880b1036158441480c50aa2210c1be811f1e41031640d80c5018616945fb88009017206c080882918d2202a400c06d00d238f475a853d1d4d158634588010ac21e5c4148a8b107115862b08f2090031584790883910861a2c2a589bd100120e6595883910852fde03680691d4a151471d4b2b80da01ac35988370ff615b41bf8eb71d4a17d47354b27840a098a56bc0d707c917fe27081e70bfd26f62c289bc8ac320a42b0902310352a960b390b68f97161408f90248ac31f2c2b08a79102e20244148c69021207443e14a799b460dea2b0c8430ac21fea510c6b706ba36624dfc2f9076e0cd24cac969040a09ac1524987888234f2412c80110121534412497583fe3622100c3ad05f608024a3c3af137d1e5e2c28946819f160c3cb403f819e00fa47fc3a11efd0db635a86e906da3412246c08709191c3e03090088bff17fc3878d7a90a301347b447eb99160f923e2cb9718bd1e6e16f821f04d11d261118d9a8d1f0eb462b46359ea644c4697461b875a1b9226dc05908a1126e2af8f4487f3172c67a42cd954a2b5a03ac07501770ebc113837317bd01d605d807507620274111900680eb074c05d858700ea111c89a40758ff601d47a985cd0d2e1a5489880bb07f200c408887ef059a03fc09d8d3d208d125e5e18bf70b162f82166c5870326133203ac7ef00e9065609d835480eb02ec03a85e5086e29f408885cb0d2e1a540ca80ff0276411a0cac0bb00ea179421b8a7d0b961a2434b8165220603d4823836921660d4a03ac0bb07f244c421b803108e6059414282cd0dba039425581870c3615bc3f7859d032a18d47428eb51d5a391426d81a90ae605c43a48075092e126c201862d1d4a2ca475c463584ae19ba30dd0bd09510b3605d83f9226210dc018811108e6059414291030b0e15bc3f7859d0c3618d41b4813b01b20584198824f04b225d416646359b7e2c7230dc111187218d40d0825904ae03d40b043f98896429205dd1310d3e02ec1d8822305be41dc6cd840708e60ab434786970d12173402a83f90c36009478888508a4f172c06cc6b7048a308a051c0d901450c362e684391ea505de20384730b9a114205dc0bb226205dc36e866e82ef1a7c0bb858501761fec33786d304323bf418684071ea60e5434b868902321e6a186c1770ff6086421c8a85017605dc21c90650d3e161433786d30432152c293852921b2058c0ae899504ce09a403585e5164e1a943618a208433113485240bb82ee0c3469e8d9b0b96)) (q (ReplayFast.packedGroup 6 0xac16984ed09de13a47008e091c0605ac124832901ea37bc2a2874101f33cf454540f580560adc0b5824918b6316407a80f9069a0d246fe8975046905ae16984ed1c0213a4701840309de382415b80b901ca00b400f802518b631642f784610efa3f540b583810cda35bc1e280fd1be105ae16985ef09d2380c2778e0909da380415b80e50056018c1438df7057237f41ec816b065217f46f742d3856e0094015806301920cac1438df705a643f2195c025056e00b400f8c5b18b219b41958651078b1814305432b805a0e0415b80e500c603e407e8def095237c470186510bde183470083c50b4e382215bc0250056018c6fa82bf05620adc7068df91bee0cac140876b0c990cae6fa82b71bee00ac14382bf1c1a13a470184ed1c02100c2778e09056e37dc15e8dfd017203941c083931be235bc3a1902f21bd0b460d690eb1bdd0b062f982bf01261d64315912085373f5c3859106846b0ae46fb41b18bde183437c8e008347135c1608bda82eb02141458f9280c7381403184d5036e3822031ce050382018c0ba8df50346056c0d881b51b9237c46c38dfc8383035428a406380c614520dcc1f305360a02031c5ef05a238040d180c70372018c22e8c430816380c6ff808720e906e60ba8df5057a08d46fe81c12295018e2f7832b1c0e06e4001806286570b4470081a308ee37fc01d90f9010e1c62168c2d11c0a134c0ba8df502b606c40db81b51b9237c47048dfd01aa151419541c19f6244120dcc1751bea070470491050e16415c3998cc71bfa06fc0dd8def1be214e464b83f280c705d46fa806303463fcc0418df1037206ec64f41ff83fe0a1a0e0c1751bea068c0e081c31bde28cc6fe4c9f803237f238cceb91c0505d689c81750b27034c28ac15b1b9105d60ba82d1836637ba0bacdfb04aa164c6fe82b31b9244fc3899001036e382482b805f0e3209346f9914d00e21ccc28a8e0d036205d464b82d11dca0a2c70084711bed164e8a687330e32068c0df81bb1dc637bc64b8e010a2a04d470690cf193d05d60d181b3036206d48868def1be2325c6fe83bd076e04d404181750b262f6a771c1a3037e06ec0e18def192e3b8c704514d8e16450489fd139226f034c8824719956a37cc38c9138a21b06cc0d891368e3344346e480390652034c6fd83411bde1c6489f514b837e06ec89bd1371bdd452606a84d521f1451e2a284628a2b06d428a5141a21a372228ad10d0a2a020c89fc1b11be114566e48dfd058206c40db8df11c12138c89f80391be6092c28a80d31bf144fe0db8e0909c60b0403081a31fe6034c89cd1351bf144de2988df0a26b09446fd45158106068c28a90f8a25701b40645121857e133c320511581aa43e2867c1f91bee07c46f98027222a183416990cf1c01445601791151c02151429e911f9c12381c0b9c4ef02e54466306911589da08fa38ec1bf0281145601c90fc868f01ac1a3869b0e3a03e477e8514a21f134420084988c9713b432550c184a643046fc510d84aa37ea884c65b1d4d410632c9040a16337bc1a48dfc85a70b4c06f8dc885a7382c06580390dfe1c4c07190011bf20abc14582d30cb63812831d0630b493afe1f58f9a87b70abc1458ebf07b642c286bc1ad1bde052486b8dc8a2033f2c82f847105ae38042f78462a1fb37ec1268df2a1d7052c6fd50e789a613547008fc91c11323e38e8c8ea1c737ec1a08deea1bf118486cc5f51c15435e6fc80d700721bfc3858fcb0f46383427784e91c12380c54585450a6e37bc0a68e06a1a300e486650cf8ece4462866c0d50dfd056e0ad8dfaa183002470550bd85160b4a82fc33d1bf51e4e2f687928f17000c008878a9f9306dc7c047b1810e134468a478389563c523b1d1051b9100667e48dee801317c415a865909a6002423087830bda1902004c659056a17c426980090f621902004c0190012196415a80d70ec60b4c14485f120ae417c37f80931b9237d41278df305161bd46fb47638be20ad432c84d30ec6191c32047a39bf20ad406b8f211bea1e8c55ac24d1bf51e8e6fc8e0b0be2196426980d71be600e437f87a30e261c542f585f90c4e408c280439189a6381213fc391076209fa4cfc2df133d29de55a8a77076e2892538ca1f15620edc5384f139e2609a2857ca9b1556154c55e4e31925a23ee47d891890db2a644368109129138b62c384c298fb32a47164c01980238c42588e04980312cc2568e028e4b03543928ea687ff0ffc63e4b49969230020cdc19b215d1bde06686f6a15f0144097489380aa1a7c3508892a15701640974893881a224a753c4ad1d4d02ce34f86a1004202ca84fc0d50e4a1402845d0af09f924e600b845e919b24e4466820d141941e64fc8a57076e2a6a530ca61140a0edc5514f878dce3e1a839c5e70645419e2b5859ca007400c6cd5065848a099a677c07f19dd411e1af8b9ca04f0edc6675025848a0992677c5630882121a623c441188e33ba7bec55b1e89378e2b688c69bbf171431d82710c65374636e83889b9f373c6e5cddf1b960a2c6e84ddf851a0a3c6ef4ddd8d1a3df237ec2450c2e1a5c1a843c58dfa0f146b74dcf9b9e37741488de2a02f1b747db5009843e251a73cc583088e39e45ba4fef889a3fba7d0c5cf04362dd24cfc3ad043e0a9217bc2f702060c524cec6d90cdd2426484899d0c42) (q (ReplayFast.packedGroup 6 0x372402f8ff30066001401d80390e1e37fc6f9832901f100460308063010a020c6fb8df107260612007c003001e0fb46fd400f800643ac6f780630022003c0d281ad1be23824009870b1fae3e6c19483d50a6608f2009c00901960e42007c00f001100468758def0012032c0ad8dc9010a020c0578df71be23abc39d400f8196056c6e4805f00f1000e8758def0012032c0ad8dc91bfa06ac05b91390012032c0ad8dc921d637bc6fe81ab016e003c8758def1bfa06ac0ad8dc900be002406580030d021c2c0088dff002600cc01c8df301f307c400480bd02b6372403082490bde00c47b3840b1c061c147004013a1d637bc6fe81ab02b6372402f80090196000c7f9401182b6372401d80f8800737f48758def000600440098df301f21c2c7eb8237156a37d207cc0090196056c37f8dc880270b0c0ad820504c600240078ca5010a37dc16b85ef02b6372400980090196441c3858fcb0c8e06c470683eb1c15003e6fe80f9001e37d20bac5b501f9003e0ba800f00060ca48758def03560024065815b1b92334437f4175a1d637bc0d580090196056c6e4805f0d021c2c7028175112e37fa0bad0eb1bde06ac0ad8dc90012032c05e806118b631646fd833b068604cc6f9803921f104ce0f88c8e81f343ac6f78dfd03560024065815b1466372207ac0e3001100662a885531525002607c8e010012006427582d11c11006607c8e0100da0caa004c01901f2380403680f5001237d4158815b1b92164c02f806302662f6c0438e0309ca0322099c15b1b9204cc07a40199c0a08d470480f5001237d4158859302b6372487580191bfa03e4700806d09ae1d9c70640f99c0a03d40048df50562056c6e4859309a6436438140099c0a01ac07a82c302b637240318e0b019206a41a48e01001238340ba84ef09d209247048e0306520cc4871854501f22a2c00290cb0e2a43320d4c15b1b92382c07a859300c2018c0f58e010c1a13ac2728e0d1c12380c1228243028206a416941eb8bde056c6e480f50b26002470684e907e5070615790bc835306b46f7413980761c9207acdf91c160d3407a80630be617d470682791c0103d60ad8dc9035201a4035806d1bde04e46fa8e0101ea07043eb832f1bfa37ec12b8df303ce00e437f870b1f963f5c04980b91d7e451c70441c18352056c6e4806b1bea04e419481c11be6095c6fd40f582b637240d4806d00d637d403481391bba03d419486b706aa095c6f981c185362b3a07acdfb03520704036815b1b9238040348def1d7e382426f80f5228d07060ad8dc900d637d403481391bfa0af400c41a9869a0704706806301920afc0ad8dc9099e04e43818e0109d613947028e091c0619543d882c1035206bc0f58df11bfa37dc1c98cb703ce37ca0e0c15b1b92018c70280c9038213b42748e0107e7380c89d90cb0e2a0e460ad876282eb0b0c70684e91c0613bc7048403010e01940e084cf046607c40fc8df31bee0abc86b817521462f6c32d8761205e31fc22f84610c5e150c30043499bf2196c2c984ed09ca3834701834903e207e46f987311bed0d262728e0309d638242768e0d0b260184124833105a64502198c1ad035e42c2169c05f010e0ad4267904121f232a4019840b1e6d095689a84eb1bf208fc2058dff0076104c70187250cb6382a0b4c06100c614f46f78349028104ce2c98726803337bc0d5801881eb1e048658f3b0e2a3b940028076816f28cc6fa406180c238041c880611c0204cc6fa802501ea383405b8e09197a37e40ad8dc921b2315a07ac0611c0204cc6fa813901ea0b4a099c0b71c12009403181331c1a13bc2ba41339c0a04cc6e480611c0244d43d1413380c2430470040fd89ce3ca205bc13900c2380407290eb1bde02dc0d6854501ea207482740b7816e37d48758def035a0184700854501ea0ca489a8df91bf6164c12a824d1b9237cc01c86ff0e2a05a487c90cb0bde36ea05bc13921d637bc0d680611c02151407a90d90f761c242324061a1d637bc03080f518b6316409985ef066202dc6fa860d1c1a382c07e8df10106069409c90a30bda44d46fc83eb8cae190207ec0fb01fa05aa05bc15b1b9204cc2f780b7065243ac6f7832f07d637f46fd80ad034a37c41f68c751bee0b547eb849c87d743ac6f780b7065e37f419480631bf60fcc6fc83eb07ad0fce0ad8dc9066204cc2f780f50b261e2c68a4331a1ce3812195c063019104ce0168133047d08f61c98df682d303d416b8df7010a43e2099d0eb1bde03d407284cf09d613947048e031c0a06b404381c102d238140e090eb1bde018426784eb1c1206b407a84e51c06021c340870b005a14e41988e0708ee11ec6ff90ef1b9102de05b84eb1c1243ac6f784cf035a38140e080e501ea139470180870e1d02de05b8f3b0e22056c6e483f31bf2164c88240b7a1d637bc0318133015a02dc0d681a51c1237c407d80fd065637d411e8ca5225508f61f98df901ea00b40318c5b18b208fc2f78603047a38343ac86590bf2418a099d0eb1bde039409943f3804a018c528432b804a018c06490eb1bde00b462d8c59035a06947048df10b3e03ec195434da26a37d2195c16b047d08de197823685a7056c7908dc8856f0e046b7423589aa38120b5c6070c1e1a6a09cc1c11c0903d615b80f51c1a0ad489c40f981f204e207ac2b701ca) (ReplayFast.packedGroup 6 0x5ba139c20507f60b940e586110192002427885890bc616c456284f51609038634b868d01c2092c13940e1a02a03820b7c0091d6e154431b871d11ce2b8c0b78ae68e3b2c0c66788ea8cc30e9c1b88f730cc20f665a781cb07b119861b8868d03aa0814180805b0692107c34b83a71ee6198400486170496093c070871d02c119862f18b068053077c092837118a61a64014839d0a9634dc521852f14823e5451f4029824a075402d83710a5e314c34683010d261a6455d80290cc20dc4297843108722912014ca4306e214bc1d38c530d1a0df434c8abb00521f842cf8a4a805304940ea805b06e214bc62983010d1a1a4c34c8abb0cc210c40148551147d198635080310cc201a43ef856302c100a61b8852f024a0e9c0ea8f7318a6016c1a48205005210c44da86ab0ce21afc524861f169e291c0ed91230c8a330a521cabb06e214bc629869910520e9c521859f8b3e38f42188da295770bfc6294ab58b0a0f1a3ddc63b0f761972549cee11da618b47474a7b8db2199a531c56f0fde3ada36ac46f0daa05aa528cd9b08a928ce78282d28f2702140418e428c8324843c9864089c31384231464189ae0ad432c864094530e8c1994081810a02040438e14942b156c4efc57d078d263677e839492ff11a489144198e120e721afc35f083232224bac1b503c524a601e81891941248626b86590a01245e07183ef05d923d60db85ba8983130460748c596be2fe45e2854d172122ae37f8753006e000a446c3ad1a45128e27484a290a3035c884483b8a7203b23ebc58b15d51eee25686308f6326142a789768f473b9c32b8e968f37305c60f861d18191e2e49089290c3a24723b2c1b302811326376857f0cde132406e87608e4b1c948938d2e815f1a6428885130bce02ba3b1c68d0d2e184a3b0c4c9223a130a3aec6e30dba15a4610475b89d212823acc55f206a3d123a5c55b14e91d0e2b180b8830b1b8c0c247419156154c44647258e4a3d4a39dc02d004604ba38cc01d004a019c38c473194f61b02392ca4f045a101a38cc12f02c10e3610a822100610e2e7a790aa857b0af415c8e5c83ff1a3434286930d3207fa16ac38d071603b47da82d481f703ec0c1470f8d6228ba384c115024600c211bc2bd046d1c16256910e8abb15f42ae459f8ac6167a381c4d30ec9192e306864a8ddf160c4c645e586e640220fbc1f70bc919b629b8bf685a30644168466180ce2142323c3a51e3d18d61838c6e8c5f0c1450a4415881610541ca45958b2a3d6a315c2d90991186e78982668c1f036c60743f181b63bca076c1a501d906660de80f1033205fa1f3c3e707e21b92305c1af19c5181e322846b2191181621e84c28c071bb489446018a9e3d422fec61f161517de24387370909177e2b68f868b4f13ac7b0459f8246110c1ce4593848e080a2aec55d08dd15d621883988a870b6426145338b962dd228ac56b06fe14aa26ec69f0dc90ea63a58d3c847b1a8411e40f987521bbc07c44b1982e307c31d8c1c86bf0d7c71e81211ee511c60458298854f0ab415383a3050d119621e8f5288c33e5c337445d8b060e62224c1bb07ad111618f868d07050fce27a86628083010421585f7011d0fb64bf85de87d72c741edcce515fd0e463118b1c86b71994372434d8d2e0c1c1828660869710f4203434980da33c2007c4dd001d0d16015802f217e29f422a434380b21d72198c4b309623b3a197c0db01490cae1db8a8c864b0dcc2be812508de1a64288851320e50b8617d8c8914c50b4e078817e85a303c481842bf80a20282158c2b1057e15945e442c196de0c8215fc2b10b060afc2b28b54857f0afc158857d0582159467e8be4858315945fe42bf9a960ac682a858305620afc46289e0857f12442be858314522aea158c57d0a9623d42b18af31de22baa14dc02f050909fe1b9894684ab1bb4783423d8dda313a0bec12702f908d611090068457144406c41f98c6a44c45278d2f214907c61d68b97064907ae2248ef483ab0e9c41d41c18b9611120d8c2fb06be048419141a9875a087c3c24185a21613320bec22b000905ce494891709ea23da0b4c06b2159056e2738cb88027004c70d8e1105163862099c58b178d03e617083fa81eb1a8c30d40b988763baa05bc3730f3502be1d789de80f31b2408640638a9e41fa030c6db098500ee34b868906a100ce26a81af0d01004e0098e7f051e3942009c291051a393a008c3a706b5003e2008c9c801332c46598b0f1631000e001800901c637e41598dfd055e37dc15a8e0d056237d405c90eb1bde003c70080130e1644040b48545223d003e00182b31bfa0abc6fb82b51c1a0ac46fa905f08e1000e004800321ce3292002c2fd1b11000e00280130e2640043858fcb21d637bc0d68e09034a37c4001800f1bea03d46fc800900c232940088345069600cc700803b1be6018c6fb81f902fa31cc13f82ac80c7002406581c10ca619646418e0c8077002465290eb1bde02f40ad8dc900c2316c62c81331bfe2cac70387a302e63832019c009194a43ac6f781ad1c1206946f8815b1b92316c62c82550b3e05aa008c009000a004c385875b21d637bc0d28df10006003c6fa80f51bf2032c0ad8dc900c2018c0198df7002243f2019c17d03aa31d2008c1e907b50016001800f1bea004407a8df921d637bc00480cb02b6)))) (q (q (ReplayFast.packedGroup 6 0x1adc1b48245032a01fc132838d0bce28d434b81f71d5a11ac2404981932e408c4c04a438a122f3a520c07f06d2065413287e300621e54241411b823600c21c8cc0b0c42300c1c881df03dd0e4635d8a4107210b8635b824506d206543518a2105c129060f78361048a1adc1b4807f032a4194132838d03ba0bb20cac307032907be0f78bee946b091451a4a3f8aa22eca4e2c2fb002227140778354946b1adc3098a351ca528f67d68e530f2a036251ac46b0c9928c609e80c8945b090410b8264944308940d849c58bce33324dac41f09ea12e24cac2fd06de1a3a475cb1d1143276c45088eb16122654139895b205a434c47949958d56077c648498d874e3dfa475c32b07c22a3243ac87510e123a63f78efe815f02bc23748a1963a20b61c8882c907f336456e439196120e4458d432b907e0cac4e248439f661b0a195c83f065628c241fca4d076e276a41bc95521a623b241ac9512046253a419caf720462b8a192c55f064920be20f81011b1909ce0928272905b3954360482b8b66196c1f24829824a411a16ec2dd0191209e06a87b2904b161423785131459206e20f8ab4902f162c2d8480ba0462b9a034c06915ed20261218d8a838b05840e2814083370ec40cd422b8d2a08aa3fecaf51e6a337a3fdc2e501911fe606e80a4803b00744c647f7803a3cb23f9c01d1fcd0d7e00e835e8833007420c40af803a02ba1c6c01d07191c2600e87088e4b0074392475d803a1d72230c01d08c11fc600e90f0864b0074192434d803a0d320f8c01d03e1056e00e815a868b00741a247e7803a2d92170c01d05c11f8e00e8c8e8fc300746e147df803a293a3ecc01d19e91f4e00e8ad08f9b00747e047c9803a34123e2c01d0f891f1e00e8e3c8f87007465e41f9803a07e2323c01d0c8d073e00e81ce8f8300747b347bf803a2a123b5c01d172d1d9e00e8b5c8bcf00742f3471d803a29f238cc01d1a5d19c600e8cc28cc30074662465f803a1daa2c8c01d21c9075e00e81d68b1f00743b340c9803a0322018c01d0061162600e8efc8ac30bf41b9868e8a5f1c5c1028ba10b21031624880c51a8d12d68118ae488bb23a481188e686fb408c55f4337947a292a16acfcd15e908fe0b1826b11b508c610683ec83370274155412f932a197a085ca650d81038617c83b70d5626fc80682d5066d03167d18655096902f6212903a80db1b1c575406b95b6209c5834069961a1b3456340678226017600e88a0805310d422e40278d6e08fa012c01d024e2f3200ec05d14f201741bc806b00ce099400e82270a5e031200ec0250e320174173883f05b60de4035806704ca0814036801d004e20bc11883a70052152c3fc810b0b1e2024282852102023e741908ddd106900a60128daf0ff1009602e819b004a0dc4014852f105236bc3308670804b009438c805d00d6019c00e802705b60de41188264804b066c38c80bd00ba01b40358069004a0074173837901c214bc1f781d1025e15841a785891b221fdc3e687f30c4238fa05ec05d00d6019c1b880bc83371c6438e805d06e2152c035806704ca066c510837d13c1066e0cd8d51106d066e113805d05ce1f043df819b0f83187c31188328ce31c6402e806b00ce0b9c13287f7040a089c33887f08f7f0174173822710591c763fd856901891c6602e806b00ce3efa330c5530fcd047634c8f4480bb01741b4811d0ff5162603680670ac634720cdc621105504760cd811d0b12198440486ab13c236ba330c5631b5d16461d8809d0559066e02e83730336074c062458f8ada205a0cdc11d03361f0402e83731ff61f1a0cdc19b146a0472056c0ad0dfd066e08e85890f8601741b98ffb0f9104760cd811c8b130dfc02e411d8fa620a402e837f20461f62085c563024a0382061c11d11fd02f6113826480bb0174085852f105202f481187fc817b1fec06180bd0ac6038408f81e28a5f1fec0cdc5691b5d042e297884280bb14bc421805d10521fec2b480e1020240a440d405d8e3a154c02e810b1b321a94613410b940e1f1a02ec7fb00d2019c187819b02021c642b081610a96017480f806b00d2019c1aa82ef0f7d01763f1806900d619843f1852f0ff6066c38c806700d2040441481610a9616bc40b85890b22163c085805d0fb11efe405831280bb1efc02e83e107ca0ef48a2471d86fa309a38cc1010ad203822c4c06d00d2019c6ec85451bc9066e18785170ff614bc38e819b19be20a4034858883371f8c29787fb0e3a0c3c28b806900ce009440b81610e32066c0c381d3104a379c70e87eb0df51c762a58a73102e15a463488288cc323741a7459f82560ebc7ae8699064116260e987188a5f1fec29780c3017a01a4033856d1eb21e72297c6cf01890fee2be85ba865b0164196437d8d521aac3e942738052158c13983fb06fa13c658d862316110fee1bc83a71ee614bc1ec427384e60df60148565207909ce1bc80290ac60e9c7b98e55228600a20b7c4b11dc100a6092837100520386033806902c100a609281d518a61a641ce805b069211bc2c186db06e214bc180849b00521a341be83a71576167c01884390cc207f4070888d083e081434b868d02de0fec125861715ea00242f1416f85de0ed457c8ccf11d103861b883a703aa3dcc34683010db6016c1a481fd1916107c34b82ef111a038413983b50c22) (ReplayFast.packedGroup 6 0x76606c8607066e0fac17886691fba21d40ec887b0c420ea45898847151121ee58588ed108e2a1a43ac8790c4221ea303c6bd001a1aec450807515ba14663038205080e11cc20f85bd115e1464188867c87d729243108a46866f00344ea862113ad0b3606c800d0d76149c5e08adf13b20cdc16683eb108e07444d2484785e2409a1f5c2710d762b7c00689d905e221d41e38ccf1fba18842e283b715b218cc1f589a48cd32b543108ad887d718e433440d981b21d241f5446593a2408c4e743eb801a119406c89db0d561aec41688a107461b4411e83eb0d8520fe57d8eff0aa22b9a06cc83f1b36089c232883f1b36081446480d9108d232600689da908f1c5c41a483f907e11941928b09001a211c4ed488f8c8a19aa41fc00d0d7622842328527107e2c247b1884791e6434c4ad483f801a3bba3f2d02314051efe006890c8e3b089c75846f199aa2f5a06ccd3d089a0c3489880d8898b3bec10284c48c6f42446cd46079fb21c5c42b4527801a36fa1e4c10907923fe2262c4c51e65132628f85250a0a042449a44c5883e42ea1e5c3cb1229119641f8439801a210a1b3cb09162e0d9c47944199dfe286a1e6c3ab21a623947fd8846875724bc42b89d3139a43dc46443a98c4223ba1ccc0c105d90d3680b9076867b09a419e82628303255c3108954809b101c1a68398801b06040268cef001a18840c0804d075210e42938b108753013400686210fc900360c0804d19de00321a6c5110a260442117c07f0ac6121a006c00d163506061a681810c4208bc5c4434d830218841178fff136e2ef2117c00d009a3ef435b8245211a364209fc581027d06060068b93001a40345e3413f8de20eaa088d131045200c206cc589016101f67a3847c803f3dcc371801c801b0134006801f04ba0d3439b82e903f21adc6cd8607048a095c03e80c881631c2424d401f809a003400f830d043244c42c485271ffe1c244f08f4480fb04fc1aa401f801a1bb4337804d001a007c03e82c30c6e0f94540407d8dda07f200fc6b71a7a172c12283a9086e308a006c0b1009a003400f81f900fe0da409d811100fa0582058c00d009a07e409d83692206007c06c822e80fb152c31b401f801a01340fc801f226201f41a6869f1a7a1adc6cd8607048a06042508d9108ee02c452043658882402a06ecc0f01ba3f4a1a5cd9f1ea225e4840888e845f08bc335424f86ca0f3409e834e81631b4c058866e830311e41278d9081ff13145bc401980322a742a78a9480fb07e423285cd0d120d2c03f83691fda065412591190cd5003602691310d7601d41b4910303020c3410c85890e121d9c018813b01fe01f42a5800c80fb058403e8fb8801b003431b41818d7606021e3caf710f22b5480c8954845f35e42648650836308bc0d84347861a3d4c34a85cf08310cee21b8f528637101c21b871c81b303644f74181801a1fbc31b40d985d225d2039c30d088e38e47a985cf0e11003635d804d00ea34f46cd80d900b6172c35b800d061a308c3b38247078e00c42c48709030201ca006c05b0b961adc34f90bf08a22f642b787ef08163644127800d190a0c6c1a3833b02c1036606c804c8dfb0304264c0c703c5036669e85cb086e03620fbc9450f7e1322026ca310dfa01340fb8737161128c60fb804d0dfa187c39b8b10912b34a405184868e6f1bb42b48f6114ea1cdc27686668fcf251483d84c883c31a9c844867d062a152c28181e08fc33ae489e47bf8c7235623bfcb3d17fd1cae80688948dfb1cac5f7872b0dfa1a9c7bb8bb68ec710c43df472b8c3e1bf60268bbd20462fca31bcfff0d8518462b18f608a9318dc57c44f19166247c0458b4288e3191430843c78d4216243f0404b8886121c02583c688b7116c2a4441582be05341aa42b1879e0322115c3510efe0d52096d099133a0f1208dc12d0235053e2e986950ba21c2423741238dda42d41ef407b8dda1184301404d83ee01ec158804d045501ee0fb804d05622a340a781f7009a01ec158854b107e0da412286b7032a048a0a7c2b103ee013403d82450d6e0da437e83b50e5628c42af814f06aa1d8c3228add14e604240eb887e856307dc02682b100f50e46322846b0c290ac61b485690dfa01fc7b0906508d61982026c36305ce4194788804d048a1adc0ca81cb00fa1f9a115c22b12b501ee03d8a8d03ee1bf41b48391048a01fc832826505860b7c10284f115362aac43788e108e22a44067848920d101ee0fb86bb146a0fac51a86fd076a0da435d86b7048a1cac518856f02b2053c03d83551bba1d9c1588414946b1bf41da836900fe28c23f8c9852046266a1c8c2450d6e07dc1b481950dfa0e441e682e720ca01f403d87e781921f9c74a439187221aec28b856f0fde07dc37e872b15191bf61b482450d6e424c37e834f0ec613b409e80c90fe201f4832422b86d2091435b819504551cae1b48d69048a39ac6b586b7032a0ca41da8a3100fa01ec3f380d91ca611b43ca877f060607fc8598e3b1d0a1cac7224391872207da518cf7920c90e461b4807f20ca0b7c174839112ea13c60b28c3887230da412286b70dfa0d3c2358a3083ef0e4431181f70c3e3052115c6a305f6288484983550fce04f451e41238456126c62581230fce03642058e5283ef13c435b824506c20da403f819520ca09941c68f1906c2)) (q (ReplayFast.packedGroup 6 0x1dac19041d985920b12091c1d100c503de4f58d0113f101ee031801b00f601fc0cb827f05fe0c041128031010310bc234848080f7006c826806302ca003403d86bb1dfe38c43d880ff21a6336a03dc9431386076482c406380c60fe4040807b00c60034437884b10ce22ec6e381f710d501ee07b808100c6003403d81f7024600341929079201a298203dc08100c600340fb8081003603dc2d485ef050608642a5807b112a28e455888e1156e44bc2e08271052a385c31980d70c81086600d80f7050602040318a3911c22adc13883730ad23a1207bc08100c6003407b81f786e6076a07bc21903ee0204031801b001a0f9416180f6843307dc04085ef0ca6003410c8eff05ab0f84164c3b720f2154c5364219801a0f9410c83e1058b41e42a98a1684331b0c33a8bd50fba287c3ed88d71386285c16282c904e2333c2d7896909c6182a0fbc08100c6006c006801903ee03de1b980f683ef0064174812d86e607da00cc9cb0d56006436140f780fe346c092856303ee099c10b822502c219ac05f80c10b12050407b812c83ef01fc092856302c206cc0f141db85fa0e8417581db08923d320edc2fd07420bac7a583328103018c4c681b505ce076c44780c880c7003400d8063130e02044a181c78d561ec4361408180c6366c102800d01021c5c43340818036018c6cd8205130e1c5c102800d1fb227e2031c01b00c602043f886ed08c235ea040c081043222cc869884a81030864031808103ee0bc42f7865300360b5431287a90f4e3bfc18a87330a96040408181070626071c1868207123d071e3768d7b0afa23d47be81c71f021a2c34a8470861b0bc418986ab06722fbc603883116862f5c811854109220cd42e48d7d0c610b5686988f904df434c17886ab1dfe0c542a581010206041c18982090bb219f42818f45185a238448c89271222408c1f084910a161d341de8e7b103d07de00d82e704320bc40fb83128433003450f800d11ae003400d8063041a0c6418981010cf2178420f8a15142e408c50240d9941a408c4ff406380c625dc031800d01b2216c44390d3109103660318b8100c602042f7801b001a036410c90d31209086617b88cb13ba271c4fa87d10f9e0834045845905323bec16282c9195a09ac13782c30a96109c2108895192a39ec03f8dcd1ba609346e740d980c6006c17381f70e2e03620fbc20503c30de468d406383c20204006806303ee3bfc2a7897c83ef07dc04081e1135a3d544b241f783c21ec44d185db2175018e498893b00c624d20f0c1e1010200340fb871703c2212c10688b283ef216442f8863214221120f0cffb02120034840854f21e627fa0ecc8d7041a287a040c01b0102160c21d80cf099a41ac0c0cf470901020604080d91dfe152c03d80fe81b300344fc40818102107c0c090bb0a96153c2a9807b1121020604080d8830303647fd8081083e18044c240818036020483588d5090d036600680d90302213442f8863155a21120c0c0d9001a060420f81d9135a32b449d41d9801a42042a5854f0aa601ec4fe418180360034040906b090e152c8408a071269036600680d9119e230c42285db2105036600680d9109a083442f40d9801a03642ed8a1e81b3420c4d6893b0b8207dc4668553099102062638f471f3101f621d807d019d006e00d806906cd01ce36186a90d562802034c22708e61a5c3e4401b81b2006c0c081d9001a1aec41680730446101c223841f1f8a1a5419b80690c42202c16a8afa80d32c2c5638bb90afa01a42488aee80e7076400d808101b206042c28337001a1aec039882c81030764040857d01b2006c0c08337068e18841a58b128103036400d83371066188441f401b8036076406c89550c3e254c10c91310b120c3405888350037076406c86bb0036161403a808106fa0bc458885c503c10df600689d30c3e27521a5c2f11a26140c5dc401b83b2036400d834b06cf03641b38b10810303642fe8b0280370ea40ec801b0afa0eac039cbb90d2a266200dc01b096a2be200dc07307560bc40ec83a9061a0d1c35385171dfe0c54689854b020203ac28183390e2e0e741028043094e107c69484730b9e0a04040837d08ba081c00d89e31f21006e248848f15da006c811850e86fb0df456143ab83b20ea4186821922621624058800d08c901ce03983a9868e0d9e30f8b08868f076406c800d161623b443c83ab06ce2b1c1d4854b15de0d1c248841f212d0ea606c800d1dfe27521b3c00d01b201cc1d5434b8696037616f90171fa2088c06e82ac8697111c7e842d58afa2ee2039c07303b3076416a862116350b5606c8b1083b3076406c86bb06960d9c16a8ad50c3e01d45694367801a1aec03a88a114b20b7c4ce42d58d7601d406c800d0d761fd41b3861f13a60b5477f4367984e2bda1a5c1d9001a1aec1a589cd1f6e1bb4474434b83b2421c0ec80d90d760f1c30f87fd1fa2107c3f7834a83b303640ec83a902ca0d9c5da8a5903010d9e1f580d906ce19a42a78ae30c422b9a1b3c1d9075205942c083a50da2036437684dd1f16076436883a902ca16041d286ed09ba0d9c1f543ab93aa20dc58043a987d60ea41f586bd001a2b7428c83ab079a3fec43b43eb81b20fac844895487d7076448780d9001a42244ea8ad51ff621e2166ceff14450766166852703b20ea64a6854f129d) (q (ReplayFast.packedGroup 6 0x4041888d271ef9029e05380d90c422e24310809300361da439580eb883e420a06cc00d000a242c05380d901d63fec45c88b505e21d7c36140eb800a2e4a06cc01b01261da420f800d000a27dc8418864814f07042a580eb02461d2400d904d01b2029c049800d040e18dc1d4420780361da420f8f6100fe41343a485ef210618dc002800d0f9e1f444fa89dd1196022c84b84b9091e195432d84f905320a5417b820b040e09b473d8c951b9a192c6ea41c18036024c0068769083e070477f82348383048c00685ef072103ae0918749003641342eb85ef0126001400686250f521da420f80eb1112403444c40eb85ee420c4fb88051716201c591890119d21c5c84b8107040e123c2a040d984520702052ceff0301024e00d809319de029404980eb0c46006c4c8822f12fa10ec2a889611a1a162c4c440a58126006c677800d0036024c075862301b203ac31180a51b0202942a5800d003603ac311821904dd09fe2a8854b14ea0edc4da8b2c84df283459c8be919d22f2c53a8491174a107c28484b7031215ea10cc0a50a9615440758623003629d45d88b2d083e0796366849117310296006801b012603ac3118ffd04de079416d82e5014a3bfc50688cf13ca022c27a85631c49079631180050036003477f8a0d13ca13d42b1861100fe0de43d1864b04cd024e0758621001a024c0f2893d0d56086436141e581d6024c311801b001a09fc82681e484ff024c11083ab012603ac00d82cd067107967fb896c812703ac311862100361aec049827f03ca1aac361854b16f610f453a427f8126006c826827e812703ac310800d04fe024c18686ab05e21b0c5ad85531fba2292186c9f310c207dc1a3409384fe03ac310801b0e9207941788eff0a962254166830d16e61ffc4428803164223f4045871719d20814021820702063ccc20f807f212e12e4247865b09f2165c14a8c951f4a09b46e98dcb012609446e6430d9fba33ca166c7490aa2154c2a588fb11062c7c4da8a74846b216c7a8885c83cb03ac13f8621069503fe07f8efe81d7006c075823508820b3400281e500350b36186801b01d608d4220833705990c360758235003611047998205000a00341868efa83cb3bdc53a40eb800a260407581e485d32fac30f8bf083cb00141be81e51dfd03ae00d82e901d610ec19a43378a9629d219ac22f003503ae19a8337000a3bfc17886ab19d21c5c10782090bb219f41e480eb05e21aac2f78005078d0f262a88a42878f2efc5978813173e1244285881f1f461d3415d8e7a866f00140068a13000a00343f24335800a003419b42cd801a001484482cc81b30cd406c43b79eca244a186c441210a0c321d5c00d1f4d0ea642d854f10b90e4677f8347140e27b219cd12512d508d6002800d046a0ce44a04235800a003411a8b5f1dfd0df60068a1b0c3e288a1b3c0af1dfd0d2e00689f910ce04241a390290aa627f21a3c4c902120f2420f9029040a3ccc500433992e6335c4cb4235942608d44fb43359dfe152c19a433785aa106219ad13301710c365098551140509fe00280ff05d2188c0068eff04fd0ba600280ff042907960f2861f05a909be311800d04dd0b5651f8bea859343744f842c596fa153c5d9427f941a27c449d901910bd09be36186ab141a20ac4e44235a0322192110c005001a03fc10a862316e1085600287be83cb2eec2a88bf083b30c5484d82f11381071613e88088247001421c81231726188c5c04181801a27dc31189f0824700342a787b1140a3fec44e40ff96be188c13f4005830203fc002801b001a0b7c80b866f02461b6c0e24181800a0b7c335866f0db6006c07f8181038b088410a85890257158c095846e83033eac30686108257158c2ba8708824f05ec01841239f560b5c15240ff800a10e484380af81fe154c69840978762025c11a407d890a121c234845680331b0c33986ab0d4e3f8c4f38d011431001600281d30036001403e83650d3e416c00c800d0d7607440e28b6880fb00140e9801b003207641648005030216140b281270a9601f409180af0c3e301c1a589a2815f02bc4914123875e04ac0914181800a006409381d30589033e21781811c5902be60190d31351001600c80050e6e006a002c01b000a33bc00d8019000a0764057812d00320b24057801b000a033c00687f504de187c2788c07123e2ac445989a30b8a0bc41f2818d0e2e2f5c14581e51f2109be00c82c9015e006c00280cf18062d2c45b826f13510b260068a1f0c3e28920eccd7921f5033e2c1843b0fc2033a002c019003600340ec81270e8203dc16281f92262001407f85531ff6266a002c30b00090b16078861f04ff336c5c040f19712154c5f940058742089c5ac80f1000908664c9896e83ef283c2a989f283b3003435d80af024e071607b82d5215d02be00c801b001a01fc1bc80ae824f003400c8b68815f0b9c30d4063825602ba00cc01b0032018c80587cb088616241218391039d048e55a90391049047e09583af0b3e0c8422184310ed501ee08f85630f96144c0e24025824e089410b80248033018c00c801b0872152c0eb864508d6418200cc06300f6048c0b2800d003207641f040f7942e154c4fc407b801a01ec69e841f217643b203dc07b001a03da093c3af0f1e0c9c093876a81ef1b0c77f867301ee287a012c3af004a) (ReplayFast.packedGroup 6 0x3a4c76f8e491bda134415c81a7007244520eac59d0c92075417b4339842a15b42a581d110860ce21a5cbf51d250d1e1248264868b11a424242c9859204ca19dc00d0d7d0ce65f28bc917fa23045528a7e866f092c1a74335819211ac2424311881a1202186cc1d16aa2e547aa8c0c85ef0b142588ee885830b045a642e98c76300a170c42517210b5630e8623182d0b2616482cd0c3a1bc2166cbdd0b162ef2164cbf30c3a2fba162cbfd17ca162c5e442c1971a304405e8c04853f30747d18c0c8533300463e8e2a814b02942cf4063852a018c227429796322b2c27a8afc852b16142c3844e842b059c10a427f84fe17cc2fa8ea884ff39942f88e7084e70354882426f853e3d0a136c437185d08561b88215000a1aec0ef8a6284b71adc849423595e61f5c57f42339e822c6a052c529086a0292114ceb31d5618b4741413382662fea110c697083908663b98520842b2c741b8821508e904ce0998be2842b1bac1b883a702ae0b02029c6b306ed007673c84470b063f6c2668053003a3e8404f80c109523d5a105c57d0dda35ec23e88f51f0107960f280a12021067618f83230242067479142079cf2111c7d0822d003907fe03f80ce83ef14340fb41fb9702153c5db41f986020bfc1fb8437089600c20fbc8d91f46207c15d857081bb1d2406e40b780fe02da052c0a50641012e354804a82533cc43a34119825204643ef41eb9a421f0450441e585c607fc15241d984fa362a0eac7f50d7d029634c80a480cf0bf403341c786ba28b20e2c0d11251070606b8920837f1aa43874167874e059a0c0c5cd067505ae28886ee804300841a2416786de1c74139414f86e61a3c2b0821f05b607fc12d413180fe15a4234842f090504b620e868b0c2d048e143819a81ef016422b4011802206a40264011809a1adc17d824506ba0d5407b8143002103de07b804c82370dcc1d383d881ff1a6428985110bce0c8a07bc2fb0d6e0d74122835106aa06fc07b82eb07a903de1ae86b7048a0bec1a88355037e03dc1d083d481ef0d747b9821705f61adc122835106aa06fc7d68d4305c228cc5ac83d481e3089402c832681b31a6437780a48163046c2f38326814b0bfc08d81eb0ed5024e1b9876b030101ce24f9032809b00147d986c080970014360401b932a0592002c00d000a188402580b1003627cc8068a008037006c05881d30149006e05880050c42012c006801b03ee01ca00dc00d0162012c026801b01ee024a00dc01b01c20132058c04d19de006a049c00d0d86281c7d484c513d901360258005001a188c50f404b8d561b0c049801b01b2012c80584430f96162434a868b083e013449580b1000a188431180ff17ce090c309863901e103fe2a88bb103ca2cb2078c99117d22ce45e587171e1208141358d8a81b31aac3618093003604943a1804d016200143118373023e22346c0827f17d22e9459c8bcb1ec61424781816714d102c60498325029d024e02680050c462e0477f804d000a153c3118bb6809b024c00d89870099024e0588366809b006c058813101260364220858511aa013206cc0050c4202c40788efe816304c40a74019971e295c54d8dc712090016002800d0032048c07f812d01621aac00c8005003603643e5850313020bc477f82d50cfa176418940ff825a02c400c800500360dcc08f80fe825b006c058836501b102c600c801b001a012c351816b038202c42b1812504e601fc1b9812d1a5602fc071863d0282099c7b083010da907060b5804b0032006c006807f06e60704139812d01c6186a0e0c16b000a00641748cd7175506063e3802b00b905ae00d80e10095006600c814f83a6012a06cc0051726001477f854f178d00660e9813103be006c2b48005001a0c9403f8373014a006453a8f610bee10fc1a480c10d1e0bb430d4019814a001406c800d003240345c282c48263006c070c22701c20dcc191811303f1048e3f28a1281c31a5c17f83010e3219da06ccbb30c3e2eea052c04b07f2012c06c80a5003615a431181df0bde2e04311801b00fe0dcc00681230592153c54f80e114b615847408906824704c414b40a5800a036400d8569001a242c02581df0149019e1b983a100ce23fa052c01b00fe0dcc00280a5058a053c0c08b8b152e05ac4808dc70246294a0b5c373043e15841328a53046626fa0a7c01b00fe0dcc2f78005001a153c5018bbf1542038452e812391fe0bac08982050bce32b423481fa814b001400d800d02460294098d0291ea2040420f8161090604c422d41239dfe280a06cc04b07f20882058c00516be0852053c22502420752025c01b0126029c0258c47001a1da420f81c71266180449a40a78096029c31189a2814f012c00289b08097012c05886230c42029c049801b0afa001400686bb188e1d2c7af88ad1432107c21d8ce917722cfc2818bd30efe228c781404b8126006c053855b0162188c623857d00960034308846b143e006c2ad857d029e00145dc868b0b12090c3268612816302c404980a7000a006c62380d906f902c6053801b0126311c002855b0afa012c3a58431083e003430880b101b30bc400680050036311c485857d1772140c38b867d0bb2302a058c55b0afa053c48586a1144e286c2e08cad040a083446980d9062a076417786d1024602c40b5827d0405048e0e2858881b3))))) (q (q (q (ReplayFast.packedGroup 6 0x18c20d80f120561e1c023840d0b3e006c244827586560f4c1198add16123e8c80d8ec681e3011c206841b0036013403183d31e2e03c433b80f50962075477040fb9e2e0d2407d41ff8a96076e0ed838481eb25fc62e40f18b3e19dc2b780f480c7011c012806309da03c40ff8f6f0d6619420ffc02f050e267c00d804d07a60a7a078d08d00c50296209802480c7006c1e9804700c6161c0ff806f014a30f47168025085e060447540b78a4a146c28f40a583fe018c02382750f0e192435984ff014a38b407880b70102115205bc04700c607fc13a86490d6638b400d83d3082210bc81984ef016d09d600d83d303fe01bc02380630de635520ffc063008e40840ff83170d0e3dba0ffc047004a018c05d81ff11d509b67b781db8d1a317a031c0630f0e076c02382e918ba1a6434686970f2e0204227841d0f89079601c88268263040408e406383b6011c62e80bb0d321a5c0988f6100c609d2098c01b008e17940ed81e5009a02ec1e98947040a152c155807f0ac609b4240841f02610aae62e869705fe1a6405d806f0d4609d414a835b02ba099c1248645039d03d603180f483cb011c62e85e500360f4c155807f03ca3774785804d053d0aae00d86f3008e02ec62e83d303b601bc35182ab052a1b92155c6970d3209d620e8024825b174409641e58c9e0e6430d41db808e317434681db1ede13a46ae86490d1a40ca0edc0470176009420680f5008e0094206859f0ade01fc1884019803227e208ed0791eea298207ac47d11d5024e7bd85a480fb0b345f94047808e158400d81da80e7152c29285210a0a2afc2128ae0808f01cc34786971f8a01cc347868d008e0e14039868f00fa01cc347821f008e024c00d868d01020f4c27f9067016f0cac11a8e9c812715ac08e40818ada260a03ec2ff111a087c0ac8346808f01cc347869300360f4c17486a3008e079412a8093009a3c5c03e84b10c920204217876881030024770404780e6011c05b88ea808f0ba403981e501261a3c17f86970d261a6410f828900360f4c18786f301ea23ac03f842f009a09d478b897f096239647638deb008e02020b7c00902dd09d63248287055612fc326846d08390796039821f0d1e0bfc144801b07a60ba4187804d03ca3c5c475807f00fa12c43248e591bd600e4040c0770e1a166c1088ccb03d239dc16b8e9080fb01cc446821f1d62013434782ff05d223ac03f810101260d1417b854b083e3652039c07318da0ce4040807300360f4c17486a300fa0954049806f009a127c3db8f1720d609d203ec073010201f439b88ea84db013478b80fa814f029c7444131995a0c02053c04d17e902061748081014e089c1368092814f01cc0538c6d00360134258892d03aa307c4fd8abc814f01cc636808100e60ba447581310125020600d83d301021e1c113831f05fe01341428f171b360d9a040c07318da0c9c0538c0d03aa33b450f407d80e6020417488eb00fe15a403e432780e6020419380a70a560d260268c1d172a07542d18b54814f0c9c1748073010213fc05388ea864f01cc2b4856b11d502062af8080814f01fc03e4081824a029a039c01b01020df403983571ede1a3418f8cb520ce0f4c1958235162e3a3460d88f280e7006c040837d0f0e2c24040801b06fa0dbc03984ff04660dc41028b17195a3e8c20f848900c23c72174c225199102c61748c0680e702c4040801b06fa0dbc039864907a61674195823504663b7a039c7870d66014c36d8327042e08943e385d100e60184391902b19061d82039c5d11e8e01ca193c01b064e0c7c09081590d2e09a47c782ed018240cc1a484cc86fb01fc7c4856d06f71bf42fb436f81021e1c584836f040a02c458b8acd1eaa2b721b7c081063e1a341c280810a960c7c3468f6f06dd0dde6318b1086e30c7c346838486df2c6c57f82351a1a2b32040c01b07a6020410b804d050a0a7e78b829e86031db45c642f997fa2f245aa86c717290a7e162859d17ea3a3207dca6f143a301417c829e810302c4193831f02420bfc07d830100fe0994124836f01021f1a1b7c31f05fe01fc13282490d2e11cc193812100f90d9e2588649069f2fd47484301863e1a5c23988ea81f70c7c19381010162152c177884300363c5c10c80fa853f29bc667891c81f70a7c48140b180360f4c0928eb10642085c34c868d060201341a78f17016205ac86d80fb06a30b142ce8e471c52388c0c488c0869f159423786db07050ce61138bde82cf0134324816685ef1204132846904910b56033861a853f2e346678a5484bf19240268f1702cf12c4750411d8dd21112053c11d0641019e05f82ec8037077c053801b0ac20dbc1d3806705d60f2c01682fd02fe3d320a7c5e31819029e88180a71a16053c162859d06de059c32481a789623af20b3c21506de1adc12283611389053e0538167002200347ff825e823733842f18b4518c610945c140a78236085419c837b02ce038403f80a7074e024c0a78205034e0a7c15ccc1f183a303416a8ce0853f00147d9825f815e1afa0d3c4690022120c60e911b1819053e19c80a7074e024c017821500fe0dbc1a2814f04920fbc12f414f829e085403f811b014e0e9c0498339068a0dec0b380e103a2069c0eac0050f35069e2ce802f050a1924016818303aa231405782c509621e4c72d829f0cba) (ReplayFast.packedGroup 6 0x85c102801f083e01be0378c0c80130dcc0078b9d044e08140088009016e3032004c01106e6003c5ce8227044a085c1028f730dc6007c07f812b083e00240a740d98dba43a2067c2e116a102f65a48b3f0c3a0b82053cb4111622474053909c816f01bc5a48f9d18322d447aa8b90814f029c602402180422ae2023c0470c3a08645c3406f8bc232b42df8c10808f0b042e0806f1692011c3dd8b2480df40ec03740b18cba27ec0b94021955e008454c405980b205da039c1251ee61b742c18c770cce35e483d876080d3152c00d87ef1a8601fc1bd4011802201a2036cbc30a9e2e3a033c6e30dba16ec7e4847e80770904130806705060f5401d820280d300bc006897080a71aa43538bae808f334c2928425166900665ac82d305020062017c373001d008655980bd151d006619981bb1e85003e007802100321d74007802100360ebc1d6837d01610086034800f0742008463688ea8043006400786dd008e3dbc34680210646030c00780470f0e0ebc01786dd00a600647b7868d00420c8c10283570a961b8c30d90a700da133420f8b09016e2b72036caff15ba2c240368acc8043003c1d783ad0dba011c0298787005e00641ab86e302020c74090815922260d1c04f8021099a01cc56e404780d2011a05dc04d1e2d00be00c802f014715941ab402f805e003c09280190dba028c06c80c30645028e0078125017600bc0b586d70d46028c35c80ff01b20c8c34d82170ba9028e0078125005e00641d786d70dba1a8c07f80d90646199c32283c504ce429c0c2402f824a02ec00786e3075a0ebc1d0801b005e03fc192846f0aca114c69483d3009a3c5c051402f824a00ba061c2590cdd02ee11384730d2e0c8a00cc0190036003c1d780bb0d9e0df205dc01b001e0eb4058c3a1009a24b40268c1d14fe2af46e38a2e80c7358401840258b12126a00cc019004a003c36e856b1e390096012801b001e0e841e9825e804b006400783a1004a0fe4475402f81fe0e5200cc01b001e0e8436e8019040a089c01780530656018c1e98649023900be0078019044e00ba053ca6f04e22472031cb1b1f3a2c4200cc06300320c8c34b81f9001e006419180a70c921a341d0801b009a0f4c36e832b071205ba00cc01b001e0e841e980b1024a013432480190f0e1fbc2b784b11e2e3b6a00cc0b1001e0e84092810100360eb405d841f0032148c2838505117e2e6c81d8b988177003c05880630f7212241198b171f462c22058c00f014f0e8436e8053014d018e00786dd00c602c400786dd00c6014c32483ad0f0e006c1d083d3024a113c1958b1b162e23cc5848233055626ea058cb6f0645029e6cd88ea8147060c1a840638036003c1d083d3009a3c5c0318d9b008d018e026864909620a5c76c4047801e00be1d088ea801f003c0e98046804b1ba4029400f808e030c0238025001e00bc10f82df133e3fa4130402f801e028c031802f014b15b41ab406388661682017c04700360f4c03180a3001e00bc14280a501ea013487d8c0d014e107c206840b085e40e40588c170b7e17742f085f11d923a2c70f862d051e2492058c3d3069d029e023801b00c6003c051804d023e30341e980a5005e0a1407a83fd014e033c3358e2d04b2094c209829f1c9a305a053c3d3181a29fc5ca80b1084a029a058ca8f13d223dc6e38b4c814b011c00780a30036013408f8f1706ae3dbc2a5868d02620c82051c047001e09b403a88ea80fb34e4037cd471821003e031801b00de028c007842f065608cc07d400f80c601bc0c080a3003603c4091800f0162302a007c01b00c601bc023802f017606041e9829b01e2028c08d8123009a12c400780a508ce088410281db1526318c609400f8956167403e8ecb1dba3b0c74683ff0be21df42a38bdd177a2fcc0078ef080fb04cc03e863b092d048e0c083d31dc20b242ce8ede823b302c0588ea0823708cc00d80fb87a63a82078c0470b3e01bc0c080a30036013478b8a7714e241e42df8a610d5a07fc2828f75039e19f205dc21f0245028e031804701ea018c03783f9008e23ac2e885872056029420584c280df00bc00d83d300de102c20b8677017603c408e80a3043e08840b340a3805e01bc20584170cee02ec078801b008e018c0528467023a0f4c14280fb18162fbc5a184f5023604e424380a31d820cc4710411b9526246c33140fb80360f4c0378417081619dc01780bb01e2011c03180a508ce04742cf804d023603ec0edc1db027311ec16a85a505923b4476a8edf1bd23b0c32a81388443088418f411b803601342cf80a507a63b147698ee1096209d44c1868d0f1e081408d427588f60d1c76b8205095a2d1208ec0470036013478b81ff02390886346834708f6260a08eca7714c21ab42cf90790a0a29c408e8c65039f040454140f1817601bc20b840b0cee011c2cf801b005e018c07885e5050a09d2078c01b065502ee037804708da073a037c06f008e088405d80f103b601bc1108047017615b4078c02d005e1c6408f801b009a179407d40bb80de011c03180f480df011c05d804700360f4c078806f0442103c3518295089e1b943cb86f2844303c40238c5d0d32088213ac3d3046609d476c8ec71d222b74584901b095a28ec47140f1881a3e6407842ab9d8e176c72c429f9dc23b3472b85ff1ce904be30e812e81e3)) (q (ReplayFast.packedGroup 6 0x7fe2d581f98fd239b20f8c5ab1e9239b20f7c2d91ccd0786439875283b737840418d071a120fa41fa8e611cbe0acc88a41d9857a452205ac4e90169073e068908b011d071e0a68e368377135c26a8e710f8639b2020c4b3008106a62688e66833b14f40a28e3681c7135c0ce40df81be038c13341819cce12bc0c084fa834f13ec0d0c4ab094106063c890570ea505ee25584af1e2a399a08dc6f7007e0a241468e4b1e963972079c7531bc1036e34f8f0e818708fc0d040998446018a03ac0990896132a035c181013a161c1d88223224e046c4c5901080cf05f417e83a502f63eec137806680af0d9403a40358012000e301800309d21292001c06b000a180c37683fb0b7616040d3806b00e6030c06d81a9037619bc37186530b52000c02b815502860b440ef81cd01e63ce402683d5066d000e00182991c6638d46eb803515822b24249909e837706a430186ed0b761604035807301b6069c06183fb0ca616a41c5805b08a2000c20580051c5e38d46eb803509a6427a0d4c6ed07f616ec0d3895b15ba1604084887e80d701ac0d486ed0cde095c29541a98352069c4ac41a98dda0fec0d385bb0b0206a45ca810910f906a67f0806a81031c5c4e68fd910ad01ae0d386ed0c0618e40358c31010211ca035cf870dda16ec2c0860304ba0b7c19781a707f6113c03540818b7a2b2c5788cdd162901ae2038959160e2b2c43e88f100d602020d3c1cd04ba038c13c8f60806b00d401e8dd681e303c44d04085810a1dba0cec65509f9065e0268a2a832b1b043548aea830b01cc0c1c20502ef3be43604173994e31c4149416f8d664352070c37f01c1059e116821b0061053e0738e9a81b7036c84a413980ca021c26c8bda82671b44317824703b101a608580690d8904c625d89ac825f0134162412d8c7604ba07ac0f50c6104ae26884ad0e01048e3998fcb0a8a137c49c8ee482433f7c6c1411f8c92167416281a6823b16743248233046a3af202cc27d00b1046e8938031045a0c6a08cc6951fde162208bc26b206d044e354897c82231ad41c48d3d1b361b4c2e5869d048a364431a840b022103fe2818101093503ee782904281eb122426140f1935e18744d340bd80fe002435b8245017a419402e824f0ff611ac39e8ea5090103be479820d12b503862b284fe81b3159482840cf84fa3da205ec6b7048a06541b0838d00b902de3b187d881630f0c88240a7887608ba051c55b041501ce0318073009a00345088bb680e7002403980a31676408c59940a380e6028c2be804d001a029c362810b105e12ea053c00d1422257a051c00900e60134006810b0146029c25d81090d821aa458f40a792ba40344af40a3909e22047f284ba80e70024051804d00e6003408584bb083e040405386c10d8a152c1ce86991ffe23747fa40a7801a042c212893681470134006901d0d8101ce039804d001a41f4360407d8b7e2cda039c1df00c607bc00280a303be02c403982db03c202da039c0a700fa077c0048379016e078455382c30ff2091405e8ced11ae01cc43340bd93620fcc4cd40b783be0f6c05140b19676154459940a78146029c2a8880d1779029e0ef880d17e501f681681df0146029c17380b10aa20de468d88e719da08344ed807d06ed02c669f8918814f0b9c00481e112b5028e362800d0c46440c486409f86f20b6c68d4081841a022c707405380a61b0203ec2e71e2101ce106808b1c2101662e9805880df0dfc05140298a2200a2034c54b1035019e016811703e1018e6cd800512e1018634a81191eb9017603f902480b30c142c94047a0a6254201dc76502c100be00286c48043194400dc65f0cd500660458902802306b42ca400f8b1615da004c6a30012003c36883a105fa00bc1ae86b7048a43fc7b9878501de085c3f1805d06be1e54096400f8012006c1b9802f05f6091487f825b027a0f52004c00f06ea1e1c00486a3005e0bec35a8011024a2884040811321d20e1436981590686071c0104011801e00bc35a83751ba23dca007c00f05fa065c00c800f801e018c01d802f03520044004806702021f9c034804700c2086402c4067801200ec01781a906ba3dcc5ce82250dc61b743338d79013e1d84274818480c700bc0d4800900760d74039403b8022018c01787850dc6019c00884b10c9206a400d82fb06ba0024089812100760a14037819d03ba1f043b0406f8b3a0b141a54067805e0d740088b9d00c7081411382b880c3222c44d8c69115101665b08b6b154a2dda023ca5514be31a4535402180c60182004c009001f0dcc007401f92ce17da007cd43001d0026004801985fa0e841b988ff05d6085c347801880130dcc007801f0d6a02041b9800f003e1ad41c28021042e0dcc007801f21ea00241b6859d022628840d482fb0d6a0a0c32486a302b2051c1aa8353049609ec0188d61046a3a1c58b402186e6003c00f80d90f09007e008801f00420814113830c8043004400f8059181a2c74010873705f1008600d801106e6003c0d480090202007c02c8b1d181a1e1432484b1004201fc0378ea3019e02f402380b10a96019a037cc0d083e075403e405981c2007c00480590b41007e092800986e6003c7b986dd21d20dcc00781a9173a089c10280110012007c037873705f2029a037c20500d601ba00fc373001e2e740088227044a) (q (ReplayFast.packedGroup 6 0x3974725853903d20044383857a807b378406a803c80170144713804f1c820624005404f8912016c0278e6d010a39942738e690016061c41c8f2900f238da042c48900b6013c7368de100a20214720800b030e20e40b0408580a2389c0c481ee80b7016c27280511c4e002c0c481571c81016e7328e6b00a2389c734800b030e062472081491c6e01e407e8e6d0b56016a03cc0511c4e16a402d8e6d005b36cc0168f3080b7134c0d68152809f3784066803d9cd6399c0288e271bc200dc73485ab09aa1bfc84f870b0e223f2c2f4804f007a398c33680b11cc9013e7e585ab1cce13942748e651ce214dc32a84e10bf61b042ab403d9cd639a42d58de109aa014471380370dfe1c542fc81a6802f37847358e6900a2389c01b86ff0e161ccc61a8e3703661c542fc85ab09aa121408d8e6e801705141338145011e0a246f0801702b6016c0288e27009e039c71b800b01ca01e473480d1007a037c0a18753095612bc82b8e67081a1f043f481f31cda397426a80b5122e39c473081af0109056e132814580a2389c02780e70375023e37d8de0809f005c0288e27007a0514027840d011e37840a1875309561c34397810d0a2e056c132805b090a11420adc0511c4e00f4027808f03c23782047c017009e082c04784ab1cca005c0a28e6b009e10340ad853703f1056e7348145009e005c206808f0956056c73781990caa128c73841999cd2399426981451cd6034428087910d9600142ab415b895607fc735408f9cd2399426981451cd6013c06880511c4e00f406f808f0e3e17e427d85ab0113056c736404f828a39a406880511c4e00f473384af011e1c6c364810d002e0144713803d1cd239ac73384af02863784027851701a2023c38f85f909a2022427d85ab0a9a39b43da8e65081611e4793845109fe33e47e741459cd203440288e27007a05746f081451cce1ca4651414582ba378400b8e6901a2014404481811cca22ac3858733033205147368ee5038d051602880d10112060473288ab0e2a17e4269840d028906660c08e650a9606642d740179cd2398c3bd8de100a2389c00b804182ba39aa00bc7550e361b24068851d0e7e005c02040799cd203440288e27007a067473581bd1cc614743aa80410e36005c03c41bd8ca639a40288e27007a06f473384af09a2073a0dec1bd0ca639a40288e27007a080c73684d50f06073a105c47905b1080e06f815a83df0144713803d03c31e0c0a141bd833a194c73480d100a2389c01e8e6509a6073c25584af1cce10343f48e691cca134c73586531cda16ac84f85011bc21e3409181bb829238da0cec15d1cd20144713803d1bc21dec731875302861c2c25584af1cce060473281991d6a39b20ccc123038d060623b82d882af037c3f9415381ce15142cc8ee4826b19b43a2873e8257066484f411b81be140432a82791ce103ce44b83c3025502c6243821680a3080c0588e6301be014473681b71cd2054c6f0821f09ae1fdc738405181e639040288e6b10763cec38882270162398c44b8e6881e702c473180f31cda054c6f08e6909aa087a079c157037a0b4a058ce69016239940ab80df02361e4482b81811cce04d40798e12826b12f415f411b8162399408d819d00a2134c09a85a902a6378406a84fb0956121426d419d82ae002439d418180a239ac817820b1515046e028815701be060420680291cce303c70984af023606746f041818a2e39940ce8de101aa089406a80511cd6134c09a85a9030213ec70984ab03c1067628b8e6500a239ac26981350b520674575855508761e647378fcb1516118c733875b04fd051627387e91aee12ac70980d109f502c60288e6b081602c46f08479028a05ee71b821915d502c673480b11c2605ec08d41998caa39ba08dc7530e2a17e43869045019a04d42d484fb023606ec72f40b19cd2054c6f080d5016206060ab8e6901be0afc09a85a901aa0662079c15301e5014609a818100a208840f78e630a52102c26d857f0c5507be7348221030205646f0821f09a207ba028c13501be055c15f857f030201442ad85290a85014609a80df02ae0afc2bf818100a2130c2b482d880a308b40288181081611dc52888d0845b04d406f8157057e15fc7c68d071a1216e41514181826a05646f085a91cca088473484d301aa087c7318529030212ac27d8225844a1e420c0c21f1cc603540ab81350b52037c60784db1c2610340c042218ad204d210fc157026a16a4110889707861c020d4cf471cc9066625584bd035213ea0c8c1a50e6601c4340853119320f04194838107a239820abc1d30269050e3a980cd0ef104d61168e631cd2087c0a18e37026a134c73284790376099a09ac23f1cda055c73581350a7a3d247324135847e39b406f8d071a12093c7328135035606947308e4103223ee40cc83e8849f08fc7368247836e037c27580c8826b055c7358e69000204d43858153219a378209acfcb0e66117c00b8134847f39a40ab8e6b028638dc11f8247044d08fe399883b047d091e06a849c845b08b411fc2d11c8108b62ce8e6d02ae39ac73481431c6e20ec79d8711112e089e0a98de0844b1c9c6f0422181be12ac25982bf1c25087e2ce82351cd9086629c87571cd9085e44b87150bf204ac0f741e183c2082e29e8203828638da0f0c7530e2217a40f085551cce) (ReplayFast.packedGroup 6 0x2ea204ec0051a8e012c1f08a9e811f152c55a841f000a02e422385490113351c58440318a9626f4288851301f62ad42c2832d006209044d540858306018a040ceeb00e501e600489b080eb081402e40718b0e01d202ec36900b90196183901280b70e940938b5880ab2c244ed805180a243d41b5811106da0472028cb1d001a0652024d131050e0d32022cfa30cba12b42ee40418b06081a01ac7eb031d002e158804c8007074c00580030dda00d433781b9069a00242db825704b208e426e82e707660c0c125854b008215a420a86a506762c72005c6ed0cde000c12582e704ae199c020869f009a011452c81c903ae0f4427686450015011601a800300120104102804d0abe15a40408958806b1bb423086ed006a199a020c6ed217215ac230803480071bb4001856b1861000e00486ed0cce0104001855f0006152c0318407083e3e7a020c6ed08c100f6515861d143900b656b85b2804f161c1d8809d0186066a00bc90901e100460698c7f00721c82005cc171e2e3a6474f400180160004736400b804e39a40088de101aa002c00b4001848e0002005c02700a2389c0088de1006e00040058e67010e037c23b8e691cde398c06a889701e612b4200842d0e161c542ed863f0bf2392c78d885101c6397c73881b90a5a13b43388e6d1cc216340ec40279cd2002c73380271cc600446f0889701e61c2c2d4863f0b3a3c6c3eb8e6c804f014471380111bc200dc000840b1e7e2ca473484cf09d639c473680271cd616ac09540278002102c79f8b2911a200f40a6800109d639b40088de11cd2035473884cf0bde014471380370016399c0438e37035a00b40138e5f056a43e2016c0111bc20354738800b1cce021c72e8d250576359c2f68642804f00042758e6d1c6e06b40088de101aa39c4063805f0016399c04380511c4e009c38590570e6601c40d1814f1cc20ca41f787bd07a20adc72040278022378406a80511b6e389a008c00102ba39ac008840b08f205240bd401182ba39ac73480010016399c0288e271cc6011420084ad0a3a10ac3bb85e91cde00142ac85a903e1000600081491bc2014471380370022002c733897b1cc900467348e65008239ac000802d029237840288e27006e06cc29a853b0016399c20184d900ca021c06a805b0dfe1534385870d1f961cbc73980270282039429f8011021d009e73280411cd600040168027029237840058e6700a2389c01b80d50dfe1c2c7e58e730bde1c3482284d900b6154429b8e6d0092398c06f81b303c6341c684813b1ee201e470984c100aa412c1f480f9023d01e600081b30016399c0288e27038a05fc72040279cca00b4000800b1cce13642d48e69004e016e0058e6700a2389c01b80d501e61bfc73187150bf213ec25584af0c1e384a020c14d000100b6000814d1cca39ac29b8e6d03a61672008c5c705ea19f2000ce651c6e0044000853d008100060008e370016399c732802d1515013e1c98286805b014471380e70016399c20184d901be1df43c085471e76126409b8ee501da20541948e6d1c8239842c787bd1a49004671b8e650016399c0288e271bc200dc0168011151500b66f080011c6e39942a2853d1cda39ac2da81b700a2389c01b800b1cce399420184d91cd2035437f870b0e2a3f2c31f85f91ce6126401684fc809306dc0058e6709b2225c06a870b0e2a1eac31f85f90e0a3a9c016c63b20de39c2000ce37000239a2008c78121963cec38a80ad1eb5000625580511c4e039c0058e671cca100c032808701be12bc2568e131cc60154307903907e2061c0cf8e41034a004406a80d71bc2397c0ae829d054239ac72e8e4b0a7a00040f4874e802306940288e2701ce39940058e6700221cd48078fd5027205c42b98e6d036e16442778e71056a0aec72f829d1cb900460d280511c4e039c0058e671cca136403280871eb63b9429e8e6d1cd606dc0ae8de1006e1bfc0ed81910e15002e73481a90016071c005803d0022398c0168de1112e1c2c39980df1dca022201ec0511c4e039c0e3402d82ba002a008c00b00a2004470981811cca39a4068815d1bc222ac385814d1c6e048c0ba8e6c802312f45f6400b8016384c008802d1cc612f478a402d805a080c73680511c4e39ac20f851d156a39a42d581d316f100b60058e13005a01241018e6d1cd6014471380df014212f47348e630b56147401e85550a7206ea01ec0511c4e1e643998c35037500460058e13005a01241018e6d1cd6014471380df1cca14dc00880a1095612f47348e630e061dc44004011840639b47358e650a6e014471380111c8203a40058e13030e04d473184bd1cd216ac737875b04fe18540e98ba6805b080c7368489007a39a2013c1491bc100460088e6d004e061c01640279cd239ac0058e13002239b42738d771cc6014471380271c6e039c39f872d1f962cac0d440278016384c0088e6d032620e2008c00b1c26064c008800b1c261224734803d1cd6014471387a1097a398c775851d00fe21c2008c00b1c261224734803d009239ac2d584d500a2389c06f81870f4212ac25e8e63008a147400884fb0f2240bc3ba86cb0cda10ac2ac8e6507fa013427280270ece08aa008ce691cd6002c7098187091200f43d084bd1cc601447138045095641ac2d584d502c602ac05480d71cbe052414e90a71c6e)))) (q (q (ReplayFast.packedGroup 6 0x44da006c0010d3a01fc006801f004a11ac00e84eb09da00c40174025804a00c602680051f850096012854b00fe120420f869d0d423e7a012c07f001a007c5ab85a71ec21a7423584ed004a00be16284b11b81009601280051b79007e06380c10ad20cd400f8ff0801b00342b487cd03ba014417681cd05b90036006802f0d3a0b12017c02f0d4202ba006c00d00aa1694018804c80ab0144006807f00a9019673e8c9280ab1a7434286e10b4a314401883d71afe3c5c53380c918f6032c6608e7d1a2e09446b6403186d235b2006c67f0d0a1a740188369027a35c41a9800d03860b146b6403180a201fc02a825104ae19840268031036e1a14370869d1afe314468b8cfb1e2e00e40f3839700ee31ec3858cc11fae08da02ac0510d3a06d409786850dc21a746ad8d6d1ef602ea028c05103961fea028c1df06f235c4173807f0d3e1a7402880bd001a019460b8d5f0be219246b940519ae20b9416d82e700a20154032c69f09d60b246b64055986e359413987150bf21c2c06a80c71ae2357c2408055005602cc0a084ab195e038c0918d7309de35b202ac69f0d463a941a34051818e1a0c33f85ef08d6185c896824b09de05a40188c511b2633ec6d681e51b4100c634e812e805b19242588d72803b13b453d4001809e145402a800101b2013a000c055001201445848031005a1fb44cd8aed16f20ca400e804f06d6091427f80010a9607b46cf8cd3047610a42118105010e1d42016c03100aa013c016880f163500b602a800912b60194546806d00620ca4027836b048a13fc83380010a962bac11a8ebb03da16b401690b70cb613cc30483de80cb0194018405180a2015602780311f062a34004804f00aa2c6c0b7803080ab256c4ed82f1062600c44ad805510fe01bc0348b0913b614bc077406f95fe2b3427a82350b6101a64ed82f1200600c202ac9db05e2013c7ee80e115b900c6588801d8062276c357801d162e1714004895b009e3c04281879715ba1414575401d90fe00c44ed801d1612015458d804f0012256c7fd806f15b9015658b80690bde187481d8f41025a34cc022841f0dc612242618acc803b025458b804f00362c6c2f782330c9200c44ed86af10fe17141788ce90c6619f47ee810104d6140c56e8d33003a15742448acd15fe0dfc27a822880630ca402a8b170b8a01a42f7804f21ea2c6c0188233207604b4022841f0dc603d45664069809e01a400d8b1b011e3a0447940699612013c04a88f300fa43d403440958012256a047ca8d011e08544ad408f951a23cc04a804f00fa2c2402a808f1a1d01f6018807c812b013c37581fc80d3434c4ed40458b820112032cf83009f018c58e4049a0b208146ef8d9b182d0086004800a803743d42ef80090dce3e143448473040a256c38b89da80170124001c00b0746000c7bd874905be2d4c010400b8d2e3f12001cfc500161a5c1d1902d0006037411180950139002e00585cd224e025c323400b9f6e002c1d187470db61b9c5b386650036026458e401b8d2a40b482480c1224e18143928223080e0a94153804f00ca303a005c6970b961a24368912700061a7c328882101421b9c00d8651017e0f3c005824900d102862e586512009024e0948747093e024a04ec3a30dfa1fcc0f18121079e0e5a04ac2e30129023e344899880b3046410d805880a70bbc1ac403380a600ca044c0531f8d021e0298540810b014c862408380a61a02040c0531f2501b60408be50106282c0368009131e0214463837f0d163c7436d913308dd01b6004898f01022f940418a0b05e22bcc5b6806d0ace2f745d185051a262f82036c08117ca2bcc5b68009131e020c5058bd1174631a40808717040a01b2042c08107c62f92041c0810c322f92040c0050e6101ce039828f0522347a039cce7051a33aa036c37f0ada01fc7c4803b00560d1a013c101004d01a61628da7182d018e00280250d89014e4118083010e15ec284881c8097033c0b24047837e2f22018c61d16350096026804700620014025805300c608140bb8985024a06c410e802480a7011c018854b000a2f0c5db8d4719c2107c10289df1052040425d8984808f012c0048047000a01b43d881fb16c6351c28e84ba808f002403987b0806302bc0268009000a00c40808131008e00c40808009000a014c67082050d8212ec02e8ae880a7014c01881010012001436084bb0225014e018810100120014031820500a605dc4c240538aa20c644cd40478062040400480050976011a018c54b000a02140298205006215245848d47083e01a404040538012014c044899a810b0024029899b00e70014042405380121544575805300c6081404740538aa22bac00480050062081404e40318e8600c42a586a1000a01cc0b28ab5088602dc099806900a50226002817680630024002803101121544575874300e60814047809d82ee26b4670897c811f00143608177130e2ba2044c031001200144cd81850a96001405c8eeb003a152420f808880630da400480050062018c1b2820502ee011a018c54b00620ec455a8005011e012c0348bb0811f0a0c20f80051a8e023c2a88b09120e296c5cc843b04e22fb46818b2c811f012c5d240318a9626f407d81d1156a107c01883b5011e41b404e85130a22059c031409d800a0274050855102162ec2050c0051422) (ReplayFast.packedGroup 6 0x83405f40c3806e042402840bf807e00e47b5806880af01842c580648037006c02b40bd814e000205ccffb00bd02de0808200811f002401b408981120f7404740b38012002a001c003210e0024058400381660e8c84782050012000c059803f016e058c036805b218601aa05bc39b05de02d6189803680070024843803f0006018c2e080b5040a0b7c337866b0db61ce42f087470f4902d61d1908f01670b7c1358009007e000c03185c1222218ca058c0af0017002c01f80630b0616743a384c30746107c656820505be1704335893f0549009e01380368153019401f806d01521252057c03f00ca01b405485091e1a01aa031c0631819005e03180168033018c00c404980c60122023c063008d02b60318c168157018c7f540a980c60b12050c06309610276031886c8133018c420409780c6297a04ac063146d02460318aa8811f018c4f4408d80c6258a044c0631661021e0318a8e8107018c5a8408180c622f203ec063129101de03188de80e7018c55e406f80c6307a035c06316a901a60318a7e80cb018c5e4406180c62ff202fc063145d016e0318b9480b3018c52a405580c621a2028c063118101360318b90807f018c60e403d8d620bc438b83e1062a082410783bf077a040c1f282cf00da142440b8ef10cfa13cc20480888073018c496403780c626ca019c063052e3aca00ec3030da201646424017802e2e5400e810903a2230200ec6d1003a2e545fe8c69179100762bf801c804f416484d8205004d0016002813e806300141f3402f800a0952016c00520b500960028a58803f00146ba401d800a353a00cc9b305e629fa00bc0091365004e002806b20b5004667480ff02f100360758fd0800f01842e685cf089a016a002c00100fe0014006899c800b00340038013000a017c5d6801f0032441438587330f3e05540af814b00220b1c00e8025002e32ec0168cc0802f00345d68017186a00bc64d4017802e345a017c1ad0a721eba012cdab197e36e426a81ad010500762ce80190296057c0aa837906d200140038ff1004a013400e4025801a2eb46438c811f36019200ec013003e001c002801902be052c00885a9004a196c0068bad220a1c442f48dbd0ab2074c00c801d0026007c003800502960044012865b0a3a001c0068b270bc500960068bad1a2232ec00bce7d07c1004600c815f02aa0de434e86a10d462a6c0128c9b1b56005c008886d03a62aa2012c01906f2003400f8013000e196c593869f0d3a1a8c0128aaf07da2522012c6a302ee252a00fc00d000e099c1b4801f004900b601983e0804b1a740cb401f801a001c59386a30e2e26c200cc00d000e099a002c019000a121c000401982be30da002c019040a107c62480130d3e1a7462a865b000a30646568c088033001c0124013802600340aa8d3a80270034646801300321a84351869d001a34ec1bc83e510d9007634f869d0d4220645bf4019802600346198bad03a6074434e801907ca2aa200cc00d1a76061c01b91050e1a1cbc0a58cab01ce043400b815f1a99005e2a685c28027013400683691a7500462a785c2800f001c006869f0d3a1a8c0088d491b62005c002801900a2004c106828b181234b416582d706c62aba009c00d000e00446d88019049a1b8400e802d05490046003801300320044016869f0d3a1a8c0178017000a305c01883690e2e007a018c0050d461a7c34e8017001a0834604865b0caa19246ab402f801a354c67f828b1a69004600c8007002200b61b482d68023003400386e100260a9400e8d531a6a0abc0088cff007236a432c86491b89007634f869d000a1e2a00cc013001a09a2009c007049a35c434e800500590046008824d186d00460038c55000a1a7434f800d1866312432d8c09107a1a8c00b80d70dc209a461580310faa083415682a511260b5c622833d0682134461d8c25056606ac0404007803231540068007003a00642f786e11b6200446e2860d1b2e00f46b8824d005d00461228010800f091400e8019007e001c3068db11b8a00460088cff049a35c2008c0390d3a1a8c32c89b1056a1a7c3508da90f5a083438a8c0916fa17e44858f250381001e006803f175a090c00e80190bde1a7c3518db11b2e44b401e84d30c723a940038cff00721eb4385870d1f96166c7398da511261bd469a801300223e8c109403f8032315201ec481000100be1568cff112600e43d68da50f1244ea00ec019001a354a00cc019001a00741268d3a80330064006801d186635242f78ceb21a21c4c12285eb00a90066006801d1866352400080d50bde1b8434e86a10caa355c3068d4109021214269854b007a09340038ceb21a200e4385870d0f663f2c822859b1a8a1be4449840518d60ab437a802f04260844048808d0c463fe400c403d801a34ec00ec5ef007a007432b865b1b6a18346c78001090200345d680510072441c3d9870d1b3a4114274889318f2068401f401d8bde00f4122801d00ab0134313401d8c520072028ccf7049a359201ec001048a312432d85ef007a24346268c490cb6003434f86e10d3a1a8c3138c090f4e3f2c61b824d185600c43ea8477055a31044498e73188900f636f86d90d3a1a842a5848508d6231447a81dd019100c661585db187d00be006807318d631841458c66804b0034131401f8d3e1a7401e401d8e2a)) (q (ReplayFast.packedGroup 6 0x184002800b0072000c0348065154a01b2005c289001e0044010801b07c100260078051002201ac0008021000e0024051801300d20f8400680390016022c84e8387031900368438009801e01440028063002201ac04c802100de005401c8003001201a401b8019062a416400f83e1020e040c104850300da0ee400e800d114d0056144801680270014001800b0025003e0368025000e0004008800f00c2002400c803700d2018c035831520b204040058f7d142a0ec4348841f047a00fc062806e801f00940028023017601a401083b907760044035800700ca026400087cb1a8601b40078037002a205c24584f70109008e1f08020802f005c010c00500e5007e3ac8006802f005c037401b80a200e4035808b00160ed484e826b031a058c1c3800900d2014c05a400b80720334031400583be0194036800500d2018455281d100a10016003801f015e160c002800b040a3d5c261801380c6107c00d4005800e004c00f80af0b06029c004803705120e0424482d9000a0ff4288802902d601b40808159028e015c6ed80211fc214ca010c03f00c600842bb820f03ed001624480070026007c0578583007e002401b839f0da2026c254806d00ae00142998063103e09ac3e98031054900160038583000a08140158f370b12008408a8c28804300fc00380630b8219ec2bb401f800e02f40029103000e0184037806b007201444da822f0001004e881803f01420044009806300de01ac0ea8044802700440ef80a10c92001c1bc8cef006500460278007811e0044028806500b6001c0848c6900c1001e0ef800680230744003c00700260044026808100f202ac8418faf083e152c53a8000802301cc009805b0022023c028889f00d1007616783e48023001c00880179d0200e2009c0070026007400f807300b601ac00b8039007e329c1da802100d20e9418180a8804301cc00b8039007e0b2c1c08009006e02fc0248062802f000c1d88069001200dc82c820500460b0c01f802100c61d2400b82a480470f9403940218bae168c0ea805d0001007e004801f004e00fc004801f003a00e41388037004201cc0258eec804300fc6ef80ac803f0014034401d800e01ba009c00500e602ec1f040078026001c02d80651ea21534030401380b6002401b80072106074c02840078012001c03e801300ee000c04a801d013a426a00ec009000e004c03b800300fa2a6c1c78023010d004e003800900fa107c00e8013012a008482c401d8012001c54d809d154631a400f8090800f016c0478007002600741c7806b0047107c2128063080e3cbc034401d8012001c01c8005083e0074010c205041a101c031401d80320c4a003c00700b600e40048037003a014200fc41f0ed20002003c05b0006002401b801f0042001c63480968043002401b909b001200b200fc003001200dc00f802d2135007e8438a6c803b042401a40158e5e40fc84d90590086158c1798517030e26f41b2810d0a06018c00a816d1e06438413b88da801b0eec1c3800c802f045c056400d891a15ea005c003013e0002001c06d002e002c0b1800d000601440c580b70059000e00886d10746000c01780b280070044001800d060628a4135800b02c600fc429806a801b002400b8037003a00441d186d1047a02c2005c03f0022000c006806307461b447b68d85067e00dc135801f047a002c011401f8022005c0018f6d006e0e8c1cb82ef005a0c5200ec02d00a9004600e804700210076181801e80230074037803f00be00240328017013201cc028800d00c600dc008803d00c1007e006806300e600fc00f826b12d2028446e8854803f01cc46e8a28803b0074004801e803b01bc006803f00c60e8c00e812d0159007600b8051001200dc02d8fd900ea0002006c08f001a145c010801c801b005c028800d00b5007e02c805a803b016c004803700de00fc00b805100e60c3c00f8303003a02b481b826b0551007e02c8017006e014402d805f05e2019401f80550e2e0404102804100d601b400f8509092216f478183f7031226e202cc017006e02e4028405599d2017a025c205041a366c031402d8186016a015c02b061207d40f9905c803732b401f400f8a06003c036400780aa042402c400580260014036800700b6141c012803f00be002401b871705e20814689804a8027005c016400586060e940028397076a024c85480ca800b058c003805b00da005c01283a50da2001406d80130af21bcc408848900e2358c795400582c6002400b802d0da20594002803f00da001c02d850701260e947818087011a02240414007804a006c102801708e61a5c003401b80121b4400d800500cd006e012801b01260e9401b807300de1c5c02f830301910336106808e819701bc6538072804b019c0498063004a017c869808e804b0c0c004802481930b2c0b94025804a1b44002809300c600dc039806f0462434c65381d5168e017a054c3970666058c036826b10a5024e00b803881130c0c1658ca7076a0ccc1358d1900c602240569037007d02268638eec80cf005c0b240238b82207c2488088802f074c00b401f80ca011c8384017815201ac00f80230de6005c027c0a7009d012e6cd80ac8047007c2c386e70006012c011806702fa07aa011c01f0dce000c02583b11412024c094830b004607aa05fc0370072) (q (ReplayFast.packedGroup 2 0x2c0018001000e0012001d0510005002e2b6800280130dfc0014007800603842b28006800b000c0528005000615b47c48de300fe3d8434484870bee3ae420580c1018e186c3ce82ed1f8a28240a880f70075001e03f807b0bee0304063879c800b000c88b80008007001c0018cef0001000e00780510012) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35072 : (runProg 6 (evenMask 217) (s35072,get4 s35072 0) p35072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h80 h84 h87 h104 h107 h109 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s35072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4562,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5476 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u179 179),Z6894,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5002,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5588 u36 36),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6102,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2950 121),(R Z7646 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,Z5274,Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5693 u36 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u36 36),Z6400,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3323⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5387 u107 107),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1447,(R (R Z5778 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6592,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R Z5499 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1718,Z5956,Z1718,Z1718⟩,⟨Z2671,(R Z7004 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z5032 u109 109) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,(R Z5622 u107 107),Z1114,Z1114⟩,⟨(R (R Z1919 u69 69) u109 109),Z6168,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7740 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z5305,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1337,Z5710,Z1337,Z1337⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨Z703,Z5406,Z703,Z703⟩,⟨(R u126 Z1533 126),(R (R Z5794 u107 107) u109 109),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6662,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4729 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R (R Z5524 u36 36) u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨(R Z2850 u63 63),(R Z7322 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5056 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z5655 u36 36) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1968,Z6222,Z1968,Z1968⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7771 u104 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z545 u107 107),Z5324,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1375,Z5741,Z1375,Z1375⟩,⟨Z2202,Z6506,Z2202,Z2202⟩,Z3443⟩,⟨⟨(R u71 Z749 71),Z5428,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1564,(R (R Z5812 u107 107) u117 117),Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z6706,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1788 u36 36),Z6046,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7588 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5246 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R (R Z5674 u36 36) u107 107),Z1223,Z1223⟩,⟨(R u7 Z1996 7),(R Z6288 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),(R Z7796 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z596 76),Z5367,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1424,(R Z5759 u107 107),Z1424,Z1424⟩,⟨Z2282,(R Z6544 u28 28),Z2282,Z2282⟩,Z3524⟩,⟨⟨(R u80 Z804 80),(R Z5456 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6808 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4582,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z5486 u109 109),Z873,Z873⟩,⟨(R u1 Z1678 1),Z5860,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,Z6898,Z2656,Z2656⟩⟩,⟨⟨Z247,Z5018,Z247,Z247⟩,⟨Z1076,(R Z5595 u36 36),Z1076,Z1076⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z7652,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R Z5283 u107 107),Z459,Z459⟩,⟨(R u121 Z1279 121),(R (R (R Z5697 u36 36) u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z6412 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328⟩,⟨⟨Z657,(R Z5391 u109 109),Z657,Z657⟩,⟨Z1464,(R (R Z5782 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2401,Z6620,Z2401,Z2401⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4670 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1732,Z5968,Z1732,Z1732⟩,⟨Z2731,Z7142,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z302 7),Z5040,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u118 118),Z5636,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6188,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7753 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z5310,Z484,Z484⟩,⟨Z1341,(R (R Z5717 u107 107) u109 109),Z1341,Z1341⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,Z3388⟩,⟨⟨(R u7 Z720 7),(R (R Z5411 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u87 87),(R Z5529 u36 36),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1756,(R Z6010 u104 104),Z1756,Z1756⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7396,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5210 u36 36),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1196,(R (R Z5659 u36 36) u117 117),Z1196,Z1196⟩,⟨(R (R Z1974 u104 104) u118 118),Z6240,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3119 u116 116),Z7776,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5350,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1384,Z5745,Z1384,Z1384⟩,⟨(R Z2213 u171 171),(R Z6514 u104 104),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3449⟩,⟨⟨(R u80 Z788 80),Z5437,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1580,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1580,Z1580⟩,⟨(R u57 Z2524 57),Z6713,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4977,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5566,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1794,Z6056,Z1794,Z1794⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z7592 u28 28) u104 104),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5251 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R (R Z5678 u36 36) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z7850,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z612,(R Z5374 u109 109),Z612,Z612⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5764 u109 109) u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u76 Z2286 76),(R Z6554 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3550⟩,⟨⟨(R u1 Z817 1),Z5462,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1635 80),(R Z5839 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6853,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R (R Z4478 u36 36) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4603 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5490 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5864 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z6957 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z270,(R Z5022 u107 107),Z270,Z270⟩,⟨Z1088,(R (R Z5607 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1879,(R Z6132 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z7659,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1296,(R (R (R Z5701 u36 36) u63 63) u127 127),Z1296,Z1296⟩,⟨(R u121 Z2117 121),(R Z6430 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u80 Z679 80),Z5397,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1475,Z5786,Z1475,Z1475⟩,⟨Z2408,(R Z6636 u104 104),Z2408,Z2408⟩,Z3691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4691 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,(R Z5509 u36 36),Z915,Z915⟩,⟨Z1740,Z5984,Z1740,Z1740⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7158 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z309 7),Z5045,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,(R Z6196 u28 28),Z1931,Z1931⟩,⟨(R u57 Z3034 57),(R (R Z7759 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z5316,Z493,Z493⟩,⟨Z1359,(R Z5723 u107 107),Z1359,Z1359⟩,⟨Z2187,Z6480,Z2187,Z2187⟩,Z3415⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5416 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1546 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R Z6682 u104 104) u116 116),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4946,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,Z6018,Z1760,Z1760⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7520 u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5218 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R Z5665 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7784,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5356 u36 36),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1389,Z5750,Z1389,Z1389⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,Z3500⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5447 u36 36),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1600 u87 87),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4331⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4992 u36 36),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1032,(R (R Z5576 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1814,Z6068,Z1814,Z1814⟩,⟨(R u57 Z2939 57),(R Z7596 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5256 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5685 u36 36) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2024 u104 104),Z6368,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3306 126)⟩,⟨⟨Z621,(R Z5378 u117 117),Z621,Z621⟩,⟨(R u76 Z1432 76),Z5769,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2308,(R (R Z6562 u28 28) u116 116),Z2308,Z2308⟩,Z3632⟩,⟨⟨(R u65 Z840 65),Z5467,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1641,Z5844,Z1641,Z1641⟩,⟨Z2619,Z6885,Z2619,Z2619⟩,(R Z4490 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4615 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5494,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),(R Z5869 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z6980 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z291,(R Z5026 u107 107),Z291,Z291⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5615,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,Z6148,Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z7734 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,(R (R Z5297 u63 63) u127 127),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5705 u36 36),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2140,Z6440,Z2140,Z2140⟩,Z3373⟩,⟨⟨Z685,Z5401,Z685,Z685⟩,⟨Z1497,(R (R Z5790 u107 107) u109 109),Z1497,Z1497⟩,⟨(R Z2426 u63 63),(R Z6648 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4707 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z5520 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,(R Z5992 u28 28),Z1746,Z1746⟩,⟨Z2825,(R Z7251 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z5051 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5650,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6212,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7765 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z519,Z5320,Z519,Z519⟩,⟨(R (R Z1365 u28 28) u155 155),Z5732,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2196,Z6492,Z2196,Z2196⟩,Z3427⟩,⟨⟨(R u71 Z742 71),(R Z5422 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1555,(R (R Z5807 u107 107) u117 117),Z1555,Z1555⟩,⟨(R u80 Z2499 80),Z6690,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R (R Z5551 u107 107) u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1764,Z6030,Z1764,Z1764⟩,⟨Z2888,Z7538,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),Z5224,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1208 u20 20),(R Z5669 u36 36),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1990 7),Z6272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),(R Z7790 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5361 u36 36),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1393,(R Z5755 u107 107),Z1393,Z1393⟩,⟨(R (R Z2268 u12 12) u36 36),Z6532,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3506⟩,⟨⟨(R u80 Z800 80),(R Z5452 u36 36),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5828 u109 109) u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2564,(R Z6754 u28 28),Z2564,Z2564⟩,Z4362⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4997 u36 36),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1047,(R Z5581 u117 117),Z1047,Z1047⟩,⟨Z1848,(R Z6082 u104 104),Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z7615,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5267 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5689 u36 36) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2046,(R Z6384 u104 104),Z2046,Z2046⟩,Z3319⟩,⟨⟨Z628,(R (R Z5382 u107 107) u109 109),Z628,Z628⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5773 u63 63) u127 127),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6576,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R (R Z5472 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1652 80),Z5850,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2626,Z6890,Z2626,Z2626⟩,(R Z4506 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5478 u107 107),Z859,Z859⟩,⟨(R u1 Z1672 1),(R (R Z5856 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6895,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5589 u36 36) u107 107),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z1868 u116 116),Z6104,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2951 121),(R (R Z7647 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z446,Z5275,Z446,Z446⟩,⟨(R u121 Z1274 121),(R (R Z5694 u36 36) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,Z3325⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5388 u107 107),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1458,(R Z5779 u117 117),Z1458,Z1458⟩,⟨(R u126 Z2391 126),(R Z6596 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z5500,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1720,Z5960,Z1720,Z1720⟩,⟨Z2677,Z7006,Z2677,Z2677⟩⟩,⟨⟨(R Z296 u69 69),Z5036,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1119,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1119,Z1119⟩,⟨(R (R Z1920 u69 69) u117 117),Z6172,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7747 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5306 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1338,Z5714,Z1338,Z1338⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨Z705,(R (R Z5407 u63 63) u127 127),Z705,Z705⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6664,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4730 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5525 u36 36),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1753,Z6004,Z1753,Z1753⟩,⟨(R Z2851 u63 63),Z7340,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z5193,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5656 u36 36),Z1182,Z1182⟩,⟨(R (R Z1971 u104 104) u118 118),Z6224,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7773,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5326 u63 63) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1376,(R (R Z5742 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2206,Z6508,Z2206,Z2206⟩,Z3445⟩,⟨⟨(R u71 Z751 71),(R (R Z5430 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u63 63),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2515 57),Z6708,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4962 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5562 u109 109) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1790 u36 36),Z6048,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7589 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5247 u36 36),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1224,(R (R Z5675 u36 36) u107 107),Z1224,Z1224⟩,⟨(R u7 Z1997 7),Z6292,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3209 126),(R Z7830 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,Z5371,Z599,Z599⟩,⟨(R u84 Z1425 84),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2283 76),(R Z6548 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3545⟩,⟨⟨(R u80 Z808 80),Z5457,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6818,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4586 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z881,(R (R (R Z5487 u63 63) u109 109) u127 127),Z881,Z881⟩,⟨(R u65 Z1689 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z6899 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z267,Z5019,Z267,Z267⟩,⟨Z1077,(R Z5596 u36 36),Z1077,Z1077⟩,⟨Z1873,Z6124,Z1873,Z1873⟩,⟨(R u121 Z2956 121),Z7653,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,(R (R (R Z5284 u63 63) u107 107) u127 127),Z460,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5698 u36 36) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6416,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3351⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5393 u109 109) u117 117),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5783 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2402,Z6628,Z2402,Z2402⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4674,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z5506,Z907,Z907⟩,⟨(R Z1734 u36 36),Z5974,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2732,Z7146,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5041 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1127 u118 118),(R (R Z5637 u63 63) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1924,Z6190,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z7754 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R (R Z5311 u63 63) u127 127),Z485,Z485⟩,⟨Z1352,(R Z5718 u107 107),Z1352,Z1352⟩,⟨Z2183,Z6472,Z2183,Z2183⟩,Z3390⟩,⟨⟨(R u7 Z722 7),(R Z5413 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1542 126),(R Z5799 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,(R Z6674 u104 104),Z2459,Z2459⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4936 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R Z5530 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,(R Z6012 u104 104),Z1757,Z1757⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7491 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z334,Z5212,Z334,Z334⟩,⟨Z1197,(R Z5661 u36 36),Z1197,Z1197⟩,⟨(R Z1975 u118 118),Z6244,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3120,Z7779,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5351 u63 63) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1385,(R (R Z5746 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2242,(R Z6516 u104 104),Z2242,Z2242⟩,Z3488⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5442 u63 63) u127 127),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1582,(R Z5817 u109 109),Z1582,Z1582⟩,⟨(R u121 Z2535 121),Z6717,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4978 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5570,Z1023,Z1023⟩,⟨Z1797,Z6058,Z1797,Z1797⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z7593 u28 28),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5252 u36 36),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1228,(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),Z1228,Z1228⟩,⟨(R u71 Z2021 71),Z6358,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),(R Z7852 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,Z5375,Z615,Z615⟩,⟨(R u84 Z1429 84),(R Z5766 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u76 Z2287 76),(R Z6556 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3609⟩,⟨⟨(R u1 Z823 1),(R (R Z5463 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z5840,Z1637,Z1637⟩,⟨(R Z2611 u118 118),Z6855,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z4482 u36 36) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4611 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),Z5491,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z6961 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z271,(R Z5023 u107 107),Z271,Z271⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5608 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1885,Z6134,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z7686,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z469 76),Z5292,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5702 u36 36) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),(R Z6432 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u80 Z680 80),Z5398,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1487,(R (R Z5787 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2412,Z6642,Z2412,Z2412⟩,Z3694⟩⟩,⟨⟨⟨Z35,Z4698,Z35,Z35⟩,⟨Z917,(R Z5513 u109 109),Z917,Z917⟩,⟨Z1741,Z5986,Z1741,Z1741⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7161 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z5046 u63 63) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1137 7),Z5645,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z6200,Z1937,Z1937⟩,⟨(R u121 Z3046 121),(R (R Z7762 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),Z5317,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1360,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1360,Z1360⟩,⟨Z2188,Z6484,Z2188,Z2188⟩,Z3422⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5417 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1547,(R Z5804 u107 107),Z1547,Z1547⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R Z6684 u104 104) u116 116),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4948 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z5548,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,Z6020,Z1761,Z1761⟩,⟨Z2878,(R Z7527 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z5219,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5666 u36 36),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z6260,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3195 126),(R Z7785 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5357 u36 36),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1390,(R (R Z5751 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2254,(R Z6526 u116 116),Z2254,Z2254⟩,Z3501⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5448 u36 36),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5823 u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6721 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4993 u36 36) u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1038,(R Z5577 u117 117),Z1038,Z1038⟩,⟨(R Z1815 u107 107),Z6072,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2940 57),Z7597,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5257 u36 36) u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6376,Z2038,Z2038⟩,(R Z3315 u127 127)⟩,⟨⟨Z623,Z5379,Z623,Z623⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5770 u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2310,(R Z6566 u28 28),Z2310,Z2310⟩,Z3633⟩,⟨⟨(R u65 Z843 65),Z5468,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1642 80),(R (R Z5846 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,(R Z4494 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5496,Z897,Z897⟩,⟨(R u65 Z1704 65),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z6990 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z292,(R Z5027 u107 107),Z292,Z292⟩,⟨Z1103,(R (R Z5616 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1895,(R Z6150 u104 104),Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R Z7735 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z476,(R Z5299 u117 117),Z476,Z476⟩,⟨Z1322,(R (R (R Z5706 u36 36) u63 63) u127 127),Z1322,Z1322⟩,⟨Z2145,(R Z6444 u116 116),Z2145,Z2145⟩,Z3375⟩,⟨⟨(R u80 Z689 80),(R (R Z5402 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1498,(R (R Z5791 u107 107) u109 109),Z1498,Z1498⟩,⟨(R Z2427 u63 63),Z6652,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4709 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z5521 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1749,Z5994,Z1749,Z1749⟩,⟨Z2826,(R Z7253 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,(R Z6214 u104 104),Z1955,Z1955⟩,⟨Z3071,(R (R Z7766 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z522 76),Z5321,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1369,(R (R Z5737 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2197,(R Z6494 u28 28),Z2197,Z2197⟩,Z3428⟩,⟨⟨(R u71 Z745 71),(R Z5423 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1556,(R Z5808 u107 107),Z1556,Z1556⟩,⟨(R Z2501 u104 104),Z6692,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4956,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R Z5553 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨Z2897,Z7565,Z2897,Z2897⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5227 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1219 84),(R Z5670 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1992 7),(R Z6276 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),Z7793,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1421,(R Z5756 u107 107),Z1421,Z1421⟩,⟨Z2279,(R Z6534 u28 28),Z2279,Z2279⟩,Z3517⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z5453 u36 36) u63 63) u127 127),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1606,(R Z5829 u109 109),Z1606,Z1606⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4999 u36 36),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1049,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1049,Z1049⟩,⟨Z1853,(R Z6084 u104 104),Z1853,Z1853⟩,⟨(R u57 Z2947 57),(R Z7630 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5268 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5690 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u36 36),Z6390,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3320⟩,⟨⟨Z631,(R Z5383 u107 107),Z631,Z631⟩,⟨(R u84 Z1438 84),Z5774,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6580,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R (R Z5473 u107 107) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1654,(R (R Z5851 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2630,(R Z6891 u28 28),Z2630,Z2630⟩,(R (R (R Z4510 u36 36) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4577,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5480 u63 63) u107 107) u127 127),Z864,Z864⟩,⟨(R u1 Z1674 1),(R Z5858 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,(R Z6896 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5014,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5591 u36 36),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6108,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z7648 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,(R (R Z5276 u63 63) u127 127),Z450,Z450⟩,⟨(R u121 Z1276 121),(R Z5695 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z6408,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1459,Z5780,Z1459,Z1459⟩,⟨(R u126 Z2393 126),Z6600,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R (R Z5502 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7027 u104 104),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z297 u69 69),Z5037,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1124 u118 118),(R (R Z5628 u109 109) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6180,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z3018,(R Z7750 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z482 76),(R Z5308 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1339,Z5715,Z1339,Z1339⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6460,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u7 Z716 7),Z5409,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1536 126),(R Z5796 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6666 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4922,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z5526 u36 36),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,⟨Z2857,(R Z7358 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R Z5199 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R Z5657 u36 36),Z1184,Z1184⟩,⟨(R Z1972 u104 104),(R Z6228 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7774 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z574 76),Z5334,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1378,(R Z5743 u117 117),Z1378,Z1378⟩,⟨Z2207,Z6510,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5431 u36 36),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1578 u63 63),(R Z5814 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2518 57),(R Z6710 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4266 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4963,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5563 u109 109),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1791,Z6052,Z1791,Z1791⟩,⟨Z2913,(R Z7590 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z387,(R Z5248 u36 36),Z387,Z387⟩,⟨(R u84 Z1225 84),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2016 71),Z6352,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7831,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z606,(R (R Z5372 u63 63) u127 127),Z606,Z606⟩,⟨(R u76 Z1426 76),(R Z5761 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2284 76),(R (R Z6550 u28 28) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3546⟩,⟨⟨Z811,Z5458,Z811,Z811⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,(R Z6841 u28 28),Z2596,Z2596⟩,(R Z4470 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4594 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z5488,Z882,Z882⟩,⟨(R u65 Z1692 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6900,Z2658,Z2658⟩⟩,⟨⟨Z268,(R (R Z5020 u63 63) u127 127),Z268,Z268⟩,⟨Z1079,(R (R (R Z5597 u36 36) u63 63) u127 127),Z1079,Z1079⟩,⟨Z1876,Z6126,Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z7657,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5285 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1282,(R Z5699 u36 36),Z1282,Z1282⟩,⟨(R u57 Z2102 57),Z6424,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3352⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5395 u109 109),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5784 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2405,Z6632,Z2405,Z2405⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z5507 u63 63) u127 127),Z909,Z909⟩,⟨(R Z1735 u36 36),Z5976,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2735,(R Z7147 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z5042,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u118 118),(R Z5639 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1925,Z6192,Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z7755 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,(R (R Z5312 u63 63) u127 127),Z486,Z486⟩,⟨Z1353,(R Z5719 u107 107),Z1353,Z1353⟩,⟨Z2185,(R Z6474 u104 104),Z2185,Z2185⟩,Z3412⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6678 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4937,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5531 u36 36) u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,Z6014,Z1758,Z1758⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7492,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z5215,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R (R (R Z5662 u36 36) u63 63) u127 127),Z1198,Z1198⟩,⟨(R (R Z1976 u104 104) u118 118),Z6248,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3121 u116 116),(R Z7780 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5353 u36 36),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1387,(R Z5748 u117 117),Z1387,Z1387⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,Z3489⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5444 u36 36),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1585,(R (R Z5819 u109 109) u117 117),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6718,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4322 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R Z5571 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1803,Z6060,Z1803,Z1803⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z7594 u28 28),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5253 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u87 87),(R (R Z5680 u36 36) u109 109),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u71 Z2022 71),Z6360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3304 126)⟩,⟨⟨Z618,Z5376,Z618,Z618⟩,⟨(R u76 Z1430 76),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2288 76),(R Z6558 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3610⟩,⟨⟨(R u1 Z825 1),(R Z5464 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u80 Z1638 80),Z5841,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6882,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4485 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4613 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z5492,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6976,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z289,(R Z5024 u107 107),Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5610,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z6136,Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z7693 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5294 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5703 u36 36) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6436,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3359⟩,⟨⟨(R u80 Z681 80),(R Z5399 u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1495,(R (R Z5788 u63 63) u127 127),Z1495,Z1495⟩,⟨Z2423,Z6644,Z2423,Z2423⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5517 u117 117),Z935,Z935⟩,⟨Z1743,Z5988,Z1743,Z1743⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7165 u104 104) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z314 7),Z5048,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6204,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),(R Z7763 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5318 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5730 u109 109),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2191,(R Z6486 u116 116),Z2191,Z2191⟩,Z3424⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5419 u36 36),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1553,(R Z5805 u107 107),Z1553,Z1553⟩,⟨(R u80 Z2487 80),(R Z6686 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4951 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z5549,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1762,(R Z6022 u116 116),Z1762,Z1762⟩,⟨Z2884,Z7532,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),Z5220,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R Z5667 u36 36),Z1206,Z1206⟩,⟨(R u7 Z1986 7),Z6264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3198 126),(R Z7788 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5358 u36 36),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1391,(R (R Z5752 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6528 u116 116),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3503⟩,⟨⟨(R u80 Z798 80),(R Z5449 u36 36),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5826 u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2556 u117 117),Z6730,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4995 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,Z5578,Z1044,Z1044⟩,⟨(R Z1817 u107 107),Z6076,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),(R Z7603 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5259 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R Z5687 u36 36),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,Z6380,Z2044,Z2044⟩,Z3317⟩,⟨⟨Z625,Z5380,Z625,Z625⟩,⟨(R u84 Z1435 84),Z5771,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2313,(R Z6568 u28 28),Z2313,Z2313⟩,Z3635⟩,⟨⟨(R u65 Z845 65),(R Z5469 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1646 80),(R Z5848 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,(R (R Z4498 u36 36) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z5497,Z899,Z899⟩,⟨Z1706,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1706,Z1706⟩,⟨Z2667,(R Z6997 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z293,(R (R (R Z5028 u63 63) u107 107) u127 127),Z293,Z293⟩,⟨Z1105,(R Z5618 u107 107),Z1105,Z1105⟩,⟨Z1897,(R Z6152 u104 104),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7738 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z5301,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,(R (R (R Z5707 u36 36) u63 63) u127 127),Z1331,Z1331⟩,⟨Z2151,Z6448,Z2151,Z2151⟩,Z3378⟩,⟨⟨(R u80 Z692 80),Z5403,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1499,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1499,Z1499⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6654 u104 104),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4721,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z5522 u36 36),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1750,Z5996,Z1750,Z1750⟩,⟨Z2848,(R Z7254 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z5054,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R Z6216 u104 104),Z1957,Z1957⟩,⟨Z3079,(R Z7767 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z525 76),Z5322,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,Z5738,Z1372,Z1372⟩,⟨Z2198,(R Z6496 u28 28),Z2198,Z2198⟩,Z3430⟩,⟨⟨(R u71 Z746 71),Z5426,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1558,Z1558⟩,⟨Z2507,(R Z6694 u116 116),Z2507,Z2507⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4957 u107 107),Z88,Z88⟩,⟨(R u84 Z1013 84),(R Z5556 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1779,Z6036,Z1779,Z1779⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7568 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5239 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1993 7),Z6280,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),(R Z7794 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5363,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u84 Z1422 84),(R (R Z5757 u107 107) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2280,(R Z6536 u28 28),Z2280,Z2280⟩,Z3519⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5454,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6794,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5000 u36 36),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1054,(R (R Z5585 u63 63) u127 127),Z1054,Z1054⟩,⟨(R (R Z1865 u104 104) u116 116),Z6092,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7631,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z431 65),Z5270,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5691 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u36 36),Z6392,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3321⟩,⟨⟨(R Z646 u69 69),(R Z5384 u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u76 Z1439 76),Z5776,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),(R Z6584 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨(R u65 Z853 65),(R Z5474 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R (R Z5852 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2631,Z6892,Z2631,Z2631⟩,(R Z4554 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R Z5483 u109 109),Z869,Z869⟩,⟨(R u1 Z1675 1),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2655,Z6897,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5015,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5593 u36 36),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6118,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2954 121),(R Z7649 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z457,(R Z5279 u107 107),Z457,Z457⟩,⟨(R u121 Z1277 121),(R Z5696 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3327⟩,⟨⟨Z652,(R Z5390 u109 109),Z652,Z652⟩,⟨Z1461,Z5781,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6604,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4669 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R Z5503 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1731,Z5964,Z1731,Z1731⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7097 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z298 u69 69),(R Z5038 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1125 u118 118),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6184,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7751 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R (R (R Z5309 u63 63) u117 117) u127 127),Z483,Z483⟩,⟨Z1340,(R (R Z5716 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2164,Z6464,Z2164,Z2164⟩,Z3386⟩,⟨⟨(R u7 Z719 7),Z5410,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),(R Z5797 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6668 u116 116),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4925 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5527 u36 36),Z958,Z958⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨(R (R Z2872 u117 117) u127 127),Z7367,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5207 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R Z5658 u36 36),Z1191,Z1191⟩,⟨(R (R Z1973 u104 104) u118 118),Z6232,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z3118 u116 116),Z7775,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5336 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,Z5744,Z1381,Z1381⟩,⟨Z2208,Z6512,Z2208,Z2208⟩,Z3447⟩,⟨⟨(R u80 Z787 80),Z5433,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1579 u63 63),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2522 57),(R Z6712 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4965 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1792,Z6054,Z1792,Z1792⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),(R Z7591 u28 28),(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5249 u36 36) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R (R Z5677 u36 36) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3301 126),(R Z7845 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,(R Z5373 u107 107),Z609,Z609⟩,⟨Z1427,(R Z5762 u109 109),Z1427,Z1427⟩,⟨Z2285,(R (R Z6552 u28 28) u104 104),Z2285,Z2285⟩,Z3547⟩,⟨⟨(R u1 Z814 1),Z5459,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,Z5838,Z1634,Z1634⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6844 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R Z4474 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4602 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,Z5489,Z884,Z884⟩,⟨(R u65 Z1694 65),(R Z5863 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6951,Z2659,Z2659⟩⟩,⟨⟨Z269,(R (R Z5021 u107 107) u109 109),Z269,Z269⟩,⟨Z1082,Z5606,Z1082,Z1082⟩,⟨Z1877,Z6128,Z1877,Z1877⟩,⟨(R u121 Z2958 121),(R Z7658 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5290 u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1288,(R Z5700 u36 36),Z1288,Z1288⟩,⟨Z2105,Z6428,Z2105,Z2105⟩,Z3353⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2406,(R Z6634 u104 104),Z2406,Z2406⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R Z5508 u63 63) u127 127),Z910,Z910⟩,⟨Z1739,Z5980,Z1739,Z1739⟩,⟨Z2738,(R Z7156 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z308 7),(R Z5043 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5641,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,(R Z6194 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R Z7756 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,(R Z5315 u36 36),Z491,Z491⟩,⟨Z1358,(R Z5722 u107 107),Z1358,Z1358⟩,⟨Z2186,(R Z6476 u104 104),Z2186,Z2186⟩,Z3413⟩,⟨⟨(R u7 Z725 7),Z5415,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),(R Z5802 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6680 u104 104),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4941,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z5534 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1759,Z6016,Z1759,Z1759⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7510 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z5216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R (R Z5663 u36 36) u107 107),Z1202,Z1202⟩,⟨Z1977,Z6252,Z1977,Z1977⟩,⟨(R Z3123 u116 116),(R Z7782 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5354 u36 36) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1388,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨Z2245,Z6520,Z2245,Z2245⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5445 u36 36) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1591,(R Z5820 u109 109),Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z6719,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4329⟩⟩,⟨⟨⟨Z141,(R (R Z4990 u63 63) u127 127),Z141,Z141⟩,⟨Z1030,Z5575,Z1030,Z1030⟩,⟨(R Z1813 u107 107),(R Z6064 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R Z7595 u28 28) u116 116),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5255 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5682 u36 36) u109 109),Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z6364 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3305 126)⟩,⟨⟨Z620,Z5377,Z620,Z620⟩,⟨(R u84 Z1431 84),Z5768,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2289 u107 107),(R Z6560 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3613⟩,⟨⟨(R u1 Z827 1),Z5466,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u80 Z1640 80),(R (R Z5842 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,(R Z4486 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4614 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R Z5493 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z6977 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z290,(R (R Z5025 u107 107) u117 117),Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5614,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6144,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z7723 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z472,Z5296,Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,Z3372⟩,⟨⟨Z683,Z5400,Z683,Z683⟩,⟨Z1496,(R (R Z5789 u107 107) u109 109),Z1496,Z1496⟩,⟨(R Z2425 u63 63),(R Z6646 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4706 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z5519,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,(R Z5990 u28 28),Z1744,Z1744⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7217 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5050 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6208,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),(R (R Z7764 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5319 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2194,(R Z6488 u116 116),Z2194,Z2194⟩,Z3425⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5420,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1554,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨(R u80 Z2493 80),(R Z6688 u104 104),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4954 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1763,Z6028,Z1763,Z1763⟩,⟨Z2885,(R Z7537 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5221 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R (R Z5668 u36 36) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),Z6268,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3199 126),(R (R Z7789 u104 104) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5360 u36 36),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1392,(R Z5754 u107 107),Z1392,Z1392⟩,⟨(R (R Z2267 u12 12) u36 36),Z6530,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3505⟩,⟨⟨(R u80 Z799 80),(R Z5451 u36 36),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2560,(R Z6746 u116 116),Z2560,Z2560⟩,Z4350⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4996 u36 36),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1046,(R (R Z5580 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1846,Z6080,Z1846,Z1846⟩,⟨(R u57 Z2945 57),Z7604,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5266,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z5688 u36 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2045,(R Z6382 u104 104),Z2045,Z2045⟩,Z3318⟩,⟨⟨Z626,(R (R Z5381 u63 63) u127 127),Z626,Z626⟩,⟨(R u76 Z1436 76),Z5772,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6572,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3637⟩,⟨⟨(R u65 Z847 65),Z5470,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1649 80),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2625,Z6889,Z2625,Z2625⟩,(R Z4502 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4633 u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R (R Z5498 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R (R Z5872 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2668,Z7002,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u69 69),(R Z5030 u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,(R Z5619 u107 107),Z1108,Z1108⟩,⟨Z1898,Z6160,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5302 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1336,(R Z5708 u107 107),Z1336,Z1336⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6450,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3380⟩,⟨⟨(R u80 Z693 80),Z5405,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 Z1530 126),(R (R Z5793 u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6656 u104 104),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5523 u36 36) u107 107),Z943,Z943⟩,⟨Z1751,Z5998,Z1751,Z1751⟩,⟨(R Z2849 u63 63),(R (R Z7255 u28 28) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5055 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5654 u36 36) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1959,Z6218,Z1959,Z1959⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7769,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z531,(R Z5323 u117 117),Z531,Z531⟩,⟨Z1373,Z5740,Z1373,Z1373⟩,⟨Z2200,Z6500,Z2200,Z2200⟩,Z3441⟩,⟨⟨(R u71 Z748 71),(R Z5427 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1559,(R (R Z5811 u107 107) u117 117),Z1559,Z1559⟩,⟨(R u57 Z2509 57),(R Z6704 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4960,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5557 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1787 u36 36),Z6040,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7578 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5245,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1221 84),(R (R Z5673 u36 36) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1995 7),Z6284,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),Z7795,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5364 u107 107),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u76 Z1423 76),(R Z5758 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2281 76),(R Z6542 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5455 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5832 u109 109) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6795,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4374 u36 36)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5586 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1866 u104 104),Z6100,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7641 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z5273 u117 117),Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,(R Z6394 u116 116),Z2054,Z2054⟩,Z3322⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5386 u107 107) u117 117),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5777,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2388 126),Z6590,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645⟩,⟨⟨(R u65 Z854 65),(R Z5475 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5853 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z4561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35072 ok35072)
