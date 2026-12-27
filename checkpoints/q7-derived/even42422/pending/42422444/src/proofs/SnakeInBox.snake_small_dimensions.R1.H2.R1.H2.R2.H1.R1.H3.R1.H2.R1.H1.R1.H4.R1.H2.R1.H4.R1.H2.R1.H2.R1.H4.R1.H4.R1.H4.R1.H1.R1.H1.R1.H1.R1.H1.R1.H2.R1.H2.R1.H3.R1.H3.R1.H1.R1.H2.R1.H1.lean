import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24529 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130514566271811592) (lf 155653) (lf 155653)) (node (lf 169328146415636) (lf 1071933684510670860) (lf 169328146415636) (lf 169328146415636)) (lf 6510338139) (lf 3359031)) (node (node (lf 1695889) (lf 137999044624410) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 936833390257684506) (lf 1581121) (lf 1581121)) (lf 61029808365639) (lf 3408255)) (node (node (lf 981871590655615122) (lf 138002266783818) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 128107132035269) (lf 7969876249829001691198) (lf 128107132035269) (lf 128107132035269)) (lf 131407076245678) (lf 125358016593996)) (node (node (lf 125355399856260) (lf 828743704423596040) (lf 125355399856260) (lf 125355399856260)) (lf 16040730831) (lf 17248821441) (lf 126456722931776))) (node (node (node (lf 1409359877) (lf 134702523580428) (lf 1409359877) (lf 1409359877)) (node (lf 135802505322647) (lf 1044936278552674324) (lf 135802505322647) (lf 135802505322647)) (lf 53332690018385) (lf 3162439)) (node (node (lf 10403094675) (lf 138002265882656) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 114354578571296) (lf 14161584323) (lf 14161584323)) (lf 8121032805) (lf 8412535038512355262492)) (node (node (lf 86321998758028) (lf 1103509464806129726) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979639883) (lf 999917870841004102) (lf 58829979639883) (lf 58829979639883)) (lf 2023635) (lf 100067101294636)) (node (node (lf 15772000419) (lf 7969876220142187741192) (lf 15772000419) (lf 15772000419)) (lf 123709085524113) (lf 3260681) (lf 8634112164368642523208))) (node (node (node (lf 11074183301) (lf 134702523645972) (lf 11074183301) (lf 11074183301)) (node (lf 105015911276699) (lf 828753600967917590) (lf 105015911276699) (lf 105015911276699)) (lf 7181475939) (lf 3490135)) (node (node (lf 12282159251) (lf 1103500666968145956) (lf 12282159251) (lf 12282159251)) (node (lf 1026932878649893058) (lf 855785095410728998) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 199018987479114) (lf 112161729380396)) (node (node (lf 10671579287) (lf 134704670638150) (lf 10671579287) (lf 10671579287)) (lf 44535388921925) (lf 206716307046488) (lf 8412553067204515938358)) (node (node (lf 103915460010125) (lf 7010429357724455305228) (lf 103915460010125) (lf 103915460010125)) (lf 5973270551) (lf 3162391) (lf 136354475212896))) (node (node (node (lf 112710479126669) (lf 138001058545686) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341815) (lf 1071939182068809750) (lf 4228341815) (lf 4228341815)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 972878684649324680) (lf 1103496269055787046) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 44535120453641) (lf 972885284000301124) (lf 44535120453641) (lf 44535120453641)) (lf 7449960527) (lf 126456320278586)) (node (node (lf 1351843) (lf 1130525566220091472) (lf 1351843) (lf 1351843)) (lf 1062963875027697804) (lf 2056429) (lf 7379562422871689527354)) (node (node (lf 532527) (lf 972854491231813644) (lf 532527) (lf 532527)) (lf 6107521051) (lf 3211559) (lf 1130488177992351752)))) (node (node (node (node (lf 548883) (lf 1130522262853320712) (lf 548883) (lf 548883)) (node (lf 1396149973036711974) (lf 7674521155976508391444) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 778271) (lf 3391803)) (node (node (lf 113261375897744) (lf 1103509462390210586) (lf 113261375897744) (lf 113261375897744)) (node (lf 106115624304824) (lf 107764488110112) (lf 106115624304824) (lf 106115624304824)) (lf 135805726957799) (lf 94568469331996)) (node (node (lf 1286173) (lf 134705745166440) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 8781623061066245931070) (lf 128106595131529) (lf 128106595131529)) (lf 909393) (lf 1867876)) (node (node (lf 1324087980348203042) (lf 828753600028393480) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1071978771065200842) (lf 3252619) (lf 8634058116775067467840))) (node (node (node (lf 2483134469) (lf 1103492968776024076) (lf 2483134469) (lf 2483134469)) (node (lf 9076626847213796245654) (lf 936830091722801172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510223393) (lf 3293511)) (node (node (lf 12013723795) (lf 134705744511008) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 130849266253856) (lf 1613893) (lf 1613893)) (lf 13282196222757368004680) (lf 105563585773596)) (node (node (lf 103364630315148) (lf 138001863196740) (lf 103364630315148) (lf 103364630315148)) (node (lf 120410416455883) (lf 8560262138778398425162) (lf 120410416455883) (lf 120410416455883)) (lf 2056371) (lf 112161729380396)) (node (node (lf 15772115107) (lf 1044909887320539144) (lf 15772115107) (lf 15772115107)) (lf 1008921229322190992) (lf 3195149) (lf 125358016593996))) (node (node (node (lf 17716813828) (lf 1103496267847827476) (lf 17716813828) (lf 17716813828)) (node (lf 12953559227) (lf 1044936278686892054) (lf 12953559227) (lf 12953559227)) (lf 15504023779) (lf 3424613)) (node (node (lf 12416376981) (lf 1103512761596231716) (lf 12416376981) (lf 12416376981)) (node (lf 1026932878448541828) (lf 936849888703545382) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15772442827) (lf 128654404042796)) (node (node (lf 14966579351) (lf 134705744511046) (lf 14966579351) (lf 14966579351)) (lf 42336231399437) (lf 141303956300009) (lf 105565330604086)) (node (node (lf 385063) (lf 7674512144379207122956) (lf 385063) (lf 385063)) (lf 1777753) (lf 3326231) (lf 128658296356966))) (node (node (node (lf 112711552835717) (lf 137998776188950) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691405495) (lf 7969930271034297679894) (lf 106115691405495) (lf 106115691405495)) (lf 130307766132933) (lf 3252619)) (node (node (lf 50029859659795) (lf 1103503965637296166) (lf 50029859659795) (lf 50029859659795)) (node (lf 48933703852101) (lf 127555697705030) (lf 48933703852101) (lf 48933703852101)) (lf 7449927727) (lf 1572928)) (node (node (lf 12013854883) (lf 1103503968992739416) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 2105533) (lf 8633941019886220738618)) (node (node (lf 450611) (lf 882806691430170636) (lf 450611) (lf 450611)) (lf 122610245001371) (lf 3326247) (lf 1130493675550572552)))) (node (node (node (node (lf 1335429) (lf 1130531058946473992) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 81368558338068) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708908190) (lf 3375425)) (node (node (lf 114358941221000) (lf 134701314785312) (lf 114358941221000) (lf 114358941221000)) (node (lf 140750441922744) (lf 127555697704992) (lf 140750441922744) (lf 140750441922744)) (lf 1108016365787996386) (lf 128653330300956)) (node (node (lf 1946378261) (lf 1130511271360757822) (lf 1946378261) (lf 1946378261)) (node (lf 128107668906121) (lf 1071964470836248644) (lf 128107668906121) (lf 128107668906121)) (lf 203416228479026) (lf 128657491050586)) (node (node (lf 127005875298467) (lf 936849886690279432) (lf 127005875298467) (lf 127005875298467)) (lf 6510223433) (lf 3350935) (lf 119860189937736))) (node (node (node (lf 4630814725) (lf 1103509461450686476) (lf 4630814725) (lf 4630814725)) (node (lf 16711622839) (lf 7969930269934786052116) (lf 16711622839) (lf 16711622839)) (lf 141302345490641) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 134702523777060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940561512599404548) (lf 1044953867785797664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 136904835899593) (lf 123155772080156)) (node (node (lf 4228128799) (lf 1103509465208782916) (lf 4228128799) (lf 4228128799)) (lf 129207314784459) (lf 9224480056518695862450) (lf 126455380754476)) (node (node (lf 128655344107682) (lf 8560262102494514708488) (lf 128655344107682) (lf 128655344107682)) (lf 745555) (lf 3162383) (lf 8634112166567665778764))) (node (node (node (lf 13490069641) (lf 1130525562193559572) (lf 13490069641) (lf 13490069641)) (node (lf 12953559197) (lf 8560145016600784257046) (lf 12953559197) (lf 12953559197)) (lf 15772475619) (lf 3391851)) (node (node (lf 14564139159) (lf 1103486373450989606) (lf 14564139159) (lf 14564139159)) (node (lf 12027736546106405347394) (lf 1071957877524906022) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 15906726061) (lf 1490998)) (node (node (lf 1297071879269629980) (lf 1130517869235929162) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 114912724082885) (lf 9445854497302812360888) (lf 112162400469046)) (node (node (lf 7449468967) (lf 8781316788803793485836) (lf 7449468967) (lf 7449468967)) (lf 66526963769417) (lf 3277083) (lf 8634112174264247173210))) (node (node (node (lf 918828891648401540) (lf 1103503964563554326) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015911309487) (lf 8560262110191096102934) (lf 105015911309487) (lf 105015911309487)) (lf 9003074085041039229092) (lf 3449251)) (node (node (lf 102815008792731) (lf 1103512761730449446) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729259970569) (lf 999913478834339920) (lf 57729259970569) (lf 57729259970569)) (lf 61030076833871) (lf 126456722931776)) (node (node (lf 1351717) (lf 1130534362850115672) (lf 1351717) (lf 1351717)) (lf 5302214727) (lf 1153058959936815292) (lf 128655343566906)) (node (node (lf 12550856883) (lf 1044936278015803404) (lf 12550856883) (lf 12550856883)) (lf 1126020317460381850) (lf 3244337) (lf 138001058430984)))) (node (node (node (node (lf 1597603) (lf 1130484879725854732) (lf 1597603) (lf 1597603)) (node (lf 105015642841255) (lf 828753600833699860) (lf 105015642841255) (lf 105015642841255)) (lf 122610177917086) (lf 3547567)) (node (node (lf 3422724115) (lf 134703328296992) (lf 3422724115) (lf 3422724115)) (node (lf 5033730115) (lf 972885277557686304) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 94568469331996)) (node (node (lf 1946329101) (lf 1130517868430622782) (lf 1946329101) (lf 1946329101)) (node (lf 1044953874296242312) (lf 972891874627551302) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2007251) (lf 128658162139236)) (node (node (lf 126456052375714) (lf 7231979435594699227144) (lf 126456052375714) (lf 126456052375714)) (lf 123709085573321) (lf 3383707) (lf 136352864600136))) (node (node (node (lf 13221568645) (lf 1130488178797658132) (lf 13221568645) (lf 13221568645)) (node (lf 172627486793778) (lf 8559982887014198624278) (lf 172627486793778) (lf 172627486793778)) (lf 140752589668560) (lf 3211601)) (node (node (lf 10537312389) (lf 134701180829732) (lf 10537312389) (lf 10537312389)) (node (lf 125907840344261) (lf 909828290805055524) (lf 125907840344261) (lf 125907840344261)) (lf 136355080077512) (lf 100067101294636)) (node (node (lf 6375596059) (lf 134703730999366) (lf 6375596059) (lf 6375596059)) (lf 1053962173398221003) (lf 16712130743) (lf 7379535399074901999670)) (node (node (lf 164929764360204) (lf 666609712812425228) (lf 164929764360204) (lf 164929764360204)) (lf 14698569875) (lf 3293455) (lf 128657491050586))) (node (node (node (lf 1207006483456303108) (lf 1103472078725873686) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 35738356244527) (lf 8781532967083465801750) (lf 35738356244527) (lf 35738356244527)) (lf 15772442787) (lf 3285391)) (node (node (lf 14564139145) (lf 134701315047462) (lf 14564139145) (lf 14564139145)) (node (lf 57729259987013) (lf 972881985465417790) (lf 57729259987013) (lf 57729259987013)) (lf 1067481769849749676) (lf 105565599039546)) (node (node (lf 1297089473536073756) (lf 1103509465611436106) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 130306155323589) (lf 2056427) (lf 126456051843126)) (node (node (lf 1958063) (lf 7969669056758351577100) (lf 1958063) (lf 1958063)) (lf 16711885001) (lf 3277089) (lf 1130480481410842632))) (node (node (node (lf 647215) (lf 137999044313114) (lf 647215) (lf 647215)) (node (lf 864796144299327646) (lf 828753601236353050) (lf 864796144299327646) (lf 864796144299327646)) (lf 1892455) (lf 3219847)) (node (node (lf 120409073885339) (lf 134703329247300) (lf 120409073885339) (lf 120409073885339)) (node (lf 57730333745161) (lf 1071975470918910040) (lf 57730333745161) (lf 57730333745161)) (lf 131407344877774) (lf 125357748158536)) (node (node (lf 125905692565637) (lf 1130534363923857512) (lf 125905692565637) (lf 125905692565637)) (lf 7449731143) (lf 25636356158) (lf 112163071557696)) (node (node (lf 12550824083) (lf 8781532961585907662860) (lf 12550824083) (lf 12550824083)) (lf 794701) (lf 3391797) (lf 1130511267736879112))))) (node (node (node (node (node (lf 286725) (lf 1103496267042521096) (lf 286725) (lf 286725)) (node (lf 20669825044) (lf 7969930265536739541004) (lf 20669825044) (lf 20669825044)) (lf 794719) (lf 3424567)) (node (node (lf 1433759) (lf 1130514567479771162) (lf 1433759) (lf 1433759)) (node (lf 4362592289) (lf 1044919782925189146) (lf 4362592289) (lf 4362592289)) (lf 61029808136231) (lf 3441023)) (node (node (lf 981886983952629915) (lf 134704134553680) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 114912455598217) (lf 936853181466984510) (lf 114912455598217) (lf 114912455598217)) (lf 1076488969238724782) (lf 128656551526476)) (node (node (lf 1026915284114751620) (lf 828747002958528520) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966972619) (lf 141303889002688) (lf 128655746220096))) (node (node (node (lf 2483101701) (lf 1130507969470382092) (lf 2483101701) (lf 2483101701)) (node (lf 135801968320663) (lf 882786895523250196) (lf 135801968320663) (lf 135801968320663)) (lf 53332690018337) (lf 3211591)) (node (node (lf 12013707411) (lf 138002668584992) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 118753161953312) (lf 15235326147) (lf 15235326147)) (lf 7047258185) (lf 7084387479601361141788)) (node (node (lf 103364630364308) (lf 1130531062570352702) (lf 103364630364308) (lf 103364630364308)) (node (lf 12175256455500821782594) (lf 1044953867785797702) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2023603) (lf 102266124582956)) (node (node (lf 15772115117) (lf 8560172030501967134728) (lf 15772115117) (lf 15772115117)) (lf 1008921229322191048) (lf 3293449) (lf 9150620998433449492552))) (node (node (node (lf 13221666949) (lf 138001058529300) (lf 13221666949) (lf 13221666949)) (node (lf 12819325083) (lf 882806692101259286) (lf 12819325083) (lf 12819325083)) (lf 6778806339) (lf 3318163)) (node (node (lf 12282224791) (lf 1103503965503078436) (lf 12282224791) (lf 12282224791)) (node (lf 918844288368394372) (lf 882806693175001126) (lf 918844288368394372) (lf 918844288368394372)) (lf 199018786078794) (lf 1409068)) (node (node (lf 12819095707) (lf 138003205521478) (lf 12819095707) (lf 12819095707)) (lf 5436448843) (lf 25233924200) (lf 8633913996089433210934)) (node (node (lf 130303739076749) (lf 7231790286609372577804) (lf 130303739076749) (lf 130303739076749)) (lf 6376022039) (lf 3227927) (lf 126459138850916))) (node (node (node (lf 112711552868493) (lf 1130507970141470742) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309039) (lf 7674755344256643710998) (lf 4228309039) (lf 4228309039)) (lf 1603338648727093284) (lf 3359091)) (node (node (lf 118759605059720) (lf 1130517866820010022) (lf 118759605059720) (lf 118759605059720)) (node (lf 57730333745223) (lf 1071964475802632260) (lf 57730333745223) (lf 57730333745223)) (lf 7449960495) (lf 128655343566906)) (node (node (lf 12013838499) (lf 1103509466014089296) (lf 12013838499) (lf 12013838499)) (lf 1062962225558880396) (lf 2056381) (lf 7527136375461634375738)) (node (node (lf 532525) (lf 1071933684510359564) (lf 532525) (lf 532525)) (lf 52232909840411) (lf 3227943) (lf 134699301470216)))) (node (node (node (node (lf 548899) (lf 1103503963624030216) (lf 548899) (lf 548899)) (node (lf 1396149973036711958) (lf 8559964871516177481748) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 123710025195727) (lf 3522875)) (node (node (lf 9731940489) (lf 1130531060154433562) (lf 9731940489) (lf 9731940489)) (node (lf 1153027620231151800) (lf 12348604448) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407277777063) (lf 100066027552796)) (node (node (lf 18143888236565) (lf 138004280049768) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107668971721) (lf 8781695118660283990078) (lf 128107668971721) (lf 128107668971721)) (lf 860241) (lf 1884262)) (node (node (lf 1324114368627269666) (lf 855785093397463048) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1712209) (lf 3285391) (lf 8634112159970596012096))) (node (node (node (lf 4630618117) (lf 1103496267310956556) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 972858889278636052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287299617) (lf 3342663)) (node (node (lf 14161207443) (lf 138004682096672) (lf 14161207443) (lf 14161207443)) (node (lf 55530505183301) (lf 972891874627551264) (lf 55530505183301) (lf 55530505183301)) (lf 136904835916005) (lf 8043681221830785957916)) (node (node (lf 1302559) (lf 1103496271069052996) (lf 1302559) (lf 1302559)) (node (lf 129206509478091) (lf 8560262142076933308496) (lf 129206509478091) (lf 129206509478091)) (lf 1859795) (lf 119858310889516)) (node (node (lf 102266259734690) (lf 7969930263337716285448) (lf 102266259734690) (lf 102266259734690)) (lf 1008921229322158224) (lf 3244301) (lf 126457528238156))) (node (node (node (lf 145140366778372) (lf 1130517865612050452) (lf 145140366778372) (lf 145140366778372)) (node (lf 12685107373) (lf 1071957876451164182) (lf 12685107373) (lf 12685107373)) (lf 15772459235) (lf 3457381)) (node (node (lf 14563860629) (lf 1130534359360454692) (lf 14563860629) (lf 14563860629)) (node (lf 1026932878649892996) (lf 972878685722574886) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9224444023324234498250) (lf 136350985551916)) (node (node (lf 14966841503) (lf 134706147213382) (lf 14966841503) (lf 14966841503)) (lf 5436448837) (lf 141303956185273) (lf 8043645207327418089526)) (node (node (lf 516143) (lf 7969660049559096819724) (lf 516143) (lf 516143)) (lf 6510288969) (lf 3162395) (lf 136354877866086))) (node (node (node (lf 112711552966797) (lf 1130514567211335702) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691405487) (lf 8191291199919214952470) (lf 106115691405487) (lf 106115691405487)) (lf 128108474179749) (lf 3375481)) (node (node (lf 10404224882845128286226) (lf 1130525563401519142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 44535120437257) (lf 130854232637510) (lf 44535120437257) (lf 44535120437257)) (lf 909391) (lf 119859653066816)) (node (node (lf 15235080355) (lf 1103509466550960216) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 2007277) (lf 109963645616186)) (node (node (lf 483379) (lf 101164465569804) (lf 483379) (lf 483379)) (lf 1126021967331868874) (lf 3522861) (lf 1103473177297993736)))) (node (node (node (node (lf 1597573) (lf 1103512759717183496) (lf 1597573) (lf 1597573)) (node (lf 105015777091735) (lf 936830091722489876) (lf 105015777091735) (lf 105015777091735)) (lf 123160269373598) (lf 3408193)) (node (node (lf 1204243) (lf 137999849668640) (lf 1204243) (lf 1204243)) (node (lf 140750441906360) (lf 882809985133166624) (lf 140750441906360) (lf 140750441906360)) (lf 9076870068535266394278) (lf 136349911810076)) (node (node (lf 18143888187405) (lf 134702925660222) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044953874766045380) (lf 8191327254005001420868) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 2023669) (lf 125359358771296)) (node (node (lf 127005875364007) (lf 972878683709308936) (lf 127005875364007) (lf 127005875364007)) (lf 12396644407632502292552) (lf 3449251) (lf 123158724870216))) (node (node (node (lf 9463472261) (lf 1103512759985618956) (lf 9463472261) (lf 9463472261)) (node (lf 16711688377) (lf 8781587009179482718228) (lf 16711688377) (lf 16711688377)) (lf 141302345441489) (lf 3195211)) (node (node (lf 1220629) (lf 1103486373316771876) (lf 1220629) (lf 1220629)) (node (lf 112713432342723) (lf 1071975465952673824) (lf 112713432342723) (lf 112713432342723)) (lf 1117020816129425608) (lf 125354795368476)) (node (node (lf 6375612447) (lf 1130531062973005892) (lf 6375612447) (lf 6375612447)) (lf 129207314768067) (lf 2040053) (lf 128654404042796)) (node (node (lf 128655344124066) (lf 8781623031379431981064) (lf 128655344124066) (lf 128655344124066)) (lf 679955) (lf 3211535) (lf 123159932829786))) (node (node (node (lf 109960827576452) (lf 1103509461987557396) (lf 109960827576452) (lf 109960827576452)) (node (lf 12684992669) (lf 8781505945485701529622) (lf 12684992669) (lf 12684992669)) (lf 15504007363) (lf 3441003)) (node (node (lf 12416360585) (lf 1130507971215212582) (lf 12416360585) (lf 12416360585)) (node (lf 1646665) (lf 8560262118987189125158) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 123157516910646)) (node (node (lf 1297089471455674396) (lf 1103500669518282826) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 114912724082829) (lf 9445854497302812229816) (lf 119858981978166)) (node (node (lf 7449600047) (lf 7231799293808627335180) (lf 7449600047) (lf 7449600047)) (lf 136904298930377) (lf 3178785) (lf 9150639026026098540640))) (node (node (node (lf 918828892453732493) (lf 1130525562327777302) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015911309471) (lf 8781623039076013375510) (lf 105015911309471) (lf 105015911309471)) (lf 9003056068993060733092) (lf 3473785)) (node (node (lf 120407194837147) (lf 1130534359494672422) (lf 120407194837147) (lf 120407194837147)) (node (lf 57730333810761) (lf 1044949475108126800) (lf 57730333810761) (lf 57730333810761)) (lf 61030076833839) (lf 128655746220096)) (node (node (lf 6778363941) (lf 1103509466953613406) (lf 6778363941) (lf 6778363941)) (lf 6375989323) (lf 7449862207) (lf 8265123232001670463546)) (node (node (lf 12282388643) (lf 7969849200743446724620) (lf 12282388643) (lf 12282388643)) (lf 794715) (lf 3260721) (lf 1103486371437723656)))) (node (node (node (node (lf 106663500726404) (lf 1130485979237498892) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015642841239) (lf 882806691967041556) (lf 105015642841239) (lf 105015642841239)) (lf 1843297) (lf 3178821)) (node (node (lf 5570207763) (lf 16442245152) (lf 5570207763) (lf 5570207763)) (node (lf 6644342851) (lf 999906875724562464) (lf 6644342851) (lf 6644342851)) (lf 7047274597) (lf 6863008536317934354460)) (node (node (lf 86322065875085) (lf 1103500668712976446) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766045320) (lf 999913472794427462) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 2007219) (lf 136354743648356)) (node (node (lf 1035927981531652258) (lf 855758700689211400) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 123709085556937) (lf 3178761) (lf 8265123239698251857992))) (node (node (node (lf 10000375941) (lf 1103472078591655956) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371814629402) (lf 82468069965846) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 140752589619408) (lf 3244369)) (node (node (lf 85771907383428) (lf 1103492970386636836) (lf 85771907383428) (lf 85771907383428)) (node (lf 112713432342661) (lf 972878685588357156) (lf 112713432342661) (lf 112713432342661)) (lf 1925227) (lf 102266124582956)) (node (node (lf 4228112407) (lf 138002265882694) (lf 4228112407) (lf 4228112407)) (lf 1053962173263995074) (lf 16577781943) (lf 7527109351664846848054)) (node (node (lf 11611185293) (lf 6051198665889813790732) (lf 11611185293) (lf 11611185293)) (lf 119860928987282) (lf 3326223) (lf 136354072559706))) (node (node (node (lf 1207006484530044932) (lf 1130493676490096662) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4362592315) (lf 936831191234428950) (lf 4362592315) (lf 4362592315)) (lf 1876069) (lf 3375473)) (node (node (lf 101165137297544) (lf 137999849930790) (lf 101165137297544) (lf 101165137297544)) (node (lf 40136939708425) (lf 1044939579503476798) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 112162668904506)) (node (node (lf 1335331) (lf 1103512764146368586) (lf 1335331) (lf 1335331)) (lf 114912724033677) (lf 2056411) (lf 128655075131446)) (node (node (lf 12819226791) (lf 8559964867118130970636) (lf 12819226791) (lf 12819226791)) (lf 136354476007624) (lf 3326241) (lf 1130484879457419272))) (node (node (node (lf 148439304618014) (lf 1130494776270176282) (lf 148439304618014) (lf 148439304618014)) (node (lf 864796144299262110) (lf 882806692369694746) (lf 864796144299262110) (lf 864796144299262110)) (lf 61029942616135) (lf 3416479)) (node (node (lf 120409073901723) (lf 16443179078) (lf 120409073901723) (lf 120409073901723)) (node (lf 99135754527523827993837576) (lf 1044957171689521246) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 131407344877742) (lf 136352864600136)) (node (node (lf 94569074278532) (lf 5460866824533992112136) (lf 94569074278532) (lf 94569074278532)) (lf 7449862223) (lf 210014103650366) (lf 119859653066816)) (node (node (lf 837769598262853778) (lf 936825693676290060) (lf 837769598262853778) (lf 837769598262853778)) (lf 794653) (lf 3424565) (lf 134699301781512))))) (node (node (node (node (node (lf 548869) (lf 1130517864806744072) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 8781587004781436207116) (lf 1499191) (lf 1499191)) (lf 778331) (lf 3522871)) (node (node (lf 1695903) (lf 1130517866014703642) (lf 1695903) (lf 1695903)) (node (lf 175926223028256) (lf 101166210138144) (lf 175926223028256) (lf 175926223028256)) (lf 131407277777123) (lf 3473791)) (node (node (lf 981886983818403986) (lf 134704671424600) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 128107668906181) (lf 972881979022819390) (lf 128107668906181) (lf 128107668906181)) (lf 7449944145) (lf 1785946)) (node (node (lf 125355869642884) (lf 101164196823048) (lf 125355869642884) (lf 125355869642884)) (lf 16040714443) (lf 3162371) (lf 136352327729216))) (node (node (node (lf 4630585349) (lf 134699570216972) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925158) (lf 7969876226739257507860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332689952801) (lf 3227975)) (node (node (lf 14161191059) (lf 134704670638112) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 122052099489824) (lf 14161633475) (lf 14161633475)) (lf 66527500738633) (lf 8412553052910864777244)) (node (node (lf 103364630364300) (lf 1130534361105285182) (lf 103364630364300) (lf 103364630364300)) (node (lf 12175328513094859710530) (lf 1071975465952673862) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 2056419) (lf 105564659515436)) (node (node (lf 12550791331) (lf 936823494653034504) (lf 12550791331) (lf 12550791331)) (lf 8265082710607389065360) (lf 3326217) (lf 119860458373196))) (node (node (node (lf 13221798021) (lf 1130507970007253012) (lf 13221798021) (lf 13221798021)) (node (lf 12550824091) (lf 101165136658454) (lf 12550824091) (lf 12550824091)) (lf 6778806307) (lf 3514795)) (node (node (lf 100066162565266) (lf 1130525563267301412) (lf 100066162565266) (lf 100066162565266)) (node (lf 8412634141899923931268) (lf 101166210400294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407411962059) (lf 125355869110316)) (node (node (lf 14966579355) (lf 134705073340486) (lf 14966579355) (lf 14966579355)) (lf 44535388921869) (lf 25233924184) (lf 7379562420672666271798)) (node (node (lf 1062952877763625100) (lf 666609715362562060) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6375923735) (lf 3277079) (lf 128658162139236))) (node (node (node (lf 95118293049477) (lf 1103489670912180246) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228309023) (lf 8560199059796312801302) (lf 4228309023) (lf 4228309023)) (lf 128108474425509) (lf 3424627)) (node (node (lf 118759605043336) (lf 1103500667102363686) (lf 118759605043336) (lf 118759605043336)) (node (lf 48933166964745) (lf 114361557975110) (lf 48933166964745) (lf 48933166964745)) (lf 909415) (lf 109964048269376)) (node (node (lf 15235063971) (lf 1103512764549021776) (lf 15235063971) (lf 15235063971)) (lf 1062963875027648652) (lf 2105589) (lf 105565599039546)) (node (node (lf 167130062766124) (lf 828753600296828940) (lf 167130062766124) (lf 167130062766124)) (lf 122610245066955) (lf 3260711) (lf 137997836353544)))) (node (node (node (node (lf 1161964990027153412) (lf 1130525561388253192) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 105015777091763) (lf 7969687075554907602964) (lf 105015777091763) (lf 105015777091763)) (lf 123710025195679) (lf 3309887)) (node (node (lf 14026940557) (lf 1130534358689366042) (lf 14026940557) (lf 14026940557)) (node (lf 1153027620231151800) (lf 114361557975072) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407143526567) (lf 1277980)) (node (node (lf 18143888236557) (lf 134706147819630) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013001) (lf 972885277557702724) (lf 119311039013001) (lf 119311039013001)) (lf 202317522337872) (lf 1917034)) (node (node (lf 1324114369164140578) (lf 882806691161735176) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 53331750412361) (lf 3293443) (lf 112163608428616))) (node (node (node (lf 2483200005) (lf 1103500665357533196) (lf 2483200005) (lf 2483200005)) (node (lf 12953526455) (lf 1044916484390305812) (lf 12953526455) (lf 12953526455)) (lf 123710025179345) (lf 3424585)) (node (node (lf 12013756563) (lf 1103473179177041956) (lf 12013756563) (lf 12013756563)) (node (lf 11953832472922519257092) (lf 999913472794427424) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 128108608659657) (lf 112160655638556)) (node (node (lf 2214846491) (lf 1103500669115629636) (lf 2214846491) (lf 2214846491)) (node (lf 120410282221763) (lf 8781623070961850581072) (lf 120410282221763) (lf 120410282221763)) (lf 1859763) (lf 123156845821996)) (node (node (lf 128654538801314) (lf 8560226073697495678984) (lf 128654538801314) (lf 128654538801314)) (lf 1008921229187940496) (lf 3260685) (lf 128656551526476))) (node (node (node (lf 145140366778372) (lf 1103500665894404116) (lf 145140366778372) (lf 145140366778372)) (node (lf 12685107357) (lf 855766397270605846) (lf 12685107357) (lf 12685107357)) (lf 15369789635) (lf 3539301)) (node (node (lf 12416376969) (lf 134702523793446) (lf 12416376969) (lf 12416376969)) (node (lf 56630151028807) (lf 999900283486847014) (lf 56630151028807) (lf 56630151028807)) (lf 15906726117) (lf 102266795671606)) (node (node (lf 999903581552459926) (lf 138004682096710) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535388872717) (lf 136904835801273) (lf 8633941017687197483062)) (node (node (lf 909359) (lf 8191020978444014092300) (lf 909359) (lf 909359)) (lf 8120967257) (lf 3195163) (lf 136355146301546))) (node (node (node (lf 774704907479523460) (lf 1103500666028621846) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106115691405471) (lf 8560226081394077073430) (lf 106115691405471) (lf 106115691405471)) (lf 130307497435301) (lf 3408249)) (node (node (lf 10404368998033204142098) (lf 1103509463195516966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 57730333745221) (lf 1044946176573243466) (lf 57730333745221) (lf 57730333745221)) (lf 909359) (lf 123158187999296)) (node (node (lf 1466531) (lf 1130531064315183192) (lf 1466531) (lf 1466531)) (lf 6376005711) (lf 2007229) (lf 112162668904506)) (node (node (lf 417827) (lf 936849886958714892) (lf 417827) (lf 417827)) (lf 1126021967331868826) (lf 3178801) (lf 1130494775062216712)))) (node (node (node (node (lf 1335443) (lf 1130534357481406472) (lf 1335443) (lf 1335443)) (node (lf 101717107859607) (lf 972858889278324756) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926708908190) (lf 3440961)) (node (node (lf 1543675923) (lf 16443179040) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 104458302767136) (lf 1597507) (lf 1597507)) (lf 1108013067185963174) (lf 6715389547731715719196)) (node (node (lf 2214830101) (lf 138001460543550) (lf 2214830101) (lf 2214830101)) (node (lf 972891882211803272) (lf 8560262135479863541828) (lf 972891882211803272) (lf 972891882211803272)) (lf 2056437) (lf 128657893703776)) (node (node (lf 100067236438178) (lf 1044936277747367944) (lf 100067236438178) (lf 100067236438178)) (lf 114912858317001) (lf 3482023) (lf 125357748158536))) (node (node (node (lf 10000343173) (lf 1130534357749841932) (lf 10000343173) (lf 10000343173)) (node (lf 136352328261814) (lf 8560262109091584475156) (lf 136352328261814) (lf 136352328261814)) (lf 123709958062288) (lf 3342667)) (node (node (lf 1243008891726479364) (lf 1130507971080994852) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125907571876035) (lf 828753601907441700) (lf 125907571876035) (lf 125907571876035)) (lf 136355080093924) (lf 128653330300956)) (node (node (lf 2080595991) (lf 1103512763743715396) (lf 2080595991) (lf 2080595991)) (lf 981897982156300482) (lf 2007269) (lf 136350985551916)) (node (node (lf 1417261) (lf 5534689831825006821388) (lf 1417261) (lf 1417261)) (lf 6107586627) (lf 3244303) (lf 125358956118106))) (node (node (node (lf 1155085) (lf 1130531059751780372) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 7453367393773962166294) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 3457387)) (node (node (lf 14563844233) (lf 1103489671985922086) (lf 14563844233) (lf 14563844233)) (node (lf 44535120453701) (lf 8781623047872106397734) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 125356540198966)) (node (node (lf 10625756967207516225564) (lf 1103503968053215306) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 112713566560397) (lf 9187586568371679461560) (lf 123157516910646)) (node (node (lf 1433767) (lf 7453160222693544607756) (lf 1433767) (lf 1433767)) (lf 15101272265) (lf 3211553) (lf 9150621013826612281444))) (node (node (node (lf 385055) (lf 1103509462121775126) (lf 385055) (lf 385055)) (node (lf 7084410014100092207262) (lf 8781695096670051434518) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9003074083391570215076) (lf 3539321)) (node (node (lf 102814874558611) (lf 134702926594110) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933703852041) (lf 1071971072872398928) (lf 48933703852041) (lf 48933703852041)) (lf 131407411994831) (lf 136352327729216)) (node (node (lf 10773348923200854310916) (lf 1130534363252768862) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7449731147) (lf 25636487262) (lf 8634112156672061128762)) (node (node (lf 12282388627) (lf 7969876222341210996748) (lf 12282388627) (lf 12282388627)) (lf 745549) (lf 3309873) (lf 1130507969201946632)))) (node (node (node (node (lf 1089541) (lf 1103472078054785036) (lf 1089541) (lf 1089541)) (node (lf 100617327796375) (lf 101165002440724) (lf 100617327796375) (lf 100617327796375)) (lf 6510338137) (lf 3227973)) (node (node (lf 1812127763) (lf 16844898336) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 1044942872669356064) (lf 5033746499) (lf 5033746499)) (lf 8121032807) (lf 7084369465202851627036)) (node (node (lf 103914386186389) (lf 1130522266477199422) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 1044949469739221062) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 128658296356966)) (node (node (lf 12550791341) (lf 7969849198544423469064) (lf 12550791341) (lf 12550791341)) (lf 114912724066449) (lf 3211529) (lf 8486529204579442917448))) (node (node (node (lf 11074117765) (lf 1103473178103300116) (lf 11074117765) (lf 11074117765)) (node (lf 172627285393434) (lf 936831191234117654) (lf 172627285393434) (lf 172627285393434)) (lf 1859683) (lf 3260753)) (node (node (lf 1237015) (lf 1130514568150859812) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 1044936279626416164) (lf 125907571875973) (lf 125907571875973)) (lf 1630363545429098570) (lf 105564659515436)) (node (node (lf 6375596055) (lf 134704133701702) (lf 6375596055) (lf 6375596055)) (lf 1053962173398212802) (lf 136356019617974) (lf 102266795671606)) (node (node (lf 15906218149) (lf 6124985642184786214924) (lf 15906218149) (lf 15906218149)) (lf 6376071239) (lf 3195157) (lf 125359358771296))) (node (node (node (lf 1207006484530167821) (lf 1130494776001740822) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4362592311) (lf 972859988790263830) (lf 4362592311) (lf 4362592311)) (lf 57731139018789) (lf 3408241)) (node (node (lf 118757323341960) (lf 1103492970520854566) (lf 118757323341960) (lf 118757323341960)) (node (lf 48933703852103) (lf 1071961177267748926) (lf 48933703852103) (lf 48933703852103)) (lf 7449960551) (lf 1523770)) (node (node (lf 2617548835) (lf 1130534361910591562) (lf 2617548835) (lf 2617548835)) (lf 130306155323533) (lf 2056379) (lf 136351656640566)) (node (node (lf 16040452263) (lf 8781325796003048243212) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 3309861) (lf 1103464381204840456))) (node (node (node (lf 1302673) (lf 1130507970409906202) (lf 1302673) (lf 1302673)) (node (lf 864796144030826654) (lf 101165405093914) (lf 864796144030826654) (lf 864796144030826654)) (lf 61029942616103) (lf 3359103)) (node (node (lf 120409073868947) (lf 16845832262) (lf 120409073868947) (lf 120409073868947)) (node (lf 99135754527527676485861384) (lf 1071984267011932264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1076488969238724782) (lf 1671244)) (node (node (lf 125355869642914) (lf 828739306377019400) (lf 125355869642914) (lf 125355869642914)) (lf 14027448523) (lf 17249018081) (lf 123158187999296)) (node (node (lf 20669939748) (lf 972854491232124940) (lf 20669939748) (lf 20669939748)) (lf 630813) (lf 3473717) (lf 137997836664840))))) (node (node (node (node (node (lf 286739) (lf 1103500665089097736) (lf 286739) (lf 286739)) (node (lf 34638307581975) (lf 8560262104693537964044) (lf 34638307581975) (lf 34638307581975)) (lf 778319) (lf 3359035)) (node (node (lf 1695919) (lf 1130525562596212762) (lf 1695919) (lf 1695919)) (node (lf 141300197744825) (lf 104465953177632) (lf 141300197744825) (lf 141300197744825)) (lf 128108608643239) (lf 3539327)) (node (node (lf 981886983952621714) (lf 134705074077790) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 119310502109321) (lf 7969930293024530235454) (lf 119310502109321) (lf 119310502109321)) (lf 909417) (lf 1835104)) (node (node (lf 1368103) (lf 972852292208558088) (lf 1368103) (lf 1368103)) (lf 16040845519) (lf 3187075) (lf 8265123235300205346880))) (node (node (node (lf 1409392645) (lf 137998105100300) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925142) (lf 8781532965983954173972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510288929) (lf 3260743)) (node (node (lf 10403111059) (lf 138003608223776) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 127550328717344) (lf 15235375299) (lf 15235375299)) (lf 8121032777) (lf 7379562406379015110684)) (node (node (lf 846763051944411276) (lf 134703328313412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12175328519692063694914) (lf 1071978764487606342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2056403) (lf 109962706092076)) (node (node (lf 15772115119) (lf 972852292208869384) (lf 15772115119) (lf 15772115119)) (lf 941365585509941392) (lf 3178765) (lf 123158993305676))) (node (node (node (lf 1122313) (lf 1103489670777962516) (lf 1122313) (lf 1122313)) (node (lf 9224227824150620029082) (lf 936849887629803542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7181492323) (lf 3391845)) (node (node (lf 10134659209) (lf 1103509463061299236) (lf 10134659209) (lf 10134659209)) (node (lf 1026930679425286276) (lf 909828290939273254) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040943819) (lf 126455380754476)) (node (node (lf 12819095703) (lf 138003608223814) (lf 12819095703) (lf 12819095703)) (lf 5167996997) (lf 206716307046488) (lf 7527136373262611120182)) (node (node (lf 1433647) (lf 7453151215494289850380) (lf 1433647) (lf 1433647)) (lf 1540282755513466902) (lf 3293463) (lf 136354743648356))) (node (node (node (lf 112710479093893) (lf 134700241305622) (lf 112710479093893) (lf 112710479093893)) (node (lf 96111964126363120197550110) (lf 8781559988681230073878) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 125909316706469) (lf 3506547)) (node (node (lf 1269787) (lf 1130522264866586662) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 118759604551750) (lf 57729259986953) (lf 57729259986953)) (lf 7449927759) (lf 112163071557696)) (node (node (lf 1368227) (lf 1130534362313244752) (lf 1368227) (lf 1368227)) (lf 1695823) (lf 2105581) (lf 8043645209526441345082)) (node (node (lf 1466419) (lf 7969741114352389636108) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 3309863) (lf 1103472077786349576)))) (node (node (node (node (lf 1204357) (lf 1103509461182251016) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 882786895388737556) (lf 101717107957927) (lf 101717107957927)) (lf 123160269373646) (lf 3350935)) (node (node (lf 14026940553) (lf 134701180551200) (lf 14026940553) (lf 14026940553)) (node (lf 140750441922748) (lf 118759604551712) (lf 140750441922748) (lf 140750441922748)) (lf 135805726941351) (lf 125354795368476)) (node (node (lf 15944730714125) (lf 1103489673596534846) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035209) (lf 1044942872669372484) (lf 128107132035209) (lf 128107132035209)) (lf 811059) (lf 2031736)) (node (node (lf 1324114369164197927) (lf 101164197134344) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 6510223437) (lf 3318163) (lf 8633995070778330677320))) (node (node (node (lf 4630683653) (lf 1130525561656688652) (lf 4630683653) (lf 4630683653)) (node (lf 136902151184567) (lf 1071938082557181972) (lf 136902151184567) (lf 136902151184567)) (lf 141302345490649) (lf 3457353)) (node (node (lf 14161240211) (lf 1130494776941264932) (lf 14161240211) (lf 14161240211)) (node (lf 97926681079912863791333380) (lf 1071971067906097184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835915977) (lf 119857237147676)) (node (node (lf 2214846487) (lf 1130525565414785092) (lf 2214846487) (lf 2214846487)) (node (lf 129206375243971) (lf 8560289168072744091736) (lf 129206375243971) (lf 129206375243971)) (lf 1728691) (lf 125355869110316)) (node (node (lf 128655344124076) (lf 8191327221019652587528) (lf 128655344124076) (lf 128655344124076)) (lf 1728595) (lf 3326221) (lf 136353133035596))) (node (node (node (lf 17717329929) (lf 1130522263658627092) (lf 17717329929) (lf 17717329929)) (node (lf 12953559213) (lf 7674701301061115166742) (lf 12953559213) (lf 12953559213)) (lf 15369789603) (lf 3228009)) (node (node (lf 14563860617) (lf 138001058676774) (lf 14563860617) (lf 14563860617)) (node (lf 6912811079) (lf 1044936279760633894) (lf 6912811079) (lf 6912811079)) (lf 15906726093) (lf 105565330604086)) (node (node (lf 35736342749213) (lf 1103496271471706186) (lf 35736342749213) (lf 35736342749213)) (lf 5167947789) (lf 9445854497302812360920) (lf 109963377180726)) (node (node (lf 4228243495) (lf 8559955859918876213260) (lf 4228243495) (lf 4228243495)) (lf 8120901705) (lf 3244315) (lf 9150593986731289870426))) (node (node (node (lf 918820095555379332) (lf 1130522263792844822) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106115691372703) (lf 8781587010278994346006) (lf 106115691372703) (lf 106115691372703)) (lf 9003074085041039229124) (lf 3424633)) (node (node (lf 10404369013426501148690) (lf 1130531060959739942) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 48933166948361) (lf 972891881070067792) (lf 48933166948361) (lf 48933166948361)) (lf 7449960551) (lf 125357211287616)) (node (node (lf 1859747) (lf 1103512765085892696) (lf 1859747) (lf 1859747)) (lf 7449747535) (lf 1941693) (lf 125356808634426)) (node (node (lf 3959873587) (lf 972878683977744396) (lf 3959873587) (lf 3959873587)) (lf 1126021967331803290) (lf 3211569) (lf 134702523547656)))) (node (node (node (node (lf 1597587) (lf 1103463281961631756) (lf 1597587) (lf 1597587)) (node (lf 135802102669479) (lf 1071938082556870676) (lf 135802102669479) (lf 135802102669479)) (lf 123160269275294) (lf 3522881)) (node (node (lf 1812111379) (lf 138001460477984) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 936853181466918944) (lf 4765294659) (lf 4765294659)) (lf 1108016365720846502) (lf 7084324429206577840156)) (node (node (lf 2214830093) (lf 1130514569895690302) (lf 2214830093) (lf 2214830093)) (node (lf 1044949476249731208) (lf 936859778536783942) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007267) (lf 126459138850916)) (node (node (lf 126455515504802) (lf 1071957875511640072) (lf 126455515504802) (lf 126455515504802)) (lf 123709085573325) (lf 3547567) (lf 128656283091016))) (node (node (node (lf 11074084997) (lf 1103464382010146836) (lf 11074084997) (lf 11074084997)) (node (lf 1531963) (lf 7674539171474529533974) (lf 1531963) (lf 1531963)) (lf 140752589668568) (lf 3178833)) (node (node (lf 10537312403) (lf 1103489671851704356) (lf 10537312403) (lf 10537312403)) (node (lf 125907840311491) (lf 855785095276511268) (lf 125907840311491) (lf 125907840311491)) (lf 136355080093896) (lf 136349911810076)) (node (node (lf 4228112411) (lf 1130534361507938372) (lf 4228112411) (lf 4228112411)) (lf 1053955576194228418) (lf 16712130791) (lf 8486511174787770613804)) (node (node (lf 3020201997) (lf 5682263784414951669772) (lf 3020201997) (lf 3020201997)) (lf 14698569923) (lf 3260687) (lf 126458467762266))) (node (node (node (lf 1206988891270258692) (lf 137998775877654) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35738356244535) (lf 7674728322658879438870) (lf 35738356244535) (lf 35738356244535)) (lf 15772442819) (lf 3539307)) (node (node (lf 14564139157) (lf 1130511269750145062) (lf 14564139157) (lf 14564139157)) (node (lf 48933166964805) (lf 882809992917844030) (lf 48933166964805) (lf 48933166964805)) (lf 15906480301) (lf 128655075131446)) (node (node (lf 1297089473536073758) (lf 1130525565817438282) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 130305886871693) (lf 9445854496202495295672) (lf 125356540198966)) (node (node (lf 1564847) (lf 7674521151578461880332) (lf 1564847) (lf 1564847)) (lf 16711950553) (lf 3244321) (lf 1103458883646619656))) (node (node (node (lf 647199) (lf 1130534358420930582) (lf 647199) (lf 647199)) (node (lf 864796144299327662) (lf 972862187813208090) (lf 864796144299327662) (lf 864796144299327662)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 120407060603027) (lf 138001461477438) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729796874249) (lf 1044953873154637912) (lf 57729796874249) (lf 57729796874249)) (lf 131407411994799) (lf 1638472)) (node (node (lf 125905692565667) (lf 1103512766159634536) (lf 125905692565667) (lf 125905692565667)) (lf 6375989319) (lf 25636487230) (lf 109964048269376)) (node (node (lf 12550824099) (lf 8560172032700990390284) (lf 12550824099) (lf 12550824099)) (lf 745501) (lf 3375413) (lf 1103489669972656136)))) (node (node (node (node (lf 872488965) (lf 1130494775330652172) (lf 872488965) (lf 872488965)) (node (lf 105015642742935) (lf 936849887495585812) (lf 105015642742935) (lf 105015642742935)) (lf 6510338129) (lf 3342661)) (node (node (lf 10134659219) (lf 134703730999328) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 1071964470836232224) (lf 13624713411) (lf 13624713411)) (lf 7047274569) (lf 100066027552796)) (node (node (lf 103914386137229) (lf 1130525565012131902) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829979623499) (lf 1071971067906097222) (lf 58829979623499) (lf 58829979623499)) (lf 2023651) (lf 136354877866086)) (node (node (lf 12550774947) (lf 882780298453483528) (lf 12550774947) (lf 12550774947)) (lf 123709085556881) (lf 3227913) (lf 9150611991234194735176))) (node (node (node (lf 13221601413) (lf 1130494775867523092) (lf 13221601413) (lf 13221601413)) (node (lf 12819325107) (lf 1044917583901622294) (lf 12819325107) (lf 12819325107)) (lf 6913040483) (lf 3342673)) (node (node (lf 1252030385236402194) (lf 1103496268921569316) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 125907840311429) (lf 8560172045895129923620) (lf 125907840311429) (lf 125907840311429)) (lf 199018987479138) (lf 109962706092076)) (node (node (lf 6375858207) (lf 138002668585030) (lf 6375858207) (lf 6375858207)) (lf 1679437) (lf 2039929) (lf 8043618185729653817398)) (node (node (lf 15906218125) (lf 828743704692031500) (lf 15906218125) (lf 15906218125)) (lf 6376071191) (lf 3227925) (lf 128657893703776))) (node (node (node (lf 95118293082253) (lf 134702523662358) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576148527) (lf 1044917583901933590) (lf 34638576148527) (lf 34638576148527)) (lf 1603338648727339076) (lf 3457393)) (node (node (lf 118759605059732) (lf 1130514568285077542) (lf 118759605059732) (lf 118759605059732)) (node (lf 57729796874311) (lf 107764488126532) (lf 57729796874311) (lf 57729796874311)) (lf 909419) (lf 125356808634426)) (node (node (lf 11208532131) (lf 1103500669920936016) (lf 11208532131) (lf 11208532131)) (lf 1062963875027697860) (lf 2105595) (lf 8634103147273783115830)) (node (node (lf 16040583343) (lf 7969687071156861091852) (lf 16040583343) (lf 16040583343)) (lf 6376087579) (lf 3162407) (lf 1130485978969063432))) (node (node (node (lf 1433745) (lf 1130511268944838682) (lf 1433745) (lf 1433745)) (node (lf 860289795624386718) (lf 1044936278955327514) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731273252903) (lf 3383707)) (node (node (lf 837756402579759250) (lf 134703731900490) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 119311039013061) (lf 882809985267433534) (lf 119311039013061) (lf 119311039013061)) (lf 131407344681134) (lf 119860458373196)) (node (node (lf 1026915284114751620) (lf 7969624018563054534664) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966989007) (lf 17249018049) (lf 125357211287616)) (node (node (lf 20669939732) (lf 1044912086343794700) (lf 20669939732) (lf 20669939732)) (lf 1826911) (lf 3522869) (lf 1103492968507588616))))))
set_option maxRecDepth 524288 in
private def p24529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a2638c5590aba317a637c4ff115531b61ad896098d719ec3044c69825e054405f8c6797f6175a632c54303d62e2a631c63f0c1e16ba630c66f0c29317e0b381d50365317620d840e98b7190c2c64c5980f62e965d2804a98af003c019812902092e0e27f88768c0f2e0c303466f8ce219ba62ac5b900f51b8e43e8bad10c50a362ac855d0dc6158c2af8c5504aa096c13086f30dae08b41464c558ab21574371855b0e2210142bc86810cf618246214c5383d607fa3a6c2810ab215743a68c528ed315642ae87690e9b09842ac825b0e99314e12e874298a3100c2bc4c4f83d607f2625c5590aba312a626c14304fd312e0d881af002a020c13c4bad82822eb2623c55b0aba311a624c55b0aba007c0108823108a311e050811b020931160f782610475310e0f5823a988315640ef8c3f870213fa33ec67f0cfa15e22dec5bd0cf216725cbc07d172d30f6618827e98770ddc46d4c0d8116303261cc1df186f156427f4c3581422f02619c15f02f52e8603e8ba09863021427f4839817e027404a8838985f19d42a14c2d82961062614c82717e7007c024471d89be1c725f2c1d70aba15640d781b3036a056c5f24bd38cd2178a451c50911452f2e2eb88ef8cd2167a064cbe9039a2f8c2ae8c2911de051c5d6821310f609dc4498281025a032441f810b179523be5f1885d17d230a40e6855d0ab2075c0d781b317a600440b08893115e04bc5f987ed0a12141c045805311c60c3c4774c2b82120542614c37911b5309e2ad83c5083223aa612c08504fd209e2ad85590672209c1a9893e8f171564272878a98472e242a14c21804201222fcc5f903f916a633c85a8983f21ec241888097f32fe42f14c1d825a043403d8059183716c433b85a6981b00cc03647758aba156426f87748bbf0df4606459186ea0de449d458f8c5601ec2c885ba8b0f177c2f385870b1e166c3148004983316d403d458980f616c42da85870b12166c3128005800a013260bc07b05a216d460ac6690c49304e0dd81ae9823179c3218628981f056c0d94c0d8ab615645da4bc38ac6157c2ae85290a3a08a45e14c0b8ab61062604c1d7180f00540d94c0583ae06ca601c09d0b1530060248001017d2ffe01b8b5c8bdf015c0f285a90cf217ba5fec37d0111162e2c5807a97f719a42e14bf98cd216d22c5c58b0b6d2fde2c785f4800b00141684bf58cee17025f9c02317e301245f7c07b174b2e942cd4bed83b608440ca45d18cb217425f5c5b300f52f8e0ed855d0ab22f8a5f4c55d0ab22eac0ed8be382ce06ca5d5cbe3119623cc0ae8185036a15745d580750256075c13f827b17cf08141408b6a8b17162c2e280be97572f8c46588f302ba06140da8be503ae2eac1b38b9f0112052c4ba4be58392157403d8ba70b6a0a042c482770bc608140c44be397b206ec0c24bb99772177a5f0c135017d2f7e256818096d707945b5818897bb19dc2ef4bdb845a0a4a5eccbd303092f5e33c85cc97a7158c2b0855d0ab207140eb8bd2975706142b185610aba156403f8bab17ab07145e9c16103652eae0c2855d00fa01fc13d8281173a06d42b1855f011a259c45582931756084447981c917452f461c18418979f19dc3104bcd8ba6054a5cbc5630abe15745cb4bcb82a22f2603d8bc7974a174a5e2c55d0ab6040a5e1c29304ed2f060a18278859b2eac0a885d30bae161c2c485b10bbe167c03d818b009e0b344a64bbf8b8a19642f24bbd817e01245ddc5c1177319dc2cd4bb78baa19e42de41858aba15640c24bb586a60ce25d9c58f0bcd2ec634086518cf619425d7c5e700f6163c2dc4bad8aba156c5d4418583ae06ba0bec17d002206125d5c12b0aba156c096812f111a21dc5d4c0a7020d2e9e0f2807b0bda2e9633b85b0974707942f685870b6201ec1b5894c974300ec0364b9f86ee25325cec55d173701f403f827e9733076c32fc15f032916562ca865e972f01fc149827a972b15dc5c9cb350a812df6009801902f5181601c8b5684f315742ad810684ef09e404182768b2f165c302416b96fa181a0b4c16902d614c25c8c25116ed2e3e2bc85998b3219f25c6c06106c92dee5bd8606971707fc5c4c66d170f19ec2fc45998b3219ac2a24b8582ca006a5c1c5990c220a125c0c6110c0319fc3004b7f8cfa2df633f85f68ccb19942884b7b8cfe19aa2c9c5930c06082a5bcc55d048e07dc0d645fb8ce217ea5bbc06102492dd60eb81aa96e707540d643ad8aea143433e867f0cb50e8e1d1808107592dc612e820896df003c00b82c296db091c0b089ab83ae06b24d2c9a513560b7c4d345578afa155a4d2c2f3135a0b8c4d24b6b8bbe19dc2f6441180fa02042084b69849e15c2179c2f305ba26a25b3c6590b8905960b181650a612d961c1833c96c70e1c0444b618afe155a5afc5370aa92d76187805296b70dfc1d54b598612014a5aac55f087510c6218857088270a7c5aa440f882602142074b57811e0c0c0294b5586a22d4e1be833496a3135c2938519169f094c2b84b4d84a215c25a5c16703552d262a184610cda191e33d8646968f149c28c8b4589ae15c25a1c52f0a4205040a182269683010c0944b3f814a02bc0914b3d87320e840444b3b892a125c24c8b3989b62cde2a18577166b19ac271c67f0cf9138627084e300f52cce0f7825704712cc60b381d50335) (q (ReplayFast.packedGroup 6 0xf8c09c886312a20db440f893a97430e0461b4b9f92c20da45f24b83870a13fa45ec1df09fd227604681c490c715742ac81d9036600642ad8385067920fe1c0882f8ab2209e0ec84fe904707640d9481f8ab215744a88c7103b206cc17088df02c2073c45e878b80f6008c5d2476792ea0f1443b474d929a22742c8836f021a209a2ddc5bb00f51d2e12b81508beb009416d804a8b9b08140ca45c591de18ea2e0c2e70b11032663880c88b2316444a6837112b916e62d8807a81930214041855909fe03221c6c377110103260648147071a13c627881d103a6234a278c8f3039e24921c6c38d0256020c2ac855d09e225d45cf807b0b6219dc2cd81b302c2312446544f1871a13c4475812b010a020c2ad85590aba06cc00c815b067a255c1ba84e10906251a278c0c9028e16e427885c10ae6234a2e0cc0f06f604ac03d85b50cd2178c2af8563028e0a3c27081890906081448a85c10b9a22841f182cc8b830a0c2e645b98192051c600857310f913c604280830ab615642ae84e7867a00640d940c9871a0324095885d10e6303c6448c9910ee0744270848310d113865d7818a871b03240a4885d0296218c294851d045602140418559071a1d341668b83181e073c095808509c2179c32185b90b4601ec190836f06f230a443544e1839e09740c4438d8192052442e8c0f0296218c0e785290a3a08ac1c6818b181e218c09585630abe0a3c3b48c9910ee13c42e2438d819205240a588630a521474115812b010a020c2b1855f0ab2179c32185b9051e1da42708b82819303241c685c1039e081c2738c0110f117062e080c9112d173e04184fe8b9b0dec2e2c1d100f616d433485e30316137423c878a8b8303242e088a7071a04ac04280830ab231bc1bd8be48b83052c44b459f84b61b32273c12b18ea171432c85e517790e360648892859b0974647414d8ab615743a582610ecd03260a685c1059a02f404280830ab22f0c27f80c8859b0e342eb85d90cd219642cf85e30b6e17cc024801f000600740958085010615640e485cd00f6062c08484e709fe0b322e6c12b010a01f404185590392079403d818b036a139c03684ff10690e3609581510212055c2e7814b180201f440f810d0b9a17c42fa84030cd2190c41788c50b3e16e40e4803d00de0124027807b004a0e34636892e903f100c44345cf8aba020c2ac8c490b3e19a42f881c918751736084814b02160434201882f10a207240f281b517410536095814d11ae053460085c110f6234c04e882318d220fc40f414d817a30040a685c10b9e21ec4698823103e173441fc109021620fc64a8ba0993302140418c36992b06d40dd88af0396317601181e5009223bc2f845cd980221ec2e0812b010615642ae81510b9a176412f86590be630ee0d78911836a0792411cc0110f6170409580830ab2157408681510bb219642d681af036a007c02b45cd813a173407545cf8ac6157c2e7828f1875173e1038c0f025601f462e8c951232326400e801f004a208c488806d00de06d41aa891703920da45d345c1825601f42ae82810b82081413b85cf040e30ec62e8c0f192a246464c801d003e0094411891100de0d5448b81c906d22fbc0274c99980221f404e80850ab61564025859b0cee16140068295067a245c14e8914992b3174600887d013a02f40a680850ab6156464c804b0b3619dc2c2800d052a0cf420789170836325264cc07d003a007c01288231932244264acc0110fa04ac025859b0b3e19dc33485850bae00340a9829919362442607c0830ab215746074c5d98ba246460080bd192a053264dc07d021604344228823007632661ad806e992b156c64a840e987730042ae820504ee081c05e814d0256156c0848c3b02a6175c334859f009e103c62e8919192b10b448ec91d0782245262ec2e1122930ee600855d040a09dc05e814d0ab631722e6c55b0b9a19e42ea8c5d02a5173e140855d0b82081413b825d11a51706600812b0b9e30ec43d8c750b8219dc2cd8c95192f31244574c9580fa012400e801f103e06ec0364c9388f2140a2e7c5cf187704ac46bc1c9000d173e2b18c01024a042405e812b010a156c2ac887b013a31d42e085c50b8619dc32c86690b3616dc2e780eb01da30ec46f83390bbe0d5446d88e311ae0b84648c025009530ee09585290a3a0f8c475814b0456234c3a68259064201ea600cc01028a30ec63888ea987730040a1812b18e2234c4498c3b189606d414181cb174d322e00f8021103e311c41f4c87804a0bc40254c4980460122600cbad0286322c643812b1892073c0034bbd810615642ae8c0f0311001e2e386430bce062400380031779171e2d185c7180132361bd8b9e97f32fe40c74c49990e050c0a2812b0ab615746248897123e01242cd859f0cee19a42e085d7017e024c2018c8c991f156c2ae825b0e7d3236082810902a5321e6438c8c978f01ec5e38156991b050c5d68c8b90c6073c5d688570286218c141814510e632240958ba7036a312a644c37710d1321e1038143028a247c1e28914990b0dcc03d461d8cd21872315c60f0c552e262a18b89189d306e60d807a990700f40dd8c8182c205ea41cc55b0aba20e405f8093020931fe5e5815098fb057c5f64c7b808230ca63cc057009631de47785aa98eb027405f45f98cf617e2639c2790142) (ReplayFast.packedGroup 6 0x166c2e1881f059a322c02442cd80f616d433485e30b6219dc2d381b5009a0a345d384dd059a13840c7831f00060574103805b10b606ec40d4767809a22022c8cc710b2117d614181508b2303a427888350b221c4442e459181d213c441a855b0aba03240838015115e106407484f1106a2eb42ad855d0192041c00a88af0bea03a427888350b22312c0da851d0a4a125c3b38ba709061dd412b86aa915f15642ae8087036520d62c8804d111a21ec41a813110f120d60268baf0ae6221a417c04d0ab2157404381b302b613840c585df0b0e0b8441a40e981d220ba44ec00710d121de46f800710d5217602680c90ab610642ef45f5984e2172074c0c90ab615642ae80870bea01341c385df07020d9c0438883110a22040e580e88b6f16dc03d4767975a1d9a41ac087009a03242ad85590aba0dfc2fa8884903f21dc37588f28fa3008462c47118aba021c2ac855b019217d2375c207017d19e65e7859a8c430134064855b0ab2157443e85f5980e041a2efc13b027e21cc5d6888681d315645de858f12a10136074804d0c4217d21efc419123d0536166814c809b0f7c02680e90c42323431283790bbe251a319c283029918962b1855b0abe249414788ab05061baa310c3df0b670d9c41743df81d20f7c2d985f597d2156c2ac85ed89be1c422d9c04d07be077c62080c90aba09fc102827b0502156463881850366238c0da815b03922daa1efcc7107be24541ef88db07be1d3431084f101d216cc272894c8b6701ec2d886770bda15642ae86ab09c208140ad82cd122206c21efc51d0c42149424b80e90ab6156461d86210e9a13c403d83df11e616cc4b8857311d516ce0438bc287bf03a40268621103e1d3427880c907be227403f851d0a4a125c074855b0ab21f44074804d103e01ec2d986790c6616c433b859b0ab625c42fa897508262e944ae8979053a0c0431243df8c421d3427885590aba021c0d983df035d207e28e8525092e156c2ac88e30fa2259a3a6c137025a225a310c83f0c411896191833f074d188602685590aba238c48c81cf03b206cc0d7813707bf056c0da8620809b01341b5836f18da0f7c4a6462180f616d433485e301d22e9c0c4820505990136310804d0a122532310c04d0192157431081df04fe189410888fc8c4b30e41c388db128e04e45f2462198e201344178559010e0e1c40f88db122a073c03d85b50cd2178c5de892e809b01343108be30a122eaa310cc71009a13c4310874d00f5188617085b10cee166c027404d809a156445e804d180203242ad89430c42072c0e488d28c4301342ac807b10c607646498624809b31c402686210e9b04dc61b4621809a188427881cd175518862b085630ab2021c2ae838b009a06bc0d98161038a006403d85b10cee166c31083890a1220d2310c55b0ab20cec1aa85090be9013604380c90aba0e1c02680750272207c475827b04fe0a0410280870ab215740d981af02b606d45b5404d8aba021c3a6838505c215640d9816118ce072446f88af004601342cd86770c4230a2633c559010e1574064827b050222d60d781b5174d1d361c2808705c215642ae81b302c21d3446988b503921e2a3a6c55903961d3403d4bf980f631bc2d949438832207a494cc6702ad207e09b8139123d1d365de86258b6a19a43128951118a207c48b46ab97f201ea2efc55b06ce032420a80e901ce158c2ac8591127e0ce42ef8413085a0e6c09289290e9a250c17786aa98df19e43194c6d86da251a634c07b0b6219dc2cd804d0006138261dc8d3124a1f4624184df0fa130a65de8950903f04dc14e881e8e3b30e449240e981d2156c064871d083124ee2ad855906791c7649d80e9070e249438e850918511c7649d80e9070e24941bf85250a3a156461d891917c6238c24b84830e3930ee0748387127630de284892498530dfc49f4c1385d60e4a600c5591801303e1c38c0183ba13fa5f3c37f070e259a49dc0e917ce24ea353c2830d4d2f9e2ad80c917a124ee07483df0b2231c449d49718192302a49dc97101d22f9c1f0893a97cf074c09b807b0192156c5d78bc3010e10625e1c5b10cee166c2ac855d0366058464b4baf8192156c2ac855d0906106404381b31743056c270497181d20f7c2c88c7104aa13c409b807b0b6219dc2cd894d106b03242ad883505ca0b844b8896711970dfc2168414906b03242ad85590aba013400f8023083220d446580871825001e1038006925f15642ae88db03b206cc0ad818a87bf156c06483de903f20fc40f43df870e1062074c0e907be25d45d7894706f231c447581d109062e8448f8137125e16244a3492f8ab6251c16d82e1125e104c4b04baf87be0f844ab4ba1819215642ae8c7103ae061447581b304fe09ec0da81d1126f056c5f3492597d224922fac94d0bea24da5cfc01f00b503a643181d9174203a22e0c3710b8103a60ec80e892a30da414e88c585c20b42074c95112ae25844a3829d05c22ebc48f855d0ab231c40d988eb02b605844628023009a166c33b8585001a03a45cf4baf92a2251c1708369026e2eba5dec47909f52ebe2ac855d18e206cc4758161039e1e2c462495183b225425d2c37708fe17024a8c95107c604e42ac84ff06ce0e1448b8c7117ca237a4a8c559187e254244ec5630ac215642ae81af036602240b0889c92a3))) (q (ReplayFast.packedGroup 6 0x17722ecc6590bb1144633385108b1b198c288400d8b1a00322c2c58500191f8604e8be08b6b04b42da45578a66155a3efc53316bd1f6e2998b608fb301145ac44718a6a11c2123c55d048d153e299854e87db156c1f643ef8ab60fba1f8c55b07e10fae2ad83ea88df14d423744778a6a11da239c53508e511d629a84748997156426545518a6615422aac5330aa9154e29985528f13023c5ff404d809a20523c3c04d10191dd602688088ee701344024769809a20023b3c04d0ff91d0e02687f88e7f01343f6471d809a1fa2388c04d0fc91b8e02687d88c6b01343f04621809a1fd2306c04d1021179e26985708b9731fc02445c3836a05ea2dac097021603aa2d8c457003514560e5828303c910862c0824f16890c8626b835e859b04dc1038c748523190c3064289852215a4144428d8c1e18d20d7c6770b9501ee03d890100f623dc0d7807b0c660c8407385290a3a2eb4113828d0abe158c1458c7105990c860d7862100f62eb42b0842100fa014c28a8c470642037a28ac56106c22d5c1b14421835e188403d8bad0ac6156c2b0855d178a041c050812901be022c0298321861a0c1c1af431f836e00a402b414d801a316c2f3407b98e206bc073804d00f61b8c3fa80d9123901ee0d78bad0a521474115855f0ac60a3c03d88df114221ac10382830e9101ee0d78bad0a521474115855f0ac60a3c0a681cb01ce0a34190871101b21c7409d831f00fa1d0c03d431f835e2eb4294851d0456157c2b1828f029a039c14683210e22034c06c8621063e145402982d308420c3c2a782348843072c38e813b00f616c42da86770cd218dc2e18743028a1d9c084873f012a212c427885108420e4a3b3c13b1072081c47383bf11d51d0e2ad855d178a041c08480930e7f04ec2d885b50cee19a42e985c3017e081c2fa88928e3b2eb442b8131050601ec2d886770ba6055c0a8886f08460424439814517891c460a680e7051a0c840e58bad009a156c2ae87ed0fbe1f94103813b050601ec2d885b50cee19a42e985c30cf61f6c0508c2b020919ee04a80be8c6701343f842cd859a0532310c0350ac6156c2ae8c56859b0c7c43082cd040e233a166c2cd0e8d06be63881ae8c13006416445cf82be06022d9c15f02fd0e3603e8081083106be0d7887b110621f40e5828d0ab2157443c813105060e342e7888d06ea2e9c0da84dd174206c21c6c1af10fa072c43c8131110e0e3403d85b10cee174c141804d0fc216cc41f888d0c42141c44545b3910e21e4442842502ad06be0d789170b6618cc02687f50c421822319c9250a0e248a310c08f0ac615842ac855d061e2ffc0298011006607140d84609924a142448c45b38b9e16ca2f1c1d90a05177e01b80528b9f0e1c2ac85cf181516ce41f8897123e0f8c26d855f0ab6157448c8439084a1dcc2bb86810cf618241f0c1eb04710b3612d82cc835f16cc2b185290a3a157c14781af07c2257445082830c42255c0a4822b09be1da21f0c1af0bbe0524294851d0456157c2b1828f07c205320d7c5b3039604dc2ad81af11420a0c310895708320d9c2f146218ae625720d7c5b30ab6177c0d788ab08320dfc45141af83960a0c09b855b035e0dd420c85e38ab2157404388b4835f0a0c09b855b083215642ae808717ce06bc0da8ba28bbf16cc2ef85e30abe158c14785290a3a188445345e38abe158c147855b0ab20a0c2f183e109be1e222f1c5290a3a25d41f186328bbf013440a8573101917362b185610ab215745ea81ae8b6715740ec8559035e06d40e581370b9a228414185b3174d17362ac81d9186215842b1855903b215740d781b302c207140ad81b5039604dc2d985cd070e022404587108b9b157c2b1828f039604dc2ad8711011602241c084390bbe238c44985cd11d5177e09b81cb0bbe16d433485e30ab22ef40c54711809a1f941418ba68c4b02142e7462187c61884312814c8c6718cc3108625819a08aa310c5630a5214742af8225051605322efc5df190a25822efc36900f5173614183e3084a1e1a2c8c3d508750b362ad85590aba1d0c39f831f0e7506161bf808881d3306c02d40c98d360974351404d81d2173407480c90ab615642ae804d1812041a026c2cd00ea03a402680c90ab2157443d818503ae06cc0da827b126e09fa166c0e917c60b34064855b0ab215742c882cd01d2013443d888110c62fa41bc8be4859b03a416685cd819215740ed827f042209ec2b1855f05250b3616680e903ae156c2ae80c9020e00542ac81b2859b03a412a804d110621ec166836706ea1c72166cbe501d30134064855b0ab21574074887d020e005c1668917067a021c31042cd81d20b3463888d287bf01ec2da86690b86173405f42cd809a03a437182cd025e225a166c0e9009a21f42ad855d0192041c05088451842166c33b85b1039201ec1b3837307bd03a6638855b01d2013406482cd17a2177a166c1cb009a0b3444088db175a2272166c0e90ab2156c064855d059a164608380170e220cf2166c1cb10c60134446887b183e0de4166893b053e21fc16d8c68859b01344468379183e20bc43d40e998e216443b38bad01d204ec43440e981d216442788767175a21dc07484f10b221d9c5d685290a3a08ac026828d059a0dd41908624859b312c2ad855d0192041c0498bad00f616c42da86770cd2) (q (ReplayFast.packedGroup 6 0x10561c183e90829115e2678457065e132a27dc68902e61a3a27cc4f9010e13ea683c03f00d932de2418cb699eb044c67a4d058b3215d2427c027109d33060ae8cc09a0704540a945038976140a680cbb3031533fe19f82c299fb0fa40804cfb82f611d2219c4330ae133e61dd853093bf044c08589de99ef0d441614cf5836e015a178c2f1124d053e0a781e499e304bc6784cf382260162427c113109d3046608850c8c9f081c3274cf1905e0122677c1b700b533b60ae818897171394587c25d0aed2c365c58542933f0b8c176899e85eb0bd457242f999da2c3417c8b0e99db0bbc1788b2299d70b6c17382e5162933a617282e105ce2caa334c01f0cd22e7a673c67d0a8526a64d482d713453396097815699c7308c6344ce181f207c41234cdf99be0bd417b8b2299bf2c6417c8b1c99bb10b406e4cdb889211c266cc4b9096e112423a4007839e001a66bc3310995335626b806b06c9334e12d857899a3093413d4ccf853a0c8a666c5f90cd9332e0b984629073016441c80b49143002c00188a0998b093466248a3852e228a2fecb590bfa07f248ec55d123933262728574998f185c3434b6184a62d82662c0f90245330e22484948993131c264849084cf04c41334cc1839213822c3c587031532fe0d981ad197b07c465dc24b048d32e60ae8cb783a2062a65ac2d100f2062a3fec3930ffa18ea659c4f508a21242658c08100fe140a657c355195b0a7c19a4cab839a3062654c3e7020d329e0b48194994b09342b84ca387c603ba650c2a70a61327e02182c892f3046c4bc4c9d8116014a64dc253024a04a40508106898b0e1426282a7066d3266073831d07dd325e2ae82490ae12da62c08b68992b110422f4c938ade0494091803b00e1323e198836298ff112463f4c8d88e211bc022895c8597110416584bc89bb137422384bc99170ad415e801a95c70974142499795c6265c16d8aea9913262456182db158932162bf855098ff12b423749d398fe275c1a089d298ff0d141a48a5698eb0f5c2a94c6d89c615da31fc53509aa15c22fec63f0bf931a60f481fe98cf098459b4c618882118262dc4ab03011216242853091b70dc446d45938b261a0a62bc20b0b2e19d2626c10f13c1311e0ea8c4182ce065a61dc03f00e130e638486fd05561bda61bc16d02de14c2618c15f032d30ae4b3825300dd30a620b807d0751309e1b985b8983f050c12180fe983705840d5467d8cfa19aa608c5950ce5302e00f8c09868a01625ffc3e306452f9e2e885ad00b12f9609a809d01d52f8e63b805697ab00bc05a4bcd83ae02225e2c1db03292f0e17785bd00952ef604a809d136d16f62de80b4975f02b40834bad88d606025d5c04500352e962298ba38a7614c25d0c08100fe13fa5bac37908f60b425b6c141014e031213ac1430486075c13a4b6b84862dd25b1c261171d2d86035812896bf13945aec3910759155e1eb855696b310fc2304b5789ca15da5a2c3d7086d26962bf857092f3028407f497589be15da13ec1d704f925c61c385008597117c322865285830b0400982ca92cf02340384961807e0d544aec29f0585255e0f4825d04152536295847108de011415082c2928f112c265494386620faa49bc0f907d924be227801a924714d42f3491f889e113400d491d849615c248ccc610509245e06b8122922b07ac11e491182c206b2480c66f0ca523f622084c291ef075c1218c4c91e70dd42dc48eb801e05ea425c1511096015a473c03f00dd238e020818091bf16a431148db853a0b9c45048d7804e2314469c65517ea169a462c11300ad099e0e5828304cd22d629a8180915f114426548ab83960a0c62a829104cd229e1a4802b00b5228e01282db11430b4444ec6790095225e019806e9127050405380fe911b135c1b1488b810201fc400845109fd221e1ea8434910b015c4258152910700e45ac45cb850604c42e546eb82761baa440c02b069a016a43fc0ff020602bc1f5487d806e0c44029487b861619922d8c0230095116622c85b090f30a8c161487786fe0c341d5487397720622437c10d02a121ae1b685b890d3051c0444863803e0bac1a68861809631dc02c485d889611ba42dc14b107d215e215839290a3027c062484f82a60164425c5a90ba921161c38800907f077c5b148398b7e16aa41ac2f50856013c417cbcb02a5207e1fc81529037313c0b58238902b0d3402c4811811e2d72406c01903012026215815283870fc420c41c1838607042b848058b722f32400c1df0a011ff6477804a8ff30a5c16847f583be09ea320c4cf0ae1144632085108fe3027409685ab0b4e16b45fd81af0bb202fc0758151040a08dc14082748fdb015c334c6690b551fa6477804e8fcb02341ad80708cff185c14242a385460a84298467b827216e233bc04917761f82338c1df04f919a647780488bdf00a40db85ee8ccf06d428a46658a9a12da331cc1105a1198624c89a48cb315745b64655825e19ea327c12f11ad192e1b588c485e70bd417946498ce21992316c6710c59180e33886028c8b19c432446318cd2193a2dfc6690b7d16e633b85b88b0b19dc2c246198cee18c230bc6190c2d182e30c860a8bff18642ff45eb8c3217aa320c6450c81190e33086548c5f1984317463f8cc2192a2c6c67f0b19183e307863e8c3f183c30f45dd8c86) (ReplayFast.packedGroup 6 0x349a6bec57f1b421e92143c24d083a324c040841683f307e46be8ba307fe0a1c6cf824d01f235d41fc87ad0ea235ec0f48d929b3f07e407c8d7d1aea09343df875503d22e8c1ff84df0aea364e3408b871b3e07fa6c5c383066d34d612381d71a6935f61438c8d8e5a0fe43bec72903c61de2396c72d03c61df25d1c0f91b260fba4a6cc8d129a0fc20fcc2870f4907de5d18b7903ee07e46454d4d889211ca69acd35035a1e9e008801905851e963d383f907e61e925d1c7d30cb211c23c9c53508922e8a3c6c78d07f21e4a693c24d0fa6134c2378471056e05846d44d0d89a6019c6934cfb89a6004c03382bf1ac921460f482088fa714b422789aa850f093414380f907121074269841706520e1c1c883f1056e0ae415f85210a560ee400d86891a9a125c25b439186fe0ca41af438989a635f468c428799f60a1c15f82b709a636ea143c49919f60ae41e583db057e0adc6d0824d1b6234341c48851050e36e4291824702360e421e5cdb3079a0f2a1c8c7d31b6a103c26985450ce616541c88361071636446b1c4df0a191f4e269840f07220d841c58d630f9e1f4c26f84050759358e3df8d630f65214615f82b905120934136824310a22ddc6c5438989a633ec15b82bf071236ee6a68da887130934686840f19f60afc15c82b7024604a4078806112c20d6c6dc853d09120e246db8da89b7336a46cac015077636526dbc1a5011136d61f987ba9a1b134c6d88cfb05720afc15b86891a1a14ec6d484b71a9936ce3e083cf0f2536c62c18da099f7134c67d8d6500ce36c21e5c3cb0f3136c669a81a51b5133ee00c8013089a33ea6d7c383082d2d7626f8b5c8f2308b43c84dad89be2dca6d5cda5048d36a61268da51b4f006c07a89aa9b4b07dc0fc801a9acb35941b14da3816a2edc0a94d958a6a15740fb844f0a6135ee26f85749a93111c27784be9a1b09a46864b7988de35ec23b479184d20a2235ac4e5093a143220ec08302962de21c8cd931b0e1c1c1c883f303c61dec2bf8da107f21e921c8c6b50e0e0c741f987bb09be107422483910f2212b46088d950032004c14f817b08e530462698d4887230e442538c110a85368629a84d319491e9e3d983f50f4d1ad66ce86b49b3f02cc0914d9d8f7e366e6c88d170e66093407c832907da14bc1238b77179a09b40f187829b3314dc07c832907da1a244138d978a56125a6cacd1706751ad63df83fb0d69364e68b84d31af936461f987b89b1f05cc25085f89b1b0a7c19d45f98a862d24336850f0bf1362e02980e29a5f14ac2908d2e935726ac1234d2f8322125a3dbc0b318d11eae3db83f50f5513762778d2f09b934d669a81ac9b131d4c1f987549a1b08b46864d878e560fcc396490182e61c22358c90107e60fdc35849018f660fec357441d8f661edc6c184dd083a24026c1c4dd1762360a6c2c1730d7934d62278d34994b15746524d8389de15d26c0c5130a2e1242117c1f104d214e41178689044935fe1398bcc9a7f091c2a282551a7e19aa497c47708e20afc4974d7d849a03e41f6852b0a5e196423a8355024935ee2968658999b07a466685449af305cc6bbc1e903f932861528ca09a2f345c12680f9024935d612481f104d2091a6b9cd730d5a0fe43584d7387f60ff43d34d718ef20ff43544d6f877203f41f64d6d86fa0cda6b5c55d03e22e9233fc67f0d0d35a615280af0035359e29b849689cf01fc04084e69acb0cf41be83649ac7137c2028b72934b093c4d24d2d84ba34b26b0ccd908ed357e00a80170366021c19e4d5d810602142734d5b811e014a6acc0e71229355e00a81069aab07a41004d53873a02226a8c5330afa15c20b5c16b07c12dee12d854316f60f826a7c2a7053e11ba6a6c16f02c211c2694cd290d05352e5bf85769a930ae463f4d478282029c0804d45999a151a6a1c6511a831974286466189ca1f22179c66105e534fe2718c509a7b09546734d3b8026060269cca7701c534de2508b48934b14cc4d24d3582c211d2699c2b908e934c626f8b948b3316646284d2f8c861a142bb4d2d92321512695c2bf02f211d2694c66f0a85349e15f83649a4b037c18380da9a47125c25a4d21814202ea2fec49b0bf933be0a480c498530dfc6144ceb805233ba17ccceb05f1328e09c8ca2918b009c4624c79803e31e2347c3690d1d10560a284149a3f051467e4cf3804e33ca5acc49b16b1347612e85788ce3052c3384c2b811a30aa082c55b0aba041400b85590206021419e814300f5251e2668946995305146544c9d806632725a5c1d51695345e68b80710022004c0d68087066d346e24185869a3303e41f74d1780fe02040d68019066d34561c38d1383b20222688c1730371343e05982029a1b07c41124ce9802a003c0c04cdf82be0662480c9010a89313622584cd08e12eee5dd804a986700dc6194a7790a20392039c08d00e522861c281d9098e13f22c3c8a10b0d277e02080ba8fab277c6268a768f47128c3d1449f8946127c25387d48f43139426f87a0935b14ec22484908cc3337c33042f399be26b417989b099bf33a466f4d0b8df21e8e253871a8f3f126c25184a10f451e763cf849d0f391fb600f87ec995302bc654483f811620fa684c15d039e062244bc08b112d05fe0b0817e9727115400d4b73972615d2347c29906820c8a344c16716e5)))) (q (q (ReplayFast.packedGroup 6 0x4c44254d4b891e14c26a0c25102511d7629d849487a30f443ae433b867601ea69fc44f02ee11c269bc01b01ea36aa69ac25b1a96313a694c3ff086d1de61fa8778999707ac6654d278ad204a268bcd57035534460a582469997096c11d465b81ee196a639c57118e6049264dc255166d2d7e225847116be3216022846e902b00ac40a4c6d8286041a475c01511d5318e09281291276028461a804300f6315e14f801a98a30cec226829f08e924ee00c80150ab6041c5e080850f9f24ec03d4755880a100c3e743d18eaa0f443a74bb183b6065a5d1c11b01c92e4e12d828497230cb41af49a785b2269a079c0f307d92dfe62b854496f314ec3ed85308e73096c39c4b778042012a2cfc7c90b3e1b3a17bc2df05ee263a5afc44b190211c23edc1f30fb51f9601f87e4951f052407148fd818203723edc1f500351f2e1bf83a48f93097413086d88f8707740cb47c1846a2bda3dec3ff0c991eee03583608f6b14bc11247b395b20a0c547478584b608e23bfc6030d051dde62786d88e6f028c052853082d7313c12d816a8e5b096c5ab46858112017c64d465b87720fb232bc0b70245193669485748bd713442ac8b688b3309544ba45538942154a2aac4df0aa7097459b44ef879e1c9a26ec3cf0eed136607c83f0898706dc3f6431d863a130a25fc4410979124e328845389be0e4221fc1730bf1107629d84928817191c6a0439f8e6a078c3c243978a6e0e5a136c27104e609b21cbc57d07a612bc2a7426d849a05bc07c8b7701120ca42058d18845f1eec1fa87ae83ef0e6c2c841b9873e0e5c044416f837207dc3de81b903ee05bc11787b482df05bc0dc81f7049a0f343da80f91a7d06e638381b90a5e154c0b781f10d860f3413643af88a62e4a0dcc70707e606e2136c173199a36220dcc16f04da1cac0b981b91b2109b60b7824d01f2091c12a826b879a16620dcc4411a6d05be0dc81f702de1f1a117c52f0aa505be0dc87c102de09ac3ae822f1ae909ae3e68db50882093407c826b048e14bc49b83ff083909ae07c825504da09ac1fc87af1722022419483f1075e1a143418c50883b137c6bd8bb1097d05be0dc87c11b6a06e43e087850f9a110439a824d01f20fe43d7841d0eba07c412389ab04aa09cc344816f16ee2f3419483f11a3214841ff885b0aaa125c27787ca883b05cc6bc81e907b217dc2c683ff075e24da1d8cc63072508be07c8db4837308bc0dc81f70f790c56636865a845f06e43df81b9062a107411784410f660ec420284df0aea1a0c34286d2883b06e4396435780ce04a218ac0f9049a154c18a852f048e26ac12a8b770c9a03e412685530a5e1a2412382550a5614840dc8085083a0d5c09283ef00aa0c7447e86570bd6344426e8736837307dc21f87b5087e06e4117857f0a6607dc12680f90aa6325c295852f09b2091c4d58b9104aa09b43448db7065234641ff83871ace15e43e287570f861a0c0f48d26887f10fc324c3f30e0910fe0dc822f0afe14cc0fb824d01f2154c64b83af0a5614bc12389ab04aa09b434484d90efe2e443ad8db718a207a419486830c92346421f83871ace1f223bfc0f9049a091c1368255135614cc2bf8c9709b22e44326cdb7065234641ff864c8d0b07a4324464d89be15522bdc0e7024515561c88bb10af506e60dc8d3487b334745bf8d768723110425f4357904e125a0dcc1b9062b03e412685530a5e26ac0088555083a105c0408071024906e60dc80f903ee09345af85210a5e0edc4d580110d120b1c18a841d082e09f41c8823106ae08a40658122862b093407c8b5f0a5e091c12a81f707de0c746cc8d9d07b203e418a83ee87b313743e14315863a366c47e86430d0a31420dcc1b901f207dc12685530a4214bc1db89ab00221a241ec81230592155420e87db04fa08c411480c70629155607c8d1707dd154e07c824d126e0fc420e8dae837306e40fb872f037207dc0f1877e86af14bc290856706ae08c42a941b9849a03e45af852f048e075c1ec852116ee2de413e8bcd16ba08c419485550aa6346424c856707220d8415480550d8605cc66581b90bd619325bcc0f9049a0f6420e812507de0d541a9831d1b3a23f418986530932191463081730d850d5e07c824d04fa10741ab4b5f81f209341f889370652107420b435787de0d5c09247b587e61ed25aec3951aa517f60f485fc8fb7259c09247b183c61ba23c7c3830671111e1be833883f30c74154835e83ef09340fc81f70f1e15fc6d087db01f22d743d8844696bb148c1198c848fb707e46be81f68f630f6411987da8f1f07e40fb857f1b421c1c24c84b1095635f45d183ff07f21e3c5ae878c8f1f1e3c5af87b08fa7078c3614287807e049a0fbc24d050e36a407c8ba316f207da223c7d3135619640088019058611ca1c4cc8b08dd0a1e1268389088e03e45d18287083a09f42978daf07e1111e3d283899b2a07e412684d31b5203e41c487d3083a36c46408475056e3694223827c9b63019c092427d84fa091a223c24d01f20ffc25581f1048e095426f857b0d02194425f84470e1536a63838d3587e6361c0f1877a850f093407c8ba303f212c40f882871a69367e00a8019077536563c18d9383c61cca6c1c2bd08e5349e2238d830c920c741d783f0929b00646ca41f7850e1f4c0fb894c96f3134c1268b79057e) (q (ReplayFast.packedGroup 6 0x2732061cdd11cda030a33bce6b1381030e0618e5b1d21030e4da867713a2059c061467792f604ac2e387e10cee00040e6858a8cef04ac3f0867717e226dc0e9814313813a464e58267936a0f044e240c38106065c24589c51d22273c0418195018626d41e289cd029626e472d82669d23020c4e281951396030c598c3c113691f861028dd08b8f0de44e2429197ea1f82133c50713a225ec4e0812b01062cc410285c705222fdc1338515046e06d45a54b3192f6270414181cb0cbe26ec0118c5d036a059c59881ad138a11e426388db138d3a3e0a380c4975b057c5d64e8d843a14c415180ab07753a2e1b4829906493a2614e82d09d0f0a0c0ab4bb99772012a738c3c51ce13a1609989b89d07052c0e1c4c703853a0625d81b29ccf11e428046e58262072c2dc40e58dca039406889be8dcb033c3724dbd9772063a376c3811ccd1b9637689c90dca27044e283791b7a077c4e840e581ca084c4e086e513921bb61b589c48dcb26e406189cb1d0201fc04780e5050608b411886f5079a0f3c3768b3d0dc93a0606189c506ce0de4689cd1313a139fe4df821513792eae1518baa9cfb26fc10a89b49cf7142c4e74e7980fe02042804e75870e39d44e64e7785ba397273ac3c5077a26d4739c0cf139539c606289b49b7b0ddc6de89cc9cdf14244e84e6d842a26fa1f2c38307c939ae10889be8fc31f844db400b8b761384146800b064d39a60958133139a0dfc733c42d082d39960538c1e9cc71e2428389ce9cc3120c1bc8c1517a60b4472fc00b196d39764e58e5b81b226fa72cc1d105c2346a6dec36b1b7a272272bc24d025139564df8e53819a03444bd82e5139539464dc812d16da26da727c0cd137d37be28a8283026237ba242c48909093936129805f0251392e12d86dc9c930a0c3f94e47918221641e088b89c8b0a5c5ba4e438fee18243ff4e418a6a173a71fc0950b1538f64bb8949090623b271dc045059138e601d80ba8c1300fc29a86089c1b010c05d4609853e3832008c53500221822701c7070a660f34387487187820ef4438486790ce380c4a04e379c6e11f423f894a9c6f23c423d88d89c6b14cc11a89089c670f5c2a74d8587f61a3207fc0ad01fd1ce612e87388e97361437740eb813a16ac2d385ad17f606bc2ec87e10e9603aa718c03900a5283627f89ac8fab1f545064a15942a34725a7c4d7169d38be291852d092138b629a84d516d138ae4dd845d138538a608681529c4f18ac663492f89a624ba0fdc019002e07ea712c4d308dd377e1f88ddf07d503f6125819f003603f46d54e23901e258c17089489c4311e425a4e1f984635da406c045101a0b1a70ec50f03f9240636185351201386e14782349c3314d429984b89c2f044c27d4e158a6a00dc709c161030118a6314815d03923402708c15d0392062a707c5a919e5186e5e7861a9c1b0d541644e0586320c6c7028e0b86b6239a704c565029610da703c4a10f293816046808b063536c60178db09c070f041df89449c0314ec1154d4f9a9e0cda1f2c2a507ca0cf26ffc737003505a6298849702d2076c10c81949bfb13542384d1986623462688c1451a2137ee21281548bdf0a0c0e585ee9bf315bc0924da3812a04bc6d14d75806635d211cc7cf053e01ea0f7c26103de08e245ec387117937de26984768f6b13941d645218a421ed26fac15f043e2f1268dc3791a35331e09885ba88bf0aac22f4a15998e2b8a506c9cb141a043450a4df382920cdc00b80c49be337c438d849b0e3d1b2e38d81730d9537c6250849d0e2d37be0aa85f38bb217ca6f6c251024937ae61b81aa9bd30e0c1f48cac9bcf0e0c6564bc7825e366a0c1c46b030518d60e58bc6820b041431a4de5853a0dc41684de3803e012a6f0c07d010a0e9a11dc1ef0475377e0a280fe925304bc49480be9bbb181421d461f8c3e16ba6edc037030205ec6ecc4d508dd375e12984d11aa137562be843a9ba7112425584709ba3059c0ea81949b9f163c168800b09c1215e16e88568ccb0c143324dcd86620fc20c1c0450305372e0c8817a9b17159c23842a78a560fb41f882a71b1537261c183349b8f139424e8c668817137c2058c6084df09bc1444dc586660faa6a1c22d0511190e1b68ba68723190c1c84c9b89be326c14744bd9a8612f26e1c04518ad0f4e2be83d30a9d37060e485868b27164c2bc4dbf8042025c08580ed1aae012a6dec08f030b052c0c24dbb83aa02226dcc097025a03b26dbc4231b6b04cc0a94db3814e347a5e1c021178536c614b82d70559234e4698cf28f970c34047842d0f95209e26388269b5f02341be835300de004c19a4bbb8caa00845dd43c781f2093448b43b3812a0ecc1e34da9849a091a331c37902ba198a6cec4c7066d366e0a88bcb9796012a6ccc0e71889365656283c5159934fe0f5858c997f076461b8cbe829b05740a68d0899eb009c67a488d80d62232695c4d71a5520fe0a5883e991f133c6474b458afa2d1263ac4d51a7d24ee2ae893a8a7314e42be823118e922ae09888aa8cc7120c3318cb685d70bac64845e58bca1684024c0490006062a5c2c0371709364602182c2923324642a1467d8cfa15026c4c05f0389269e5a5849693430be44d089a7136135f62908523016135d604580708ef31de43bd4d6788ee11c422682c29aaf2f5c2ce4d53804e) (ReplayFast.packedGroup 6 0xb9c2c3426786d60b543fc4189938a26f40c489bb04ce39ba0c4c1c906ce020400280070a1227441c389cd1a123a146e78c550b7211fc5d9859b139e39c41de82051396062443e897a84cf07241c389cd1a120d9c73a897b00463a1462c4223889611d20c7c267011e25ec4e78381137e109c4de81c90b1211e44e2818f13960c2c2a684b90446161c16d89c308d626ec0ae818b17ba166c62442239d2a273400583de831f273c4e2847904ce023c4bd8381084e26f40e489b90446013c2f28dc10b36176403b8e9517ba0a344e6818f05020a0c102867113811626133838100fe1402213c07f09161402133c9cf137e0e0413389cb06160eac21689cd138a0f141efc0d11369099e4df826712f626e41c080070446013c2d085d90112077c4e0813105060a36213815684eb04c4743426781b2272c066826684470b944e2419b85ce2dd20a3c133184d005674b800b86ce001c20b80bd19b900160038017000a26d44e2800b136e00541b3837906ee0dc41b589d1139a271c4e483e9066a10544dc81b903ba077c4de89c1059a193c4bd4015800a26d40cc819b040a051c4e0800b136e088c00a8b6b04ea06d41408ba6828f00144da8147137a081c0cd41c387d210620cdc0050b1226d20a3c1d5000a26d41118093002a26e409783de81df131c411400b938a00144da8e5b051a066c4e889c500160dc441389c68017002c4e08147000e0a340448005136a04d4111809317d62f5c2dd820504fe08dc07783dd0719002e00589bd000a26d410381c2851b066c4e88005136a27141c38e5a8387051c00589bd0b76271400289b5000e0d9c1b580891392023c74c897a828f051c0cdc9c506f2002c4de8005136a04d41118c5517660a3465b897b0163000c5f8400b81ce070c0588015001616ea058c9c5000a0054003836706f20ddc4e889cd03ba066c04481f501620ee41c645c7850219c20e1c1c3139e122c3f089c513a20de42ddc005136a04d42c4c0930446162a0e1c00501ce12640e181dd091a26d44e28017001e00540038819102e0f144e6838708320ee45bc8194838735f471784910a5602c20ccc12f1371062602580030311002e1028198800b00140a389c5038626f4727897b06f226fc0058223002a08540cc84791ca61622146c483198226ec2848e631391070e2e3800b044630644e28e551cc1002e05381c3136d00164e2800513a219dc4de80a7136e088c24183790015001600285010b76131c4e38479051a27122ddc00509fd0a3633b89bd014e26dc11183710017002c0e1c12d1371002e72a8dce800b00144e0800b137e084c728400b86ce19dc4de80a7136e088c2db8c55183216ec2e88bb3182a0a3400589d103860df44e289c90906397c1b382d10c960b74739897a8387029c4db822306ce19dc4de85b70ba216ec146800b13a2306460a89c7138a120c14e8e5505a1002e1b38093002a0e1c1c289c5139a271c1f18ca3053a18d2002c0a7136e02a4111801504aa04dc002800b06ce0e1c1c285bb138a27344e3828d07c60a745de83268017001405389b7026e095433b89bd015602a41118015000e301c23c89c51662070c25d84c7139a271c1bb83e30015070e0e18b30980f14040024bbd89762cc2002c9d10b8e27144df8677137a120c05389b7044604dc60c88ef182a0334729800512f52cc60d98cbb035919de73686768c6b0c9c11b8e808447071c00a8635032a2ef44e889c5044618d40038819102e07d460384f5177e02ac1dc8b311369301e31a81c7002a065a5dec635038e00540ca81d3138239ac31a4677802a0652111c635038e00540ca8635044627440e9867684472ef41c389c5139a3a4c00a8635038e301c0cd8819102e029c0558223043e32fa684c2e11cee25ea603cbbd138a0e144e3829d070e27341c089c90c6a01e40498017001e206440b84790916273c16f82d10c462f5c60382371b4a328c5df80af136d301e0e38c06977b071c00a81b3038e18d400b800f002a206440b8da5177a065c5dfc48d1a952ef600380ab077226d44e28b31878a10644e64635839226f22efc2830c690bb66548168859b39744e289bf019a2cc20a3c1d913a1030e3078392800f271406189bd059a26d40a389c1039e001c4e482ed12f60b841b585870906274404280831ccd0bb616689b5019e0b344da8149139a0ef44e542cd800e27241b580c3137a04ac1e289cd029605144e08bbd039e081c2c54007859a001c4bd830d139627141de83c1177e2732166c00712f601f40298013001e177c16689cf0c0a38ac4e180850756378449786f905da1e8c1eb89ca859b030c4de81c9059a273474a8e90859b0b345dfc14913690b360a289b70296270406189bd040e0b345df89c1018626f4003897b0f1234244dd4e91800e25ec06189bd025616dc5b38e4f136a3a444e6814b028a270416689b69d23001c4bd83bf1cb9001e4e280071d213a4e1e289b4800f001c4da89b90292273474989cf0256021403e82831d36055c20d842307560c2c4e54e9b800e26d40a489cd018626f40e7812b0ba63a542dc4e998c9e26e2003c0c3137a04ac0034e939d26030c4de812b138a11fc1738dcf039e3a4674889c0986f30dc0d94e939d263a5e4e68e9586ee2712749c0c3137a04ac0a4814b136a001c4e04e91828e052c4da8e5b878a))) (q (ReplayFast.packedGroup 6 0x18143e18a4f16060f0458347c398fa349232fc15f006e1f0a247c60513fe123c32f8a6c8f87029c66e465f8c0a033457945c38216009c2e1884a891f00dc0af8181147e077432f815f0f86123423c848f154e0b4c54189ff14be0dac01b8e41056a11b415c8c71186a065c5168e8d1416299451c8e890c4616a452889db14eb06ec6ba4a51804e043c6044a3f93fe00dc0af8a3f0302322c060850914e928fe55382d313fe297c51f850915f928fe66f847902be06540e38b9906d6033451f8a6514a2389c7444aa7954e374466b8c46954f0a7c01b815f18ae39040ee83850cbe30043ed8bbf0572333a52fca5f019a2ba24ffc9ff060e2a9c1e08ab0954f27fc5534a2d856a322c0578b7893ff2a0c18382d3006e39040978b1d1ba208146388c4719ae123451686550b922fec31585d716562c8c4048109022627fc0dd8c0c965711e459583c5053e131c1e08b7907ca2cba516ca35078228b2595c36b1a952c763028b1d060e0f045954a838c0a2a0c0698af29507360c05080931a12345c0978d13040a0c1c0af8037017e2fec2eb8d8916462a0c2158809180e04244ff808b093e367615c81809b1307d401b815f188e0f044b68d369b07057c01b8cdc9aaf06d46194d4b9d120f045944d37814a1e4c0c04d17818e034c5244d13860e18140af8195018e07740698d1314ea14245364d1395d20f0457b4d0981a62a4266ecc8b0301335e4d68cce99a300dc0c04ccf806e173a65fc44b0d3a26e2610cbb71aae308265bc08100fa105a654c04b1bc6008400041978036065c0ca83b90f252efe1c287c3195a0ee45df4ca5870a367246fc8df1101328e0a1824101fd31b61708dc098c701f404283aa966b151459a8b0e816302c40294c55806a37fa13ec2771b4a09f2620c379114521f62b3843a8cff19fc5ab435f86c2341c1af40038662000a303cc4d057212da12bc87d050908ee12b8607047530de2568cda915f08d406f469d89ee22ba1c4cc750711032634e80c88be707942f981568d3b096c130869c8477095c11d4c358a5a07d41c44b9382162e4a613c5230a3614a42978c36981f02a4747426b84c209aa603c12d1c512ffe0968dbe8f7700943dd46ed82961bb25f3c2511b112e9e2ae8ba697b70dc46674bcb86823a2a5e1c581086d2ef62ac8dd6904f0e144134bb7821636e2137c22d04dd2176266885c975305045d44bb5811a382a5d9c24d1a6d2e9e2b18c628f37100c3cd4b81848601f403f8c6d1a2e02847264b7382862f325b2c3e916c92d6e0ec84c7122129564c9878915dd274626b8ca4939f116c25a49cd83ba197a4e5c62b04cd27262248cc3181e12424e3c3d71ba927161cd835e938702cc2bd49c189ca2cda4dfc4e50629247626b891c937b10ec30280dc865b134c19682b706c526ee1c083aa9373132c0ec8500862b0c5428649b780860b1a4bdc08100fe140427f8559177d222e12680f9135521f65c0820884471334111481780560ab430fc61f00b109a60b98647170e3874230420d841a159442d887d03be052c40b82510296077c1c680f917b609fa106c1df0296205c1c3897b10b6077c0a5881710fa09440948c35070e09a465481990b02211429d888b0a62083414949b586160e8a4bdc41901f209fa43ec1df0296205c1c3827b01f2106240cc12f02a5205e0928ded19a11fe64e98a548fc3160464b47bb85de2f2c6db479f90122edc5ea479d812e2f0a355c37317fd19de092803b024518d6020803d024d17be0508100893f00ec037440d892e125426d849916e5002e24f800a81e7103407945e5899e335a0d8c019035606c40ec84568b1f39141bc858e8bbb00ac0868be701d9170622484ad1b05161e129812289070e2c21a43df86fa2ed2195c5670ade0a2a167c4d7074d0b3626a84748523082c1df8578851b02dc5b041998296105a0c7c4d70f75062e1aa8d8c81cb044c2f7401584a20a3a005c79f0f39001e01f8c56800b0cac001c4cf115d00060008205000637444de4001800626f400389b5059a25ec000800b000a02440e681cb13a227044e2818f02ce0b9c02781890522166a001c1c900030004166800b0122001c00a89b48003001c4da8199000626f400389b5059a25ec5f880010046162c4dd820501c9062660f8e4d16d5000e00389b503320b344bd85b918322fc42cd8bd30006013c0c582cf138903960af800b016301fc0ca407782be2eaa003c005000e031473f89c500160b3403b80b1012101de0e482cd12f627140028007018a039472a8586801727140028007031201dc00580e5018906261ef89bd0312272405882cd12f60724146858705ca272c73489b8851b0f7c4de8189139202c40e48005000e002c06282050d5502c6241847f031e2742005c18913920f7c4de81c9059a25ec4da80b108f217044e8818f051a0ddc00589cc8b830b344bd83df137a26d40c489c90392346c16982e5078a272c4e685bb885a2d6a058c3df137a0724166897b0b7627442418379016213822ddc18913920f7c4de81c9059a25ec0c7847f0b8222844e3418987be26f4166897b000e39640c48d1287bf07544e285bb1392001c1ef89cd06fe36ea1efc005000e0f141ef45bb9cf631042458e6e88430e9c21083aa8b130b84025417582ba008c02581750bba168a213c02317710f7e73e8e70851b) (q (ReplayFast.packedGroup 6 0x1a144ef413b843a170c746407582be00dc0ca80b100a601fc6188479011e32747208217090e01d45d6813b13fe05a40cb83c10a1227742d98a58832f065c1e08a3c832f0f2429d808100fa086420b853916aa065c1e0847914de295c16b8467026204b452782ed146d08661de83c114d505a601b819500a604ec047808100fa05a455082190836108c20b8b1a843300dc0ca8053011e05a458f8aa1127e01fc618815f0162085c09d89ff14b60f242438205010201f410c837b06ea2c6c58b826f1606106414183e9125202745404219806e0654029807f1862057c0588217027627fc047816914b62a840978075090e14ec1028e410b72162c60185d301260254540815319ca28a408487c301a608644254169832a32740b48509140105a601b819500a601fc618815f0162085c09d89ff02d21424530416982d214245544169806e065464e815f0162014c03f8c31042e2eb403a82050b9e142451780d315d504ee0b4813b01a60354573413b82d2065464e813b13fa03644f5413b8b9205a41528075006e0654029807f1862057c0588217090e14ec1028e410cbe2844554809506de162c09d813d152a186c552465f8b9205a41528037032a32740af80b100a601fc6188217175a01d4102812f0b9e28bc511836f069a00ac6ab80e88b9f04bc04a88d30b160dbc4ea45c982d20a9401b819500a6057c0588205011e32744fd8b19154203545148d5711ad05a61528037032a32740af80b100a601fc6188217175a081404785c90b9e05a406c8aab140628c40bd81b511ad05a601b819500a601fc618815f0162085c720808f040a14ec2438075175a0a942e485cf02d2284c557809506f2162c09e89d70c362ab20b4c19502be00dc058820500a6023c64e865f06f2355c0b4465f825e162c04a8a1e8b9f011c06980d514a917261528037032a014c03f8c3102be02c423c8c9d0b92173c133862716ce197c06980d513dd197e10280010caa14244f145cf8b92065464e89f501b227a22e4c15f032a00dc058805300fe30c423c8075054a0dac10b84870a76081472085b30b92035406c85cf141e02542c5813b027a2a4c54d861b8432170c1c645cf86d604bc2c58095143517261b58205153204bc2c58095144a034c57045b384ce186c311845b0b5216cc0da8880854b00dc0ca805300fe30c40af80b1042e0a942e48479011e32740c0845b08d6173c53789dd14b2186e1a6802b05aa0a5c133861b055d173e01b819500a601fc618815f0162085c2e780d90b92023c2848a468b9f172401b819500a6023c32f45c9808e03340678af90a122952152cd57054a297406c8a44854b065464e8df5018e033406787b3145627f45828aa30226354a03ac037032a057c0588205193a01d461981b5054a17244538df5019e072c58245c9839a28045928aa911ae035451742a5832a01d401b805300fe30c40af80b1042e121c61981bd0a76023c040807d1c8217242e784ab032e317c4e982a50fb60ccc20c81cd077e2c9a2e4c037032a014c03f8c3102be02c410b8c5b0b91229e0e68a608b930f240ca8075006e014c03f8c3102be02c410b8487186606f4638853b011e020403e8e41032e274c13782a5043a29840e98a4c854b0f242e189da84df057c01b81950162014c03f8c310a7639046fa8c7d04320a9406f4197879207c42e1807987960e3421a4075986601d401b819500a601fc618815f0162085c23c8205011e32740da8079039a0f040b48197156603540c08a1708d6025454f826f017d065e0ca8c9d006e014c047815f016208140da816900fe30c423c819701a6035457c4197840a0604235819711ae19544fc826f939617220cbc001144e237c1334169965a2abc50280d511ae28ca03cc1cd18e206d403c81cb141605a46fa80cd15b905a65048037032a014c03f8c3102be02c410b84870a7611e40478c9d1c8229bc4ee8a5305ba31f410c816901be315415282950542299c1378197114e2962505c0cf01b2292a504ca731bea2c224ffc3c9006e0654029807f1862121c0af80b10a76023c040807d1c8208740c085c30956276e20c84350795212e5e0884b02d1275e097813b152d0a9629882a518a92756588834d1401274e2658c5e90972d0c2e185ee8ff30de46554195832a311a233c2970ff1065623381948ff30de460b446788ce311a32fca690a1229ca233c03708cd170e2ad85310b5f0ee41db801a832b06540af848f806e06042248dda88cf057c5ef426f93a61fe44ea834d14c5065e2d585af182a183c168839314ba10ac51d4195988e123c01b815f0c0a0c2402881950a76085c66782b50fb605ec0c982b9091a39046388a2d18aa065c233819302be05c41378b3118fa216c57283c515e109be29d8cb303460224137877902d61b72247c3090a16123a233c84b0c0a170c504421782be26b40c0419582be33440af8309032a0774247846719161244285884b0612085c069865e842f0c2410b8d7c9097057c01b8dd10302030464545c382be0c2405982170c0a00dc6ce8a750b851f0e14187c28b87057c51b89d7147a04b42e18283149e31f452347c3949e0f04581465f82be123c302819503ba141c57a42178cbe0c1c01b8dd10f860954720815f0302037c233846d057230d46458217015e14c42ac855b1b1a01ea3e1c65f060e) (ReplayFast.packedGroup 6 0x120e241850c8aab1ba409d85548ed70f3c3b549ef8a7e12da4f6cc9d03891e561e787948e5f078c39749e389a633646fb49df89a60adc5c849dd861612e23dfccd518ae063a1fcc7ad07f21efa3c0cd490f01276e3d683f50f7124be21f8720891f24dc49741438286123a49bc44d126d080611f82008437086c60749d78afa38ca09bc3871d0503ae09b80ea8b97008c2e5486b826621aa4eac3831be507460e88d1a90af0dac42b49d3826637ea4e4c4cd16bd1d4e00980690086359234fc75307ee1a7a2b7c25b1a610eae6a080a11bd904ee05286d10f2e0eac2b7813b182223f22b7c3ab0276272424c83d50ade17dc271870d09be35ec58783ff17861ba22b7c1e9089207fc6bb80b302e2353466d8dfd0add272e1ea86fe939304ec1d5879718221e3237fc58108751abe2c081f68d5b1ab41fe83f70dfd1ab635786ac8f5319e46f240fb81f61ea41f7852f1a211ea607d83f08d671ea4359487d9b0a1c1a1c8c53f07210bde17b899105ce2b922b7c56f10fa1f9409449bb8ea60fd43a849a78b3e15da4bdc3f50e5524de15b8e2491fb1c1c1fc86fc844f02ac11344c1807a0104094447789a611da20ec915193213021c4c1f11115038e2c08b4c818316bc1f540a5827624dc3cb80c108da0eac052849907aa038c18c40c187561e5c63f82b5126e01143ed8499089202940608c7507120f5429d8229008a23f469b85590abe107249fc7b10d8518fe2ad863e926f1e5c24c853b014a0eac358c3d50d611e3637e83fd0d191ac666d8567189a10764e484368757129c37b40a5814a04ea13dc4d5071104ee24e870a814b1e5c052849901c314ec66140a58f2e038405282bd056a1f6c60884490a7614d40c885c30f4902963cb80a501c7126422484730a7608a2052c499014a0c5c070c53f07b60f2c13d8797093211246fe817909aa11bc63a853b0a6a038415b8cc300ea1dd443c813b041e038a070c53f07b60f2c3cb8499089209ec26a846f1bfa05e463a853b0a6a125400d82c30fb601d42e180e10eea08b45bc858316a21ac213dc0c10f2e134c253878c82bf112429d849503262832060c7970932336c224846f008a14ec0af817a814b1e5c224853b0a6a14fc24c893f083a135463a846f0c0a03046088389186a0bfc1d489ad198625ec05288fc818312642248dfd02f213542378c75127e14d463183a307560d6c15b801b00fe14ec0608583123a09ec3e7873707b623f2060c0c100fe08b42e6873701b5107624c8797127e10746088937099a0ea45d089ac927f0e044d64937883a112429d849919b611bc15e8dcb1985107624c83a309a6336c2248e25008a05ec5af841d174226ea0afc15f092924a65ec807a816f02dc47e422980ea330a070c0c1045201d43ba873701c111de24c8477056e24ba3d4c3fd0f51246600c81aa91bf037c07180351ab5235e01f8128879b0f343834417882e05141f846af87ea1aba469c14b01111e5e25087088e9f2cf421d4727845a119a37cc1910eb9100e20183cd1a090e46058839089070ffc241439187221be421f87268723150c33986f90e9e068c1c88796914f150c335860109c609745878d1d171624641bd81331c3e3304428487f8666132a3cdc4050f35212e12987df80d604923eac58100291d3e3a787988f871604149474f8ed61d3c70387b38a8619b43a2cc6b03dd0e4626f83908e7313d427b80888df71ce437d87448ec3008c67846fb8e7209843b046939a8e08aa342c10f18f1198e0838dec8cbf35dc0b882a48c370cbc4db45cf90fe0fba2e4cde1087116ce22889a68b170e1c20b45758b5e371400d454f899e325a28fc4d10ae113fe49b819f0b5d13261088dd0891f090c081441d83221072246c2970cc5119e2c08251052510661268ce086df02741a1c3dd01d90c863238c9485970d0c16542ed824630ac09042a584a601ac26b81c4850f094c26a8d5084df17942958942846306a42d7421980860a1a10bc531048a37aa100c1d7184d07d62a7851f08e5057e227815f08e1065e1a28b9e832b225c1908c0c82d32424058c0b10942342a058c7a30df501e616382c309a6336a03ac195006e014c047808100ea01fc618848b02be02c429d8c9d02f60604247846d00f214e411887df09fe035472684c906c235ca03cc1950dee05a401b815f1c820654058805300fe30c403a848d01023004245848f0a7604ec0bd81b500f2081464e80d3041e03645d5853110f202bc5b087d5032e129c349419794e22ac450388d7146905a60af8195193a00dc029808f00fe30c403a817b0916123c72080b10a7612340408c01027605a40cb81b5040a2a3452388d713d9065e0cb8a9105be2a2a0cbc03702f606d41028c9d032e0b7c52488d713e1065e52288d713d505a60ca803700a601fc6188075091601e40fa816901aa065c5104169806e0654029807f186201d4245807902d22bda0fac03700a6023c50f80d515dd065e16f8a1c82d30b7c5734079832a00dc029808100ea300403f8c31091a122c26d815f016214ec72081710792123c09d80790b5e170c5bc81e7041e0a7c06f80b307d60ffc0b486810ae905a65c3820080f300dc0af8e41032a02c402983c900fe30c429d8075091a023c0408c010916123c09d817b00fa05a41518c5501be08c403c41698792083c0f881f501be))))) (q (q (q (ReplayFast.packedGroup 6 0x5d43c68a0b01810cce4bd872881831e9c10c838911fa086406082f59b2615bc4ce40c18a8e19cc2ca8783018215a4153cdad09be0ffc286838b087103063d38b6f08e603041ff8dad0de508663bc81e312f61b02105c53f02ea02dc29d84cd186e082c1118b6f189a14d450381f10431082e05b84cd044630dc3d3878d02ea14ec199820b0b65030662b80c0816f1e3417e82a704a614fc05b8583078d0a9e17e8c8d016f0bd41fc83c9054e1e340ba8a0b0a8619cc335859509c619941ff8435086e0e2c2b380b708ea14ac2268d6d07d61eac286857316ad02de21a82bd09ee0c0c05b891e8ccb198432644f7886a10dc1808d8a87f30bf41fc8a0b0a8e19ac2718a1087f30a9c17a878d02ea282c1fc841904aa09cc1388b3d07aa10d41ff8b8e854f0a9c26a853f1ac21e3429f82a704a6135423984b71acd0a9e17e8a0b05ea198c153872a88e702e446b42a794160bf417a853f0cc61e340ba83f903e203e444582a70f4e11ca1fcc5470cda19443d58d4913b50bd63c6844b044631342668a0b09ee150c33584e307f2285c18082f5110e15a41ff864d1992136c3d584cb07d2048c0598c650db90fe61e4853f0f1a088c62682fd02ea068c1fc866389de18be0f184dc89ef0bf450585470cd6138c508853f0f1a088c626817513de0c141fcc309016e1cc2199c3331b2233121e3c63f0f490bf60ba878d0e4e0bf450583cd078d0a8629d87a705860a846b58c5f1046125a1e3cd4304aa34c41fc43ab8756198a1bac22d0f850bf647e84cd0ab214d4071878c85eb0c143b14219896e1e9c504820b89ee06aa0bac6d111fa1e3429a81750792082c26a82190aaa2da45f38bc30dfe14941bf82cd1bfa0c041d342198416135429a8175141614fc2ac81a316d2150c10c866b09c609dc2258223189a13540da845b046a37443e489a709b6132c65684130102220c17a42199416082c3c6855909aa14d45b481a10346112c11185430cd6138c12987c9134e339c26d83ff0996196c2ba80071681082e4f0878d1416082c2aa8a1f078e150c3368c6b141d082e2ad878d0a6a1334071893e82eb1e3450585350a8219ac300821909aa18bc0ba855518a22da45f387e10a4a01ec1668dfd04aa27fc492888312ce07a442886330ed21c74388820b0cca0dd40978479198105d610c84d50a6a1e3412981090a7e15640d180e302ea0bf2317c21909aa14d43c68253021214fc4d4855502ea068c17ec1e904ee106c29f823513da1f2455b898b16fe1d8454342198f1a08642aa858104a2282c2a0866d18d62e1c63482fd0166366409142fd84a219b45c38c690166048c64d87b90f590866266878d0a6a1564071821904460aa420d810914161504336866b0c02138c339862f170e35dc3bc8d2d1716255c59a87610f56078c28482fd186e1afa10cc4cd0f1a14d450585410cda088c10c827d98d6283210cc55901c6093407c8333043236ac11880f304f9259e2c080e317861bfc6ee837f074e0c0430643c782de094407c8df90cee259c23383c70dfd287e128853501c626a42928c5108ea01ec5d38b9d187526e61e786f6932712b46a64085866217940d189b9070e02142e745f383960a0c2f945f196de1e9c16185af0be105d60da8c4d0446116c1698305061208d46e88abb159605d44c94a1793de3132509c145011121fe43f869893b30cc42f289b91cf20e041af487f83c612fa39cc05f00ca1ce443f46938d2632ea17ac98b15822adc17a81748e6331340d489d88e57151c33584e30cda1944395873094231ba43858e4b16ad283e3688a0d83de1b72239c4b708e526a62c089a894171264626813a9413251c0d580871959281e2ac8a0692ff134c4bf4a07899a112c4bf4a05923e170a18dcb5d063527ce228849693cf0adc4f149e18dfa0fd438246078c0e088a4eccc8b096d271634689b387ee1c124d0c3cd0e1d26760f186ba933306e41b0497f933211d23ccc2bf08e90aae15587988c9f27844bf89e713b2193c4f94589804616224cdcab315aa26cc539864f161126661518cf890ff116443f801a8f030e1c4dc47318f021e0a395c1e30e461cb439841f98a1a0e2c0fc46998d320fdc3954985856e006a137c3ff09b609ba3b1c30108751cee3b1873b13391d8e57f899905ca2c023a3ca8f1a711cee17782d713351a7634e8c1a87e30fc4130825d0ec50fc639d825b0e8d0ede4c289a115110ace15984cf065e2712199c0f9076e0ccc1f8466189be19823d7c013003232842e1855906710aae3e382ab0f5d19062ac86409353156c2b849a185b62a2a4cec99d05b62c122f8c3331bbd08e62ad85610ab201ec11c85f0933f0dfc1d342f993420be44cf89a89407280c4c4447d940a11f423f8aea940b2b1423d8ad094072b141708ac894032f1414745f186ca0ce2024c1c903ca17c44778bd3009127fe0ef8c3c85172f6414549a985f226a24c8c7730e860b543b342f785ee27fa17ac2f513220b744c742f585ca0bd24ffc99515e60b8457449fd810e3092360c1e30d811dee34c83fd0e5112fe35483f70ef507e63238651192a07e425f43af974a0ebc5bc418f854a33540c78161008a0a7c6e18bb30cb6357a4fdcccb1726314a241c4df090635ea4fccc4f0e79155636885550276229a4fac11515c51ee61fa877101f21ee22aac5550f05) (q (ReplayFast.packedGroup 6 0x19c62b1855f0ab2157433889ff0c420a3c37d46718a4a14742ac804d092e1e8211cc55d193a014c040808f173608e2332c53f13ce02da0cec1a3033a067c67d81b90f7d147e29b851e841308243bf85788cc705c40ba443f814a10fa03cc53b089224dc71282bf092a372c03c42e185c232a232fc72f0ddd196e30b85ff0c1627ea07ec17901f9195e0bc8177003519260e48cec855f0b542d5861d182a0a5c13382af08f2273a31fc26709360aba00ac57f002914ae1148c7e86af15741ab44d981e61552030c0610add0216267808513b103ee287878480c309342ad84cf0662136468c80fb0a3214ac2188060810f021c60d461b89a634ca2f8c581124512a617384a88bbb0da41a08c12848309045d745c995322a8c16d89868b6727ac4be82db13d1162e50e898105b6286a280c3810a01154656283771599147e255855088af095403d428d926e0a3422b44cb814a1d5222bcc75003605e4247443587fe0eb2113c2270a61107e4df86c686c30e341b0441d8ab2133407143af8d6a107c66443918a8219b43288c6b1b5a137c1ff841c8713134c63942bb8c921c1a137c1730d91019e15d8067191d06c60d8825100ce09bc647432f865e22321b0cbd106bd0d5e0f883ae85ef068424942f3828a070a163c5590a3d07e626f81f8856711642f2426f858e26dc1ab40c18192116c2d9826f01820e6c22d82f3079e0e42060c26f01e61554179845b05ee0acc06042f7819203cc2aa826f05e60f2421d856901720d8425083c9086a0ffc2a1866b09c60bda1b0c0f50b150bde079859f0af10bce079855501920bcc12982a508b602e40d0818085e703cc17b826f0a7e116c179839b097212843e042f385ee09bc0798555099e14fc22d8389065e0acc1b08391097232741794389819203cc2aa826f05ee10ec21a8569017214fc11a845701ea0e2222bc2770b3e2b6217bc26f019203cc20d833f021214fc22d83d50972128417b842d046a05f45488afb157a04cc0a985d70baa23bc2d48c4919d6265464e89f085ef0324079855504de0f5422d83910a7e12e4250823505ee093426542f78b92327417b4389871219c422b45c9899e0d841b2861b0251132e07982770b3e2b6a030c4cf06c2132c0308d148aa71e04265426f894209ba1e6cc771bc509be064826f0b92150a137c3cd04de154a2e4c66d170e197c368426f81e603242aa856f0b3e09ba2b7c24d09b214ac2b7457581ae2d82249c65b0ae90e761ce8b8c81e7128407940f581ea195a079c0c9092603cc22d85b396c20a942c7c16111c5115e22b858b8352006a05cc0b906ad136619884d88adf0cc42f28d1901f6162a2a9c43f1b0d13ee00c8d3a892705d422d80c904a211ce2608e1288a3314c4e18c42871306a45d942fd828a172217ac17d02e909be5ca826f0cf9032625080c907120bd42a1843f0cea185c2aa8ce303460bf408a8ae30e490bf621f85430cd6180427182fd0d2d0e2617a80c9087e15540d1872081930bd40648ce30a8619d430b838913ea1ecc3b2438985ea150c335860109c60bf43d986a28193032433685428193150c22880c907121cf2064cc6b05ea03241f0869a88a30bd43a442fd97160bf217ac4a10a86114417a870c88a3124c33642f590fa1e342ac84cf05ea2da428b8581049e2d1c26e89c485eb1e34239845105ea24bc3d984f7887e1c8a17ac4cf0fc2146417a84dd8bca250c26d87bc88e7150c336878d18d62e1c26e8473125e31a421f8111188a1c8a26ec4cf0fc2145c4ec82f488e7116c21f869509f6387a1fcc04f039221ca148c4e30c020a421c4c66d0cea2e1c635861713f50bf670f81e90aa6255c68e8b7109d604f466042f5887e1a62043c4cd010d0b362af855b081e10ec2ac839b088e01ec1cc8c2c842f312c10b42a185b2163a114c309045104d609a8c0284ff0dac6364087810e32fa0f9c1f31869050e5c0814284d704b42ee41d783d207ac366417584fe128405b817504fe075c09d80a503461c4c36f826b0da9075e13f813b014a05d40eb84a1054109fe47e858102ea093c13f82a799361c3213fc17504fe1e32150c0b70d6509fe39381d78bd6093c23387d50346075c47b827f122e382211ec4b91211087664d87c482eb02dc3cb8174841712843624175816e1c24079c43f0d8503063ca8d8f09dd02de05b844901820b3426a8c3702ea14d407982a7038a00fc15040f3841602dc06084d5186e0bf450580f309ba2dec3b540f3941605d405b80c10416151c079821d03ce19b45c382f5047a039c0ff80b30b0d08f62a3866d18d608f436e42f581e61ab210ec4d5186e11241668b6f0a7614d450340f381820bf429f80f30b0635cc107c2530c7d03ce10580b70182135461b8449059a1e9c5b7817505ea14bc10780f304a61ce40e2420f8a7614bc5b785f11c1a377c01c84c7092e083c10e80da85eb02dc2ac844901820b3426a8c3702ea14ec29a8879007e0714153c2530f19082e05b844901820b3426a8c3702ea14ec29a855d03e2092c43c803f0389030605b82a7018205d429d820b07990a9e06082fd0cc5030605b80c102ea14ec47e820b895a1ac2060c0b7041605d417e878d0892282c06084750ace08641c488fd0a8e19cc2ca82f5054e1e0a1c4c5610a7607c41c480f90f26064464983c79742365a060c20b05fa) (ReplayFast.packedGroup 6 0x1b942ec8325158212ec45e8acd084a04160f08156810f11ac406405b811a023c4f2898917e6021c568808f13122a1404689e50b3616742d481050316059450c81b105a6262400f8ac51912154417380430dca2b3c560805b156a33ac18f833f021204345b78c1f14f1016e358846b067e05fc0da805a836326240b98acb003e10b45628c8905ce010c56789b5067e33ac02d8ab5036a11ac0bf418b829e2b2c0b9c2e5158904160438ad1011a2a140828133026204b40978acd158229e4520820d1cc904162d085d90b3a16a42cd81af150a02344f2807f020a28640898cf5118a054455a81b50506306c0b08ac1046e2dac2da8a78820b0414565859d0b52021c568808f131202344f2801f150a01f40b98ac5077a2b340508057063e062a050c109021a29e40508cfc831706d45ad8ab482e72b1c56281051596166c5e7808715a22a141b88de50dca0ef423c8ac1108a2b32082c08d13ca2a140438ad1029e05940828a1882cb16842ec859d0b52044c40f8cf2829f04cc0988acd0dda2b02082cac50b4217640438ad1150a02344f2810506e21544563842d0dda10545608a79050621ba082c59b0dca2b043768acd078a032c5204087811e262404689e5003e021c644804b158a0de40828acd039a2a142cd814f0b7204b453c4105950a04cc04689e5011e0dec0e68104829f16742d4859b010e2b0c0e6808f131202344f2801f150a053c37285b9158204bc52080a702ca0d2456383e902df090c5d4416580b2042460f414f86f22b12043c1cd011e262404689e5003e2a1446688cf158a0de40438acb05ca012c2cd859d0b461b942dc85a917ee2b04099812d025e2b3453c8a4102ca2ad418f81b7029d0596053808f00fa29dc10d8221175605941f38d9e810f2b141bc81cd011e02344f28087020b262400f8bf0810f2a140998acd085a32da03dc2c5136e0cfc6798a1880cf21544298570802b2df447583ba800704143d888fd002a000c05285430cda31ac5c3887d04a20aec08281b502861b7462980b30af62452001c2bb00ce21f408281b50286005429f80870ace05bc198818b0d3a000c6088477079615043368c6b0da221f408281b502862832001c2bb00ce05bc00184db002a03cc03d416f802a03cc0b9816f00f701ec3ab416f802a04ec033887d057604140da81430a7e30440b781b10e7a0f441c841b190fa0aec08281b5028600542a1827d0cd905be0b98015027605bc633875a82e7137c3864087802a03cc033887d0576156c12889230eae01ec26d800309be1f12033c015010e05cc05282bb10fa04140da81430dba06c426783310316019c22c85430aa619b41f78c6b1ab1021e43e82bb020a06d40a18015010e1b746e3870a810f1b4443e82bb020a06d40a180150a7e029404381b18e16150c33686730cd619442ca84e31a920ebc38a40878662021c3034173802a03cc3ab807b10fa0aec08281b5028605ca03dc87d057604140da81430ede098403d857682e7136c330818b00ce0aca00ac0150e1e21f415d855b0a6a09442bf85e711f9005600a870880cf019c0d840158e1e23f40828173057606d443e81430dba07ac00a82551035005600a887c82df21f408281b502de1dc2093cd59024d06760528ce6820b0414361418b81ee0ee46e641438ade05ba082c87d11fa0a9443e808304a611ca078c4d104a6071403282f680f71d14340406382e2282a026c5251a561354031893708de0ae4026835b193a1dcc285860c809b0134029807f0b9901362ad85250a3a1564306892906a20cf43b38773070a0b7c24887a10099018e2ac855d01060cfc26a81b518be018c0bb846b03763014411836509e21e243b38743020a1b8c026837900561d3407440638106158c29485250a3a149c26a8561057227b408281c50aba156462f873f0ab60cfc0c5806306b601ec3b4877306d20724284804d10b61d9c3c3829d0d5604e45fc40838a6a094c0358b610fbe02840fd80f113a22d3c1c4893b010606ca078c0f10abe2d8412987df014207ec0358535054a195c15b832d111a32841228d5d175d03c61528b6104a61f7c05081fb00d6195c15b832d111a03c46ae810681e32d8412987df0142195c49b854900d60cb40a180f1033a160a0fdc1fb089634ac0d0801a83f70adc197414384a601ac26a8143046626942bf828a828701ac1528b6104a61f7c0508657065a05e40bb86c1051a11ac4468d6919aa1e241be84650a6a13540a18c11073a2d8412987df014209e45b98d430a7a14c412281fa8287223412987df1ad22d840508cd506fa01ac084833f036a12dc23c882704f2038c2108c63082a139c0a18357051203146e885750796193c4cd805d039a169c362879b06f61cec2e481310b711b1659089af18822c4a13cc55d1aba09e2360c28d089634ac1298b610fbe0284360822303422612360c46b065e195a20ec5350839158629a84750ac214c235fcc111a9d1ac623582c08d47122c0ee8c308d3712e40b4469787d2372234ac83f041919c61ee840e86bf133c1af462182fa1b2c4634239898205ea00cc013047218cc2ac855d0032208c009823918e218842ac855d003219c4602807a8ce30134292851d0026005c00c8c570ece125c4c887430a0e0b5c306887b0ee9188600982390ac6157c2ae80190ce22f143108a010df5))) (q (ReplayFast.packedGroup 6 0x169c0d781370436328c1c68a4106de29e209bc11702ca014409b409d82a6106c141841115820f7410d80ed013a290208bc10900f62b0c02d8ac9022e262443181fa822f042403d8ac300ba2a14077805b1592022c4f288150b5a17642848ad10d2a02a62fa8ac080f7017454280ef00b62b2403d8989011600e44f280a915962b141b5811702a2035450c8121004e085c02b85a70dca16e456081cd041a2b420a8ca8500f6262401c808b13ca02a45658117060e01740b2805b159201f403f81370436328c5208a790fe2054209bca8515820a243534117821204340898a791a422862054c07b1312022c4f2805d150a01f40548109021a29e407fc24501fd02a603d89890116279402e8a8501de016c56488090bb6183c08b80a9053e2b14563834510ad045e02d8ac9150a017407788090baa16a4215807b1312022c4f2888500b2058c1a2829f158d03be098812f1582086c52040a98116279402e85230a5e23344678029004e2ad450c80a31709028608980a080f701740238a85158a045c0548a41025e016c564836b00f623bc0b6852f00fa03bc5608cab15a2080411f8137015a25e40c440ef950a2b1402d8ac906d602a4520812f05061b942e980ef02ad02a6542805d02ca016c564821b158202a450c802100962b142cd836b0dc902a602e80a904362b0454280cb159609d40848e0c84eb04c402d88351591058e02e807f036a06dc55a8163008a36940d5415587ba055210bc05d0a5a148c297807f119a06d410b41558d1e2b1a043c98900f70594027405d80b62b2415d808713120594027805b159205544f282a5158600fc03d8acb150a10ac02e88cd119e16842ec850b159e0b1413a8ac0858b020403e838d0332200445e843b090a160411887f4854b05540fdc2a513c907ae1b48ac682ab2a140438989003e01ec565805d02ca016c564842b009616742d085a50b5217643078c0714f2055456181eb067e0d1419641eb82ca016c564807d19e601641c98a1906d207aa0aac087131201ec565801f02ca012c2d2860f0b3a16a402d8ac90856017403e834d102a177467981fa8143028450c4087958a022c4f28a8500f62b2c02e805b1592021c561833d067e0d14563829f1bce1a5c1ee8a79021a04b40aa8bb701da286404e82c482ab0dac21585d1035e16dc2e981e102a90cf602d8ac9150a022c4f2807b1596215c31c85a919e6286417bc3c1058b031c52042b38bde29e2043ca850116279402d8ac9069a215c31d861d078236c452080c7143101ee02e8ac505662794162807b1586016c564834d010d01ee162830700b62b24562850915a2142c03d8ace810f2a1402d8ac906d6059465b841b072618e42d48086858b0acc4f28ac513120b1402d8ac906d605946f1801f0b3a16942d4860f00b20fec1c942c585662794146c05b15920d14563850905ee2b4208bc9e51312016c564836b02ca0a342eb863b022e2b0c1628393180e0cfc1a2832f94f20cb66f48ac6858b016c2148ac8822f045c43142b382ca022c4c4804f0b362f3c02e808b054a2b0c542898900b62b24562836b0a12142c5688acf060a1b94560884508f225444b08ac6854b022c4c4805b15922b141b58165010201fc01288a3009611e42cd86190a122b4427e84bb17960a2e2638ac681df106c65b405d81de01720c5cac902df142c56740ef959a016c5648425150901765668ac505162794542818b00b62b241b6816500ba21ac31b8393067e0d141a682c5158d01760c5805b15920db40e58ac1056618e463785a900ba2b1c14e83450d560c8c1e28a7907ba05bc520405d80b62b2403f84c705ee33ac55a8161122203bc0da8243054a017217bc33f069a0b16652829f15850ace0b2805b1592020446683930a160cfc1a28acf05662b1a146c16511de378a145cac5159a0a2c14642bb8a122b42146cac70116262402d8ac9159a059415d828d15850aee1b6802506821ff2146c03f158e2a14045805b159201fc14682bb037624440bf846b13910aee4c4858915690a36099859b0b42051c2ec81048517016c564836d02ca0a2c2cd85a5179e183c14683930a120a5419f8ca515a10a2e02d8ac906da059404088cd05160e4c2858509067e2b3c56882b3898a329445084890f5d0a3602d8ac90a122b4404589890c9611e473c428b950a016c564863b182a0a2c045898900b62b2404081cd15a2131c1468337052a192c23c85e2851b022c4c4805b15920d5414642a5821a29e2146c2eb15850a2e435863682cb016c564816504fb2b2c13cc2dd158907ee50c81eb81422b1a0c5cad100b61424564416585a6016c5648a03158a022c1b582d505be27945428ac3159e05442d4807b15a207340d9407b80b62b241b58a85011627940a885a70dca2b0430c816500f62b340c58ac7053a0c9425d88bc83172a143728ac1119a233c0c541b397d604bc0d8c0cf148101ee542813300f5062e263820107ca1214658416580b62b2419f8345158e0a7c65241518072021c19f834512ba2b1a043ccf301aa286203dc03901162794542805b15920dac0438ac7053e03540678a191482044c03d85ab0b4e16b45fd86e50bb219541e28ac102a208142e38acc80f701ec67a846b1569021e02d8ac906d60a7404589e500b62b241a28a85010e2ad40148ceb036e169c2d680e90c32) (q (ReplayFast.packedGroup 6 0x2405a405d902a16ac2df8bd500120172076c98909862ad206ac35100e62a12063ce57175102ee19f835106a6035456189e50b5a176406380bb14f1031e0158a19012e301c1f9826a817702ec0a283e9119502ee562809f813a2b32039c37d00b601cc4c4830d074d01ce04f8ac506fa00ac50c805b017616842ec80c70212044c4f2806f1b5e01cc00983e9066e2b341e28a410346224a063c37d00b60ea420d842d02a604cc56640bb80562864010837d00b6012c16983a6813f2b140158a1914f2025c085812d013e262401080c70bae17544778bd7009603b405d8c88818f2b1404f89890056286453c812d02160df402d815308360e9416983f317fd027e53c837d0056016c18687cb074a2b3404f89e500660bb403740c38056286408580971596030c5ea8989018e2b0a06ac02b14320cfc1a980cb99e62792054c12d00b62ff40548ad1158a04b43fc40a983be02a2063c29f00720c0c67b40c380562864096880915921e745618413158a0f741728bfe81770f7420940a380560f2406f409f8056286401383770836025c09c810f150a301c44288050baa06d40e38bd701da16d41ee823712322d4a04ec3bd078a06c45654043805628640a4814514822a1453c810b103100ee17585c50bb900ae562802b0076279402181511481010e05183c1159500ee0518acb0186027c001803b15920e6c021805501462b2c56182d7018e02ec4c48ac706c60dc426788a308f2027205dc0a31596010c561802b018e26241de8acd1b66058a04fc02b0f1900ee0518acb00862b0c1b5803b0195010e051802b158a010c56580bb013e030a065c2f71311030e1e08a408147000c06a898908362b1404380cb1592280c1b580a3067e0e4c07f863a814700ec561802b0006106c02d88e71b22279414f8de3158e16941a280c2810f0f54001403b8056000c20d80a305d61714609402b8006106c084802b13ca046c5428a79025a021c561803b1592054c2eb88ef05d6262408f80d51595047e001802b13ca021c561803b15922a1408d8a79025a106c08481530bae23bc1758155131100ee0438ac300562794542811b14f204b40018109083600ec4c4802502a6175c08ec8ef1912012a01dc0d5159600ac4f2811f000623344678ac500760d7421883bd159900ee06a8acb0056279408f803b0006016c03888cd119e0ef456681bf0861021e01589e5150a046c53c812d0212000c08e808702af18144c440878836054c2eb88ef010e06ec3f2411d80562794542811b14f204b408480030836054c2eb88ef02ae2624501804e822f0cfc1aa81eb072500ae0018109083600ac561815713122a1408e8ac91406378c08b85a1159a17646da411d82da29e408e8a8502ae26240158ac30006042420d805b119a233c0c48acb05fe10b42198acd06b204cc1608153158a116c23484cd0bae0e9c567813b0c620e0423e84a88313042420d805b158a0b946f185a10bb2054c6db8131159a2b041bf8b7282db2a140ab8989003e015400181090836016c0738c07024a175c2ea856911de16a46f1805905a60cfc50180cb133e10da065c003085a2b340658165814229020abc0d51596055617b8ac48057000c0158acb02aa290406a82a90212106c4c48a851032175c4778c891bc5055601580cb159500ae0aa8a410056055c0b1ca790006106c1778de30b4217646038a8480570554520809f0212016c0a08a85158a0b5c015833f069a0d245648ac717fa031c4c487bb159a0fa408381a7088d00ae015886102af031c4c4415587822b120a8c09f1c7104de1bf8025158a016c0978bc7190e228c2cd847d035e16e437681c71582022412c814517ca29e208bc01f1bc616742d085a90bb201646058c07067e0cba080c7e90c7503fe3f489888147016c19f834d093e279204ec7a109f22b42043cc49156902060db866880ff13a4568407b8a0a2b4202ec34d102d016e04089e50116262403d8acd150a04cc02d8ac9084a021c1b6805d02ca01f403f81b5009e17cc2cd85a115821764120815714f2078433d407f80f62b34542813300b62b24212836d00ba01fc0b681ab047e177c560408180f62b34542813300b62b24212836d02ca0a341c9863d0bb2054c0408a19150a021c03e8109021a0aca040c05b159201ec5668a85084a0db40b2802702260274561808107620162040c08700b62b24040833f068a32b4563408780f6017429783ed010e042402e807d01fd021e542805d010e2b0410d8a4100f63652050c3c5158902761a683b11029021e03d8acd0266016c5648425010e27940a9807b159a016c564842506da05942ed860f072615cc1a28ad105162e82043c05b159201ec566836d00ba2a14043821b15820a0c4e986e50ba5021e02d8ac900f62b3454284250116290440c85d711de021a03dc05d02ca2a14077807b158604dc4c48c91004a166c2d081af0bb2040453c80a1013a366a050c0a113ca2a140808a790216286402e80a3022e38e2080c07b1586059402d8137131232442cd8619022e0174564807d015a040468f8154814301ec561816500b604dc4c48c910b36186408b8a8500ba2b2403e810d014229e456380ad02020f743474137822e2a1402e808b13ca04dc086811314f228640568035017504de03d8ac300b62b2404589e5022e017454280ef102a) (ReplayFast.packedGroup 6 0x1f945da835b0606015612982cf08620e92021c13100b610ac66388050c1e042408b88e68077001c5638017159600cc560813103a600ec4c4802b1432010c02a89e50692383c5f5405585a63272021c017159600cc5608007158e04c40e9803b13120a640158a19005e3064479861d0ba60ab419f834913ca225c08485f480770bbc5f78c9080672b340a5805b00660dfc5e6403395922b3402d885b0575005e5668033002e010c004803b1405010e566803300b616ea01dcc9d13c9005e56680330056286402d801700762624010804b0b3a16a4021837f085a0e9419f835b0195010e0158a19159a00ec4c480210096166c0d78bf5000e2b1c562837100aa290404a812f017e16e40218145029629e4560825f0b69015656680170012279401f8ac5000e2b1c1b8829d0056286401d89890042012c2cd8bcf05a20f2402d88cd119e0524021812d01de04c453c8ac1014e2db442d822115a20a8c240801b02b6161404c809b0a220eca021c007158e0dc414e8bcf05a2016c2dc81c701120e1c03f403b802e00cc02d8e30801300ac50c81130011005e0038ac7158a0dc414e8033158600ec00b859d00860b446488989036611e40e384e912e22b4201dcac3000e2b1c56283710056286420d842d15920d0401d8393131218e431e85a90bb233cc4f281950212033c40c8a40808700cc0038ac7158a0a741b88623182a18ec00b841b085a2b241a08392802f31bc0038ac700b6005c564837f074a0cfc3388322802f31bc00b4033808600cc0158a1900862b0c01782d3000e2b1c562829d06e2106c2168ac9068200ec1c989890c760c4460a861d0c7e2b3a021c2d3000e2b1c562829d06e200ac50c805b060e0c144c48acf0042012c2cd8bcf05a211f442d86e5158100ce1698007158e2b141b8802b1432016c561803306fe0c341858989159e228c643847d0b36053c2dc81c7011205140a48a791482042c09b40339586001c5638ac903160c444c482eb0b36186400bc6710d1d004e20b840e800f005c4f28a85005628640898009000e2b0c017801300e60cfc05d89891912218200bcac5150a005c1a98ac90056286402a8a79025a042c03680430066016c0e380890296072c560406d86d610a4402405580660bcc021c01706a62b240038ac305aa0dac542833f159a10941c98101013a2622019c01706a62b24542802b14320e0c1948acd006604cc21281530212042c53c83c51a8e290200bca85000e2b0c00b8ac900860d9c1c18385158a2b340198ad1026610940a98109112e262427288a280872b1402a8013005623340218989112e35d4129806d085e161c16383e90f1d01b602189891aea225c02a802b082a161a021c01715922a1421480171592001c56182eb0b4217641b58055150a00ac50c805b008602240e3806d038629e2036c12d0216201202aca85002e2b240158a19159a04cc2128d0300672b140038ac30bae23bc175809f1311005e54280730025001e0158a19000e279400b80b50011005e06a8012800f0a7c1aa803f0592001c0098961060a0bfc5648acf070a01ea003c01312c20c1402d8355187631d4003803f00de32bc07b80708027030c009805513ca0d54561835315920cfc565802b14322b146d8861d0c76215c5424013805628640368ac30706005c53c805513ca2b2c051801300660cd44c483dd05de2ffc54240a380da2b0c02a89e500b601bc0848a8500562864565801714f2025c5ea85bf025a1e7c56480a90292028a038c02b0b0d01b600b805513ca00ac02d8c3b0b0e239a00bc05513ca016c0758acd07d2051403881091a3e040c007801700da068c5b2407180e22b24565805513ca03ac566838307d232bc561802b143200bc0638a41150a10ac6d140c781d62b3402a89e51b662e8c02a89e501d62b3454283e917520e0c6578ac3028a016c044807115922b2c063833f01da069c5b240ed85d200ac50c802f052a0ab4562861d0c76215a063c05513ca03ac56683e917520e0c6ba81a3067101c602d805513ca01c4061c0eb159901c61a983e9028a1a5c1ef80170026041c0d1807080ab00ac50c8055004e2a1408980eb159a030c53c80c71482368c20d8414818f0fa40638db281872a140758acd0056286408980091596025c09680a3029202a42df8bd501862b0c2ea841317ae0d0a054c5d7015103ae02e8aca816b044c542405d877a2b1201cc1b71569002602e8009008a00e44c487ed036a320201cc05d00122b2402d87d902dd002655a81b7159200ac50c802700ae16ac60a80eb159e01740768039016a002402d805305a60c1c5428acb158a10ac442836b05a204c4099847d1582216c56640eb81da017402d8882816b2b2402e80b5159609e4075898918f206d40768045190103ae56480eb00ba0a7c08d833f0072043c161411b805628640138838821f0c240b740eb959200ac50c8027158e0d1441c40b5816a2624564802b1432009c02a8ac50b7a0b8205ac05d159200ac50c8039060e2a140678a41158a0dac05a8ac7053e03ac0978cff109d03ae564841b084a2b341c1841514f20e3c0158a19004e016c02c8c1d01d6071c4698ac0816b04bc1a28429109d0176564802b1432009c5618863102a26242d585bf00ba0ba4565810f016901765648ac30056017450c410f8056286404a81b081ff)))) (q (q (ReplayFast.packedGroup 6 0x313c0b884750006038c3d8805d01b6020c36140e3970e314c0598c6b04a217c46a0835508ae1142070c4490a6a15640398cf881b7026c3368b87016e05c4065cc4f0db901360268e2c80bb1b74346809b0cda31ac5c38c5302222452004c0cb00ba112408e8009095a304406d855d03e21e4c1168b7d11d60eec07089c90cb203e46b840e1889204740048c1100ba036c116824d1ae1036e04d866d170e05c4116877680bb0174065c09b0cda2e1c224811d02e2080c05981fd03ce12b4052853b09aa032c3068793089204740bb80bf182214d413d85c3015e161c356405d80ba12b44e4405d81da0a04224811d11d612b4608805d013619b45c3817103fa07b40f382d30a6a14ec052820500060f54594896d01b62c54114807713620fe456940db868e1df205fc1791a5602da049c4f70edd02460f181b502e2000c26685590a6a32046418041008a02444e28c8f0f1902460718e57014a2e2436c407b870e066202ec9ad070a2df419b400980ba1124256807b1bb211bc2b3851f001202940488075073e0cac10f8c7b01b5024625680e080f712b429d8127056a002415e87db0a7614d422484ad017e170c052813680bb00244c982b50a6a11242e087db095a04e40528c110a7602fc2e1822e801312b4224875d001201746fe868880bb12b4048805d070200240af405d889212b43ae807500122ba405f809100ba0c5a004c4ad0012313202ec4ad08da017457683850d7d017625682d308f237943138b6703e612b448587931916081404980ab015e29245f08a7e801312b4224875d00ea26540c980bf12160b4c29a853b099a217402e807b0012322c057873714fe28844e48c83036a1a144f84091895a26b202cc53b03e2089412a84491675001625c86f700b212e40a180b713c60afc24386650aba07c429d8e190a62122c3c881910036170c05782270e6e001464e812110fd001613980b7057e134c0c9819103e2001404f89ab0ad2000c0dc8361087100164a3800506a20d540488d7e80b3116c24581911c3214ec0f8855d11d631ec03a807702f6162c4cb801d007a16cc02c898d131e0a5c1a781190c3e0ac202cc13515be0d3c08c80590b5616fc30e80ff056104d60e68237040a0de416d8145043e090c5218135028105161028ad711560eda0a1c791073d050653e8a7b05b6260a09cc51f0ace374a09bcc11045d04b63578002824f0f4c001411f837a05fa08ec61b016d046e1bf8a12822f16046f682fd0755043e0358d40806702cc019410b8be2000a083c55d0a62091c65080af0775041622d81038a7e005a080c25301e2130424940f782c2071207ac633172e014a077c841108615c2007c2330afe003c00140ed8792000c09d85430cd6138c339859509061c32075c253058d037e2fd866f1aee018c2a140138662004c4a1406184c215da01cc0610071035609885f4819714ac61b40c7849a03d2061c4a10a1902fe22a86f8800b13d400240bb8a6a25fa05ac535140902a60698292814f15f4007c55707ae14e46ea84370e8e0c3c40888df001e33ba051c23308cd02862ac855b00320cea04fc24d1b4d02760118bb90c91026e0528542813314e4001407f834609da03dc2b518fd01ce0b089c90306320c6474071901e01be4a482db126101b65f18ca880d30e2c21a405d990a11c202dc1f10d25015622684748087092c0e28069033e006a01dc53f0c0e02da01cc4d30ab614d4041814301c6155413684188067094c0358126802f00bc32f80170bf20e7a017c7d30e9500ae5bd86ba804f106c0014017873e128432f400996f2329a003ca850012005c5648425000e2b1c1b981330056286401381151009009e0218a41005e005c5648ac50066280c16e8026806723bc0158a1900762ddc4c4402f802e002456484250266175c08240178072010c52080cf006600ac50c8017158600bc0038ac700120dcc0998989023a3062021c0a1001100e601c8aca806700cc4c48ac5007702740044033802e2b0c0048ac5038e001c5638373114611e4280807e804f033c56540178012059400b8007158e00241b981330c0a00cc53c8141004e0f745d4803b0802201201dc05b038e02241c08ad103a6090c560403980ba0022013cac50c0a00cc53c8039000e2b1c01382d3002e00241b98133100a2fac20d8c6f17b60cfc1d140398282016c0e38089070207345684033931200ac50c8007158e00241f18c20804f005c0138acb006629e401c81410076033c4c4403b800e2b1c0048373026600ac50c805b0042012c2cd85a1179e18640a385d9038e054c044838115a22b1414e8de5080213cc193403982ca0022019c027159600240038ac7005628641f18bff1312033c0b24027802e0024099802b1432108c0ab8021105e012a00bc02b143204240898bb513c900260038ac700120dc4562400980122b4400b8acd0056016c68a814901bd00260198ac1026200ac50c81d300762b0c02189e5004e002401c8c5902ad00e600b8acb007205cc4c4403980862794004802b143200cc56081d30262005c5658ac505c62fac56785a90f1200e4462404380762b0c00b8acd00b62334467804305a609f4564837f0fca2ed41ad8054808700cc56081d3026200ac50c80430fa22622021c03b158600cc56081d3002e2b2c566805b119a233c0218ac906fe) (q (ReplayFast.packedGroup 6 0xa4701839b00222ec44008086810311e406e40478a6614d44078e21008d01fe3fd880706fe0ef44054047805e203c3fd80210fce201c01485350a2e144c29980470fd6348c0ef862905a637941de8e030ffe202c1d0814b17f9011e01484c90fdd00be37b80210a6a14cc01784b9118e011c29a82c106b60cfc0408830805f14d429984b9101d00a6014802f101e0c2c70c402f8052035c23c85170a2601fc01782d305fe0c2c24a894912620a5c2d8859b0b462f3c5fb82d106ee25cc07688a8805f01fc70c8921039614d42b68565051e22a40178283036a3172062ce1111b101fe01480210a6a14cc4ee88c68053035c23c80210a6600a416980c50fce231c45c88c1060200c445b8297077a230c025859b179e379416888bb07820de442c88c9091622b403f89a1040a0e6c26389d4818b0314014880f0602035c3fd80e905a600841c580ff01ca0ef41d640ff8ff60c043fb82970fe60b4c23c848b10260de41688c15023a32aa062c02905a614d42b6856500460314489804b0b462fdc147889b0cce00ba062c02901fe0c04062892081ff008c06b802901d20b4c23c831901fe243c025859b17ba384446a848b126a0de4372889881ff0a5c01182d308f20e2c025859b179e0ef41688379075903a6169847912d6201c4a08301004624b402582970b362f3c5ee82d106f225bc24588e502ba32d2014c0210a6a14cc37b80ff005212e44b540298dee14d408387f30ff6072c16b87f705820d441ad833f0ffe1f5c1b88029036e03a408ec1310fc5041e37b853505de0b9449382c106b60cfc040882481ff1f9c45c82e5118103c61e68cea81cb1fdc3fd87e7091a1faa06bc0dd101e008449080d70062039445440ed92420a0c0e5851b0ada145403981b5106207545a5808d0236091a072c131039625240238c5906f20dc44bb88a112b1037629a8533096900c607887f700621f9a06bc5350a66035c18084b281af00844638921129203164078023039614d42b685650ad622a409880c506e22564304829f06a220c464f80e500cd03165f8880e804303b401040879c6e38f2038c4990a6a145c2898533017d00860388087004101ee2b281df02961d3c03d40878932021c18c40b588fe1c7a037c5350169012623c8df0804301c4169806f0ada15942b580c500420c6406b80670092034443a4049809208145dd88a88093252402480dd19be23b206ecb770b360f144b98bf5012a07443758977108a2482024c5170a2636044e68494804301c41858021017a037429a858e804314d42c785330a6a01bc25a847902fa06d403882d30042211c41b802501fe08d414080491ba220f207fc205042a01fc41e40218a6614d403784b508f201c418582d301ba14d46748107004203fa083c56d0aca14cc11a8e8f051d03fe102822d042a084c03f86e911a20a0c44840c580e201bc29a87fb101e0c2c674880707821f741de880b0292031411682130fc6392437440718dee3864038406f80de23e4076c0450a6a15b42b5817d09f622d4164835b01ed01be29a85170a2614cc0be84fb0fde01bc48484b9096a0c2c169847911f624140768007092e37041b888ff13420e6c65240ed8d463104486407f839236f4025406f8a6601bc03f80a50e1d01fe299870f0276068c2cf807f11e901be2b685650525011e02380ed00dd03c60128023116d01c603880ed81da0bc43fd40ed85b20b9c3fb40e38a6a14cc05840e190da257c472891b1282213410381cf06d638fa06dc43b000503562b685650ad6203c4548831121231e406b811300cd02fe24a8df0817714d42998620816b14cc6f840af9c461bda055c72d0cb61a1a03cc25b08a100ee002803a80ef194c2294073836e079202ec17101e1016e62786e080b3044411d403d961e34741bd825d03d2185c2ff8597050a35dc5b88133198100e6255853713ad005609881cb17920352004c799016d001629d809b0cda2e1c29a844900ba15740f8853100b206d400280b702e2080c0598015198a1e32002c449007a002402c81b50cca017403c80050a76157429a81f10a6200e41dd80af00b608446d489c480b7017402c81b50a7600e44a6855d0a6a11240f88531001200f433283bb0156016c0528e0113e6095459c405b83e21a240d682711c0100e601e805d00b206d401c80b5000500f6004805d00b206d403c84d30aba14d4224853b03e214c45be88eb08d60eec07081610b8600f41b1868916b6125a02cc05b0012016403c84d30a76017406d8535089207c404d866d0ca2029400180770d3202d40b8846b00e63514287873302c2170c01e831d06c502d62ae8535089214ec0f885310772134c23a82bf016a06440d281a9078e341c69786251706266203bc53b00ba157429a844903e214c41268039129a2cfc11c80ba80b3016c02e809b0cda2e1c05b8171040602cc3bd8cc50665001629f800500b1016e29d8449017e017429a81f1033e170c26a80db014a068c071808301fe03b4125855d03e214c40838cbb00b602bc641807706c503fe0f881a30aba14d429880a5017602bc65e80ed84aa19f459b84050bd9038e05b8c830a76112405f805d0a6a07c40bb85c302e2026c3368b870d5a092c687812881b7017400480ed01b6068c27740db801201743c8862e80bb0174224809b0cda2e1c06d84d30dba) (ReplayFast.packedGroup 6 0x15942998024805f00bc0108013002215b42b28533014a014442d8e1a805f00841ff84db0dee0f3c682402590b60a3c457402381a62132010c003002600442b280d9086d004e00180131206008437b802305be23ea011c0210a6a14cc11e4021802600442b2802112120c4421d40218026142c4814013802214d428b85130a6600841878909017e0044010830f12120c0c47c8075002622c2010c5350a661a6a00ec5330a6a05a200ac5650b2100460118c830022058445a80450082007429a817d036a008400a8533004a200c3eb87f70a1622041a6880f055e1fea012c56b06ca14d4012882b1256212461c82d3023201b2012c479004a235413f8926804b11e4175859b0b3a2f3c2d4826711022092011c533002a008423c80110a6a15b42b5802f0046200c3f5850b1c22203c2f484b9004a18ac16981c50ff637941338e42804700842998015005e11e400885350ada15ac01188e10a1623b425c802505a6071446c85b10b362f3c4a8826711ba182446a4023804214cc017802308f214d47088bdd0b36012c3d1803e805f11e400a80110fce22b401888be804b008423c85350a6612e41698025002a126423c8509005e1f9c456803184fe22e2017c5350a661b2c59b864d03960db409f8cc10f161faa012c0150022200c47088bf084e3842010c015002214d429984b51be2203c4b188ed039214244bb80af05a622844ac8021118e02742d882050b4638d45fb828103ca06d405d812d05e9008629a817d190606d44188de318ee065a00acc47002a00440128015007e00840088031005d00fe00885350a660b4c25c8e22806314cc29a801702fa00c426d848b12c6252405d88c706d605d4011833f08061ff2018c5330a6a005c140817d08f200c42848901119100c64b2893d117e0734011804b0b36168c5e78bf71bca01cc4a78609105500be29a802102fa005423c80110062122c017803f127900c671183170ded00be01884790a6a145c2898533092212e416985091296012449a402992c614244bb4021802a00440108025901e200c24585091025008600a8011004224f44a4848b0a12252a010c01508f200442b6856b004a122c4b18e230dee0c5c01481c5118e1824011804b00422562012c479002214d428b85130a66124425c82d3005e00fc2848935004a012644e8266807f2594620892a805f15b42b58029038a182401788bf129e008c3d4804a805f1424464895b0046012c010c67912a1005624c847900220054285893d05ce1bdc18b80210053011472040218a6a15b4299856b117e008c46d894f0c1220ac0e281b704161b2a00ac0110a16200a009c45d0a6a1c22008c07b002a00440098499063100560098015005200844a940298c120d44040878c8043004c00a88070042230401189410022236c23c802e802b00840438011093201ec0098e05007e01fc014806f05a60054011804b009216842ec804e8113046c091404f8212023444d85cb1b6e244c0c28944802b0424046806f05a622e41b8888f009e00542d088b30bb206146db88c2810f021c01f807f0042004403d80891172207400f804881130b4c011804b0b3a16a40248825063e04243c640498a6a14cc02488da810f00fc03f8021002201ec014806f05a6004c24c833f072a0d6c18d812b010e22e440e8371003e316446d81cd039611e41de88c91166211446140878046012c2cd859d0c3216a4675882511b60dc414e847908f60c942818832807f01fc03d82d3004200fc19f835106b622ec0788828807f01fc010801100f600a403782d30026126429a8087011a3814304803f021224e445d82c90046012c14a859b0b422f3c2ec819b12b60e041d48089083604ac0a9889e810f01fc010807b05a61e340848081117620a42d88c77063d020629a856d053e327c094407f802200a403785350ada01fc3ff829f0c120d4464f81290f1901be24c85170a260774248806e80ff0204008807b002601fc24c8565010e023470287e50752022408481b508361f8c21b8def02961fca043c08100f61fec01087e705a6004429a85330fae1e34084831f0b5630540248de4810301ec3fd829d06e2004c03f80210fce00a41698011067e0d6c3eb8ceb0b56169c60a861916ea3794192881308f212ec0ee84fc80f7038c0084013802214d429980b10022008428c82ff006200a4009807b005e11e441383eb01020f5429984cb1ba10206405894511b6255203dc011093201c629a85170a2614cc02340138022126429a85170a2614cc0098047892237c2009c42d005207741bf8519187e30a4009840e805f01bc008402980e2004601782d300220c2c4078021118e252401480470dda25dc0e888ed03b6061404680d5036e20c2023c30b129225cc1e2887501a22422008c011005e0e640014011805e008429a8533002225ac46080e909690046023802f005200840088081060200c406b82d30096166c5e78bdd010e0b4c70880c511aa0a5c1de82d111d20de403d88f081af00840178029008e0044040830102ce2fb447d88f911460ef41bc890700f62432043c2d3117222dc14b83bd05a2230c1bc807b1191020616988c70046012c2cd859d17ba16a470888ed03b6231c2b6856b02ce020404688a9038a20c45b5831f021a2222040c18510d225cc1df8874802300bc040831908f2))) (q (ReplayFast.packedGroup 6 0x2a740ac85d70baa23bc2d480411a8227dc02b801f0152268a020c933193a00444d18c49157d006600d86f70b0213547168083041e013408b87d500be019464e8041003227f416183a71321010611680f48037028c00d804102761c3a00dc3d51786006c1668e2c80370f545e183ff13960e2c357839901460104036806b02ea13ec00d8d3d0f9d006e12884c1023e006a036c17102ea1c3a035c71b08161f32033c00300c3135c00d40538e961b3c37785fd0de100ce0198c5280030004075405180020b1a027c0010c81013600087e0807b00045a7401b80022da2008c0010381002602786d1008e282c2a1866b09c619b45c38009000602dc111841d0dd22c3c68e84db07fe251c1a8835508721edc6934009808e013c00880b708963134269800904460adc6d2803d0346006c34c403d8002156404285e5035216bc242401b8002112c05b84d30012282c00187e103c612fc11884dc8023011c027801113722714505844b189a02dc04285e51ba212242f284db0662151c33985950a1a0e2c1af807d0b9e0ffc2064011808e013c22580b704460adc2698009189a006c001804d0b3e02dc5058543002219ac33a84e30e0a000c34f83f7009a00f4354401b800202142f281a10912006c2d785c3015a3732027c001008e02dc269870d0aaa1b4406f84df00061a0c03087e10db9011e023804b0dee013c02880b3094a150c3368647170e31a406084a50ea207fc287845e80a3014402984a5114d014e06482530aaa12942a1866d03462e1c63580790e790146252892f019212942a180c10cda31ac02883f50e0a3314599809280a312942a1866d04d21ca2006cd010019013e02386e88097011c37b86e90206012c3b784a716f5012e0d18554808f03cc3ca80470dee012c02780f316c61dbc2538dad000600042c0854f0e31013e02586f707fe33342a286730cd6165430084a70006160421c838b0812101c35a850d039a15cc428815d09c1012e0798756808f0bd40018001008e01242f5813b0b02093c2a1866d170e013c0288c9b000202cc2f580f300961d7a028c0010aba01242c0824f025207040ba404f8002011c2f5813b0092160402780b31c9a1f5412a89fd19ce0ffc1d38438809f000402385eb0276150c3368b87009203cc63287410097198c6aa4049800217ac2c0824f09ae043c5a7806b109626a43a9893b03020712023c0010082011c127878d09ae26a44d94047827603cc35085430cda1e346358581004a07bc3524041800217aa01fc0291af100d606f868317162c3c01e8507185d00c612a838b07fe063a017c5430cd6138c339859512ea358c6bd826504c6190a014c5f709c634a468e402580022472011c04d0f190086630864500ed00760ff80158bee138c28385768027141c69a4011893a2702005c3e10c16141c34385768003004c1e48565000210ec7014001802a002c0098001002214d4299830f1b0237c44a483c110e900560058013079200442b28015061e036a00ac001002214d428b85130a66033402389088017004400586050a6a14cc70c80b10dee004c49882d71291002e00086f7002614d42998e191b02002c4a482dd12c5004e29a8533002a12e400a801300220c440668904802b000400a801d00220c340008029000201c200ac0130022033c29a85330045004e29a8533002a004c0108023816225aa010ce190027000400a896f00220084187801280430054000801d92de141c4b54015802a000400885350a6600746c080211be200040144021811e10b443b401d80220c4470c4015802a004406c886d12d20f1443340158002008400a80110a6a14cc00e830d005e25aa00ec01d0043004400a808f061e1e2400885350ada15ac64e8053038a00d401280d9004623044168021114900962b5856d038a14d42b288b101de208444a80218252385a00ac0110a6a14cc0108015004a000429a8533129200be6c08df080430084017801100620c1c06c8001121a217c483890911f2073409e82a080631594299843907b500be00885350a660054012c31109710056000896f002714244af40018022004c06680d90002219c00a802190da0f144b440158026004406c80cd000221c443340018022004c2b5856d002a14d40be8037116a034c07b80cd011601d400085130a36216c1158024802b004c00880d9002a00bc01080b30002004c00885350ada1594299856b019a014472386cb1c06071421d839b086e07640448896805f00bc01080150166000400980110a6a15b4299856b118225ac18789410d96071404580cd114a21b409783c512d2216c070848b188d00be01080130a661264017803f1ba2132411680310de900be0008021002600440178303019a391c020892707822192017c49900020c4c0088565005d010629a853308ba1f1a00ac013002a008a01fc8e512d6145c28985331282125405a40238022036401140158002004401f830f002a380a01fc3c90042004c00885350ada1594299856b01a620ec033871b08ba211c017cddd1c050006008856d0ad600bc4f68000805f3854008400180223274008801301a600842b68533025200bc000803f111e207408986b6807f008429a85330d95000641d81b7000100be29987348043008426d83ff005e1932018c91b05062292012c01100a2004c06680d90ada) (q (ReplayFast.packedGroup 6 0xe2c1048593062a1ed409784eb19810006000802f07b20ffc00a4001806200040f180190d710006002803b0932000400386dd0496009402880090e12005c38640098e020084381400782d600ba000c0030036001401480230076020c000804b09f219845f4801901410016001800f006a00140b88007001200943c64009807e006400e8008800f015c28e80350022002c01e825309f604a471d8039000d002601a80090bee138c6948578803b0064023400f800a320401b8045000d002e02b851d0095001600780050016126c00180430e1500560208002801f00bc02c8709189a0014330801d002a2c3c05986830c06000c4ab8035007e02f44de804e800b0064002802f04ba1b42002c0050006015c019803500320154012802a800b0014001805700660064029878d00920134007838b03c6107a002c00300ae00cc6268053000600bc12e8019000a013402084e500d101660198057000500ae01580470036012427c86611615001600180050eb1005e26f8016801b05740064031803200c2009cc49002500e60698038807700ec01c401f803e00e202ac7d3005d001e01f800680a7198418a838b009900e602a8002801f003c02940058072001202bc9d7000901560538004809f07d4002404d938e0012025c287000901265de8004808f003c2cf4043872e0012020cb45000900fe1eb80048077152c00240358afa0012019c537000900c600786ce805f003c374402b801e09da014c4ab0009009e2578004804712c4002401f8a9a001200dc68d0006006c002800f0dd215f438480390e1602ac49f86dd07fa009437e401b801e0014374801d0afa006c1eb803f0d85006e00780050dd200742be83d70f1a00a40128c6900361b7200ec0190da1006e08a80588033026400240178882005c28684bd0cba0d1c190401786960b2a007c00f00090056634825d0029004e17d86f68017128c37b40078632001a002c0050e1d00266bb89f8800f0be437b4005804e0014346800b000e002404d866d18d6044448a86dc8017002404d866d170e001c62986dc800f00143c68013000e134c00580050012026c33584e30ce61654052870d12ea358c6bd8255071624fc1ff89c513be35bc07e80428027001c00481a30076001c00480910d85002e2ae80070492042c002878c800f001c38440058012026c33584e30cda31ac5c380070a7e001400586ef002e094c009870107ea1c1403c86df034610642cc87188027026c33584e30ce616543368c6b170e029400380330dbe068c38c89751ac600c46bd400b800e00140018009014a09442c0801905ea010410e400580060024002841d0b02094405282a6800b00141298083016e002c00980f919060492009c705000a020c00f400b800a020c05b81710012026c3368b87019500160048005001602dc00980b702e2002404d866d170e016c02387768027004c07c82188027093431a8c808017000c004853f001607c40098c1105720e6c6868c8109a6181c23a8055089e027a009c009000a14fc25b800b049a031c05c8c81091d002e00487b1014a00ac35e40098016004c00d80230006160400e841d0276075c00481f702ea05c470f86d08047002c009800303ae0024357878c80131bdc00484a702e2308c0fe401d800e00ba00dc00b000e006c001802300961abc01a401b8036002a009c01d036a012408480128093007400580030aba01843c64035800e1aca00ec00b000e0074001802f049215742f8878c803b002c0018007003a00be02586af05e900762c082491b4210740ba813b02e2387c64d86d68027002c14080130032068c369813b005e1c52009c00b05021a2c0d1813b005e1a42005c6e9127e155400580130106068c05b81710b3e00740b586cc803b35dc00a8e1e8027002c00980350d15004e49f800b0aaa00740d186cd16f6018c009401d84ba07a406f801d0c2a27d2005c555000e14fc36a8017000e1bbc453825d0016068c36f4047813619ac271872d1339001e250804d008e012407986e70092136400381a30a8619b4635804d0092032400384d901e6011c1f88ce707fe068402781011375013e026804716661b6a026c049000e13640d186dd0942012407986e90a8619b43358c6b09c60fd438280c9000e136407d8cd316920ffc02e40498092011c027804d0ed9013e04d866f000e01dc0d187ac80930124027800704a60fd438280f9083209540ce83ff0cee13fa027c6dd009b026c3368b8718d60124003800300321ba4129807880931e34023c0470182026c3368007014a19cc2ca84d703f1011e38680070346011c37486dd018202945bd40478ab2019c003404184a2013a003c10501e6026c336865108a60414079822d08b6041407982f50082026c3368c6b170e19ac003826f0f221aec024804718a5012608280f30f222d2a003c10501e61e440248b4b000d012608280f308b614fc052817d157a12d429d809b0cda191c2308445087a118c3398595030e01242f08c6f092e136c41380c317962ae2024c09b0cda191c5ac82050319011e0168205000e24541f080e7012e09540a685210886373469f83b50e090106082843f01e5007600e8b0c803f0fd437e401b8006006612880a300360064024801f05560dd4023401f8032006c02482c10b02028c20d81b504a2042414080b10972) (ReplayFast.packedGroup 2 0x19005e000400286d1093207a412e8003050a285433f82570c2618543088b870c0618b42718c6912ae2c3c016809509da32e40068bdd0b360a441e183c50b1a110c14d8013004e008c38b400383d2097401d801f0932000c00a843b07fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24529 : (runProg 6 (evenMask 217) (s24529,get4 s24529 0) p24529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h42 h46 h56 h64 h76 h80 h84 h85 h90 h99 h106 h107 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u88 := (R u24 Z1182 24)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4149 u20 20) u42 42) u84 84) u106 106)
  have u67 := (R (R (R (R Z4150 u20 20) u42 42) u84 84) u106 106)
  have u5 := (R (R (R (R Z4151 u20 20) u42 42) u84 84) u106 106)
  have u69 := (R (R (R (R Z4152 u20 20) u42 42) u84 84) u106 106)
  have u26 := (R (R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90) u106 106)
  have u43 := (R (R (R (R (R Z5148 u20 20) u42 42) u84 84) u106 106) u107 107)
  have u63 := (R (R (R (R (R Z5156 u20 20) u42 42) u84 84) u106 106) u127 127)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have good : Claims4 f s24529 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6008,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7021 u99 99),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u43 Z2402 43),Z3572⟩,⟨⟨(R u71 Z322 71),(R Z6268 u99 99),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R Z7378 u99 99),Z1606,Z1606⟩,Z2625,Z3882⟩,⟨⟨(R Z647 u69 69),(R Z6548 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1856,Z7772,Z1856,Z1856⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6738 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2013 71),(R u126 Z3306 126),(R (R Z5612 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6062 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1386,(R Z7135 u28 28),Z1386,Z1386⟩,Z2459,Z3642⟩,⟨⟨(R u65 Z418 65),(R Z6328 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R (R Z7469 u80 80) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2677 56),Z4960⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6594,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1885,(R Z7827 u99 99),Z1885,Z1885⟩,(R u121 Z2956 121),(R (R Z5212 u42 42) u106 106)⟩,⟨⟨(R u85 Z1056 85),Z6859,(R u85 Z1056 85),(R u85 Z1056 85)⟩,Z2074,Z3355,Z5698⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6130 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1485,(R Z7217 u28 28),Z1485,Z1485⟩,(R u57 Z2512 57),Z3722⟩,⟨⟨(R u76 Z522 76),Z6386,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1759 u106 106),(R Z7588 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6638 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1925,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5425⟩,⟨⟨Z1119,Z6892,Z1119,Z1119⟩,(R u43 Z2198 43),Z3422,(R (R Z5772 u42 42) u106 106)⟩⟩,⟨⟨⟨Z288,(R Z6196 u28 28),Z288,Z288⟩,⟨(R u63 Z1566 63),(R Z7277 u99 99),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2582 u54 54) u58 58),Z3830⟩,⟨⟨(R u76 Z596 76),Z6430,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1825,(R Z7744 u28 28),Z1825,Z1825⟩,(R u56 Z2828 56),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z6680,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,(R Z1974 u110 110),(R u126 Z3197 126),Z5509⟩,⟨⟨(R u56 (R u24 Z1191 24) 56),(R Z6942 u80 80),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,(R u46 Z2304 46),Z3500,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6016,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1363 u28 28) u59 59),Z7048,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R u63 (R u43 Z2420 43) 63),Z3591⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6286,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7445 u28 28) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2644,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z652,(R Z6562 u28 28),Z652,Z652⟩,⟨Z1860,Z7793,Z1860,Z1860⟩,(R u56 (R u24 Z2888 24) 56),(R (R (R (R Z5151 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6808 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2024 u99 99),Z3322,Z5628⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6078,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1391,(R Z7153 u99 99),Z1391,Z1391⟩,(R u46 Z2469 46),Z3649⟩,⟨⟨(R u65 Z427 65),(R Z6342 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,(R (R Z7473 u80 80) u99 99),Z1712,Z1712⟩,(R Z2690 u20 20),(R (R Z4981 u42 42) u106 106)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z6604 u99 99),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1899,Z7838,Z1899,Z1899⟩,(R u121 Z2960 121),(R (R Z5258 u42 42) u106 106)⟩,⟨⟨(R u85 Z1067 85),(R Z6867 u99 99),(R u85 Z1067 85),(R u85 Z1067 85)⟩,(R Z2080 u120 120),Z3373,(R (R Z5711 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z6150,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u126 Z1530 126),(R Z7255 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2535 121),Z3778⟩,⟨⟨(R u76 Z575 76),Z6398,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1763 u106 106),(R Z7592 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u85 Z2764 85),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z6646 u99 99),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1931,Z3102,(R (R Z5433 u42 42) u106 106)⟩,⟨⟨(R u24 (R u7 Z1135 7) 24),Z6896,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,Z2242,Z3430,(R (R Z5779 u42 42) u106 106)⟩⟩,⟨⟨⟨Z292,(R Z6208 u99 99),Z292,Z292⟩,⟨Z1580,Z7283,Z1580,Z1580⟩,Z2598,Z3854⟩,⟨⟨Z612,Z6438,Z612,Z612⟩,⟨Z1829,(R (R Z7752 u28 28) u99 99),Z1829,Z1829⟩,(R u56 Z2832 56),(R (R (R (R Z5117 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u65 Z851 65),Z6690,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),(R u126 Z3203 126),Z5517⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z6993 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2336,Z3506,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6024,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1372,(R (R Z7075 u80 80) u99 99),Z1372,Z1372⟩,(R Z2449 u107 107),Z3614⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z6298 u80 80),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7451 u28 28) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2660 u99 99),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R u46 Z659 46),Z6572,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1864,(R Z7802 u99 99),Z1864,Z1864⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨Z958,(R Z6843 u28 28),Z958,Z958⟩,(R u56 Z2047 56),Z3328,(R (R Z5664 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6094,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z1430 76),Z7163,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2488,Z3661⟩,⟨⟨Z436,(R Z6362 u28 28),Z436,Z436⟩,⟨(R Z1737 u42 42),(R Z7484 u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2706,(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R u7 Z713 7),Z6622,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1905,(R u121 Z2964 121),(R (R Z5272 u42 42) u106 106)⟩,⟨⟨(R u85 (R Z1074 u69 69) 85),Z6879,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,(R u57 (R u43 Z2095 43) 57),Z3382,Z5743⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6160,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u126 Z1542 126),Z7263,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2544 121),Z3803⟩,⟨⟨(R u76 Z582 76),Z6414,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1788 u3 3),(R Z7596 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u126 Z2807 126),(R (R (R (R Z5092 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z6656,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,Z1951,Z3119,(R (R Z5454 u42 42) u106 106)⟩,⟨⟨(R u7 Z1148 7),Z6900,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2259,Z3446,Z5828⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6222,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1590,Z7288,Z1590,Z1590⟩,Z2608,Z3861⟩,⟨⟨Z628,Z6446,Z628,Z628⟩,⟨Z1834,(R Z7760 u28 28),Z1834,Z1834⟩,Z2837,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z864,Z6700,Z864,Z864⟩,(R u7 Z1990 7),(R u126 (R Z3210 u110 110) 126),(R (R Z5547 u42 42) u106 106)⟩,⟨⟨(R u121 Z1274 121),(R Z6999 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2346 u110 110),Z3547,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6032,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1378,(R Z7097 u28 28),Z1378,Z1378⟩,(R (R Z2453 u107 107) u127 127),Z3620⟩,⟨⟨(R u1 Z395 1),(R Z6318 u80 80),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1666 1),(R Z7464 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,(R (R Z4927 u42 42) u106 106)⟩,⟨⟨(R u46 Z670 46),Z6584,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1868 u99 99),(R Z7823 u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u121 Z2952 121),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6848,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2061,Z3341,(R (R Z5670 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6108,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z7186,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,(R (R Z2504 u80 80) u110 110),Z3690⟩,⟨⟨(R u76 Z477 76),(R Z6374 u99 99),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1750,(R Z7525 u28 28),Z1750,Z1750⟩,(R (R Z2718 u84 84) u120 120),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z6630 u99 99),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1921 u69 69),(R u121 Z3048 121),Z5419⟩,⟨⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z6886 u80 80),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,(R u121 Z2128 121),Z3388,(R (R Z5764 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z6178,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1555,Z7271,Z1555,Z1555⟩,(R u121 Z2551 121),Z3823⟩,⟨⟨(R u76 Z592 76),(R Z6422 u99 99),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1821,(R Z7737 u28 28),Z1821,Z1821⟩,(R Z2821 u120 120),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z6666,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,Z1962,(R u126 (R u121 Z3155 121) 126),(R (R Z5468 u42 42) u106 106)⟩,⟨⟨(R u85 (R u71 Z1171 71) 85),Z6913,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,(R u76 Z2288 76),Z3472,Z5956⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6236 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1602 u127 127),(R Z7322 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2613,Z3868⟩,⟨⟨Z635,(R Z6538 u28 28),Z635,Z635⟩,⟨Z1838,(R Z7765 u28 28),Z1838,Z1838⟩,(R (R Z2872 u120 120) u127 127),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z909,Z6712,Z909,Z909⟩,(R u7 Z1996 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5598 u42 42) u106 106)⟩,⟨⟨(R u121 Z1280 121),Z7015,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 (R u46 Z2362 46) 62),Z3564,Z6000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6010,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7027,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u63 (R u43 Z2407 43) 63),Z3575⟩,⟨⟨(R u71 Z330 71),Z6272,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u24 Z1614 24),(R Z7381 u99 99),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z2632,Z3883⟩,⟨⟨(R Z649 u69 69),(R Z6550 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1857,(R Z7777 u99 99),Z1857,Z1857⟩,(R Z2877 u127 127),(R (R Z5144 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6769 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2018 71),(R (R Z3315 u120 120) u127 127),(R (R Z5613 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1387,(R Z7145 u99 99),Z1387,Z1387⟩,Z2461,Z3644⟩,⟨⟨(R u65 Z421 65),(R Z6332 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R (R Z7470 u80 80) u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2678 56),Z4966⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6596,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1893 u5 5),(R Z7828 u99 99),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u121 Z2957 121),(R (R Z5225 u42 42) u106 106)⟩,⟨⟨(R u85 Z1058 85),Z6861,(R u85 Z1058 85),(R u85 Z1058 85)⟩,(R Z2077 u120 120),Z3357,Z5700⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6132 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1487 85),(R Z7249 u28 28),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u57 Z2515 57),Z3756⟩,⟨⟨(R u76 Z525 76),Z6390,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1760 u106 106),(R Z7589 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R (R Z5063 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u71 Z745 71),(R Z6640 u99 99),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u46 Z1926 46),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5427⟩,⟨⟨Z1121,Z6893,Z1121,Z1121⟩,(R u43 Z2202 43),Z3425,(R (R Z5774 u42 42) u106 106)⟩⟩,⟨⟨⟨Z289,Z6200,Z289,Z289⟩,⟨(R u63 Z1571 63),Z7278,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2586 u54 54) u58 58),Z3833⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6432,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1826,(R Z7747 u28 28),Z1826,Z1826⟩,(R u56 Z2829 56),(R (R Z5111 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6682,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1975 u110 110),(R u126 Z3199 126),Z5510⟩,⟨⟨(R u56 (R u24 Z1197 24) 56),(R Z6945 u80 80),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,Z2310,Z3501,(R Z5970 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6018,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1364 u28 28) u59 59),Z7051,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2429,Z3596⟩,⟨⟨(R u71 Z361 71),Z6288,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1654 u88 88),(R (R (R Z7446 u28 28) u80 80) u99 99),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2646,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z653,(R Z6564 u28 28),Z653,Z653⟩,⟨Z1861,Z7796,Z1861,Z1861⟩,(R u56 (R u24 Z2897 24) 56),(R (R (R (R Z5152 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6839 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2030,Z3324,Z5643⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6082,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,(R Z7154 u99 99),Z1393,Z1393⟩,Z2472,Z3651⟩,⟨⟨(R u65 Z428 65),(R Z6348 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1724,(R Z7479 u80 80),Z1724,Z1724⟩,Z2694,Z4994⟩,⟨⟨Z705,Z6610,Z705,Z705⟩,⟨Z1900,Z7844,Z1900,Z1900⟩,(R u121 Z2961 121),(R (R Z5269 u42 42) u106 106)⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),Z6874,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,(R Z2081 u120 120),Z3375,(R (R Z5712 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z6152,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u126 Z1535 126),(R Z7256 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2538 121),Z3780⟩,⟨⟨(R u76 Z576 76),Z6400,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1764 u106 106),(R Z7593 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2766,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z6650 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u46 Z1935 46),Z3115,Z5435⟩,⟨⟨(R u24 (R u7 Z1137 7) 24),Z6897,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,(R u43 Z2247 43),Z3441,(R (R Z5781 u42 42) u106 106)⟩⟩,⟨⟨⟨Z293,Z6212,Z293,Z293⟩,⟨Z1581,Z7284,Z1581,Z1581⟩,Z2602,Z3858⟩,⟨⟨(R Z620 u5 5),Z6440,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1831,(R (R Z7753 u28 28) u99 99),Z1831,Z1831⟩,(R u63 (R u56 Z2833 56) 63),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z6694,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),(R u126 Z3204 126),(R (R Z5522 u42 42) u106 106)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R (R Z6994 u28 28) u99 99),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R Z2342 u110 110),Z3534,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6026,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1373,(R Z7077 u80 80),Z1373,Z1373⟩,(R (R Z2450 u107 107) u127 127),Z3615⟩,⟨⟨Z387,(R Z6300 u80 80),Z387,Z387⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7453 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2661,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z663,(R Z6574 u99 99),Z663,Z663⟩,⟨(R Z1865 u99 99),Z7812,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u121 Z2949 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨Z961,(R Z6844 u28 28),Z961,Z961⟩,(R Z2052 u8 8),Z3333,(R (R Z5665 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6098,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z1439 76),Z7166,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2497,Z3663⟩,⟨⟨Z440,Z6366,Z440,Z440⟩,⟨Z1739,(R Z7485 u80 80),Z1739,Z1739⟩,(R Z2713 u120 120),(R (R Z5015 u42 42) u106 106)⟩,⟨⟨(R u7 Z714 7),Z6624,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1914,(R u126 (R u121 Z2992 121) 126),(R (R Z5273 u42 42) u106 106)⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z6880,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u57 (R u43 Z2099 43) 57),Z3384,(R (R Z5761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6162,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u126 Z1546 126),Z7264,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2547 121),Z3805⟩,⟨⟨(R u76 Z586 76),Z6416,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1818,Z7628,Z1818,Z1818⟩,(R u126 Z2815 126),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z6658,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,Z1954,Z3120,(R (R Z5465 u42 42) u106 106)⟩,⟨⟨(R u7 Z1149 7),Z6909,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2285,Z3469,Z5848⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6224,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1591,Z7289,Z1591,Z1591⟩,Z2610,Z3862⟩,⟨⟨Z629,Z6448,Z629,Z629⟩,⟨Z1835,(R Z7761 u28 28),Z1835,Z1835⟩,Z2838,(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),Z6702,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1992 7),(R u63 Z3231 63),Z5559⟩,⟨⟨(R u121 Z1276 121),Z7005,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u46 Z2351 46) 62),Z3548,Z5994⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6036,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1379,(R Z7129 u28 28),Z1379,Z1379⟩,Z2454,Z3632⟩,⟨⟨(R u1 Z396 1),(R (R Z6322 u80 80) u99 99),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1669 1),(R Z7465 u80 80),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 Z2667 56),Z4952⟩,⟨⟨Z683,Z6586,Z683,Z683⟩,⟨(R Z1869 u99 99),(R Z7824 u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u121 Z2953 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),(R Z6849 u99 99),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2067,Z3351,Z5680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7195 u80 80) u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2506 u80 80) u110 110),Z3691⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6378,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1751,(R Z7527 u28 28),Z1751,Z1751⟩,Z2719,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6632 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1922 u69 69),(R u121 Z3059 121),Z5420⟩,⟨⟨(R u85 Z1108 85),Z6887,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R (R Z2131 u106 106) u107 107),Z3390,(R (R Z5766 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z6180,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u63 Z1557 63),(R Z7273 u99 99),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2560,Z3826⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z6424 u99 99),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1822,(R Z7739 u28 28),Z1822,Z1822⟩,Z2825,(R (R Z5104 u20 20) u84 84)⟩,⟨⟨Z811,Z6670,Z811,Z811⟩,Z1963,(R u126 (R u121 Z3156 121) 126),(R (R Z5469 u42 42) u106 106)⟩,⟨⟨(R u71 Z1172 71),Z6915,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2289 u106 106) u107 107),Z3475,Z5960⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),Z6244,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1603 u127 127),(R Z7354 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2619,Z3875⟩,⟨⟨Z641,(R (R Z6542 u28 28) u99 99),Z641,Z641⟩,⟨Z1842,(R Z7766 u28 28),Z1842,Z1842⟩,(R (R Z2873 u120 120) u127 127),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6713,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1997 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5609 u42 42) u106 106)⟩,⟨⟨(R Z1282 u90 90),(R Z7017 u99 99),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u62 (R u46 Z2364 46) 62),Z3566,(R Z6002 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6012,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,Z7030,Z1341,Z1341⟩,(R u63 (R u43 Z2413 43) 63),Z3579⟩,⟨⟨(R u71 Z331 71),Z6276,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7413 u28 28) u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2640,Z3884⟩,⟨⟨(R Z650 u69 69),(R Z6554 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1858,(R Z7778 u99 99),Z1858,Z1858⟩,(R u56 Z2884 56),(R (R (R (R Z5149 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6783 u28 28) u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2019 71),Z3317,(R (R Z5615 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6074 u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1389,Z7148,Z1389,Z1389⟩,Z2463,Z3645⟩,⟨⟨(R u65 Z422 65),(R Z6334 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),(R (R Z7471 u80 80) u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2680,Z4973⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6600,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1894 u5 5),(R Z7829 u99 99),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u121 Z2958 121),(R (R Z5237 u42 42) u106 106)⟩,⟨⟨(R u85 Z1060 85),(R Z6864 u99 99),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z2078,Z3359,(R (R Z5709 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6136,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1490 85),(R (R Z7250 u28 28) u99 99),(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u57 Z2516 57),Z3763⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6392,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1761,(R (R Z7590 u28 28) u99 99),Z1761,Z1761⟩,Z2757,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6642 u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1928,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5431⟩,⟨⟨(R Z1128 u88 88),(R Z6894 u99 99),(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R u43 Z2207 43),Z3427,(R (R Z5775 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,Z6202,Z290,Z290⟩,⟨(R u63 Z1572 63),Z7281,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2590,Z3837⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6434,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1827,(R (R Z7749 u28 28) u99 99),Z1827,Z1827⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z6686,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1976 u110 110),(R u126 Z3200 126),(R (R Z5511 u42 42) u106 106)⟩,⟨⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),(R Z6961 u28 28),(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,Z2332,Z3503,(R Z5972 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6020,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1368,Z7064,Z1368,Z1368⟩,Z2431,Z3611⟩,⟨⟨(R u71 Z364 71),Z6292,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1655 u80 80),(R (R Z7448 u28 28) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2652,(R (R (R (R Z4911 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z654,(R Z6566 u28 28),Z654,Z654⟩,⟨Z1862,(R Z7799 u99 99),Z1862,Z1862⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R (R (R Z5153 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6840 u28 28),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,Z2035,Z3325,(R (R Z5653 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6086,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z1426 76),(R Z7156 u99 99),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2485,Z3654⟩,⟨⟨(R u65 Z430 65),Z6350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1734 u42 42),(R Z7480 u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2695,(R (R Z5002 u42 42) u106 106)⟩,⟨⟨(R u7 Z707 7),Z6614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1902,Z7845,Z1902,Z1902⟩,(R u121 Z2962 121),(R (R Z5270 u42 42) u106 106)⟩,⟨⟨(R u85 (R Z1072 u69 69) 85),Z6876,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,(R Z2082 u120 120),Z3376,(R (R Z5713 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z6154,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u126 Z1536 126),(R Z7258 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2541 121),Z3783⟩,⟨⟨(R u76 Z580 76),(R Z6410 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1771,(R Z7594 u28 28),Z1771,Z1771⟩,(R u126 Z2803 126),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R Z754 u80 80),(R Z6652 u99 99),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1937,Z3117,Z5439⟩,⟨⟨(R u24 (R u7 Z1139 7) 24),Z6898,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,(R u43 Z2248 43),Z3443,(R (R Z5784 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6218,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1582,Z7285,Z1582,Z1582⟩,Z2605,Z3859⟩,⟨⟨(R Z621 u5 5),Z6442,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1832,(R Z7757 u28 28),Z1832,Z1832⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z6696,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,(R u7 Z1986 7),(R u126 Z3206 126),(R (R Z5532 u42 42) u106 106)⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),(R Z6996 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R Z2344 u110 110),Z3545,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6028,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1375,(R Z7078 u80 80),Z1375,Z1375⟩,(R Z2451 u127 127),Z3616⟩,⟨⟨(R u1 Z389 1),(R (R Z6310 u28 28) u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R (R Z7454 u80 80) u99 99),Z1659,Z1659⟩,(R Z2663 u99 99),Z4922⟩,⟨⟨(R u46 Z665 46),(R Z6576 u99 99),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1866 u99 99),Z7813,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u121 Z2950 121),(R (R Z5174 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6846 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2057,Z3335,(R (R Z5666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7168,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2502 u80 80) u110 110),Z3670⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6368,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1741,(R Z7491 u28 28),Z1741,Z1741⟩,(R (R Z2714 u84 84) u120 120),(R (R Z5017 u42 42) u106 106)⟩,⟨⟨(R u7 Z716 7),Z6626,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1919 u69 69),(R u126 (R u121 Z2996 121) 126),(R (R Z5275 u42 42) u106 106)⟩,⟨⟨Z1076,Z6884,Z1076,Z1076⟩,(R u57 Z2100 57),Z3385,(R (R Z5762 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,Z6164,Z247,Z247⟩,⟨Z1553,Z7266,Z1553,Z1553⟩,(R u121 Z2548 121),Z3806⟩,⟨⟨(R u76 Z587 76),Z6418,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1819,Z7629,Z1819,Z1819⟩,(R u126 Z2816 126),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R Z782 u8 8),Z6662,(R Z782 u8 8),(R Z782 u8 8)⟩,Z1957,Z3121,(R (R Z5466 u42 42) u106 106)⟩,⟨⟨(R u85 (R u71 Z1167 71) 85),Z6911,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,(R u76 Z2286 76),Z3470,Z5855⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6226,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1600,Z7292,Z1600,Z1600⟩,Z2611,Z3864⟩,⟨⟨Z631,(R Z6534 u28 28),Z631,Z631⟩,⟨Z1836,(R Z7762 u28 28),Z1836,Z1836⟩,Z2863,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6708,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1993 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5577⟩,⟨⟨(R u121 Z1277 121),Z7012,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u46 Z2356 46) 62),Z3550,Z5996⟩⟩⟩,⟨⟨⟨⟨Z35,Z6046,Z35,Z35⟩,⟨Z1381,(R (R Z7130 u28 28) u99 99),Z1381,Z1381⟩,(R u46 Z2455 46),Z3635⟩,⟨⟨(R u1 Z398 1),(R (R Z6324 u80 80) u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z7466 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2671 56),Z4953⟩,⟨⟨Z684,Z6588,Z684,Z684⟩,⟨Z1871,(R Z7825 u99 99),Z1871,Z1871⟩,(R u121 Z2954 121),(R (R Z5183 u20 20) u84 84)⟩,⟨⟨(R u85 Z1051 85),Z6852,(R u85 Z1051 85),(R u85 Z1051 85)⟩,Z2069,Z3352,Z5693⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6118,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z7197 u80 80),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,Z2507,Z3692⟩,⟨⟨Z493,Z6380,Z493,Z493⟩,⟨Z1754,(R Z7529 u28 28),Z1754,Z1754⟩,(R (R Z2740 u54 54) u61 61),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6634 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1923 u69 69),(R (R Z3069 u107 107) u127 127),(R (R Z5421 u42 42) u106 106)⟩,⟨⟨(R u85 Z1109 85),Z6888,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u43 Z2194 43),Z3413,(R (R Z5768 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z6184,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u63 Z1560 63),(R Z7274 u99 99),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2576,Z3827⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6426,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1823,(R Z7740 u28 28),Z1823,Z1823⟩,(R u56 Z2826 56),(R (R (R (R Z5105 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6672,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1966,(R u126 (R u121 Z3157 121) 126),(R (R Z5471 u42 42) u106 106)⟩,⟨⟨(R u71 Z1174 71),Z6916,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2295,Z3495,Z5962⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6260,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1604 u127 127),(R (R Z7355 u28 28) u99 99),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2620,Z3880⟩,⟨⟨Z644,(R (R Z6544 u28 28) u99 99),Z644,Z644⟩,⟨Z1844,(R Z7768 u28 28),Z1844,Z1844⟩,(R Z2874 u120 120),(R (R (R (R Z5138 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6721 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2007 71),(R u126 Z3302 126),(R (R Z5610 u42 42) u106 106)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7018 u99 99),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2368 46) 62),Z3568,(R Z6004 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6014,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1358,Z7032,Z1358,Z1358⟩,(R u63 (R u43 Z2418 43) 63),Z3589⟩,⟨⟨(R u71 Z332 71),Z6284,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1639,(R (R Z7444 u28 28) u80 80),Z1639,Z1639⟩,Z2643,Z3886⟩,⟨⟨(R Z651 u69 69),(R Z6558 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1859,Z7787,Z1859,Z1859⟩,(R u56 (R u24 Z2885 24) 56),(R (R (R (R Z5150 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z917,(R Z6789 u80 80),Z917,Z917⟩,(R u71 Z2023 71),Z3318,Z5625⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6076 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1390,Z7151,Z1390,Z1390⟩,(R u46 Z2467 46),Z3647⟩,⟨⟨(R u65 Z424 65),(R Z6340 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R (R Z7472 u80 80) u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 Z2683 56),Z4979⟩,⟨⟨(R Z703 u110 110),(R Z6602 u99 99),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1897 u5 5),(R Z7831 u99 99),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u121 Z2959 121),(R (R Z5248 u42 42) u106 106)⟩,⟨⟨(R u85 Z1064 85),(R Z6865 u99 99),(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R Z2079 u120 120),Z3372,(R (R Z5710 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,Z6138,Z141,Z141⟩,⟨Z1496,(R Z7252 u28 28),Z1496,Z1496⟩,(R u57 Z2518 57),Z3776⟩,⟨⟨(R u76 Z574 76),Z6394,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1762 u106 106),(R Z7591 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u85 Z2761 85),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z6644 u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u46 Z1929 46),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5432⟩,⟨⟨Z1129,Z6895,Z1129,Z1129⟩,(R (R u43 Z2212 43) u59 59),Z3428,(R (R Z5777 u42 42) u106 106)⟩⟩,⟨⟨⟨Z291,(R Z6206 u99 99),Z291,Z291⟩,⟨Z1574,Z7282,Z1574,Z1574⟩,Z2596,Z3840⟩,⟨⟨Z599,Z6436,Z599,Z599⟩,⟨Z1828,(R (R Z7750 u28 28) u99 99),Z1828,Z1828⟩,(R u56 Z2831 56),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z6688,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,Z1977,(R u126 Z3201 126),Z5513⟩,⟨⟨Z1235,Z6967,Z1235,Z1235⟩,Z2334,Z3505,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6022,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,(R Z7074 u80 80),Z1369,Z1369⟩,(R (R Z2448 u107 107) u127 127),Z3613⟩,⟨⟨(R u71 Z367 71),(R Z6294 u80 80),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7449 u28 28) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2657,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z657,Z6570,Z657,Z657⟩,⟨Z1863,(R Z7801 u99 99),Z1863,Z1863⟩,(R u57 Z2946 57),(R (R (R (R Z5155 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z6841 u28 28) u99 99),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u56 Z2044 56),Z3326,Z5659⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6092,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1427,(R Z7157 u99 99),Z1427,Z1427⟩,Z2486,Z3656⟩,⟨⟨(R u65 Z431 65),Z6352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1735,(R Z7482 u80 80),Z1735,Z1735⟩,Z2700,(R (R Z5013 u42 42) u106 106)⟩,⟨⟨(R u7 Z710 7),Z6620,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1903,Z7849,Z1903,Z1903⟩,(R u121 Z2963 121),(R (R Z5271 u42 42) u106 106)⟩,⟨⟨(R u85 (R Z1073 u69 69) 85),Z6878,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,Z2083,Z3380,(R (R Z5715 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z6156,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u126 Z1541 126),Z7260,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2542 121),Z3795⟩,⟨⟨(R u76 Z581 76),(R Z6412 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u43 Z1773 43),(R Z7595 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u126 Z2806 126),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨Z761,Z6654,Z761,Z761⟩,(R u46 Z1942 46),Z3118,(R (R Z5444 u42 42) u106 106)⟩,⟨⟨(R u7 Z1146 7),Z6899,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2250 43),Z3445,Z5821⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6220,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1585,Z7286,Z1585,Z1585⟩,Z2607,Z3860⟩,⟨⟨(R Z625 u5 5),Z6444,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1833,(R Z7759 u28 28),Z1833,Z1833⟩,(R u63 Z2836 63),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z6698,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,(R u7 Z1987 7),(R u126 Z3208 126),(R (R Z5545 u42 42) u106 106)⟩,⟨⟨(R u57 Z1248 57),(R Z6997 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2345 u110 110),Z3546,(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1376,(R Z7081 u80 80),Z1376,Z1376⟩,(R (R Z2452 u107 107) u127 127),Z3619⟩,⟨⟨(R u1 Z392 1),(R Z6316 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R Z7456 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2665 u99 99),Z4924⟩,⟨⟨(R u46 Z667 46),Z6580,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1867 u99 99),(R Z7818 u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u121 Z2951 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6847 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2058,Z3339,(R (R Z5668 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6102,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1447,Z7183,Z1447,Z1447⟩,(R (R Z2503 u80 80) u110 110),Z3689⟩,⟨⟨(R u76 Z467 76),Z6370,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1744,(R Z7522 u28 28),Z1744,Z1744⟩,(R (R Z2717 u84 84) u120 120),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨(R u7 Z719 7),Z6628,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1920 u69 69),(R u121 Z3046 121),Z5293⟩,⟨⟨(R u24 Z1088 24),Z6885,(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R u121 Z2126 121),Z3386,(R (R Z5763 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z6176 u80 80),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1554,Z7267,Z1554,Z1554⟩,(R u121 Z2550 121),Z3809⟩,⟨⟨(R u76 Z588 76),Z6420,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1820,(R Z7733 u28 28),Z1820,Z1820⟩,(R u126 Z2818 126),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z6664,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,Z1960,Z3123,(R (R Z5467 u42 42) u106 106)⟩,⟨⟨(R u85 (R u71 Z1169 71) 85),Z6912,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,(R u76 Z2287 76),Z3471,Z5954⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6232,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1601 u127 127),(R Z7303 u80 80),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2612,Z3866⟩,⟨⟨Z632,(R Z6536 u28 28),Z632,Z632⟩,⟨Z1837,(R Z7764 u28 28),Z1837,Z1837⟩,Z2864,(R (R (R (R Z5128 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z897,Z6710,Z897,Z897⟩,(R u7 Z1995 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z5588 u42 42) u106 106)⟩,⟨⟨(R u121 Z1279 121),Z7014,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 (R u46 Z2358 46) 62),Z3563,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6052,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1384,(R Z7132 u28 28),Z1384,Z1384⟩,(R u46 Z2456 46),Z3641⟩,⟨⟨(R u65 Z415 65),(R Z6326 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z7467 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2672 56),(R (R Z4956 u42 42) u106 106)⟩,⟨⟨Z695,Z6592,Z695,Z695⟩,⟨Z1879,(R Z7826 u99 99),Z1879,Z1879⟩,(R u121 Z2955 121),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u85 Z1054 85),(R Z6856 u99 99),(R u85 Z1054 85),(R u85 Z1054 85)⟩,Z2071,Z3353,Z5696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6120,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1484 85),(R Z7200 u80 80),(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u57 Z2509 57),Z3696⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6382,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1757,Z7544,Z1757,Z1757⟩,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z6636 u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1924,Z3071,Z5423⟩,⟨⟨(R u85 Z1112 85),(R Z6891 u28 28),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u43 Z2196 43),Z3415,(R (R Z5770 u42 42) u106 106)⟩⟩,⟨⟨⟨Z287,(R Z6194 u28 28),Z287,Z287⟩,⟨Z1564,(R Z7276 u99 99),Z1564,Z1564⟩,(R (R Z2581 u54 54) u58 58),Z3829⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6428,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1824,(R (R Z7741 u28 28) u99 99),Z1824,Z1824⟩,(R u63 (R u56 Z2827 56) 63),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z6674,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1971 u110 110),(R u126 Z3195 126),Z5495⟩,⟨⟨(R u71 Z1175 71),Z6928,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u46 Z2299 46),Z3498,Z5964⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6264,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1605 u127 127),(R Z7360 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2623,Z3881⟩,⟨⟨(R Z646 u69 69),(R Z6546 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1855,(R Z7769 u99 99),Z1855,Z1855⟩,(R (R Z2875 u120 120) u127 127),(R (R Z5140 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z6727,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2012 71),(R u126 Z3303 126),(R (R Z5611 u42 42) u106 106)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7020 u99 99),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2401,Z3570,Z6006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24529 ok24529)
