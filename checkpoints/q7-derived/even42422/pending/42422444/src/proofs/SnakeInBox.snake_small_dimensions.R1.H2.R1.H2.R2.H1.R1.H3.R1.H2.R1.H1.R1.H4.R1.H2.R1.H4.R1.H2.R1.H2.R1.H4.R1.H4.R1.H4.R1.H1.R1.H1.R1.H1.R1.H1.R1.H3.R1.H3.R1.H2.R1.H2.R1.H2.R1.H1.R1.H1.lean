import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s23503 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128655343566906) (lf 155653) (lf 155653)) (node (lf 837769598262853778) (lf 8560289124092278980616) (lf 837769598262853778) (lf 837769598262853778)) (lf 136354006204616) (lf 3293467)) (node (node (lf 5436219409) (lf 1103473177297993736) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405495) (lf 972886381096009798) (lf 106115691405495) (lf 106115691405495)) (lf 57731139018789) (lf 3359067)) (node (node (lf 6375858207) (lf 1103475377931894816) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 891813892429758502) (lf 1630279) (lf 1630279)) (lf 1925351) (lf 125356540198966)) (node (node (lf 1053944579064422562) (lf 1130514570432561222) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14765605004) (lf 206716307161176) (lf 9371810775139363586092))) (node (node (node (lf 2483101701) (lf 9371981922920320254016) (lf 2483101701) (lf 2483101701)) (node (lf 105015642841255) (lf 1044916486806503436) (lf 105015642841255) (lf 105015642841255)) (lf 122610379350227) (lf 3440941)) (node (node (lf 10403111059) (lf 1130488178260787212) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 891813891624452122) (lf 175926223028272) (lf 175926223028272)) (lf 1892455) (lf 3441003)) (node (node (lf 15235063971) (lf 134701180911652) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 972881985465417790) (lf 48933703852103) (lf 48933703852103)) (lf 1900720) (lf 125357211287616)) (node (node (lf 97318390243469) (lf 81372987916296) (lf 97318390243469) (lf 97318390243469)) (lf 1513254010252492816) (lf 2056427) (lf 8634112148975479734316))) (node (node (node (lf 1188989885118226436) (lf 136353669906516) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16644513974) (lf 82473304850454) (lf 16644513974) (lf 16644513974)) (lf 1810651) (lf 3473723)) (node (node (lf 1491095) (lf 16443179156) (lf 1491095) (lf 1491095)) (node (lf 4765294659) (lf 1044936279357980704) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 3539321)) (node (node (lf 1026915284114751620) (lf 138001058709546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 127555697705040) (lf 119310502125765) (lf 119310502125765)) (lf 2023651) (lf 136353669906516)) (node (node (lf 11879702695) (lf 7305649318299359805448) (lf 11879702695) (lf 11879702695)) (lf 1531274456747122770) (lf 17114783935) (lf 109963377180726))) (node (node (node (lf 647199) (lf 128658296356966) (lf 647199) (lf 647199)) (node (lf 9224227824150620029082) (lf 90169886244900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1859683) (lf 3342663)) (node (node (lf 14631256219) (lf 137998776270870) (lf 14631256219) (lf 14631256219)) (node (lf 117111478853827) (lf 828759099465662500) (lf 117111478853827) (lf 117111478853827)) (lf 16712016073) (lf 102266124582956)) (node (node (lf 58827831877675) (lf 1130531061630828592) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 8560289157077627813956) (lf 58829979607107) (lf 58829979607107)) (lf 991351) (lf 136355146301546)) (node (node (lf 12953460911) (lf 7305793433487435923464) (lf 12953460911) (lf 12953460911)) (lf 6376071239) (lf 3326217) (lf 9372062982216054931510)))) (node (node (node (node (lf 548883) (lf 9371981919621785370682) (lf 548883) (lf 548883)) (node (lf 2523172) (lf 738671712144752652) (lf 2523172) (lf 2523172)) (lf 136354006204616) (lf 3440925)) (node (node (lf 10805715081) (lf 1130500272620437512) (lf 10805715081) (lf 10805715081)) (node (lf 140200686117039) (lf 828750302432985110) (lf 140200686117039) (lf 140200686117039)) (lf 13134550210374361710628) (lf 3514795)) (node (node (lf 12886220944) (lf 1130507970812559392) (lf 12886220944) (lf 12886220944)) (node (lf 127007083520195) (lf 999900283486847014) (lf 127007083520195) (lf 127007083520195)) (lf 2089191) (lf 139650191573046)) (node (node (lf 59926672416811) (lf 138002265931850) (lf 59926672416811) (lf 59926672416811)) (lf 5436465227) (lf 136905775325369) (lf 116559775957036))) (node (node (node (lf 9463472261) (lf 119860189937736) (lf 9463472261) (lf 9463472261)) (node (lf 135802505322663) (lf 828755799320117260) (lf 135802505322663) (lf 135802505322663)) (lf 122610245066907) (lf 3309873)) (node (node (lf 14161240211) (lf 1130507969470382092) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 1044919782925271066) (lf 106115691389105) (lf 106115691389105)) (lf 15638257891) (lf 3359091)) (node (node (lf 12013887651) (lf 1130496976098770982) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 107764488208452) (lf 48933166964745) (lf 48933166964745)) (lf 974899) (lf 116561655005256)) (node (node (lf 792728653582860428) (lf 828747002958528520) (lf 792728653582860428) (lf 792728653582860428)) (lf 184723389874192) (lf 208915397443676) (lf 7822257256844736544822))) (node (node (node (lf 13422895236) (lf 9371999948313946046548) (lf 13422895236) (lf 13422895236)) (node (lf 34638576050203) (lf 101165405732890) (lf 34638576050203) (lf 34638576050203)) (lf 8523604059) (lf 3309887)) (node (node (lf 5972959241) (lf 16442884176) (lf 5972959241) (lf 5972959241)) (node (lf 13624713411) (lf 8560172043696106668064) (lf 13624713411) (lf 13624713411)) (lf 66527500755017) (lf 3391869)) (node (node (lf 1324114368627269666) (lf 1130512369530224682) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128106595147913) (lf 7969885257028256448574) (lf 128106595147913) (lf 128106595147913)) (lf 2056403) (lf 139652607492186)) (node (node (lf 12819226795) (lf 828753600028393480) (lf 12819226795) (lf 12819226795)) (lf 121510599237843) (lf 3187075) (lf 9371900852629469298742))) (node (node (node (lf 1695889) (lf 139653681234026) (lf 1695889) (lf 1695889)) (node (lf 12953559227) (lf 101166211039270) (lf 12953559227) (lf 12953559227)) (lf 15504023779) (lf 3178833)) (node (node (lf 156136825421850) (lf 1130493676758532122) (lf 156136825421850) (lf 156136825421850)) (node (lf 125908377182403) (lf 101166076264484) (lf 125908377182403) (lf 125908377182403)) (lf 58830516477995) (lf 119858310889516)) (node (node (lf 10994736881380318601250) (lf 16845832272) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14698537163) (lf 8560262136579375169606) (lf 14698537163) (lf 14698537163)) (lf 8523800631) (lf 7822239236948668891180)) (node (node (lf 12953460881) (lf 8191237149027105013768) (lf 12953460881) (lf 12953460881)) (lf 1777753) (lf 3326221) (lf 8486367067296275890234)))) (node (node (node (node (lf 1335429) (lf 9371900858127027437632) (lf 1335429) (lf 1335429)) (node (lf 65425170161703) (lf 101165003014156) (lf 65425170161703) (lf 65425170161703)) (lf 51133398212635) (lf 3211559)) (node (node (lf 1204243) (lf 1130512367248523272) (lf 1204243) (lf 1204243)) (node (lf 140200551833775) (lf 828753600967917590) (lf 140200551833775) (lf 140200551833775)) (lf 128108474425509) (lf 3457381)) (node (node (lf 12886220944) (lf 1130525562998865952) (lf 12886220944) (lf 12886220944)) (node (lf 126457260597442) (lf 972878685991010346) (lf 126457260597442) (lf 126457260597442)) (lf 2089135) (lf 119859250413626)) (node (node (lf 11068532859376786243596) (lf 138004279394384) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 6375989323) (lf 1121531563521802424) (lf 9150566939844758159404))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 101164465651724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956933029609626) (lf 3424565)) (node (node (lf 116558232961156) (lf 1130525561656688652) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171361) (lf 828753601639006240) (lf 106115557171361) (lf 106115557171361)) (lf 128108608413863) (lf 3539315)) (node (node (lf 6778363941) (lf 1130507971215212582) (lf 6778363941) (lf 6778363941)) (node (lf 44535120437257) (lf 909835988728627270) (lf 44535120437257) (lf 44535120437257)) (lf 811059) (lf 128656283091016)) (node (node (lf 1433647) (lf 828750301493461000) (lf 1433647) (lf 1433647)) (lf 745555) (lf 2007229) (lf 8486340043499488362550))) (node (node (node (lf 1206988890464952324) (lf 128657491050586) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 105016045559979) (lf 738678309751390240) (lf 105016045559979) (lf 105016045559979)) (lf 8523603999) (lf 3440961)) (node (node (lf 6107160603) (lf 1130488178931875862) (lf 6107160603) (lf 6107160603)) (node (lf 14161600707) (lf 972865486348484640) (lf 14161600707) (lf 14161600707)) (lf 136904835916005) (lf 3506557)) (node (node (lf 127005875298467) (lf 1130525563669954602) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906121) (lf 8191246189211708604484) (lf 128107668906121) (lf 128107668906121)) (lf 1728691) (lf 2031736)) (node (node (lf 1564847) (lf 909828288926007304) (lf 1564847) (lf 1564847)) (lf 121510599237829) (lf 3318163) (lf 128655075131446))) (node (node (node (lf 1140957193) (lf 9371999957110039068772) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 108864000393286) (lf 1564735) (lf 1564735)) (lf 15772475619) (lf 3342673)) (node (node (lf 2214846487) (lf 138001058578458) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 8191246171619522560036) (lf 125908377215173) (lf 125908377215173)) (lf 13355992207350703931434) (lf 128654404042796)) (node (node (lf 129204227498147) (lf 1130512370872401982) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 1044957166320730192) (lf 129207314768067) (lf 129207314768067)) (lf 17114800375) (lf 9150404810258172526636)) (node (node (lf 483379) (lf 8191246156226359771144) (lf 483379) (lf 483379)) (lf 8120901705) (lf 3260687) (lf 9371846811632964010042)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (node (lf 105015777091735) (lf 909808497985142796) (lf 105015777091735) (lf 105015777091735)) (lf 50033349713947) (lf 3195179)) (node (node (lf 10134659219) (lf 1130525561388253192) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287656622) (lf 999900282413105174) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1099005867797004452) (lf 3457383)) (node (node (lf 2886000675) (lf 1130507971080994852) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8560181059691454447664) (lf 44535120453701) (lf 44535120453701)) (lf 17114685615) (lf 136351925076026)) (node (node (lf 103915460059301) (lf 675621317093015560) (lf 103915460059301) (lf 103915460059301)) (lf 1695947) (lf 1007723) (lf 136350985551916))) (node (node (node (lf 13221666949) (lf 119860995244116) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 972854491232206860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241869909) (lf 3359031)) (node (node (lf 253975) (lf 90169886597156) (lf 253975) (lf 253975)) (node (lf 869299194305052832) (lf 891813892027105312) (lf 869299194305052832) (lf 869299194305052832)) (lf 16577781959) (lf 3424633)) (node (node (lf 94569074278532) (lf 137999850012710) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 1044943977549987910) (lf 57730333810761) (lf 57730333810761)) (lf 2007267) (lf 1736788)) (node (node (lf 3154468903) (lf 7969714090555602108424) (lf 3154468903) (lf 3154468903)) (lf 14698569923) (lf 1720444884832141406) (lf 8043645207327418089526))) (node (node (node (lf 94567664820356) (lf 126459138850916) (lf 94567664820356) (lf 94567664820356)) (node (lf 103916399583387) (lf 972865490375082016) (lf 103916399583387) (lf 103916399583387)) (lf 17047478490) (lf 3162439)) (node (node (lf 10404369013426501148690) (lf 1130500273559961622) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1613893) (lf 8560262115688654241824) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 3408255)) (node (node (lf 126456052375714) (lf 1130512369932877872) (lf 126456052375714) (lf 126456052375714)) (node (lf 1044953874296258696) (lf 972885277557784644) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2007253) (lf 136354743648356)) (node (node (lf 1369129474381430800) (lf 1044936277747367944) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 9003002018649834406036) (lf 3383707) (lf 9150611981338590085174))) (node (node (node (lf 3288473609) (lf 1130488177992351752) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 972881983049498686) (lf 69823216705591) (lf 69823216705591)) (lf 8634112179769926238370) (lf 3473749)) (node (node (lf 4228112411) (lf 1130514567479771162) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 828755801064947750) (lf 14295801989) (lf 14295801989)) (lf 1126029114627145898) (lf 105565330604086)) (node (node (lf 837765199746654370) (lf 1130531062570352702) (lf 837765199746654370) (lf 837765199746654370)) (lf 14832722061) (lf 16577781943) (lf 102266124582956)) (node (node (lf 12282388643) (lf 972852292208951304) (lf 12282388643) (lf 12282388643)) (lf 5973385289) (lf 3490073) (lf 8634058113476532584506))))) (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (node (lf 20669939748) (lf 675621317361451020) (lf 20669939748) (lf 20669939748)) (lf 14564360392) (lf 3326235)) (node (node (lf 9731940489) (lf 1130494775062216712) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117051) (lf 118757188632656) (lf 140200686117051) (lf 140200686117051)) (lf 59930162274341) (lf 3440987)) (node (node (lf 1318945) (lf 1130496975696117792) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 909828290939273254) (lf 56629748359235) (lf 56629748359235)) (lf 2089195) (lf 126456051843126)) (node (node (lf 1417261) (lf 138001997496390) (lf 1417261) (lf 1417261)) (lf 120959836651660) (lf 206716307046488) (lf 109962706092076))) (node (node (node (lf 4630585349) (lf 9372062987713613070400) (lf 4630585349) (lf 4630585349)) (node (lf 105015642841239) (lf 828752500785184780) (lf 105015642841239) (lf 105015642841239)) (lf 122610379350219) (lf 3178801)) (node (node (lf 12013723795) (lf 1130491476795719692) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028256) (lf 101165405175834) (lf 175926223028256) (lf 175926223028256)) (lf 57731273252903) (lf 3457387)) (node (node (lf 11476983971) (lf 137999715794980) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 1044939579503476798) (lf 57729796874311) (lf 57729796874311)) (lf 1007735) (lf 126456722931776)) (node (node (lf 103915728511117) (lf 972858892500008968) (lf 103915728511117) (lf 103915728511117)) (lf 1513254010252492816) (lf 2056411) (lf 9150638997438796218412))) (node (node (node (lf 9664798852) (lf 139652204838996) (lf 9664798852) (lf 9664798852)) (node (lf 136352328261814) (lf 972859992816943126) (lf 136352328261814) (lf 136352328261814)) (lf 1810645) (lf 3522875)) (node (node (lf 2214780937) (lf 134702926299198) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 7305793446681575456800) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 3187075)) (node (node (lf 125355869642884) (lf 1130507971483648042) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595147973) (lf 999917876880851032) (lf 128106595147973) (lf 128106595147973)) (lf 2023635) (lf 139652204838996)) (node (node (lf 12819243183) (lf 738665111048454152) (lf 12819243183) (lf 12819243183)) (lf 1531272257522516036) (lf 17114587327) (lf 9371846809433940754486))) (node (node (node (lf 647215) (lf 136354877866086) (lf 647215) (lf 647215)) (node (lf 9224227824150619963546) (lf 972867689398337572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6913040483) (lf 3162443)) (node (node (lf 119859250946194) (lf 1130525562327777302) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907571876035) (lf 7969786163542802956324) (lf 125907571876035) (lf 125907571876035)) (lf 1117020816129425608) (lf 105564659515436)) (node (node (lf 58827831894059) (lf 138001461477438) (lf 58827831894059) (lf 58827831894059)) (node (lf 1486237360290619458) (lf 972886377069412422) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 8121147447) (lf 139653681234026)) (node (node (lf 106114751766673) (lf 7453367386077380771848) (lf 106114751766673) (lf 106114751766673)) (lf 5973270551) (lf 3178765) (lf 7379562422871689527354)))) (node (node (node (node (lf 548899) (lf 9150639005135377612858) (lf 548899) (lf 548899)) (node (lf 1499191) (lf 747678911399510028) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3490077)) (node (node (lf 11879456905) (lf 138001058430984) (lf 11879456905) (lf 11879456905)) (node (lf 105015911309487) (lf 828752501456273430) (lf 105015911309487) (lf 105015911309487)) (lf 13134568224772871192612) (lf 3375461)) (node (node (lf 1319056) (lf 1130512368859136032) (lf 1319056) (lf 1319056)) (node (lf 127007486189767) (lf 1044936279760633894) (lf 127007486189767) (lf 127007486189767)) (lf 1892559) (lf 105565599039546)) (node (node (lf 24741897609229) (lf 1130525565817438282) (lf 24741897609229) (lf 24741897609229)) (lf 5436465223) (lf 136904835801273) (lf 8412670155297269645356))) (node (node (node (lf 10000343173) (lf 9150566955237920948296) (lf 10000343173) (lf 10000343173)) (node (lf 135802505322647) (lf 7969759128750899150860) (lf 135802505322647) (lf 135802505322647)) (lf 122610245001371) (lf 3326257)) (node (node (lf 10000416900) (lf 1130512367516958732) (lf 10000416900) (lf 10000416900)) (node (lf 106115691389089) (lf 828752502127362080) (lf 106115691389089) (lf 106115691389089)) (lf 16577798375) (lf 3391859)) (node (node (lf 15235113123) (lf 1130500274633703462) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 972885284000301124) (lf 57729259986953) (lf 57729259986953)) (lf 1007699) (lf 1638472)) (node (node (lf 846773498580123788) (lf 7231817306008113594376) (lf 846773498580123788) (lf 846773498580123788)) (lf 1728595) (lf 2056413) (lf 8043618185729653817398))) (node (node (node (lf 13422952585) (lf 9372062998708729348180) (lf 13422952585) (lf 13422952585)) (node (lf 11585104751532957909034) (lf 891797398547382298) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69825364451407) (lf 3350935)) (node (node (lf 153937533730838) (lf 16845537360) (lf 153937533730838) (lf 153937533730838)) (node (lf 14161584323) (lf 891800692518862880) (lf 14161584323) (lf 14161584323)) (lf 66527500738633) (lf 3416479)) (node (node (lf 1324114369164140578) (lf 1103492970789290026) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128107668906181) (lf 972881979022901310) (lf 128107668906181) (lf 128107668906181)) (lf 2056371) (lf 1867876)) (node (node (lf 1433771) (lf 7969786148149640167432) (lf 1433771) (lf 1433771)) (lf 119311307530437) (lf 3227907) (lf 9371927874227233570870))) (node (node (node (lf 1695919) (lf 139654620758136) (lf 1695919) (lf 1695919)) (node (lf 12685107373) (lf 972870987933220906) (lf 12685107373) (lf 12685107373)) (lf 15772459235) (lf 3211601)) (node (node (lf 156136825372684) (lf 1130494776270176282) (lf 156136825372684) (lf 156136825372684)) (node (lf 14295834821) (lf 8191237164420267802660) (lf 14295834821) (lf 14295834821)) (lf 13355992207901063921738) (lf 1409068)) (node (node (lf 96218878664867) (lf 134704671424600) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698504387) (lf 8560289158177139441734) (lf 14698504387) (lf 14698504387)) (lf 974951) (lf 100067101294636)) (node (node (lf 864788446912544912) (lf 8560172030501967134728) (lf 864788446912544912) (lf 864788446912544912)) (lf 5973385289) (lf 3162383) (lf 9150449853951027707962)))) (node (node (node (node (lf 1597573) (lf 119859653066816) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 855765302456598540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 52232909905995) (lf 3227943)) (node (node (lf 1812127763) (lf 1130514566271811592) (lf 1812127763) (lf 1812127763)) (node (lf 864796144299327662) (lf 882806692101259286) (lf 864796144299327662) (lf 864796144299327662)) (lf 125909316706469) (lf 3359079)) (node (node (lf 1335331) (lf 1103473179177041956) (lf 1335331) (lf 1335331)) (node (lf 126457663258823) (lf 101166881570864) (lf 126457663258823) (lf 126457663258823)) (lf 17114685671) (lf 1523770)) (node (node (lf 97318390292645) (lf 1130531064717836382) (lf 97318390292645) (lf 97318390292645)) (lf 6375989319) (lf 1121530463204868280) (lf 125355869110316))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 972878683977744396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9224362949183415074970) (lf 3473717)) (node (node (lf 14228299908) (lf 137999045263386) (lf 14228299908) (lf 14228299908)) (node (lf 106115288670369) (lf 828755800662294560) (lf 106115288670369) (lf 106115288670369)) (lf 15504007367) (lf 3252619)) (node (node (lf 6778298373) (lf 1103490771497566246) (lf 6778298373) (lf 6778298373)) (node (lf 57730333745221) (lf 108863999836230) (lf 57730333745221) (lf 57730333745221)) (lf 679987) (lf 136352864600136)) (node (node (lf 3288719403) (lf 7231844327605877866504) (lf 3288719403) (lf 3288719403)) (lf 14698586323) (lf 1810621) (lf 9150422830154240180278))) (node (node (node (lf 9731940485) (lf 136354072559706) (lf 9731940485) (lf 9731940485)) (node (lf 105016045559963) (lf 101165808386080) (lf 105016045559963) (lf 105016045559963)) (lf 12913288357382577569822) (lf 3522881)) (node (node (lf 6107389979) (lf 1130491477466808342) (lf 6107389979) (lf 6107389979)) (node (lf 15235342531) (lf 999887084515360800) (lf 15235342531) (lf 15235342531)) (lf 128108608659657) (lf 3539325)) (node (node (lf 127005875364007) (lf 1130531061228175402) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296258756) (lf 8560181070686570725444) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9224480056518695862450) (lf 2080894)) (node (node (lf 1450033) (lf 101164197216264) (lf 1450033) (lf 1450033)) (lf 121510599237781) (lf 3350935) (lf 139650191573046))) (node (node (node (lf 3288473613) (lf 1130480481410842632) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 12349243472) (lf 35738356244535) (lf 35738356244535)) (lf 15504007331) (lf 3375445)) (node (node (lf 4228128799) (lf 1130507970409906202) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 8560181053094384680996) (lf 117111478853765) (lf 117111478853765)) (lf 15772442827) (lf 136350985551916)) (node (node (lf 129205167038635) (lf 1130514569895690302) (lf 129205167038635) (lf 129205167038635)) (lf 1053962173398212802) (lf 16712130791) (lf 9371765739143089799212)) (node (node (lf 417811) (lf 8560181037701221892104) (lf 417811) (lf 417811)) (lf 729161) (lf 3293455) (lf 9371900854828492554298)))) (node (node (node (node (lf 106663500726404) (lf 128655746220096) (lf 106663500726404) (lf 106663500726404)) (node (lf 135802505339063) (lf 81373256351756) (lf 135802505339063) (lf 135802505339063)) (lf 104576584825608357357961290) (lf 3244331)) (node (node (lf 10403094675) (lf 1130531058946473992) (lf 10403094675) (lf 10403094675)) (node (lf 1144019321196298414) (lf 882787995705966614) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 9003056068993060733092) (lf 3309929)) (node (node (lf 11208532131) (lf 1103490771363348516) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 972874282441506864) (lf 48933166964805) (lf 48933166964805)) (lf 17114652879) (lf 139650460008506)) (node (node (lf 95119232770189) (lf 720657313366802440) (lf 95119232770189) (lf 95119232770189)) (lf 14966972615) (lf 1007707) (lf 139649520484396))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 8191327223218675843084) (lf 136902151184567) (lf 136902151184567)) (lf 761947) (lf 3359035)) (node (node (lf 450583) (lf 134701315686438) (lf 450583) (lf 450583)) (node (lf 869299194036617376) (lf 101165807829024) (lf 869299194036617376) (lf 869299194036617376)) (lf 16577781927) (lf 3449251)) (node (node (lf 125355869642914) (lf 1130525563401519142) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 111063023091786) (lf 48933703852041) (lf 48933703852041)) (lf 2007251) (lf 125358553464916)) (node (node (lf 4228243499) (lf 8191075019440519381000) (lf 4228243499) (lf 4228243499)) (lf 14698569875) (lf 1720444884832141374) (lf 105565330604086))) (node (node (node (lf 253969) (lf 128658162139236) (lf 253969) (lf 253969)) (node (lf 105015911276715) (lf 1044923084413141024) (lf 105015911276715) (lf 105015911276715)) (lf 139652943790286) (lf 3211591)) (node (node (lf 120409073868947) (lf 1130507970141470742) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 828753601907441700) (lf 55531042054213) (lf 55531042054213)) (lf 16712016101) (lf 3441023)) (node (node (lf 126456052433063) (lf 1130514568956166192) (lf 126456052433063) (lf 126456052433063)) (node (lf 1044953874296242312) (lf 999906875724660804) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023543) (lf 139653278580836)) (node (node (lf 1369129474381414416) (lf 7305766411889671651336) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 9002984002601856041108) (lf 3178761) (lf 9150620988537844842550))) (node (node (node (lf 5435957257) (lf 1130491476527284232) (lf 5435957257) (lf 5435957257)) (node (lf 69823216705583) (lf 107762072289348) (lf 69823216705583) (lf 69823216705583)) (lf 1876069) (lf 3490133)) (node (node (lf 6375596059) (lf 137999044706330) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 828759099599880230) (lf 15369543813) (lf 15369543813)) (lf 7315742821) (lf 109963377180726)) (node (node (lf 1053937981860438178) (lf 1130512371275055172) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14832672909) (lf 2039929) (lf 9150422824656682041388)) (node (node (lf 12282388627) (lf 999873890375827464) (lf 12282388627) (lf 12282388627)) (lf 8120901717) (lf 3195163) (lf 9371927876426256826426))))) (node (node (node (node (node (lf 548869) (lf 8634103149472806371386) (lf 548869) (lf 548869)) (node (lf 2523186) (lf 693635715870965772) (lf 2523186) (lf 2523186)) (lf 16644776148) (lf 3375389)) (node (node (lf 10805715085) (lf 1103475376321282056) (lf 10805715085) (lf 10805715085)) (node (lf 106115691372719) (lf 122055723565136) (lf 106115691372719) (lf 106115691372719)) (lf 13134568226422340206660) (lf 3318163)) (node (node (lf 4362346527) (lf 1130500274231050272) (lf 4362346527) (lf 4362346527)) (node (lf 6912811079) (lf 101166210482214) (lf 6912811079) (lf 6912811079)) (lf 1925327) (lf 128655075131446)) (node (node (lf 26941055131685) (lf 1130525565549002822) (lf 26941055131685) (lf 26941055131685)) (lf 14765555852) (lf 136905775456473) (lf 8633977040986658373676))) (node (node (node (lf 2483134469) (lf 116561655005256) (lf 2483134469) (lf 2483134469)) (node (lf 100617327796375) (lf 7969732107153134878732) (lf 100617327796375) (lf 100617327796375)) (lf 122610379350171) (lf 3211569)) (node (node (lf 14161207443) (lf 1130496974353940492) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 882790194729222170) (lf 175926222913568) (lf 175926222913568)) (lf 13208400238713586335814) (lf 3285391)) (node (node (lf 12013854883) (lf 1130525563267301412) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 891820490707484740) (lf 44535120453641) (lf 44535120453641)) (lf 974947) (lf 136352327729216)) (node (node (lf 103915460010125) (lf 1044916486538067976) (lf 103915460010125) (lf 103915460010125)) (lf 184723389923344) (lf 2056379) (lf 9371999926323713490988))) (node (node (node (lf 109960827576452) (lf 8486529211176512684116) (lf 109960827576452) (lf 109960827576452)) (node (lf 16644571321) (lf 1044917586855002134) (lf 16644571321) (lf 16644571321)) (lf 1826911) (lf 3244351)) (node (node (lf 5972959255) (lf 138001998053446) (lf 5972959255) (lf 5972959255)) (node (lf 5033746499) (lf 882793493264105504) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 3219847)) (node (node (lf 1368103) (lf 1130511270018580522) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1044953873154637912) (lf 110514274869385) (lf 110514274869385)) (lf 2023603) (lf 1785946)) (node (node (lf 1450159) (lf 7969732104954111623176) (lf 1450159) (lf 1450159)) (lf 1531274456545771588) (lf 1148555360443547838) (lf 116560447045686))) (node (node (node (lf 1216014783430770704) (lf 139653412798566) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9224218816401005428890) (lf 999889287162609700) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7181475939) (lf 3195211)) (node (node (lf 2214813709) (lf 1130531059885998102) (lf 2214813709) (lf 2214813709)) (node (lf 14295802051) (lf 855785095276511268) (lf 14295802051) (lf 14295802051)) (lf 1925227) (lf 109962706092076)) (node (node (lf 10994520702001000833058) (lf 138001998348358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1486246157188972619) (lf 999907975236288582) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8523800679) (lf 139654620758136)) (node (node (lf 12953460909) (lf 882780299124572168) (lf 12953460909) (lf 12953460909)) (lf 6375923735) (lf 3195149) (lf 7822284280641524072506)))) (node (node (node (node (lf 1161964990027153412) (lf 9372062984415078187066) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 34638307680295) (lf 765693309909024780) (lf 34638307680295) (lf 34638307680295)) (lf 52233044189259) (lf 3522845)) (node (node (lf 11879587985) (lf 1130507969201946632) (lf 11879587985) (lf 11879587985)) (node (lf 140200551866551) (lf 7969732112650693017622) (lf 140200551866551) (lf 140200551866551)) (lf 13134568226422339960868) (lf 3391845)) (node (node (lf 1573025) (lf 1130514567882424352) (lf 1573025) (lf 1573025)) (node (lf 113263121064130) (lf 828759099868315690) (lf 113263121064130) (lf 113263121064130)) (lf 1892527) (lf 109963645616186)) (node (node (lf 26941055082509) (lf 1130531063375659082) (lf 26941055082509) (lf 26941055082509)) (lf 6376005711) (lf 1121531563521933528) (lf 8486457131592242069548))) (node (node (node (lf 11074084997) (lf 9371927884122838220872) (lf 11074084997) (lf 11074084997)) (node (lf 135801968320663) (lf 828759097855049740) (lf 135801968320663) (lf 135801968320663)) (lf 9224371956933029675210) (lf 3375413)) (node (node (lf 14228299922) (lf 1130514566540247052) (lf 14228299922) (lf 14228299922)) (node (lf 106115691323553) (lf 7969732118148251156512) (lf 106115691323553) (lf 106115691323553)) (lf 15638257863) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 134702523793446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 999906881764573252) (lf 48933703852101) (lf 48933703852101)) (lf 1007667) (lf 125357748158536)) (node (node (lf 846771849111306380) (lf 693629114774667272) (lf 846771849111306380) (lf 846771849111306380)) (lf 696403) (lf 2056381) (lf 102266795671606))) (node (node (node (lf 109960827576452) (lf 125358956118106) (lf 109960827576452) (lf 109960827576452)) (node (lf 11585104751532957909018) (lf 84672328106010) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69825364451359) (lf 3375425)) (node (node (lf 1261056276323024904) (lf 134704671129688) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 15235326147) (lf 7969885240535582031904) (lf 15235326147) (lf 15235326147)) (lf 1621353597059760200) (lf 3441021)) (node (node (lf 1324114369164197927) (lf 1130514568553513002) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 119310502109321) (lf 891820483728162884) (lf 119310502109321) (lf 119310502109321)) (lf 1859795) (lf 1884262)) (node (node (lf 12819226791) (lf 882806691161735176) (lf 12819226791) (lf 12819226791)) (lf 119311307530389) (lf 3252619) (lf 125356540198966))) (node (node (node (lf 13825851536) (lf 9371981942711529554020) (lf 13825851536) (lf 13825851536)) (node (lf 12953559213) (lf 972874286468104240) (lf 12953559213) (lf 12953559213)) (lf 15369789635) (lf 3244369)) (node (node (lf 156136825421836) (lf 1130496975293464602) (lf 156136825421836) (lf 156136825421836)) (node (lf 15369576645) (lf 891802891542118436) (lf 15369576645) (lf 15369576645)) (lf 13355992207901063921706) (lf 125355869110316)) (node (node (lf 102816082665643) (lf 138003206307928) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772246211) (lf 1044946171204337738) (lf 15772246211) (lf 15772246211)) (lf 7986798647) (lf 8412535047308448284716)) (node (node (lf 1466419) (lf 891787498379329544) (lf 1466419) (lf 1466419)) (lf 8120901717) (lf 3211535) (lf 9371810782835944980538)))) (node (node (node (node (lf 1335443) (lf 9371927879724791709760) (lf 1335443) (lf 1335443)) (node (lf 101717107957927) (lf 882786900220870668) (lf 101717107957927) (lf 101717107957927)) (lf 52232909905947) (lf 3260711)) (node (node (lf 3422773267) (lf 137997836746760) (lf 3422773267) (lf 3422773267)) (node (lf 1144019871287689398) (lf 101165136740374) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 128108474179749) (lf 3408231)) (node (node (lf 2617548835) (lf 1130494776941264932) (lf 2617548835) (lf 2617548835)) (node (lf 126457663250626) (lf 972878686393663536) (lf 126457663250626) (lf 126457663250626)) (lf 15772475599) (lf 125356808634426)) (node (node (lf 103915728511147) (lf 666609719791681544) (lf 103915728511147) (lf 103915728511147)) (lf 13893198023) (lf 2056315) (lf 126455380754476))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 7969885229540465754124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9224371956382669815962) (lf 3506485)) (node (node (lf 1237015) (lf 137999447916576) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 828759099197227040) (lf 869299194305118384) (lf 869299194305118384)) (lf 15504007335) (lf 3375481)) (node (node (lf 125905692565667) (lf 1130512369261789222) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 972886383511928902) (lf 48933166948361) (lf 48933166948361)) (lf 13651140118577370775602) (lf 139651399532616)) (node (node (lf 3288719399) (lf 7305631303900850290696) (lf 3288719399) (lf 3288719399)) (lf 14295916739) (lf 137455329837244) (lf 7379562420672666271798))) (node (node (node (lf 11611021453) (lf 139652607492186) (lf 11611021453) (lf 11611021453)) (node (lf 103916399648939) (lf 891800697082265632) (lf 103916399648939) (lf 103916399648939)) (lf 140202699612367) (lf 3547567)) (node (node (lf 50029859659795) (lf 1130494776001740822) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161633475) (lf 1044923081460154400) (lf 14161633475) (lf 14161633475)) (lf 16712016103) (lf 3359103)) (node (node (lf 100067236438178) (lf 138001058758704) (lf 100067236438178) (lf 100067236438178)) (node (lf 972888033719779464) (lf 909834882237677636) (lf 972888033719779464) (lf 972888033719779464)) (lf 2040053) (lf 126459138850916)) (node (node (lf 11215908654132681342992) (lf 972878683709308936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119311307415701) (lf 3449251) (lf 8486529194683838267446))) (node (node (node (lf 5435957261) (lf 134700107628552) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956091) (lf 118759605043288) (lf 69823350956091) (lf 69823350956091)) (lf 15772442819) (lf 3391829)) (node (node (lf 6375612447) (lf 1130511268944838682) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 972867685371740196) (lf 125907571875973) (lf 125907571875973)) (lf 15772442795) (lf 139649520484396)) (node (node (lf 129205167055019) (lf 138001460625470) (lf 129205167055019) (lf 129205167055019)) (lf 14832722117) (lf 16712130743) (lf 7084387488397454164012)) (node (node (lf 3959873587) (lf 909801896888844296) (lf 3959873587) (lf 3959873587)) (lf 991321) (lf 3326223) (lf 119859250413626)))) (node (node (node (node (lf 1089541) (lf 136352327729216) (lf 1089541) (lf 1089541)) (node (lf 101717107859607) (lf 972858892768444428) (lf 101717107859607) (lf 101717107859607)) (lf 104576584816600607743361050) (lf 3309867)) (node (node (lf 12013707411) (lf 134700107661324) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 828753601236353050) (lf 1581121) (lf 1581121)) (lf 1099004218327990436) (lf 3359083)) (node (node (lf 11476967587) (lf 1130512369127571492) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 8191327243009885143088) (lf 57729259987013) (lf 57729259987013)) (lf 1144042963649282222) (lf 109964048269376)) (node (node (lf 103915460059277) (lf 101165002981384) (lf 103915460059277) (lf 103915460059277)) (lf 1695943) (lf 1007675) (lf 8486529189186280128556))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (node (lf 12886417590) (lf 720658413683736598) (lf 12886417590) (lf 12886417590)) (lf 761941) (lf 3391803)) (node (node (lf 12215050386) (lf 138000119005226) (lf 12215050386) (lf 12215050386)) (node (lf 869298094524989600) (lf 972878685319921696) (lf 869298094524989600) (lf 869298094524989600)) (lf 15503777959) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 1130531060959739942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 118759604551760) (lf 57729796874249) (lf 57729796874249)) (lf 2007219) (lf 126458065109076)) (node (node (lf 4228243495) (lf 8560009900915381501960) (lf 4228243495) (lf 4228243495)) (lf 981901281160872082) (lf 14093884496544902398014) (lf 8486367065097252634678))) (node (node (node (lf 647185) (lf 136354743648356) (lf 647185) (lf 647185)) (node (lf 105015911211163) (lf 101166076821540) (lf 105015911211163) (lf 105015911211163)) (lf 17047478478) (lf 3227975)) (node (node (lf 12483518610) (lf 1130512368188047382) (lf 12483518610) (lf 12483518610)) (node (lf 11953940559313576148996) (lf 828755800930730020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15638241481) (lf 3473791)) (node (node (lf 1035927981531652258) (lf 138000521101360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1044942872669454404) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 136354877866086)) (node (node (lf 106114751783085) (lf 855758701360300040) (lf 106114751783085) (lf 106114751783085)) (lf 9003002017000365523092) (lf 3227913) (lf 9371981917422762115126))) (node (node (node (lf 3288604689) (lf 1103472077786349576) (lf 3288604689) (lf 3288604689)) (node (lf 96111964126363120197550110) (lf 972885281584382020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 59930430971973) (lf 3539285)) (node (node (lf 4228112407) (lf 1130525562596212762) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 855785095410728998) (lf 125908377182341) (lf 125908377182341)) (lf 7315742765) (lf 116560447045686)) (node (node (lf 1053944579064430763) (lf 138001863278660) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14765605060) (lf 1693419988264484952) (lf 105564659515436)) (node (node (lf 12550824099) (lf 1044909887320621064) (lf 12550824099) (lf 12550824099)) (lf 8120901705) (lf 3244315) (lf 125356808634426))))) (node (node (node (node (node (lf 286739) (lf 9150620990736868098106) (lf 286739) (lf 286739)) (node (lf 20669939748) (lf 720657313635237900) (lf 20669939748) (lf 20669939748)) (lf 16644776136) (lf 3391773)) (node (node (lf 11879456909) (lf 1130496974085505032) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117047) (lf 127553281785936) (lf 140200686117047) (lf 140200686117047)) (lf 13134568226422340206628) (lf 3342687)) (node (node (lf 532513) (lf 138001058627616) (lf 532513) (lf 532513)) (node (lf 12027736546106405347394) (lf 972878685722574886) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1925295) (lf 136351656640566)) (node (node (lf 26941055131661) (lf 1130531063107223622) (lf 26941055131661) (lf 26941055131661)) (lf 1695823) (lf 136905775456441) (lf 9150485875051465343020))) (node (node (node (lf 4630814725) (lf 9371900862525073948744) (lf 4630814725) (lf 4630814725)) (node (lf 105015642742935) (lf 828753600296828940) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066955) (lf 3244337)) (node (node (lf 12013756563) (lf 1130500272888872972) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421857) (lf 8560172040397571784730) (lf 106115691421857) (lf 106115691421857)) (lf 13208400238713586335782) (lf 3482023)) (node (node (lf 15235080355) (lf 1103475378334548006) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 909834889216999492) (lf 57730333745223) (lf 57730333745223)) (lf 974931) (lf 139650862661696)) (node (node (lf 846773498580123812) (lf 828744803935240200) (lf 846773498580123812) (lf 846773498580123812)) (lf 1513254010252492816) (lf 893021) (lf 7379535399074901999670))) (node (node (node (lf 109960827576452) (lf 9150611997831264501844) (lf 109960827576452) (lf 109960827576452)) (node (lf 1531963) (lf 738675011216506906) (lf 1531963) (lf 1531963)) (lf 6376087631) (lf 3277119)) (node (node (lf 5972877321) (lf 138002266488906) (lf 5972877321) (lf 5972877321)) (node (lf 13356277955) (lf 8191237162221244547104) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 3375485)) (node (node (lf 1324087980348203042) (lf 1103490771766001706) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 119310502125705) (lf 891817185193279550) (lf 119310502125705) (lf 119310502125705)) (lf 2056419) (lf 128657491050586)) (node (node (lf 11745452199) (lf 8191093033839028895752) (lf 11745452199) (lf 11745452199)) (lf 1531274456747122756) (lf 3162371) (lf 8412670160794827784246))) (node (node (node (lf 1433745) (lf 136355146301546) (lf 1433745) (lf 1433745)) (node (lf 9224227823600260169882) (lf 1044925283436396580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7181492323) (lf 3342667)) (node (node (lf 6241394715) (lf 1130491477735243802) (lf 6241394715) (lf 6241394715)) (node (lf 15369543875) (lf 891813892295540772) (lf 15369543875) (lf 15369543875)) (lf 59930564976683) (lf 116559775957036)) (node (node (lf 10994736874783114616866) (lf 138002266783818) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12175328519692063694914) (lf 1044943972181082182) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1040503) (lf 7379517379178834346028)) (node (node (lf 11879686289) (lf 7969876220142187741192) (lf 11879686289) (lf 11879686289)) (lf 12618104422856315781190) (lf 3244301) (lf 8043645209526441345082)))) (node (node (node (node (lf 1204357) (lf 9371846814931498893376) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 792714907673296908) (lf 34638307581975) (lf 34638307581975)) (lf 52233044189211) (lf 3162407)) (node (node (lf 792721505079361672) (lf 1130511267736879112) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 140200551866543) (lf 8191093041535610290198) (lf 140200551866543) (lf 140200551866543)) (lf 128108474425541) (lf 3424613)) (node (node (lf 12886220944) (lf 137999447359520) (lf 12886220944) (lf 12886220944)) (node (lf 1035941177416278210) (lf 7969786166841337839658) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2089167) (lf 116560715481146)) (node (node (lf 11068532859376786292772) (lf 138003608223824) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 5302214727) (lf 1121531563521933496) (lf 9150539918246993887276))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 7969786150348663422988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956933029675162) (lf 3391797)) (node (node (lf 116558232961156) (lf 137998105182220) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171377) (lf 8191093047033168429088) (lf 106115557171377) (lf 106115557171377)) (lf 15638257831) (lf 3506547)) (node (node (lf 1351717) (lf 138001058676774) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1044942878038360132) (lf 57729796874309) (lf 57729796874309)) (lf 811091) (lf 126457259802696)) (node (node (lf 846773498580074636) (lf 8559982879317617229832) (lf 846773498580074636) (lf 846773498580074636)) (lf 6107603027) (lf 2007261) (lf 8412553067204515938358))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 972862191840198682) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8523604047) (lf 3408193)) (node (node (lf 1269787) (lf 134705073782878) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 8560181050895361425440) (lf 13624729795) (lf 13624729795)) (lf 15638257893) (lf 3473789)) (node (node (lf 10847144912193109418018) (lf 138000118448170) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595131529) (lf 7969885260326791331908) (lf 128106595131529) (lf 128106595131529)) (lf 1859763) (lf 1917034)) (node (node (lf 1433767) (lf 891813890416492552) (lf 1433767) (lf 1433767)) (lf 117112149942421) (lf 3293443) (lf 126456051843126))) (node (node (node (lf 1187857) (lf 9150639028225121796196) (lf 1187857) (lf 1187857)) (node (lf 105565801365676) (lf 107764488765508) (lf 105565801365676) (lf 105565801365676)) (lf 15369789603) (lf 3293521)) (node (node (lf 2214846491) (lf 1130500273828397082) (lf 2214846491) (lf 2214846491)) (node (lf 13490495621) (lf 7969885242734605287460) (lf 13490495621) (lf 13490495621)) (lf 109412288167125515646877738) (lf 126455380754476)) (node (node (lf 102815948431523) (lf 138003608961118) (lf 102815948431523) (lf 102815948431523)) (node (lf 15772377291) (lf 1044953867785797712) (lf 15772377291) (lf 15772377291)) (lf 974903) (lf 8633895976193365557292)) (node (node (lf 450611) (lf 7969885227341442498568) (lf 450611) (lf 450611)) (lf 729173) (lf 3244303) (lf 109963645616186)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (node (lf 105015777091751) (lf 891794099475628044) (lf 105015777091751) (lf 105015777091751)) (lf 52232909840411) (lf 3309863)) (node (node (lf 5570256915) (lf 1130522262853320712) (lf 5570256915) (lf 5570256915)) (node (lf 1144019871287689390) (lf 972878684648833046) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1099005867797004484) (lf 3424615)) (node (node (lf 2885984291) (lf 1103478676735262756) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7969885249331675054128) (lf 1646665) (lf 1646665)) (lf 17114685647) (lf 128655343566906)) (node (node (lf 97318390292621) (lf 7969624018563054534664) (lf 97318390292621) (lf 97318390292621)) (lf 14966972619) (lf 1040507) (lf 128654404042796))) (node (node (node (lf 11074183301) (lf 9150639012831959007304) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651826838) (lf 8560181039900245147660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810525) (lf 3522869)) (node (node (lf 3691241495) (lf 134701181468708) (lf 3691241495) (lf 3691241495)) (node (lf 869299194305118368) (lf 882806692772347936) (lf 869299194305118368) (lf 869299194305118368)) (lf 127008828350631) (lf 3408249)) (node (node (lf 125905692565637) (lf 1130514568285077542) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 999907981276201030) (lf 57729259970569) (lf 57729259970569)) (lf 2023669) (lf 119860995244116)) (node (node (lf 4228259887) (lf 720650712538939400) (lf 4228259887) (lf 4228259887)) (lf 14295916691) (lf 2089087) (lf 7822284278442500816950))) (node (node (node (lf 11610988677) (lf 9371999951612480929882) (lf 11610988677) (lf 11610988677)) (node (lf 103916399648923) (lf 87970862989344) (lf 103916399648923) (lf 103916399648923)) (lf 14967062734) (lf 3195205)) (node (node (lf 50031738740763) (lf 1130496975025029142) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 8191327234213792120864) (lf 15235375299) (lf 15235375299)) (lf 15638257865) (lf 3383707)) (node (node (lf 126455515504802) (lf 1130507971886301232) (lf 126455515504802) (lf 126455515504802)) (node (lf 1044945627757707400) (lf 8560199085085080240196) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007269) (lf 128658162139236)) (node (node (lf 1369121227842879504) (lf 999900281473581064) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9003002018649834406084) (lf 3514795) (lf 8634103147273783115830))) (node (node (node (lf 2214731785) (lf 1130485978969063432) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 127555698065512) (lf 69823350956087) (lf 69823350956087)) (lf 15772442787) (lf 3424597)) (node (node (lf 2080595991) (lf 1130512368456482842) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 8191327236412815376420) (lf 15369674949) (lf 15369674949)) (lf 15772246187) (lf 102266795671606)) (node (node (lf 129205167022243) (lf 1130525565012131902) (lf 129205167022243) (lf 129205167022243)) (lf 13624713357) (lf 17114783927) (lf 8043618180232095678508)) (node (node (lf 12550856883) (lf 8560199052099731406856) (lf 12550856883) (lf 12550856883)) (lf 66526426865737) (lf 3408153) (lf 8486484160886587736122)))) (node (node (node (node (lf 872488965) (lf 139650862661696) (lf 872488965) (lf 872488965)) (node (lf 135802102669479) (lf 999880490532716556) (lf 135802102669479) (lf 135802102669479)) (lf 104576584825607806998102042) (lf 3375405)) (node (node (lf 14161191059) (lf 137998642544652) (lf 14161191059) (lf 14161191059)) (node (lf 35738356162593) (lf 882806692369694746) (lf 35738356162593) (lf 35738356162593)) (lf 1099005867796758692) (lf 3391851)) (node (node (lf 12013838499) (lf 1130514568150859812) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 891817192172601406) (lf 40136939708425) (lf 40136939708425)) (lf 1908913) (lf 1572928)) (node (node (lf 103915728511141) (lf 891794099207192584) (lf 103915728511141) (lf 103915728511141)) (lf 1827023) (lf 2089211) (lf 9150611975841031946284))) (node (node (node (lf 4899020805) (lf 128657088397396) (lf 4899020805) (lf 4899020805)) (node (lf 136352328261814) (lf 101165137297430) (lf 136352328261814) (lf 136352328261814)) (lf 14832853205) (lf 3440955)) (node (node (lf 1237138) (lf 134701986775088) (lf 1237138) (lf 1237138)) (node (lf 1597507) (lf 999900283084193824) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 3506553)) (node (node (lf 125355399856260) (lf 1130500274902138922) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 122058139484240) (lf 57730333745161) (lf 57730333745161)) (lf 2056439) (lf 128657088397396)) (node (node (lf 11879702699) (lf 828752500516749320) (lf 11879702699) (lf 11879702699)) (lf 12544200349672429731908) (lf 17114783967) (lf 9150449851752004452406))) (node (node (node (lf 385055) (lf 139653278580836) (lf 385055) (lf 385055)) (node (lf 9224227824150620029098) (lf 891802896105521188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139652943790286) (lf 3293511)) (node (node (lf 14631002258) (lf 1130514567211335702) (lf 14631002258) (lf 14631002258)) (node (lf 13490495683) (lf 7969759141945038684196) (lf 13490495683) (lf 13490495683)) (lf 136904835899593) (lf 100067101294636)) (node (node (lf 1400875) (lf 1130525564072607792) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 8560262135479863541828) (lf 58829979639883) (lf 58829979639883)) (lf 8121147495) (lf 139653412798566)) (node (node (lf 11879702701) (lf 7969849198544423469064) (lf 11879702701) (lf 11879702701)) (lf 9003002018649834291348) (lf 3293449) (lf 9150639002936354357302))) (node (node (node (lf 5436088337) (lf 1130493675550572552) (lf 5436088337) (lf 5436088337)) (node (lf 96114251522628260181950494) (lf 108861583917126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 59930430971941) (lf 3359063)) (node (node (lf 6375596055) (lf 1130494776672829472) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 882806693175001126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693613) (lf 1490998)) (node (node (lf 1053944578930204834) (lf 1130525565414785092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13557596300) (lf 206716307161192) (lf 8412580083304722071596)) (node (node (lf 12550824083) (lf 8560262102494514708488) (lf 12550824083) (lf 12550824083)) (lf 136903762026697) (lf 3277083) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p23503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x322e0f8820498f30aa44784c61984a09dc0ec4c5383e2080a60bc1f504f209325ffc08518392e3636b86d517fd18ee0f8824d0c761b5c35a857e9283022460b444d805a314a225cb8d10f10d7e0a1853f0a96167c0e885a505360d7c4a08235185630f414b829d0b46168437a86e10dd2113428e806d094201bc63c845b0896034c47e444d870e0e641cf844d184202044c78989082e23ea226c0d7089a23f24a0c5a503a2167c14d835f028616841138c8b0a3a055c1c3839f002a3034630859f0b4a0a5c14e894112d206cc0408c209917074c640c4af0a4130f60d981b5125123fe1cf845a916b25441f289488433167c2d2821905350d7e0e9835f03a230f42cf85a5116a303414d8c2b001e085c62988d511fe030c44148b58b461ba42d288b50dc1174e04185d2916b034c2cf85a511d6085c14d48b3916a227c07288b286bf0d7c64581d1187a074c629802b192e01f40a18bb91179314e2cf85a100860124034851d09ae14821afc35f185e050c0e88c3d191a322c5dc8c5298d7167c2d08c6b0a39314e44389030186235a5dcc1d1036a167c2d0811918a60e1c28e84a1177231da1afc01703a230f46468c8b036a05140a185a30b3e16842d28297053a1ba43788c21070e0d7c28e8373094232044a64c8b83a230f42d1859f0b4a0a6c10c80e111a52fb60f88bec91a7322c46880ef11a531060328c410c312f0e0168bc29943168c2d0894d177e252264fc1c90b4a16840be81810306044c6294c9d80ca326e6318c2499331acc3094c97805622d264ac2190181324e35985dc9923168c2d08893177e22425f6c20317da0932647c6d70c75323603e807910f52fee5fd857e991703c407b88e6991316942cf854b0a7e30f411a829a8bcb1b142f24c1f983e075a5c4c20b1849176629a85a917121aa22dec5d90b79321e2ec8bfe990b1b1430c4c6398c6184a641c39b18e9320649b889318ee01e45dc4c5d8bd61b0c2f1460f80e606340eb45d3805201622e8c66100ca174c2fa45c98c1e185c2e485d10bb6197c62e4c7f8bde01922e6c0650bd617bc2e485cd0bb6197462ecc5d008131f603283070bde31ee359865c98f330ac2d2859f052e0a6c14e820b03b2188c2e485eb0c1e01940a680d711d531de08c814898eb168c2cf845e98e700540c04c718b4a16840a38c25022624fc0e4818098df2efc4c24c6d91ee2efc47c4c6b870e3082634c5e50d8a1892633c02b0085229e07288a698cb03944814c638d6617ba314c5d10c51318662f88fd01fe234262fc0f701f6238a62ec005060d316e0408079112931660e6821702a917fe35285fe98af16942cf82a9042e0a5262ac20b053a0752629c1b50b4a167c0328c210bde0a742e682950c26082c0a34c35986a183a0eac1d5176e051a628c6c30c1d313e36285fa989b16b42d285a1035606bc0e48c48989706bc624c11d0301311e1cb845e8cb31b0c32c4c45871603ec621c06517f217aa620c6c50bd930fe2d2859f03860ab414b4c178b5a16942cf8c16987b16942cf82ab052d30ee0418042987300cc02c4c37813202f261ac6c30bb5050e2d285a1028530ce2e88616986300a4021469f8d961a7a617c219017930b630b80650ba217ca615c5a50b46308a0a1c1c902f904ee09d8011028530a62d285a301c1309e1a68048984b04640a34c238142038a610c1d5183f019431186c30bd5307601880589837019c14d4c198236055260bc06701160af414b4c15858e0c42609c013003204e2608c5bb0bb31b542ec8c0f8d8e16a2606c5a50b46038a5c1c55d1705302e2ac82eb08860f5a5f6cbed0c75302609281270aa5301e2aa83ff09b21632602c3c1180719ec2c085d78bae1afa600c0d301d12ffe2ae863097fb08145fdc6b70c5f1b2c3174bf98b922fde33483a297eb0a5c035845c97e715d42aa823b0b212fa62aa8be897e3048400d46398dae18e2318c5970b79175631882a30baa19425f7c6d517db1b5c3164ba9840a16a45d4863097d711042da46ad8d5a14d233bc6bb0ced17e62eb85f88d031b5c3404be989aa16325f3c55509c2163233fc6d70cfd2f962d2826104c607f40bd4be397ba154a5f0c60917bf1aec31841e183d207840364bdd802a005c23c4bdb82562f660e5817a97af07240bc4bd5838e05ea5e9c44305ee0df25e8c44106de0df224bc557092d2f3e1d683be979b047c08e8bb4979709845da811d039205ea5e4c11d033205e25e3c28304c12f16045804297870d440244bc1813a02aa5dfc395059e0dca5dec09901552eee5dd89f9064627ba5ddcbad13fa0c9c4f64bb983ae2ede30786c30c4509962d2826b04c92ed62d28264976701a422b4bb18b3e09b42da4baf80d2042a5d6c339064227ca5d5c5a90d1e2ea635d86cc8243047c0908552974f0e541864ba5872e0dca5d1c58b08112e8629081c5173f0e7c0364b9d813e0ef25cdc38907492e66044810a972f0224021404581120d3402245938aaa164a5cac5550ae216425c9c08b008d2e461a78046971f19643618668971b224c20b8898971716a415086c90d96193a5c4c6d70d8d2e1e0e5817c970b15fc24386b70d1b1b2c3464b73897a2dca5c1c57f0b762e0635a8b7f8dae1b525bec0a901bd2dee2b1858096f30ed41db801a96ef1604294820296eb16740fa827304952dce09181c702b9) (q (ReplayFast.packedGroup 6 0x73c0e881cb12be24ec4bb8951023203e403285ed0bde1b1435986190c26307c0b48c25031213a467a40d1881e262c4c7838900f6167c2d280d501a225442e3805f01f2317c077897712220a6c14b8c3f0416089c14e895f102a24ea2e3c59f0b421474250840f13160e2403d85a50fde25dc14d85c7115a2614673893b037233f2456c389058a10523f7c59f0b421474250838900f606ec03285ed0bde1b1435985fb0c3219743098361082a26146738c7712751056192830681a31684207898f00f6169465d817d1276060c03681e712be06d40688c1e81ab103c4c5898f073a26141628325082a25dc06a89510fde327462f4815976e30923f7c5a50b3e0a5c192840f131601ec3f781b312be0aa44b747ef8712310a2e3c98b071201ec32e86b30bde01940d981b912be24ec61f82271222030c68740d58b3e169414d820b131e01ec2d08cbb030224ec089811d124a008402085db0d86171c00680d510291056207839d130a0c941c4807b01f210544828950882b16842d28cbb030224ec08e81bd1a322492207c7ef03a206c42078d09188a25d2207c7ef039e07140d8806b081e105420b80fb01a6168c2d088ad12162efc1b982c9121e25744c1897d00f20e4c011831f123b345c032490f81f601ec1c68c4500ca25ec2f5833117f1242e2ca898912b624dc03d838d0232019461685eb0bda17bc36186c50d66188c30c861303ae05a40a384fd08ce33d2456c7ef0396105c07d8d1a8fdf242c06985ab0b46167c2d088ad121e14746448bbf06e6006400982c900da0e1402a80870a42133c26b813d123a1fbc192831f12f91fbe2d287ee9913167c2d0890f0a3a242c20b85a512e634a414b8d0f03c214842578c8901862432487c90b082e0e741cc89811a520f9468748ad882e03ec2cf85a10b4a22b428e890f1a4e253c4a18ca1052e07846228521127e12bc61e490f8b3e16842d289731312253414b807b071a32ec0be893703ca327c4ad48ad870e0e644b98989129a01ec65d8937193e256c6688c3f115a03944864775830e1dd2485c27101f6034c2d585a30b3e168468e815f0376338c5df839906e601b428e801900260b240378385010a01540438521099e04f44878983121625641c68cfe921f03ec1c98c45121e33fc4ae4ce3882e03ec2cf85a1131201ec1c680650bd617bc36186b30cd2184c671851d094234bc4c08ce718ee24da697c38d00f634b619283a699c7105c4c4807b01f60e3403285ef0d6619742f686c50c3201a41ce8981064a338c696816499c7044c0058119060e338c49b4d2d8b56060c6918d2b80b200d41be4d238b560e0268ec41701f6348c6938d1b9942347468d4d238b4216944c4894d071a32ec0c0891f0226348a48ecd09123a25640c2835e993b08644b74815931e0e2440a89510372327240ac98f07120d742d58c9f102a257a694c97303a208644b34d278b4a16840e581810032168c692c39906e5348e2cf85a11302262449b839d00f60e340de8cf29a4312846164d1d8726105c2d585a30b42247c1cc837300320b241c28d1d010a311403681cb129d247e2d085a5129a262465d81cb00f6247a68dc393082e16ac2d185a10b4a346c1cc837300320b241c28d1d188a253c68fc1cb0301311603d8325188934762d085a5036206dc0368181010e24fa68dc5a10b4a24344a6898900ee32ec0e5891f83020c9449b811d037a247c68cc0650042345e2f78d1599260102689ccbb129d23766738982812723744a489710126344612480d88beb17d40324d0f91c6105c46f4d0d9a1a06ec67389709a1b32ec67389489a17339c4c2838d130534262d185a112e225dc5df841712e5341e0ad81eb04160a7413e4d0587ca237a482c1bb1885229e453890499cf167c2d08ce686c306ec1248009001603641b081688b9b0cac2e64d038bd601923bac29f04921dd2680cce9036e250a67fc065183e17ac361862319ca250c0c2891899fb04646164c6d8b4616841c8839318d933ee1c8898899f3147c4c8496192c212b44ac4cf78a3e25e2637cc6f131533d6108820d0bb130b6616814899c333840324c39976e0532454c185115230e448c4bb7976e0762679c0650bde1acc3098ceb029133c636586ab8d5614d240accd107011bde13a86f68f97168c2cf85a50f9609cc13b87fa8f73168c2cf85a50f72205413c87e699df079415c4ced849209f2675c4a10a3933a60dd81b312ad339e25e851c99cb0a7c0ec4ce38942055a631cc6302991f2e2d1859f0b4a1f2c13a87aa99c317c466fc6a50c8d337603285eb0d86188c0ec4cdb8b3e16940e1829a8c3b1a1430e4cd9838a147266bc099017d335609d813f19a704740d546618c961982668c5a10b4a065c0be46018d0a180262ecc5d00c9333e08e8138999b17b40324ccb927e09244ab4cc9810e07aa62cc11b18b1331e2bd8240998b324c2f34cc384920592660c59f0b4a070c14b4cbf8b5a16842d28cbd835e06b40df8180997716842d28cac99731b2c31e4cb780562f1265ac6710c9617a2659c0370155068604381a103d532c604381a1187132be35c8650995b048c0e381808b9f1a142e74cab83820552654c57f194f16a435b86cb0d91175e2eb867a994b070460c4ca38aba15fa35cc6bb0d7117ce2f98064992f16843a74c8d985623c233ac6cb0ce9) (ReplayFast.packedGroup 6 0x6cc45e48d9800a22f44b789151a0922f64af83e511b1177618088b511ad08661928005117a0e640b18cbb000a03444a1893f129a06dc46e416380d600142cf85a5073e058c02f80fb1a3a24ec4af829705360a741058219102a254210cc06b0b4216940c0817d0226060c0ea4163873e01ac002859f0b4a058c14d820b043224ec4af81b500ca326c4c14219800a17740af8219187a247e0dc892a843317742cf806b0b4a058c14d820b052e0a741cc800500ca17bc3598613043224546128936922b01942f786b30cba17b4362866501a20b144568367094231ac0b08d36843301ac4aa83e5043223622eec5a500d6167c0b18297053a0c9400285a1123e06040be8015023a060c4c18c57036a245401080410bba1acc31381da98af00141f280bf11b1260e2d0806b0b4a167c14b829d123e05f40c180650bde1acc3098c210b3e01ac2d2829b041631c4495491f927e24a40da8cdc91a709243884163873201ac19280050b421694469816303020474472893112ae24640da8d1891cb0014068897f123e237603282c50829234e1928005117b33a4621416380d2001449f8943036e01942f586c30bb6188c02081d7003e060c4528c1d1179001600281c102c60e1c4b388dd12ce0e1c1c985a30b3e116c4c74163800a07040b188e501f233fc46948e591ca058c00281c111ba242e1ce898291cb058c002890b02c600140e08cbb11ca167c2d0851d0a3e253c25089751a2e26440dd832b18f9261e1cf898e91cb058c0028cbb01a20e644c48975129e0b140dd8065082b23942f64163800a07042d1859f02c6105407c88d3187e259622f8d1c882b1054002859f0382169414b816303c110560b180050382105468680650bd61b0c3348163130e00120b1c0051a66315c0b188df873a25920b1cd33000a315c1cf896f1a6600142cf81c10b4a0a6c1138c3f04e2234c65d80d10b4616842e688df00ca34dc0b188509a6f168c2d287f491bf0e6469980050b3e07042d2829b044e30fc69b890d0186237a69bc5ed0d8a19940688d35858a0d8a699c005197603441cf8399073a347420a8971129226040dd8d3180ca17b436285fb0c3219946974d1d81f203ec4bb4cf987ca236a2e6c3e511ad10560028cbb01a21734032827b8b46167c2d085a50fea2154428816304f6250a004c5ef0d6619742f686c50bf622b420a800912e50016002838712ce32246418cf892cf0e1c1c58c7518dd00164b380050b4a070c2cf81e1052d33ee2cf81c30b4a0a5c1548c3f120d259e2cf80050386169414b82a912ce25a2631cc6300c9259e0028c3f073e33ec1ce85a50386167c14b82a912ce259267dc0fb01de24424b3c0050b4a070c2cf82970552259c4974cd1837230924b3c005073216940e1859f052e0aa43f781b919f6259c1628cd1115933ee2d085a50946147c0f2817d12a533460688d1c800b00144ba80050b46167c668838708be33e61c385a30b4232245df8cfb131d334607c800519f207146948939129e06f408c8cd09a5f0d841b14cf981f200141cc839d131224e44c182c5037a01942f786b30cba34bc183832b19f134be2518cf891571b143324005800a168c2cf88ab08bd23560df806c91570e7c002c8d5000a31bc4558977126203ec0e2851f1a5225e44a1833d0372310a637c5a30b420e341c48c6e915700144554905811a01b2455c0f90b46167c2d08c89038a14745df851f094234a4455890501f203440de80650bda1b143328c43067a0d8c4c6493d80ca17ac36185db0082000c61648ab81f222ac482c93d067a24144944d298b4216940be8cf783ce01b2455c00b01f206f4616400591aa00141ce89708bc732c41c0400591aa034407c838700d616842d28399073a260449a81bd00ca17ac2f686c30d8a178c2fd86190cca0d8c00283611292243c0be88ab0306014246ac30119122354498838b01a20e644b982c51a3a22b42518cf69a3b196c472c6c50cca0d8a46ac39901f20e2c2d588d500ca06ec0de8929121e0e0246ac399071603442f685ef0d8a1acc2fd865d0012105428f8d1b11ca128c49d83e511a923964c983e511c9346e05f8c3981f201ac2d085a5002a024404c818101b2092445e400981f2034400482c501b2092448f49618b3e16842d281d1052e0a6c28e829d0416148425084c3095a258461c89349a2f0afc1628cf51311234e067859f0b4a03bc46989091a13089c14d4cff987e25d267ac5a30b420dca679c1c100d9339e457890f129d32262a3853f0b3e16846444c9d839e3272671c1cf19cd31962a3853f0b3e16840e2851d190631924c3c1c111ba339c28f83a7067a261a668c59f0b4233ca64ecc810a3932260e2851d18cb147c2604c458716253a5fccc651149034649280d0971f2e3c4c08bb78712260a5c7c38f071626224bfc1b7037a24aa4bec59f0b42072c28e84ad0a4125ee2d085a5126a25240e5818102260522492c5a30b3e23fa487c1bf19a1242e62b89688fdf01942e6c5eb0d8619a4696440f803e01420c4c59f0b4a200a068c5a30b42103c0688bbf07320dcc4c282bf059225fc011831f0312263a2e3cc930c35062603d838b031206c40e8897701f224720c4c38b00f6167c2d0851d09420e8c5c7841481ab01e41c785cc81a3103c4c584110832034c2ca898f00f60e2406881b1038a))) (q (ReplayFast.packedGroup 6 0x23bc3d58143039206040c182970536044c62a47ab8002038c02d805f012a167c2d287ab11d913a61cf8c8881c730a404a8711185213a4206800111d623bc0da80e289d330a404a84e90e23167c2d281cd0536085c00088f089d31fdc27446ab9982336c154823489d313a461485a5012a167c0d88297000223ac0da8c7911dd13a6614840d000223bc47c88eb09d20e2447d44e9800202542cf85a500ca327c2f788ed0d6607443098b890535103604a80010a9614fc2cf85a503860a5c14d82a9191a08d206ac39f001103461c3838f19c625c204ac00101a2025406a840d08270e64004440d8b460354000859f081a311c03b440d812a03544bf80e38b42168c5df8001073233d400b82c9181a23d447788f700460c7c03c80410bb61b0c2f58065071623ea06ac00101aa038c388809501aa038c614897f0002168c2cf88f911d6117c00088f712fa23b408c8c9709ce13a447780790b4616542cf85a500ee23f46368c2d00ca1aac2f786b30c26307c61281610ada08343fd8413081a1762071cc2901aa000447c8095000223bc2d1859f08be00041c781b700f201dc03285eb0d8619a469688fa81ab02542d185a5073a1fe4071809b118a02542d2806b0b42168c3fc80e3002a06043e5809b00020e7c03b87ef02ae128425780d48f9733a4680893e81ab1f2c4c8898901aa25723f7c5a50b4602543fc80e30136232c1c3809512fe00041cf80770fee1fba3fcc001073e01dc3fb839d070e23bc47d88f7036e1fba3e5c07b070e00144634163837a24a204ac001012a034661488f2812b00043e587f702c6000406880950e23338c38840958b42168c3fb816319122efc068851f012a06ec0008c6500ee31bc03285eb0d8619a43fc898d067a310a3fcc7f7173503463fb8163012a06ec000838b064a31d406847f7800201ec3e5cc2911f5058e04a81bb00020e7c03b839d02c60004388c5a30b4a23dc071809b118902560008095197630a447642198cb2176a04ac219038a00042cf85a1012a322428e8301095a34a4650894f1252254c1c481bd067a320c068c0771885025610c81c500020e7c1ce80d1012a01dc0de8162843301c403d8ce682c70e1c00087ef11f6261c61583e511c1025600085a30b42169447b80951291034600085a30b4216944758929012b31cc071407781fa04044718c2b11f900162e888ac8003000403c807b12ba0014000807719f50016000807b00e201e406885a30b4a25744ba88d319cd00060028001012a08640b185a1070e018406885a30b4a2574004893917721c440b0874682c7058c4ae45dd853e1f9a10cc2190bb91ee63e587b88bbb025400281d5188a32841c8892512a107561c38d2712fa2e3a0b1c94f0392075204ac095000200142cf85a503a20a6c0b18939044e0024470890b07ca261a0b1c1630bba06cc2cf80950b4a1eae0e8829b04160a5c14e88148bbb02540e88163000207562cf85a50536082c14b829d0b42253c65d8143030224e40c18113036a075204ac0010bba058c00280951976340403285ed0d8a18642fd8d1312ea000400280d10492036400381650306061c0c288cb115e248c004803700d20162355c0650bde1acc30985eb0d86188c63045dd81f225d204ac0950433000406885a30b4a234c4ba409582c600042d085a51272253c4ba81bd039606040be80f90226060c04a4163800200144ae400192ce000204bc249041e1eaa04ac0650bde1acc30980d11842051c10587ca80030004002859f0b4a02540e8829b012e002410b88de812f001404b816312c230f40da897d1269058e2cf85a503a20a6c105839f073a24d44c281b501f6327c0328c9b1291025e4ac839d12fa338c4b0891f127d0256000800501a2058c04a8cbb001234041cf8399073a34744c089711a62252204ac00102c6168c2cf821912ca00040b18219000a167c2d0809512e224c44be81b512860464690851d00ce307c0c18187115102560008163000a03442d185950b3e16842d281b700ca17b436285fb0a42130c2ee82490ff21fec06c8007012e025435587f708ce15942528cf10d291aae2568d211269177600285210002058c0db80650bde1acc30982190d5625242ee84ad062e0cc418782c712891aae2cf85a1039625f428e84a112f5086606885a10b4a01ac1cf839d1a3a24d44b881bd00ca17ac2f786c30d66188c3098c1f03b2060c3e5817d041630944a44163800a03442d185950b3e16842d2895712b203e45df839d12fa256c671893f199624ac4bf81190ff21fec690806509d21fdc2f685210aca1b1426184a50bf61a5406c86cb012e0254355400182c60c9400280d10b4616542cf85a1000209c40e8851d0a42135c26a84c3105a2e0c4154001800a058c00485a30b3e259400040098b3e168464e4001864a00140048ce900ca17ac2f685ef0d861b1435985db0bf6184c00082491262309410580bb0182236a000c0d101b200040204009800a0864004897f036a24c2004c21902c60c942cf85a100ca177469381cb19d600222eec0650bde1acc30985ed0d8a17ec2f586c30c46176c068892912860104000800301b2051c13981d8843300144ab893f1a4e23920b1c16300d6167c2d2839f043234746848c5e84330e641cf8163197601ac002859f0b4a086414b829b053a085c11385dd11b2) (q (ReplayFast.packedGroup 6 0x185a032c0070a9614fc0328c2b0d550196032800702c630fc04587e6812f192c33340658012169400381c30b3e0aa414b405b801a173c30b40079852001a004c0011115001e02d800711f2075447b838f0012025c47788f311e2000443c8089197623b40dd87fb008623a4007801d0052061403288a111a201cc07e8076812f23cc47388ef053e16b415c81cf000221e422688ef197623b42d688e9034e06143714009800e000443c808b012d001e0048007000220ac4464065843a02f2004c009000e016c03280111976348c04285ad00ca046c0d3805880cb073c64081568013001c04680010012025c449400980b6001c046800900ca025e6188d2280cb07540bf80011122348c16281d50002224444a851f11360c8c12481bb011a07042d1859f0b42169403281eb0342060c43f81171986186c359865d060e128428e839f01c5019600082b31115002602d8007197600042d588870312000465d8887011a010a003c09712e6016c00380d1121203bc4ab807d19761f2c0ea897100ca17b43628665058a00241cf897701ab105c1b140978b5a001c15c805b1976025c4ad890d129a0a7c12480d50eed0d8608d813e84f701a422f4189805200bc1c1409780b6001c2d682b9031232ec2d5800900d20e7c2ee8029012e14820c4ccbb01aa112a04bc097008d001e2cf80070b4611620bfc38f176d02561918c7c800f016c68e800712e625dc20b8977072232ec0ea841512e209ec46e400780b632ec003894d0492262c2d185a5031211243fa4093988205a2003cd1d00b6070465d80950116075427384e902fe07ac0c1851f012625a4003807f120d001e03285ed0d8a18642fd85eb0d8619a44b78417000e252420689528127070404581eb030632ec2748d1d06c201942f585ed0d861b1433485fb0c32024c4c7894f082e001e1248cc3000e0362049c093132610344c240939a3a32ec20b87b9043a024c69b82490b9905fe65d84e909ce0d840bf44e98376254420b827a89cf07041c3838f1a150d8665d8361131e184c4a74361997601fc4818613122107561ce8ce282ff022c68e8cbb0b46169428f81e502fe263c4a7841711a505fe03285f10d4a191c2f786b30cba17b436286190bf6168c0bf84170e8905fe0e08cbb12a2264c12483611a0e128425e898506460c1a04ac001110e0924274405b80b60004416887880b7016c0ea8973012a24944bb8417000222343fd817f12ae24642d685a31286069c0c286e8812b07544b98925012910660e5851c81cf00b40234095921225dc20b85a30b2a167c2d280950fea21542b385bb0daa1b6436b86cb0d8e18f407381f10495039e27380e70b51104620c84110bb105fe04485a10b4a1fec0218011005232fc0bf47e798ce22ca0bec5ad0b421694625817c83ab16b402d85a10ff2072c2d2817d030204740d7801112fe03e40ea87e7187616940e585a102fa060c62d8c1e8fcf000461d88888eef168c2d287e70b3e1fb4224898a8eeb17c403245dd8b5a16940d58bf90492229c2ee841712221dd445845dd8b4616943f38777053e061c451444b8002168c2d28887111221ec22582490bb91fe63fc882d82c6348a415cd2300522e5a3fdc02d172d1fe600088870492168c2cf88ff09d11fbe0168bc489d300042d185a501c7112c3fa4097869e0df202dc05b121e348a03bcc5d00a1016e02d80e311e6025c03b40e39a3a025e64184e880b7016c00081c5012e21e4045871111a213a447b83e511f9025e02d80e30fde0e7464181c50f56025a3f7c54b0a7e08e427487ef12e233e44bb47ef89d2092469b8d0f0fde26041f2898a8fdf169420b8d0f1276083c3d640978a9614fc11c80010b4616944418877111a112c04b40e3838a0004443808b01c61c461ce806c81c7235c27488b4812b168c2d0885080b7071402d808d00da016c00080950fee21e204ac39f00b6000407180950fee2262071c0010fee224a04ac05b01c6025438886c50c221fbc3fbc0bf001e2e5a3f7c39d0002220c44881190182082c0a784a30a3e226a388c417073a0e1c33287111a6a25c2388c3870cca18642fd84171a5d016e0e2809500021c4443c88fb11ce022c03f805b00d91c4607187111912320c0e280010fde1eac22547ef838a000469b8249111a1eae045806c8e23038c04a839f00b610543888613122201fc4c34711931201fc48646138492105c69b441592ea01fc484404d805e0132071c001110e022c0e2806d129a253c1c48001110e02541cf839d01c6019403a88a502c700a461d40e3929a252416288ed12a2105c1c48414812b02540dd81b9126102560b1894280b70e7c1c380650bd617b42f785f10d861b1435986a50cd217ec309864700b6025407183a511f5038e1c3839d00ca17b436286190bf617ac3618669073e01a40e281eb0a3e060c071824912ea25c44bc840d86460e9a071c165000e046406c8937082e24ea04ac39f00d2000404a820b01c6103443c40e380d20004071888d081b010c00780bc81c701a400080bd001e30e4021844a812b0a741ce838700d2038c67688eb11f6025447b40e3873a0e1c034893112ea25c404ac0010232053c251851f074e226c18b804a80b717b436285fb128625344768951082e346a000cc29012a1c44614840d01c6016c02f80950002167c2d085a511d6) (ReplayFast.packedGroup 6 0x105c06c4c0d81fe17ca605c2d70aa5301e00880aa829f06e40a74c05814a02f25fcc083008d2fb6479858297d3191c34984ea979702fc11c494f84d2253a5e3c5a504d216d25e2c55f0af92f06015804892730ffc605448b85b624e41e1852f0a66122c5cd8204927319e433e86870c6e24e2242c4650909149e293852917052eee2bb82870b892ee61b7838289a711a42694bb78d161a1427542f588ce13aa171c2e305ea006a03bc01f00ed2eb624a837e89a7134c24b4a29831a28a25d3c4e10b1d186630c867b077d13b623284ec9493294c52480e514212e7e10286370d8216025cdc6870c652e5e0f7820497272f7c6294b9194a203945044b8f8aae16d25c6c6b70c5e314a5c4c3ad07de0f025c1c3c116ef08144c9c6370cf926462548552931f191c343848491a30e3c468498d8b3a1922483c9070c79262e2d982bc9313071c0918156930f07044c0424b991e092a4c2c1290256154a4c1c1b30be5260608d815691270b1c449497f8722198a4bec1bd020231fa4bdc25d01b925e62b285ba92ef2cac1988b3c92eb0e7418941bf837e064c0bcc11d02f1194632786510c5e1ae45bb4973971a1ad24b8c465091525be50e80c7140525a611e859092cf021450d4965897a05724b0c1c900d9257e0e6815492bb00ec00d495b8af2154a4acc1e304da255e02a81aa82cf06cc08b818502cd24fe1ca893e92ab09740e4829292a713b4138815f04bd25465ef8650929f0a040fb825e8ce3118c24340b38ce21a2a056c0b3001e02b24a6c2eb07bd25262a68496928b0ecc605494387660f5a49fc2cf061d24ee34486a09273081c298848a926f07bc31b8202926b19ec32e4931887e0ecc1ec441f8892107a495c3b307b924a62d085b4924b137424b492387660bdc1ee44ef8c8e1a4c277461f8d0a187a48fc2f7093924662998204922b05cc132491187da3012487c44106de10b2486c2f1092d242e237801a921315742c086b516fe16e2483c6770781240e2ae858091ff072414b48fd88de11b400d48fb876610b247cc1df19ed23de13585b4883b10e420e48f58a2201b2479ccaf054523c612985b491df0fb447248ed88d61262475cca70af923a61ff8be691cf04740bd48e5994e1602471c10305711a0e34186b90b0110761d7841c91c3021403648df801e04e246dc5b306f92366220843291af0b1c1a0830c91a7092413f48d1858a0cac10cc30704320102465c1b7053e09f2463c02300f20cdc02048c5836e0a7c2f980e304f922f605080bc916b028406e442988522df2459c08b116300bc5c848af8aa6048400d846d028122a606e80e1015210b2453c02d06a2011a206c47708192296205845691470c54450c4b30972154a44dc2d305a2154a049c1bb0492024a44cc5350495225e10580bc912b003c05f489386860c3a448c0150155223e15785b4911b11ac24b488b88c6122a444c08d055a0422443c1a30b69220e14c81f7176921fe282806c90f70b3417f42238456088c2a9487987360c5243bc1d1173d21ce1cd8312905b11ac27c482b858e20561cd830c8ff707c412547f988860f623fac4ad06291fb60d285b48fcf0b1c18647cb8aaa16d229ac6430a691ee60ff80aa8eef074414946e9858e0c5236bc4a106291b562e1845e8da7110c2da46d182420502367c5cb0c591b36160830685570aac11e46cb993219b2364c5c308b91b1e2e181d105311b160e8806c8d870aac08645c78b8e010235dc65305450b3616682cb0aa508de07d8662845f08bc2a28236834304040d045bd8b2e16f231dc5630c7500161c780048d6706d440a46b1871a0e9a357c1b719c91ab62cb8c868d57165c5c146a989862eea353c5a517951a962ce8bec8d47167460b469d806e04e234dc33b17591a662d28bc689e3166427844ef8b3213ba276c59909d913ae2cc84ea883f166c20f441b8b36106a2dcc5970b71092e2ce824a883b166c20e424f8b3a093a126c59d049916ee2cb85ba8d2f1aec356468f8d761a5a344c6bb0d1d192636586488c0f1b2c303400d8d660032331c6c31a05195636186628ca7195432946438caa190a31bc6550c6d183632a860c8cf71a2433d460b8d12182a349c6a70d451a4635386988d0f1a9c34845cb8dae172a342c6d70d3919c636b86928c97192c34346678c9619c2332c6850d35195e36286568b531b4c2d4465d8da216a2324c6c90b51191e36785a88c7b1b342d445358d6214d230cc6af0a69172e3548534801b172c0064617849203e40dd827c8c2715cc6034601806e2f0224cc557093109862d282608b8b167c2e2458d8aaa16321ecc55907b110be2d1842e89f3168427c44318b4610c2219c5a3086510b62d1842c893f155c24f449b8aae126a24ec55709390f7e2ac83de87b715641ed43d78ab20f5a1eec55907b9163e2aa858e8b2315542c842678b4a099a131c5a504c5097e2d2825e886b168c21a406586ba0192000c001192117ee2b98be88be30b3c5d345ef805a2e4a022c02f008917b600088988bd7000444b45dd800222522ecc0011125173e00088908b9b0004447459580022222274c001110d139e0008882889b0004439444b800221e2223c00111191056000889a881b11d400d41eb84da069a0eac66907490686224844719c209fa0c4c29d021105fe1cf845681c71a1432440d18c02)))) (q (q (ReplayFast.packedGroup 6 0x1b42d780550709355e2b482770b75066600b8013015d01de03b8199134f0e640e5818100320dca36dc9a70db535560f786cf172d354e13b8b971aa32fbc2dd44d385da134a6a3c0a101bd35162c08d3b8d6e337631786751a79326e4c983c090eb165c43a49778c9218f435b8bdf193615fa49ac4d119b9201e49a83c49003162c4d8419987320662354cc870d6d1a6e354869a833323e40cc464d854219345bf85ba8333200403b837305ae0b540cc85571a8a201c2a285c11871201e2d28806833305bc03b8373002604fc0cc48078aa6096c2e2419984d606bc0b68198900301dc1b987fb802e037a387c97713a9190627d88168c0b004c09f441d81d61814340841d109914d62e284f18a6e16d20ccc05500d901de2208077085e14ec2a18d4703320d74400815f0a121714138883f0e1e1fec320869309e2119c41e424b89b612620ccc0771a8e1104217853b049620046a38441085e15342a1853b0756168c1ae815f0a1216d42e2819904e214d424e849905b20bb426184db100e233e1f683eb1065201e1df86790ce619ec3498c8f0d7e13c43fd852508ce15f440345359a7616643fe885903e21fec233856b0a69202e2708520849701dc6a38441085e092c29d88018882168c2da8195033a11041b4836b119d092e2a685430a760eac22085a302be16d42e2819904e21424400849d0932136c16c8911078a202c33981f1049522661828a8090032004430885b0b3a07c42b584631131233e6a28385119e072c17f801103013536176849c9a8f1104217853b0b4623da488c5611221350e177838497fb07bc5fe8b7a9a830bec09b849c993f13741768356934f1ae465148c38a62081245dcbdf040922d602a88ba8d2f1a5c35048758c921adc65140779a8211041b485a310ea22d46a58d4d12c2351c03b85570b6a09b40ca8199021e35142e285710a8215dc24e82ed0802011c11f89a7193d01de1b48d4b12c211041b585a3118635341c282ff1a9a351c6568d4b0306233c0ca85b5008601da461cd4d06ba057c06783691a9625846a884410b46171429b8577118616d40ca85210986354c69d87fd10ba1f346a188169aa72004433881b1a861f426a8c3691a9625846a68d490b4611042aa85b5032a11041b4836b070a233c17f487582de036c1358d4108820da41b583851a7e21d400d407780ee2272277c59909dd353e1e389930411230e0f2826d1185353600780dc9a97019c0c0801501b935262b885c49a8f026c0584d458a42072c267851c9a8709cc31d48cf8a42135c20c48c3835e047409f48bb80360e1443ac03b03ce06ba03bc8cf1192230c45d8875071a01d408081bd00ed35061b480551a5934fe0b6806c9a77166427d8d3a9a7b24641e04d3b88ca13ba653cca70b0530c603d8c30812703e4049463b8b3a18ea68ac07b1a29346e044804a91a706ec469400580f60012359c0790d6501462a78d1a804b00940284c918656324260bc0fb182d2ee62208bb89a73070c482441f8762107a661c1bb19851ac603f86b08d5f01f435742c387120b0a4b8c4fb12e134de05080be92cb073c4b2440f80e2103a34cc2690d312f260e48bc897b713d45ed4d3385920f72698c42f0aa22ed2697c39f1a5b072c0364d298736235a693c54504bd348e0fb82309a4307040ad4d1d802a003c09f4d1b84c2099c1358bda8433073c0ad414b8432052a68cc54f0981345e03c85c9843217220a7c119029d327e62f89d4934f317c4d38c5f018a26c25b4c32519d11aa65b486a88d4f2ed40c986a68d372da44fe869b13fd2da664f8b689a2b0cec1d04d13822a06f40a3413d823a04f2687c3b3085d300621d8c009a1b154c166847300350b0e16183629a170a6c14c826917693106256831097ab048c5ea42dd81123102013c027065e120416e4d098382055a683c03500b134161f783f51081340e0458c409a03012c024806900260c3267fc44307b933ee21c83af077d33e6154852099ef10ac06f4bc984a22f22676c139093905960b2861d130533ae2a18551047133a66748331066e2d9a674cb4d067a2d4a673c4410701339624b8ce38a9a0f72670c2f719b932461918c9080a306340284cdd88d2125a66dc6370411332e4ce8a71064a29ca660ccc1139e0cd45924cc186520c6c4e64cbf8ac2160265dcbfd0afd32be1928b3c99430cec5994c9f86520c941958b6e98ef06e463b497392e6328a64ec5710b19075633181d480cb01942ec4c9b8a52081264bc6b70c5e2e5a5b4cc9706760cf45b44c9796c60cfc5b34a4b949629540728a1699230c744f24c8d88ca13ec2434c89863e2d72643c62f0411320e284845c956f03c45014a939526030c55b4c81863e2ca2443c37b110d31f62ae85b898f31adc63ac62f0405123609884ff091931ce63789ce8433002c001821898e315c42c74c6f864a0cc45924c6d8aea08ec2c74c6b9736080a632c27104712ab654689c501862ab2498c0ab126131864ea80c5134d317e52980c3147d31762d18bea98af030c55f4c558aea163a625c0c31481311e4c98c8a988b11a42604c4186a2012a465c0f3119530fe0da8c2c8b9317240a44c3d8a9a15440964c3b830205ec0fb8c3984d60982618c3a117f33454336402980522fe2613c02f184d0f6e009801916f20f6a615c1cd1a1130966048154982f) (q (ReplayFast.packedGroup 6 0x14241ae852f0872191a33bc43b107110e621b893480ef03a40a083af087201dc420443988d2133c24b839905ce0dca03bc4390aba05040748bbf06ba01dc2d3883d05ea1a8435c8ca30b02130c26483e90f16209203bc59902820d7403b878909fa303c3428b888873050442143af828203a421c83ae8b5f07dc13344398e6e0d7421d8be8875f20ec0a0c0e90ed214d434b8769107e14240748bbf0a1e0dcc00c801700260a3c0a080b110b610e43a3859b075e19dc3d045358ada0a3e07485a504d61dc447b850f0a6a14dc14785af12ad1e2e1768352887310e442847878aaa23dc3b8c43700ed1da60748d730ada1a5c21e80e91ae61da41cc83730032005c00981410162165c21e8bbf0eae1e5c33bc4ff026218f452f8a6517be19dc103853307c20f023b4c85710e21e942cd813109fe336a3b3c4e10b251a5e21e807701d215b421e8077087a0d745f4859906ba1e4c27e863d181e2f7c34288c309d519ee1ae8be88adb0b5c692441f96ee0f1a074c41f06d61104693879901d219ec3ec873f0a1220fc37e8789107a13f41ae84670ada13ac3508bdf0d1e35dc097890b0986129418287288c6b0c1426483f10c6919ee3cc80e9083e1cfc220883f0a1216941ae85990cf635243e58253085e0eac3b381ef0ed213f40c8884508ce1a5a3b4c5990f161e3427d84650d2f15b434b476786ba1da40c887c68cf70d74297864789fa0644422884708ce13ac35086b9110620ea297c78b0f1e1e3427d8465115e220a074c7990882349c20f80e90fb214bc41f867b087a35c43ef883707d6238a31acb8b0b0114be220883f0a120d7433d863509fa10f42cc85a90c7a191c31b86770d262e5c275852f08ce0f041f687da8cf710f42d285570b6a136c6a48c9d04a60fa4217854d0932125c09782d91a9d18d621e8767172e18d433d83ad12220f041f587868ecf10f43b8876707ee35125c5c6bd0d2212923d0c7a10ede118c2b68d548d2f1a5c27547998f321ce2485c49f09320bec4854b8985ea20f20c8c4fd026211945db8190926b2fa439d490797360822457c6b70d3e13aa434c1c50a41218e66c85208fb311042d287d88f33107c22080e9087a155c5e3835d1ae21e6440f85970efa206c40e84fd0cba191c33d869305ea20642fd893507d20b641e347998b4a107c2208d711a4e03a43ec843d06ba21a42cb879910c615a445c88af07d61f02457c8b9115d15a62b48d52915f1f441d684fd120d218e2cb835d10ce20cc27e86470d260bd44318401115d1e663cc878307d610f445c876b11c70eb464d8b9690d310f4434879b0b3213f42d48637172e1f4c0fb8b8a9173136c2ba84030b1922be2678d310be214842f7869a8fb30bb426e84970a9e155c17684dd070a125c24f854d0a8200cc457477f8262187e63c8b7a8323119427d8971090e0b6426183850a42013c0e984eb0c3e0642074c41f01d210f43ab86f1026213fc09d82090c6e16a405688b88c1b2ddc5c440e9883e10f41ae8d7117d203a42cc843d06ba1e4c27e863d0c8e2f7c33b8693172e1f6417a8d3d0fa903a61ae80e9087a2fa2074c599087a11041b48d7d0efe13f42d4860d0e4209a445a8281019e03a40f088e29afb07dc1ae86ed1717166421e84fd0b52183431e8bdf0412081429884ef02be062c0c280eb1716033c13882669af715545e34d71887a35c2441c55f110535e62ae85970c921adc4728ca307d2130c1a94d7783de080a605c2d51815336e66d85a89aeb04bc698477f8b4a1dfc3cf82690f950b5e00c801305ad35be29d85b4926f24dc2d44ced83a6148245ac26903ee0a0413042d785ae0b24676441f86d20dac03b84371a4e22d41358d6f03fa107c12f48b580ee10dc1358d2706d605bc45a816d06d201b26b9c43d00ed35c61f68d44978b13145e24d458a4e351269ec5fb07d234f26b2c2d708f134c623484cf0931349e1dd80db085d1a662a28698910713142bf43c58c6a18dc33d85a90a560f1241fc28d102715dc2e247ed92320f12356c3ad120d16f61a9802f06b110761cc851c80ef01dc135841d0b7a0dd41bc81ab083e097c2a7851f092d16f66b9841c883f0e646b8441d80ee34c43f6826b083a0de40d581ad03be347420f85bd01be220a2dec25f04c607f46b2813e883f09ac20f850f1ae1107e69385c4883b09ac03b841d176a14f447b441d8b4a09ac3e580771a621fb40678d6501be005c0ff837304be143c138841d107e20e441d8841108613ec22486ac883b005403b835d083e16642de8d7503a604fc0d6804f171613ec20e45bd9026205c40f84490ace16f220fc41f07da219a2dec4fb0b7935d668e81a68fdb09ac2d281e5034e06ac1cc83790fda0dcc29e801701be09926b9c55711ed34c603b8369088209ac69880db06d623e46b781a7023e35c412f4bab8b32119427d8bab090d31e60f78c789ae307444ab4d6f91f2006c02b81aa97d3166423284fb17d1255e47c895700d935b6645820503de1eba3aac4c90ea935ae35485809ad3110c2ac88f78b4a23da699c01b015634ca6b3c3fd105d1a0e0cd8384883f219c42888690ac21a0c20f4d65801e037a6b1c26d0f9535861ee8d5f813602aa6aec44305d6356404d83dc9ab7168c221855911ed356622182eb01560f722d7c16d0b4a143c2e2837304b60b5416b82c90aa6) (ReplayFast.packedGroup 6 0x231607988c49a4f00b45f84c018056011a5f0cc0117c2322a479c8f30afd33d62cf85b491eb143c47a4c5f86d210b25dbc1c512090a26144806c90af215c5db41dd835e06b40ee8180963b086c2a945d583e209d42ea4b0f88da0ba424b4b0d8976154a57bc2730ba92b8e23781350931208e280850d03011f863f0882283bf06b40d7849d03be11bc235818095bf09d46a88c52831f05840c7444d98be26720a1c5950286113256ec2f7070928be17483b507b928ae17b874694532c345148adc944b28945878a2f03162b8a512ca25030a06345154a25944a061c56f4a3b95ee28ec0c68b1c99b313243af4c9d805e01225c4c46b09322e2464dc03b092d21061f6879a86bf0b5c1b9414382860d7c0c384e8823f153c08f884091bf005446f4c7d8592006a63cc1d10535268e52c89a30186290a635c1e5035d31960ff80bc97df33d40034be5817e08d25edc44910a517562ea8202978b07340ab480d83a214723f0c80d04e61f825dbc27505451efe1b5837c8f6715e45bb85528f4f1ecc3df470b84ea1e9a37cc0870a411bde38586f70df12ea611a8b9f814a154a5cdc067052d2e2e191833d139d2e2623584f9199e12625bbc1f916ed2e1603380690a392dde0fd801a8e1709dc13c870a94cb073c0ab483987f620923f5c55d10711efe3f582790f7d1b6e22286da8fcb154411847b78fca09e43db47b384ee09d43d94a5f8aea25e204ec09d013e154a52ac0a5047125e60fd82308f5b07c40f787ac90b321646ab49718232024a4adc305166d255e122878e92a715842bf46db8db631f24a8c5c10aa524de0338298926b119427549318aba1b642dd48498b2e16644244911847a163a478c1310dcd23be26c858c91c707bc5d442f985f2121a467c2eb06f922ee27d85991175230e05a8c6485cb0b941ee48bb8262336a347c28d0aee1a3a3d1c4ff09f61e8a0b2c1b302c922be262874c910715cc26a858e8d1f07dc3478d2290a33524428845690e308f463846f582621bd242ec3ff0b1921665f78d768f3b119c3ce485792a20812428c39f1a91211e2638670908b14843f78356815f00c40574843839e3092420c497007604e23c1c5a50f0520e62c08b810b7520de2018592905f0b8c24b47df842e097a3edc78d08651f6600a801907791f1e034845c8f831584477421383de084a3d2c50f08ad1e862ab846912b51e6e39e84c90e511e660fe825e8f2f233c420879587e220923c9c55d0ac6157c3ee478f817e08ba3c6c39708b91e2e13081fd83fa07fc00d46998d321da23c4c28317ca072c131478780d6115a3c1c25f0ee32f6c2a947698506171239bc46712a625e234bc5430796163233dc44918f9191e2608635873a0c322c2c1210271160e0fb828d04c115b60fb828d04bd14c62e983568a5318d4291852d173d10e61138266875f2e1435b853118e90be62948c6a83231aa42c1407780ee1d3a093c4ff0ad901de03b81270283110c1cc83730032005c00982d51a65049e1d780770ab20ecc21f842f024e15c43b8412780ee10fc1d783b3085e156447b81410c8e01dc1d783b3087e10bc2ac85a50b6a095c693843905f21cdc03b83af076610fc217843905f20da4693812710c61614498412780ee0ebc1d989390b4a10fc693863d085e15642da8257028210e417c867b05b2094c47b835d0aa6359409383b3127210fc0c842f582621baa0c8c0bf04721a5c17a856903221df234bc79b02621a5a33dc3b30ab219ec39bc5731a1919ee49f882f10b20c14498881707aa04340838a54887310fc1d984391ac10bd63e782f50f81050621f83b309b60bdc24f81411ac115b6098893689df15e42398552875f13bc1d7856d0d4219ea35cc1310de515b603b8d690ad91a8621d88528adb13bc1d7856d10b91a3e5ea825e8cbb07bc5cf463d8ab2110c5e3460b89961c72277c4ef075e19ec29ac43b0e8913be1d780770ab2110c47b84ee8a5f153c12f44ef80ee2efc277852f0ada14d422185990c7a1ae430582eb070a174c1ab835509860fa42c1460b8b3218f435c850910b220bc2af84c90afd14be03b84ef177e15b442f85350a5e0bac6bc452f8b32157441783fd11c913be21d856d10990bd62b3846505ea0c1426386a10d1e12921d7c75109de01dc1ae83af087e0bdc1d983d707d2169c21785590ed21dc43a3852f0d6e16042ae87368a5f1d1c34f82f50e990ebe2778077075e166432e860b05ee0ecc21f842f019e14ba31ac8e50c7a14a445d452f81d6013c1c243af80ee0ecc21f842f0a5e13bc17b874707ae0fa42ac83af0ed218d43b8c5a511e217123b4c5410ab6247c2c0812f0d5118d627e879b0aba160435b862f040a1e543c185310c691d1e23484cf092d1cde2af886489df1d443a583af09de01dc1d9843f06ba10bc2d3852f0e8e0f5c16c869702621cdc1f887828e8f0fa439bc7370262321c35b85830b022f142ae84cb1062142441a473788ca1e0c26588af0b051a5e483897089df0ebc03b835d0c8e2fa41d9843f085e033c2cc865d0c1618f45ef80eb041208143c98531031613ba323c4fb0a6b13f43c9452f85d6357421cc3dd00620e121d7cd5b00ed050621f83b301d300ec01b83dc80ef01dc0a0873e80ef03a403b856d075d01de3c38076851f15542d281f70aea154a03bc07701d214d403b8141051e))) (q (ReplayFast.packedGroup 6 0x2243d58a1b140e283c1c581b3030a379c60f4117897a285c2578a2100de008419580410bb6177c08b8629141e22f60d98dda822f286c08b838b099b12f450b4117811a281c0378069113e227408b8a17099a06ec50984b5097622f45018d1587ca2e7e3648a1e917b089c05e866581462e7a266c0c30cc6280c07780f3140a284c11388bc822f286c03480210962288419e8ddd094204bc2ed85df0bc231443328667022e282c2588a21067a133468a8dc511ae287208bc11703720522701c08d140e022c06189949c03030c6ef4dff87ca377a6fec1d3020637dc0474dfb871a310a6fcca1118b228226fbc08b069214826fac4e5030137ce28f8a209be303cc0db866280bb0174030838b07120e3450b8a19143e36245db82c9141d37be02e806112ce02341c58389071a283c50b8a19143e0b246c4495d859a25726f6ca111bd708745014d97947a37ac6cb8a0e9bd7022c6818043143a003c1f18de9817e280a6cbc38900fe30fc6cb8a1f01ea310a6cbcd971bcf03c40778de59406378e69b8a049b2f30fc1c4807f199a22ac33186691b2e01fc2928a1c9b2f0d44613804b142a01a445282c2987f06c40d981b5141a365c5054a3d86322854017831700910b7608a81b507160204034839f0732287c50c82dd140e03d461f8663094619a45108d77063222c450a42dd8716011416e865f18f630cc63f814701fe03ec1058a3c85bb0b1416e8dd1860e128c5104659808a283c04080210082176c6288659141606d408a814704160e7c1cc8a1f143225fc6d6c0ff01f628f651e8a028cb301145078081004201042ed8659070e378c250839f143e0f945018dad1a6e089c5028a1301f237426f1c8ad073228626f0c08912ce265402280211bb9377e05e8a028fef0c34034804685bb0b7450e83e30fee280a6eec07b00810e9e04083a6808b0c941908319132a28740228a149bb706140eb4dd9843a28426ebc39705a9375610b8a10801717d4616809700160d9a61ac25b1792145c35348c788562efa00eca1b094206d401e81d3113e227449e838b071a285c50f82c9140e023c43b8a130186280c00e85f0859312841cd84bd095a282c51081b50a1a01b450d8089132a0cf43f48a19059217c23f4c38912790b262568a21143602244ca833d097a282c250889f113a375c509801d14060b241078a150fd230d4463401d861212cc2508dd504161fa462885db0082007405f80a50f65375e1cd86c8859334a41648397113e22746eb896f132a0d141864dd7905612cc16482ef05d637543d980a5084e0ef26eac0bd180a028c4504dd38716286a51ec8bd14092646255899090770d0c62048099012279c1928b5890130c6418f89f88fbb0fec41d47bd8f7a202413987dc8f631ef413b82750f611f8655e89b1018e2a223d3c7a70fc1032606380c914792a4e54989cc9ba306dc48e4bf980f62fe46c24dcf82c60e126a4c39d1a9212f400c83148a4b0e2c29248c19182156405648c183ca155412288c09b9b0e7418a4cb5996a0e8a6e5c11f027537262a784f51a152046083871e8fe7029c06e470b84ee1c2a3e4c7c90fe609cc4084dc7864a0c644f54ce998221482026c08b00993046045804a97270eb41f683c097231574608485783e2215a523c4c3065633a2310cb91148d063e27e818f1726188268cc5451a31371650484811429370e14685ae9b830f5417f409580ea02526dfcc7b060d25361ff894c9b7b16cc17684dd070a127c6ddccb10a41080600c8017040136e6203894299c7110c17b8ce29b6f005c1dc80dd11b136d6135878b02de1e623c5c01b01b61e2a6d9c46f026a247a222c445121d35de1c583a297f7158c5fd8d7685eb0bd43a542f989fe0be26d8c173129d36be02a81ae931f118c4c74dad817a00540ae424f8af208e20b0c161049d0b5616a842706e5027604e801a9b5715646d4c235175202fa576c28305690be609882f89387270c1948aec9b4f110c17b83d6976f0e7c5db4da580f2363a6d1c5590b4610fc2da4da197de0b240034d9f80720f5a04fc09b013e10ba410cb1f09462bf23f4c1bd02991f962a187e48f7b20843f482790f7901c603880409b3b110c1ef4a4f943a293c0728a589b3700b42c24c6198c203240618a969b3302740554d97824612bc0ab4d958816037a225cc29089509360fa824c9b2718a43574d91836606146104d8f836607626c6c02d092e04fa6c5c123038e05526c4c395059e0c522e8c5d1060e002c616481f820e207a292c32107410ebe1b788d885f30ebc29282f8875f0ebc2bf4d87887a35122ebc5d7197d36161c483a29b07054409c4d5d88860e12324c43b0c911a4e23286870d2635742434cef84da33ba6c0c03b18f935561f68d55120535fe3c580a10035345e0da8d169afb12c44494d0f887e343a62bc07900812a6654c8c5713ad35e6220842e8d331a6406f84410a6e2f1a6b9c2f11249172e2ce81f10b9535c6317859d03e224642e54d6586960f726b0c07b00fe03326aec4ed025e057c0d34d5b83ca14826aac6b70cea2f3a671cce30939354e3638bc7053535460e589851875352625e8a6480b7045402d8d1291a703e4469493589f624d2276c4fb09d9233e22188ce9a7b167c5c74677887a19da4d3c4f7134d121627d8484804b01cc0124943887e250a208c59b0821) (q (ReplayFast.packedGroup 6 0x25e20583731431018e1138314808b002c03380a1140a03ec07c8a1f10ee284a005c20d00da01bc0058a1300c6282c0508a05014a028c0068017113e227404b80ef09ca053450c804504561b542a984f51b922834105811919a2184464c8c85115631fc0b480d7096d08ae04b820d113a227c05080a3014a002c50980ef029a2864036806f140a0034048822b05360a64123829d03c2283c0ec8625189e305c5cf4045913a227c05080a3014a002c50980ef029a286425088a1008a285a0a6c4f309ee114c2a940ef812e0834036806f0016284c0318a0b014a028c050800d002e227c44e880d094222844c88a171442011450c8bd706e6108c6a98a1b04160e2c19183a30d960532022c20d00da01bc0318a0b01422814006838f0a2603bc5038b9912ce01142e489948a27318c230c20b0181025e106806d00de002c50980631416028450280a5014600340488017002a227c44e85c10b86154c50f80fb08c228641c8897f082e1dd42f985f50c4617fc6198097182e091c25b8181141a33441058293053a07840ec8a0e896f13942388c3a88c313cc5eb44538b8208ac685420d841a10461ce8a16841b12fc1c380a1140a00341cf8399143e2864049c0fb082e237202fc387012200541ce839f0732285c50f8a19082e305c162805e8017028450280a3001a024400a827101f212fc32585ff00160e1c1ce839f073217d450b8a1f1432025c20b8c17058a092425b83668017192c2ff84bf0142281407c827100c6282c05280a3001a005444f889d012612844508a1704222834229820d09ca13dc50f8a190726105c005421181f2003404880170232092467e8c7701b20e3c308840b143232141b984e502d10836229851308b9024e32585ff097e028450280f904e2018c50580a30122005c00a86d51856024c50c8b0d08a62e94506840b1a21024e00b8c2b1b9a285c25f80a1140a003407c80631416028c05286d50bea025c2f9861d0c96337c2ff82710122005444f889d058a25c4229851d141a16dc2df81190492234c661855301260364108820d08c213f42084971913e22742728367081635442a984f512e135462df845e985712fc0508a05001a03e40318a0b002e028c05286d50bea025c32585ff04e2024400a8a1f1856286420b8c170492283422984e518770d9c16288fe985728145868bd79af20dca586c4e509ee25c64b88a0c91ff373450b46d59b9a196e6e98a168c9712fc0508a0501f20294051800d113e22743ba8a1b07160e2450b8a191142362225fc07b143512de2728a0d08a7060461c817a80c737640314227896e12fc2a9405f86ce091c6fa400d836200540068155044e285c02f800d113e22740fd84530a2614540f180a50776280c22f860387ca287a229c00d036208b600a8156844f003400b8e0880c700540aa405f80be0e741cf8a17143e045c00a800d0362018c0ae889f113a0284052822d044e284c6a88dda86cb0c9451e899480c7017c1ce8a1707322864162839f143e286c00680630122005c007889f113a12842578a2106460c1c32d8c4f06ca091c0fe8c1703c602a4502436580be146c1cf8a1f073a285c00681b1002a060450681bb142630ac08bc3e51405017e00681b1002a01b402f8181141a06ec5098157022e37e202fc1b1001a005c0078015113e22740fe805f04a3055c0f1c4b51619017e00b800f03fa00340d88015014a0eec0548a0300be12f450b81b907ca1b5450f41b998722f54133405f82ba14741468c3b0b5d00360d88015141606d40dc8a0f141a003402f88f902f5017e50581bd142600345cf8a0b0372283427b8a1909ca06f4509805f04ba281412380630122105c60b8603012e0d9202fca0b036a283c0d8800d037a284c03681b9141a005c00a889f113a06045eb81e3052623fc0fd85c31c3e144c50f80a51b9a280c1f28a16801b282c0da8a0f037a284c0d8805f001a0a5c1548a10801b0e6450c839d142e0b141cf8a1f143606e450681b5141e06f450980630122005c007824703fa09741288a05082e305c2fe860318f6025c1b382c309ca28543538a09022a00340108995116628f46e8405f873228641cf8a1f037228340de8a1300c6017c0d88091002a16dc28b8181048e09745028417182e180c32584529c3f170427a85529bcb03fc07d8de49c3300646e64de781ea37ea6f1c0231861376e0dd8a0c9b2303f450180f91bc530361838c7b0cda1ac21d4c31700f60ea232bc39d072f07143d54027836a01f408a81490c2230cc32b8027143e0e346064027873a21cc694830d095a285415f802714410b5603d84a31442309c50a82d5063237ec50f42d59bb62e645038de71c3230fc0e984a11732281c6cb8a19071601ec44f889d025e364470d8a0d00ce0e5c27b8b8505aa16fc4c2817b0302387613581ae9b230e5c1c5807b00da21dc0e58a13141a0a7c6c84e1b830a307a70ccbc31411385e40a8e15859e0b1c1bf4e0d818a287203dc07b00fe3832709c985030138466c48a189c1f01f403c8e0d940e2e644ca44b18962055a705c20b02a9380e0918a0d0032380c43b8a1f07ca285c704c4bd1b99380e0d98e03141d052e19584a30295381e1928ddc9c0b08942a982cd014a2de41de4ddb8a3e283a6e2c0f101e6177e50182271425045e25e8a1700de01a40338117132a) (ReplayFast.packedGroup 6 0x6c65cc8a07039e08644c48a651302371450680111412010c0138a1700de022c5078a1b036606141c58c1e804f009c0d8839d1bee0c4a013c14f1442195c5078a1b1c1e002c25084bd141606d401386270c563264333814902260454504802d00360b1c1678a1514320cbc6c240278422283432b8a0f097a282c0da84a10362286c7078b99140e08340eb8a03030637f41158a09004e072450e422b805a333a108c657141e12f450581b5094206c47078b99140e31dc64c8627041a280c078822b19f906c632b8a0f073a2e64503806d0362073c0e581d1141628345098119042212840a4821d9932189c35742119732281c0e88a1301e6195c50781b11c1e286c35786230cc60e24708420d9732281c00586af142630bc50841c99732281c07881b5029e288470783391bf6287c70b8df710ee0ea45098d930cdd053e0a78a1706923854620414f8392283c61f8a1b00f62e64503800d140603c41c580c5143a0d4464e8a1518fe31ec0a781c305aa282a0e4ca1b1732281c32b81c7142e365c50c41c787320e5a0e1c38b06321b320a7c38b0096309c0248067142a004418c82c102ae12841834123871628f41d34101942e282c09181011411048e0da807b070e01a4005839f143e0d946f285d10be6198c2518c330bb628846ff83e1041628740a788a7132904060da81d3073e287c1b2807b070e01ac16e89950042196448e80f5140d03ee1cf8a1f00f60e1c08d8123141228340d98e1b1b5a03fc08085de81c7261c504802101c60e5450c80fb14420cf45fc40fb9c3212c2071c0e300d903be67980e39a4203660468a07142208740618a02814f06d40058c93193205a444b896e803b06d470784a10fd2007450c406388d61272022c2c71075003605f800b80c6285c6e984bf0016280c0718a1f001a03f402f8a12801b03640318a170016280c1f18a1d008a282c006820f18fe324c64c80ef09460c145108d13029e029c50440ef801a01146318a0a814f2f0c4ca4045839e011450280a9014e005444f889d04a1035e27b8d1e808b01140058a03038a035c0058a0300c603bc50b40458016280c0318a17008a03be1cf860281c7018c50b800b022d01160318a170016280c02280ef1416083c68a8a12808b283c02280d99426002c50180630123285c1f28a1f00bf0e7c3644045808a383c0058a0301ee018c50b800d002a072466681c301c6313c45583e5141a091c50f805f0302139427b8a19058a22941b340459c1e03bc505800b140603dc0318a17001a024400b806b03a2072c5098a0d041e092402281c301b20e4c1c7840b143e28641b9851908bd03be00a80fb01de383c6848a0e81df03ec0e48015041a071c0e681c1141a284c50780ef0385083607d822c8393018c32d40fb802a03ec0e68dd502a905362e1827a81f703ec2578a2081c7002c50180f7001a17cc07188c5029a09f20e1c00b140603dc00685f301c6092430b88c5029b0a740868a0681f7284c0318a171ba6002c03181cf097e12d42508a0301ee285c0068017001e005444f889d0be617d4071866101f60f9450f839f14360c8c18382c5143205342db845f07761ecc0aa414d91a609fc506824709ee32b2031c14d0016280c05b80631416005c0058a03029a083c509800d041a128410882c9132a070c1058a110392283c1548293143601ec14c8cfd141a2554616893d022a0c5c5048c3506190726164899504220834250800d002e383c1ce830d062e24f20e1c1c30392283c5068e0f19f9018e108814d0416002c50180151956362c0aa8a0f141a07347078a1301fa018c4c182730c52363a164c14d0416002c501801506160b24509430b884608341858df70d89108e00b800f0fed0e8e034830c84230e8c1088a1287470534105800b14060054164c20f1416073c0aa4211842226541c386c5045737dc70b822794360e3450f4211870e0534105800b140600540618a0712ca282c1078a1303a237bc036420d802e37320a6c39d002e053418641a19afa28820a7c14f008105a662b814f8006051a0a6c00b1406053407b8a05014e02a400b889f113a228a0a6c00b1406003400b8315094205344ca80c3140e286c02e807b18c612f4505414d97320d1c7068a0681af01b43d580d681f700547054063873a002c5018063141e071432b806d01af2654068c08d012f030c50340638016280c07e800d002e018c50c80971416083c1ce80d118fe0e2450d4097873a227444f8097140a029c054822701ad018e04b8a050152029c00b889f113a0e5407d8063141503ee1ca8097140a002c50180fd001a005c08c820f01a2186c3228c7f02d209fc27288c7089e287a068cc990dae053a04bc0910016280c07e80d101b2003407d80971416083c0d08a1f002e0c54250814f0c2a0b2466f88cb140d03ee1cd8395143e105c50c40ef84160562068c00b140603f400685ff0eea01145058387012f005c25e8314808b17f464c8119041e051a005c01701a223fc00581cf141601140e58a0d08c23342022c00b039e282c0508a0503a2284c0e58a0d049204640e28a0f1c1e0114035800d0122005c3088c99190a313c63f816901b20e3c272809681a3002c0e78a0b0396283408c81c5141e383c0e88a1300d6028450280a50146003444f889d0942228450b821101a2052206bc0170629))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba183c9390a8623a216ec4db18d90b562af84c509fe23aa164c1e519aa31aa160c35b0dd20d6215bc3ff128904b60a8812c856b0e7c43140b7816e2d8a05cc26d01710ab635b8d710d690aae0d781a904d6347a154c2ed124909fe5db852084fb110c1eb419987aa066212dc0391b810946100889a849f08cc11a81cd022d091e5588a9101862722116c10d0899075e0eb85c48457158c654422784d22bb210fc0270a9a0eba10ec40d09f1083e56d8ae5041e2a2a10bc54f03f607e4417421181c611e45ee8c06841b12bc10c41db85da127a0ebc2b7176e0ad20ccc03903320bfa0e7c04f030e28a20e5c89b0619072600a801912160bfa0e3c03510f5070e1c2844106e60dfa0dfc7770b8906c61398279101d03561c880d483431064406825e831309b46d1416991360c420aec4f906ee06b20aacbdb10d5053e23b8026829700b4024414791fa126a089c4430f950406283887e81f7041c5f640f7835206bc2d9826b134e0e02078cbd5049d038e00b8013015503661fd883c81a3150c2a882328173079415a40b790120cc44f7409784d20372048c57500f734dc119405d98c21f82020cc47078d00fe0b984f8804f0dbc27c40238136037a00ec37f177e11041c2400d8f2e29d2005c3e51509000e0068a03004e265404b8003003a023450781b7142600345018091000606dc50981b3141a06d45058dd516e5000e0068a03003a009c4ca80d10006286c00e802700ba023a001c0031416008c0068a03004e26540618a11140e085c15540038006282408a800b0bb631440a3801d00de02dc331400b80062824013899500420034501801d00d225bc0618a0712ce0184703803f1429000e0018c99003a01bc05c8c7e800700740068a03004e26540618a0712ce01042ed8061142a00ec0a78027132a018450a800b0226000c00d8e07058e285a020c023001a280c00e806f0016314433180b701ee3344502897b141900fe46b8a1680470034501801d004e265401180d1141d008e00e806f004e26540068a03142603f463f8c990cc6176c011806900f628540208a0b041e318c0b48a1b094200fc70386e9142d01060118027132a01040108a090236007403381548083008c0068a03142603f40138995003a01bc33185db00f62854033800b1c02281c4b38c190082282203dc01d004e2654005806112ce038a011ca13004601ec5054041804e265400e806f00d201046f080d880f7003450180fd003a01bc01389950cc6176c50d807b00c2285203dc00d140603f40138995003a01bc33185db00d2002c44f889d00f6023c5088215043e029c50480211bc2247406cca17067a0682053c11b12b901ee00e802701b22652011c00d1406284c07e801d00de01a4013899512de030c50389670046285446b8a17064a057200ec101142e007403d839b1bca287a03dc01d01f6282c03d8027132a003450180fd01e2284c5038961141a02dc0c486b2803b286c00e807b01f6282c0da8027132a383c0538a150047008c198891c814f00740808a1700f603ec50581b51c1e0b1c63f8101142e029c18681010821029e013899500f603ec5058a1b1926018450a8101142e0c5c1a080a680c3008c1988ddc803b009c4ca800d12de089c0808a171a52285450d8027132a01840808a1700f603ec50583890662286400e8d88816f082c00580b71bbd02e600580b91bd1040650d830100f603ec080814b1a5a28320aecc7f123a3264001814f8176051a0a5c0fb00f60c04080814b0d8a284a0a5c0fb141604641c5807b036a383c0058d9118fe32640a3820f1bd103ee0e78a1b00f6052c036814f073a285c07d839f02ba287c1f28dec829f288426684a1004e265419e807b1c1e0e7c1cc8515143e2864456865f18f618a433686b1140e044414e8da503b628340c18bd4829712bc03d815701f601b203dc07b141d03be011833117f1038e7008a0680f737cc0138995001601ec250814b141603bc0718a17073e287c50883e51bd637fa071c1c1004e038c4ca414b80f6128c50b81c50e21038e0718a1a822f30240ab407b804e26540e28a1b00da01ec1c3839d07320e7c50b8a19143e22b432f8c7b1866045c46880211412261c505897d18ee052c5098a0d0a2e06fc5e4825d04b61a9a08bca1b004e26541cc8a19073a285c45686610bc2197c6198c7b073e287c1c3833d00f6071428d814b141612ec6ee8027132a002c44f889d0046008450a8a09194a046c4ae8225022d052e0138995001625f40a58a130416380414c82ad140d009e0d881c3004e283c0e281238a1601b2013ca1b038606c42508027142e053c510838b064607240e7806d0732048c50c866d058a36fa0e1c1c3001a280a0e1c1c71416053c510808b141e286c0138a1706460e2c03781b109422e64503800b01e20e9c336866f0cd231ec314830703861abc1628a151426198c50c802f1c0631f20e3c027142e053c5108a1b06460e2c0458a0f00de06c42508b99140e06d40e541b1804e285c0a78a211732281c0d88a0b0946071c037808b141e286c0da838b0646072e0068ab70ba1071e0138a17029e28840d88a0b09462e6450381c9141e07140e38a1b00da28641c58323073e0b146068a1e8393282c01381c900da040450d41c9829e28840138a1709462e6450381cb03a22834509821d18ed) (q (ReplayFast.packedGroup 6 0xfd40a9809509861afc35d80ad0ebe327429082b31345046e08d8a648ebf125c2a7854108de299411c46bf8bbe130c05686bf05ce0bec5bb84b50a82126446f8139199e046c4a7822f01ba14846588889149d1afe24f8497023e150425a46bb898633e2359c1c307320dfa32dc4c30bf3127c173890a8bbf130c6ad44b5846a12d411945bd99b21cd225ac11b178900b62bd8095096a1d1c698803b08d215e42ab84c305ee0b9c20087970c8e2ddc0a8802d0c0617ac3d08e05021a1e22286c6770af61e5c3518d45104d12d63a38d31007611a42bc84c305ce191c0a88d5b02710d661ac875a812b02541e144b38b3a1aca1e1c8af0e95036606c874b098a0f0c39e43918bbe2132108c2111b310d66262875e81b3036426287dc86130e4432d83910e590bce0f08520824707a42904095812a130c434852103d2048a164c4fb0de10a4613682c881e307dc14080f0844b14840f4851882a715ec20340f1916a253c6a380f0828715e4118815300d903462ac85a30766154a066c06502850256284850b08ba02543ba850b0a1a033413885090ac2130c036822506b2022c29040958af202542bd850b0a1a033428482451a9212cc0688b9b00d908961f485810fd61b04393881f0d7503462d281f71b5503363ba80950ab215e4261830902a212d46a480cd0b460ecc1f1843f0aa607ec69982f31b9e0d5a066c775012a15ec12283091a9205442848561098608945bc80d105e616f405a835707d200f42c086bf0bf20a4440f80cc844b15e43ba80950af6142c2868309048a089411981fb088601b41c38d5888a723e429042258ab208940f185ab1b42335c1ee43098af61dd404a85010a1609142bc84c3046208bc3f28d191a6e0c245eb88ce87c300ac1ee42bf8ab22de43d94291921211243a2422187da1ce204ac50b1906025204ec29100d902562bd8d05080a09145a18b3d071a25ac3ba84a109860f8404e81f708a608941108b11152e2c840dd80fd1a920d642de8b3502c62ddc51982bf0129027626184b502a225b44b585791a920d641a982cd013a29d21f0c57b080a0914682896d12d614242bc879f07c214346d481f70eed1e7e2bc854f046a02fc04c8a748f132e744d14787851601b23c2c16306ad1dde14b89568c6b0b1c31a47758af6091420383f50e211d5654a80c313a51cc62208ce7085a014c2ff407b83ee348c03d81b8838f0df40e383808e5f1b5c41c4711821a204455e470b9b3e0f6236bc4cb07ee1cea36ac36507b9120642f84cb10690f0e1d68561197e1adc33a83c3090235aa366c56111ca11f46aa46cb873e2eea328cd3704710a8632882a08d6716644024207875a081c1e046a5887a2092349c4fb0d251a8e224882889eb09e406984f508fe1a9227ac0d30876303c64786a2836313d43da84f503621f8a27ac4f504e61c2c3e146b19a8e08e2353c59f0d1709b42e8468584de16d2276c68b0d0a13b2149c787052505fe0bf85c48cdf08040e546698f4a1da2332c42901be07fc3c14663915210c2330c4ff09f61e1232fc35d11b5196e262872e8caf2d845ab8417154d0ebe2ab83af0a86195a1d7c36f08d613e40bb83af0cb22f4412c82fb05ce1e2a322c5970c8a1cd232cc3af01b6243c1b7825d043a21dc0298ce68a5f05cc297803e8caf11ac5f58bd1004e0bec0bb82550c05192e21f89228c8b166428187308c830974070462b8cca02fa314c4e118e1189614382388c3b0fbc5e7460d887e24aa2ebc1ef0c19144e0f785128a970fb42eb843d0a95186e2b985908c2f10ec4c6454b87da2f3a211c42313fa32245b344c18a9e15142a5855110861302211cb69084627ca1e2c2f708863392102c3c5040a14b429988068c2b137c42e46118b4e353a307c5411219046e237811b0931182e2428075927624d2001c00301ca295a039c07314620204516407380e601d458943a3830a288a1a2c2c7068a0e8a016c02d029517f6135825e86c32de41ee402d86c217f408d802d023629921b0c4dd06c1180e2d185530bff0eec1dc801a805b00b409f84691b1917f608d802d05da04fa2fac02d027d0d860168360879f0f3c5ce45f3864a345a2efc44910bd176e5c6857c8ba3156436945c996f62e046ab409d805602722dbcb77163914e65db85c485bf0b7c1d4452587ea20ca28ec5210702021c28c44bf89ba12fc57182e28a3334ac1c045178f461e7c27e886e833f067c29045159b4e153448f45138ac632ea076c0ed036e0094634860e89eb1c2c3f844ef818a266225fc4bf092d13363058720897f23f409b849e849b09cc12644bd8fe62f8c06e44b7820e215a258c029193a0e1224dc641103511de241819088c30914127445f820e206a103c993040d114e2a2854b0aa2261441143e7876211241f3444f80fe1492211c3231b8d10461b58db681d710f4075438f871e34d20b4c53902d110362d08d6285cb110c1724143989a050a1fdc443129907ae0f281ea80e3007c03843e3887e23ea1f0c1fb1751077613681dc875311043df439784da31aa1cac2690f110e4e0fc84ee8723132c3aa438780a6350a1b3c2c705a20f721b2c03717e10d262158ba4816f02dc404832906420c6c4f240b7816e0d2419a832d13d90d265a6833b13c102de05b8b4e868331cc59941698a82153c2a38168839b07340ad430b99aa) (ReplayFast.packedGroup 6 0x1bf43918335065a27f2391c9eb06762d7238ec9cb16360c9458b46fd8dfa1c74197833113fd1c764fc833716dd11be237849c8e230cec1928a348dab1b5438847098e122722292c3f30a4909f65bc827c8e371a8c15d40c7960e031c54846bb99821aea388cb35195e2752384cb01064a2c1237ecb5f16b20cf44f346d7938a2bd41928aee8d9b2b9c1928ae88d47019c08544238d4620d203ac0751919034606884228d7f17742e683190b9d198633086bf067a0cbc4e646bf93b20cc45974095812a1b321a0c3410d7e32044e946d58daa274c19089ce8dab0ca465046cd93b22d041928b388d771aec59546bf98de0c644e646bb93aa0c7c59a46a5978a08d2330cb4113a60cdc594465d937a20044dc405999c60bdc2218a2f070a00cc1b08db300b201a41b98bd2887710ec427464789fa329a322c029116606ba312cd8906a916f61fa85bc87530b9c1d445bd8b7a1bfa307cba500ed172626e81da8b7b00b42aec5630a67325c2be4531820e205a168c31105a20f5a1f3c56707cd14be135852e8937137c30743cf85960f3a1dac06917410b96236862485c30ed41724091847602420e7c1d3039d01f603e8df08463041c24d42219a0a2d120a8c43d107903660f78150805b0364110802d0986110c17588cf070a36243c241a3957e2ae41f28a8881b3088406c802d098608c42d9852103460bac1c24231803a03642618d5b0a120b8414a8221046215ec11f89630ba10b8606c826b0b4a174411040ab8156006c17083608487158c2af87d4844314c400e857b0486088420287108a63177c06c44cd84d6005c0078d3f0f31130603b843087871ec43de411b8a7a130206cc4c3005a046c23083c3098600b406c84b58a1e076c17682a90a4232c4249c46d03851206224884e81b3046c06c446188860bac46783851b1214c21f6c4c50e450f0e08d802d09861484431839907da0f0a0a9c03302a50fb60ed82ed19620dfa1a9c43d0f890c26184876d09f61dba184c4fd09fe1f5a118c01d046209ce393871b04e61c22178c037003508c600e86f6823700b4269811b0dd608c43a5802d05e20fa43bf42f189860c24164c43d0e7108c600e86fe8237046c11882c90dd908c627e84ff0ead046e08d82f10ac600b42618509046223941f4830904410bc600e86de8237142411888e305e2046a184c2eb119e25141a942fd8ac61c22178c01d11761c02118c59705f9046e00e8704805b1cac08d802d0612132400e84c30d7e0fa45fe87028237046c3954151887a107a08fc2891019046e01684c902360fdc41e411b9b0e1e6c016c02d0e5503465238c9113c20cbc4f640959716274c1958b32805b130c04a8ce1005902561fe801d09962ff43e6402d812a34c4097802d0f2a0074068402d87da0254698812f0e8e0b64284801d005a187c384402d887a1574481802d0d6e14cc63a40d18c3e1bf204ac5090e5e120404a811b0bbe047c068411b89961ca424084cb0c8a10f4366409582360254396411f8b92133204ac5610129046e26586610c8a1ca421e87c081a3007438040958dae197400e86fb09961c0200ec11b003a025406882f10986142424f8b0f1b9a2112068c11b003a15dc2cf80950aae15ec26185bd01a22b8c09b8b0f023e2ddc00d8b790aa62994249846101321834118411f88d2130c58784970c8e054415f40d18b7a025400e85770236237c261811f01a208c600e80950a12046c26185770af6101c1fa865b048a08c425a465b8a1e115c5dd42e385ee127a068c43f01a2124c17145bd8236025417b85bc8c4b0b9c24b42e98aee2f2a150c469188a0b1c323411b812a0ba41768625012a007408d82a085d3025400e82e90c490a8600e80950a12210409785770b3e155c2bd84c305d2124c01d8c1505ce2ddc2a9865b04e214840e985ef08021a6c150871c8cb7140c2bb85c51bae196c1de801514ca295232dc4c311ea14840438ce685d3140c261849708da143c174411b8a0614242bb86cb050e130c32d803b05ce356c5bb811b11be2f2a32dc4c3092e11b41744625812a130c0ed857b0802025400e86250a12130c42084990cb61a9404c824514e91a962bd801d012a14242378a650a9e15342ab84608c4b130c36582f288c315dc2cf862508c10ba626185211962070a15fc2e9057d187617b84968b7b130c24f4353977e0d4a10bc019042d0bf62cc8762842f005c0098216857f11a417e82be877f11ac15442e389862c3c2ab84970a9a151c2a086d4842f130c17188fd092d00b660183be803b00b404a857b0039054e5c28058803b0aa42a085470a9a130c176888d09a6085c2ab85bd08c2054c202835b06a6058c00e41538986054c1e245bd855215042a3854d05da22340ed84d30aae356c4318d9b073a327a286cc9f00660ace6c4837e846329d40a9c099015600dc261849f09320bf447e402d87ea054c2bd802d048a1c420e4c14b193a127a016c02d0b7a130c04a81530d7e0fd415981c90d7608c460a8c9d0bd61afc2ab85210d36223c220850d121108c624f8497111a11bc44a813919de2e1408541c98986025401681530d7e0acc2ef85bd0ebe025426185df0eea0b9c17d8b77193a305416c86bf093207242a0823104e224c434d87290cea1a9430e423194ca08c23bac49f0ebf237c05f46bf85ee25246d342b3805a))) (q (ReplayFast.packedGroup 6 0x9a44a7817703ee14042978db10272140c0ba88b5050202446a38239024e10dc08085050a0216840f4827b05722384290837f09c604ec1a5845b09da108c39786eb09020b540aa44ed8ba2341222dc39109da108e51d86ea8273140c4a7817502ee36c41408269012216842358b8f0e1a14045c4850509ba147c15c806d11c2022409c849d1126110422d85250df61bac51d84230dae1bf40c6871c827304e401dc03b06fd1c3627b894e8d731ae43ac46fb880e35cc20246bf99ce09ea13cc0130b4a167c39382790d7e31e400346bf8b461684009801700322efc63e86be84f31bec00987270b4a1c342cf873504f231e422347278b3e1694014804700d2306c38846f7899e2e120aec46b02ba018a328c1f70eee1942378c4db04d62b8c2ba8a650ca11b5e36b89c306760c844e046db811222c2292c5251ae63412349c137026a006a33bc23d0aea09120fec1fd04cd19be1378dcb04cd198e2c585208c870d3c64e463f820e206231ec03b006a32f2242c4850de1182e4e889d7082e26a223acdcd06ad0a66305831d066e26d20b9c26b0b4a155c01f846b02e6350423a879903fa074448a829916fa254231dc13111151866337830c895b12b44ba44ef863235da064c9a3019213bc4cd460b95860cac4d9460581761bfa2d4c1630efe012a2cec311166910e60fb8d37087107ee0fd8be28a9715dc143878886a30d4437b43ed8a860fb21e7c3cd079e0d5229fcd6507b10f8602388b107c1000e0018a4c8a5f26245e2825e8a4700740aa451d95c6006c09b85f883bb004409b82fb00ae018c0ee450d887a2e4a27ac4dd0aae134c17685c905520b9446f854d0a8e150447e8d270a1913c62bc8747099e34c4150803b1b0513360b48c15092d132e17382fb16ed13162d88429181111c6220866288cb04c4378436781c60d9a230c01503f21d7a222c62b17ba02fa048c1f70502024445a42e181c60b82059c13101650fb62a685511b5102ce26380b287d70fac1f6443b91c206aa1f6c3ad0ad61862126c57704990f0e21f83c287cf1e1c26643e388860df21e1c3b30e4501ee2bb828d00f50d4e2d08470855b00a41c2427386ba0b64305424d851a348a0a8c45518bd049e29f84f081a7006430240278b7a140c2de850101a6009c26284c3024e16f41f681510e062194262843b0a4611fc42c415188820dbc01f851c81a716f42808127004e132c39585bd0a06034c26283ed02a21ffc43284c509ea213a0a8c4c506de233c0a887ff0b3a093431f864317be16a423f8c5281a7009c26285bd0a021c0a013c225055a0d4c01385bd0ab2110c1358928804f049c01383c30fa609cc40180d310a90f0e09382730d55034e069863a86a7009c2de85010ee6049c3c9857f0d6e18bc1a9867710ea15fc35a8b7f0d6e19d431787271aae1f121a9cb970f75009e2de836f004e0f8c3e38100804f049c2bd85bd055a00fc1a9852f17a20b642a58773004e25cc2a6844486a7049c2de82ad0af6140401f84110f2e1004188823f07850bf618283f107cd0a660b98298855b1b6c112c5030b79049e15684c31ab60ab40168503055a00b426584c3024e1cac2808460824f0ab4016847b024e14041ac4127855a165c09382ad005a130c1b784410449049e016847b0a021e5433b8126855b1dd41a9855908860ab45d882fd055a0d4c221855917621dd434984650b3215fc35b862f123233c40f787d2855b0d4c31e82f9055a158c3b542ad8d260be43bc8465055a15fa3c2c1eb0f360e5a1a9c5130d260d4c27d84e50f091a4e34985030eea1dce3e985630eea15fc35b862f172e1f4a36dc7750db61bd45fd46db85f21dca349c5130e09196613681e50d25195612080b882e319545fb4027804e1b6c0b885fe8a5f015c1778bb8807f0dbc01f852f0a9a19623bacca30d6e18bc5cb86fe8db71b6c487474985b61dd2397c5970b361d22393c20909061fb2238c4710f65148e2cb8277172111ce4bb85230a5a32ea13ec2f704f904b6239812c8c2b1564397447588ea1c9a24dc49b0c2913d62cd84f4897b30a425e414383f6050a1d7c5a1075d01fe03f8de68f3f0a1c1744207887a081a2f9c38b0be50fde1fb85268f370a0c0b68cef0a1e2382093c4c5024e1c0a3cac6ed098a1bba100c20118151e3e5d98d2e8ca307dc3288260825b07e4096478992f21e3a0ebc2870aee075a293c5271a7615f23c2c9770b321f423bfc08b035d0576135817302b90f0e14a8b21166a06c60d8830507851ac63588c388eef26243ef41c5838a33223bac3f719f51dbe26e849e8edb03441ab872a8ec7110467a408f8a3e023a276c3f50ea1023e04788f483eb13b4646416183ea0582325c59f130a347a02cc64b00b112d626e84b481670c14059475f8aee02fc1194757989626821b8c0211c0d08862028220843b006c1b8821c8def0d3c1eb46258c4a0df2126c24d0eae2dd2139c6f704e51d5e0af80cf043d1cb61758d5c85330a6412f454b8e5a152c3d3433986722692397c44312511bf637e8996890f01ac14c40b388c612940598486845708ac3e6472d8f921edc13a82770f511ca6083881c8e4f0db427c47238fb610ba240c48110c91a6e60a869a8e2316ac6d083848dfb1c4451c41c18382309219fc41713ed0ce652d80c314890cce39186fd067e0ccc19c89e48e47) (q (ReplayFast.packedGroup 6 0x146404380050a120df429084c3006a0b640278065019e1d343a580850c121a242468484810b03ac375874f0e7213f4467856b01661caa002c441070200fc05780ff0a32021c29080f3095e00142168c3d0e610016220838106fa00d4057803f01fe1464043852101e612bc03280db0956135c2508045010a01bc2e985a3085204642da8129000a17440584005919222fc0028927126622040c283250dc9001608a81b50292326431381d9117a24044428947129604140024129924221f448b891b0be6244a08cc5b104ae343207fc44106de087c0a7850309f208742a68101085a014c35f40f3970a146206bc5b10a7a2ed2057c0af06de03cc06b40f9887a149a079c42b00ed035e01f80af06de2f64095812900ee375c06b85a30b8616fc13085b10aa5035e057836f00ee0da422e40af99ce110401f851901ae11042d185b504b223641d983bb015e00fc2a18255010e14841be81c709c20d2c17a8d0514c5035e673853b0ab2236406d80af007e0bd445b403f8882168c135803f0b6a230406b81af034e015469740d781ae110413585a30b6a00fc079819b19cd03ce460853d04d606ac2fe805510ed03be114811681af00fc13584410b4610ac1b480ef0b6a09ac29e88c118722ed44b0805501ad03be01f836b06d210ac1358015001e07fc3c58bb512c223e402a81af0882168c5c78d1c807f00fc03b84410b4609ac6b7842c81cb341453a40d784d606ac0d7838502de360206ac12f03e903361348c1a818f00c46af40798a421fbc492884505a611d2010c07902ce00842e3409399da1932046c14b0b5102262a0891080ff08ec2ba8ba680fb079413682870d9614442818cef066610ea038c343182901863ae87a710422c8a01ec39f0b862032015c6af00fa188a012c5210bde1262011cd89119d007e0118ab1003e042a011ca69007a2724633801f804a008c558801f0106289c0728a9d14d21fcc01587b8804b008c00f854f0a8a24b4497862b048d008e033806911c2289c04489c9120a2bec00f8a69004606343008ada8047059420780710bcd007e00f89c9004a024c063401f803e0594582806f010602245138ab100c22bfc0728a69153a04640118b0308160e240b882c280c301841a28b0080c32c140448ab1004a2c1c00f844f0cd622ac0418a2701122ac4534807f01ca102c0118a9c804b007c582806f00c22c041c583a1144e00940448ab1011a2bfc0668afd09de19ac455807f08160532066c0891562022c57d8165160a01bc0db80f318850236012834d02ca1caa012c3a1144e2c140308b01003e01a403389c9011a2ac4482802515622c141c5816500de32d40348067120a2bec2078183030e2be40868179044e1172012cafb15b603fc662802480ff0e3c0be4061803e34a457f8b05125e24b40348061068e272422b80ef1606362421388a080c321cc25c81ca803f2c2400f8b0100c2289c03f8ab10112092203fcb0502ca01fc582838d007a27240458afb036e06cc57e8af905ce19ac45585e5019a2c0c16280d506c60f9454e840b1522097461140cd804a2b6c08e80d704ba033201ec03d011b040c07c4061803e2c045848061010627245828b0902ca04f40468afe827b0e346f1408d810a2ac40438afb160a0594046842315f1023601a8083160a019c04680ff0336239c09e8495171103fe4e4837115b50186030808d8bc2199c0b28b05071a08da030c08313920184582401f960a2c241c680ff011a2c0c00f8a270106021c4e48afb032e19b4649806186ee018200fcb09160a0e3400f85e90cce0b9a00fcb0901fe023458182cf003e27240458afb03662be427b8bbf004a110456d8a69013e04741784071992601c2046cb05071a0b9c336866b192622ac1d28afb011a022c07c43a582ca2c140db81b315fa2be41d08a27074a2bfc038834513910e96161840b082e190454e43a18106021407c406180c22bfa173c165160a08de03783a0832f05941d38b0481ff2c14584838d02ca01bc0cb8a9101fe310a0cbcb0516120e340378197046e34dc54e42499392007e00f8b05071a0594618419782ca2c140378bf682cb2c14034831702ca2c1c196832115fe1f9c580417d94d204645814165960a01a40b2819716160cbc0be419782ca0c5c256417d91ae2bfa0b2cb050e122c041918b0b01162bec0418a27160a05942f48667071601bc1d24165804a2f0c56d411981ca2a7404d8cf681f3024c12340cd81ca2a72049ccd714d102062b9858c80cb2364003cc3d0bfd00062a38d4100020b9424c849705da36ec2d68007008e0134033817d0355001e2d185a11a4a001c0668c59001100062d5800100ca125434140658b4a16840008cad0b5a168c2a3849d05da0b9c322844b010206bc4d38064810316942d08cad09ce0ddc02a8197000e17642ee8595071202040da8c4110ee173c04985ec800316b4000851f034d00062d58495070a015465885ab092a151c0c1837d082612041ae844b09d216542ee800118b6139c1c5811907321b14223824901f20592240c2a90051087606d821c88b7168c2208b8e884706cc03f43338a221b2c68f8b87023a33bc16ac8e1072d0ae6308848a84f71a6c1994177895a02da0bac0111121049e2058458801b10240064091929e13dc134894f02ea0a04282809103c20ae44708ce68123) (ReplayFast.packedGroup 6 0x9660a58c9d0939095e00e895284ab1c6438a82030dc1094e39481b3040614c2125c06912821c420dbc26b1a7a084c0db42498aae1b4a123c21d0ca9081e103884a81772f0405d42378072198c15d42298b160d020c0ce130fb20602113c23b050e078a0c9c3f90325087e2878452843b021403e42178a0600b210ac3bf0969049609288b483c715c42308a650f11073e27b837e831728a40e7818b15c1039620280e483b307642fa41a188aa0782070c0e101be003c0f14139815a04343948a5280f3172426982ed00f1021609c828103ee09a40f28cef175e148426780850341084e2c18425107d083e2ba8650841b12bc5324203804e007417c41ff850a01b20fec441176107d63ab8a5683c71e643fd826283b3334c0d7414d8642293a091c77b17c21e42066c0270fb902ee6ce82eb1939019606f8bcc80732fcc0fe803907e61cac24d861303ea251437f81ef0e8a1d343a58b970b360ec423186ce807307f401c826d00ca17442a485eb12722f02032c1fd17e603345f98605148500e60fe8bf30072033405d81e300ca126c381872b03b2226205dcbf303fa00e406680bb1485033660287f8807307f45f98c3702ea1a7428a803901760bd4546403997e607f40ba869d0a2a1b7c380803909fe08243198687019a184c381814d0ce20b64261835b0246319a066c0cd17e607f461b81750d3a145401c82090c661a1c36f870109fe1cac5e08847155a1c0c15885730b1a130c64686150e0907f65f986ff0592175c39c41f58ad615bc38141e38276290c53181db817600e20ecc311182a0f6a0ebcc9d17820f7a0e6c1cd02b6348438d40cd8b261384066872b07e629d45e0870e819b186c2c98b9517e61384066872b182a1b52066c8b30db6075c45880cd0575075e45986db0579072e1b3830c839334e429c41c784f22fba0e0c56111e501e626e8078836f09ac2b6878f107d06d664587128367041c3be419786f633d20c9c2db0571061e629871282fb0b94069417b8ae623ba0bcc2e105ee02041f1417184da00042e840858a1202120b7c50b11ad059e235861c82cb02bc45c4151815e054420140d98e06036439e415187fe136c51584cd03921cac0a882f7021a2044052c299014905460578150812b223c04a414f89b6053a0a8c4db0806053e17183c51ab6237c659414d89fe18ea0a4c21701a502be26f80ae827b11040a8412d8cca0382095c34f0c8904a610a877681e3024407841259a3a037a08ec5fd0233064c290406381fe130c26d84cf02321d442de8063025e2fec3e7855f0afe1adc317820302e61eb208cc4dd09b6130c24784950ea21cac48f810481ff356c26d80ff0ea1045624a810986f60e5a082c2c907ee1ce207fc57b0482356c05c85df099e137413880ff0f9e20c42b183fd0a6503fe2af84dd0dfe1cac1fe857d0d6a18e43028212815f02bc0ed40f38d9a26fa077c28d03ee1e0c214858281d7155c5d840d785ca1472059c57511d102c6539858b150502be26d82ed09a601e2005ca7f00162902053c2450d4902965678ac9063e26f2042c26d03ae15dc143865100f90206002860e80f711ac6b94075851e0a340fb8ceb014a0ba2032c4d101010146122807a809f024401340459936126201fc1f70d6100f6002826e805f1d741828732800b00fc22085a3000a04ec46f8557171e0ebc6de802f00ee130421688db04ae094c2a18495014e171415080f2805f11042d18005007e04ec5c7802f11b612542f18520805f11042d18005007e04ec5c78557178e0ebc60983690692375c017849109b601140fb85530aee1172017c02f0d9219ba017c11d17b1001600283af000a00bc01e80db0bf2136c022c5bd0ea100f622080050aae2f1c01784c1007a34c422085bd098201143ae85c9123e127416c87070ec21ccc3a0859908ce07bc21e83ea808b11042ab8bc7049600f63638050805f11040028557178e1724698803f005e011417b803d01e6093445c8244807b001402282fb0752168c2ab8d31007e0da403b83491bae013c01e841903f9013e0fb828d0aee1dc40fe4045800a0ea422085a3171e34c401f88db093a11bc1b48077069201140338b8502f6370a022c78700a100be22080050b4634c401f8989005e0114027883f01e5013e69884410aae10a402780670a31013e22085a3022e15dc0794045800a34c401f84410b5e0a34079402f9312155c16b80770692375c2d7828b01dd00162d180af01fe00141b580770692375c06b802f008a07dc2d7828b03c603ba022c0d700ee375c10682190a4212ec0e040398dbe04c4380402f807e0bd401740358dea1d6a017c441015e03fc002836b00ee0d246eb802f0b5e0a34391402f806a110405780ff000a01dc1b5834901ae2f1c1ae83850d8e099c0fe81ff05de00e4017804504fe1882022c045047e2972022c04509861b1c39580bd0dae162c107870500ea1c0201ac0af01fe001403b836b0692013c01a844101ae2f1c3638c6504cd013e00280af01fe01dc1b5834901ae0da40fb85af051a1e1c5c28053010e04b42bc86030952148201ac03f015e03fc2e98005088201dc1b5834901ae2f1c36381fd00a600c4084823d08990016057803f0882168c1c0851900ce021c29080050a1200d41068157024a15b41468577102613141334035807e02bc07f84410702)))) (q (q (ReplayFast.packedGroup 6 0x143c22b86691a3a1a6204dc0270e95023e2cf820106e501be2bd808f015201bc0d085030b7e142447a852109c610fc1d985590b3e14fc1c3821080df03242d880a9011e001428180b90342104414e85bf11ea017c2848b8700de21e41fa857b0b3e02b4202844514d6290c5368a7915062a040dd80fd071630840c2809a81930fd42bd8763015a101446640b984da23d42888959189203da057cc530c3e1eba054c503000a02a42208bb10a7614dc09e842f0b8a0a246a589588153110405780051776009c04784b3005a10bc1fa80a9005a157418440af8a122eec0028027011e033c220802d015e144c18440af805a0fd4121857d0d6e1a7c65c84b3015210b43e6885b0ffa0d740b0879d09d502a61d982c90455028607c8738813700b40c8408f811e026c0648cc6813702b42bd80e4811f10fc0758036807b168c2ab803d17d50176057808f029e0172047c05d0113100c01c406183ea1caa02ec4db00ba15d40a8858c80bb136c02e8089092d017626d82ed05ee023a021c03f010a16f4021812f01cd010e042803f047e16f4006800115c634c424c81590a8211b40df82951b9a0182006c00d0086155c62e8458801b000400680430aae1d8a021c001008634c410f82b4808b079c47a40438002067a01fc03f00c6001422c403f80c60004042803f0932125c02180d7008a0a842b985790b7a04bc383872510b21d92022c03f0002126402e817d04d60004022849902321e6202ec08500ba018c243880c80bb010c000803f092e018c2d280850aae07dc06d809b161e0b2c166828f0446086c200825900b9026e0fb8001008a12642d280850aae1a4c08882650152028404d85b7170a02e2088c0010232126202ec10d00b9036e0fb8001007e047424c40d7800209ac57180d702b207dc29740d78002011424b826b15c6035c4af8d8b04be1e64163811a81af000424c84970b4a2b8c042855703ee15e412e87a1057e257405481b918b2220c09c4043855200fe000854f008617f408c85c90a9e010c2fe816d08d211b42a0854d00c6169400080850aae045c01f80d70de2244201fc5bd000a00fa06bc08500022b8c06b875d062209ac6bf8db50472055411f895b1065035e00780d6808701dc0318085022a121c06d80690222155c47b8001008609144088abf0a462b02021c5410002163405788b907a2127c09b806900861504000858d08d211b445c831107a204ae068872a81b709ac2a784690a8215340008ae3010a368c21a80db1a6e12fc45c80a6822b11a4031800110c5018e000821e801b2ecc5d04001822a018c00684950002066c0e7400180c600042ab882d0a3e16d41bc81aa822b003424a85b3034a0e12087c24502c9018e031810f04ae1adc317800d025e0822087c0630002137426d84cf010a04541358005036e09243cb8401170a11640aa810f0e522b5a08ac71309b6021440e84db001a04bc629862d03e2133c3ae8063092a124409a813709ba155c433846702ba04542b5812b0b960ec4429415d8aca2b7a095c4111b722ddc10385770c0504561f4827d0f2d039e394870703de1c9457b87188173039c087844c801b021405c8115093a0574236808109b613745e9800d022a127405c815d08da02045e980ac822b0bdc05682f709b6021426e800d848a003207bc1e71b5d02e605c84cf022a040c07b851f035e06a42d9816b083a0e0205cc115017203de095838106de147c07b412b8b66147c0d7411589ba133c08a849d02d2045426e802909b6065a08ac4dd0052136c2678085080e305408a41038206136c0958515010a08fc0b2c0ad01c904ae26e82668207137426d840709ba040c2d984b109ba133c4ba84db010a045639582450da9040e26e85150aee133c4ba85110002155c5f58503022a06040d381ad110e040a08ac12b0052077a05cc51f0555021607f8d5b010a059405c895900aa269c5d683968173155c13680010b6a03fc6ad84dd010a07740b881c103fe011c08a80b9174605dc39541c181fe356c26e808505ba09b42ab8069073a00040ee85b5008e04540cbc40702050596136845a8247155c0fe81710aae140c288859f1ab6136c287824705120a0c2e0818112b1032610e802e811f08f441b404190e208fa017c02f006e0592019c2c90e720104389402f84f200dc2cf85770aae00cc017808f0922154c60988df077a13d4278851113021e7c13f8260811f00dc27a84f10066070c017857712ea167c2ab808f17760a1c32d80ad0206123c2a9862b084208cc69e82b10191023e27a84f1038625d40478103816e1caa047c27f0aae023c1378196811f00dc27a8797038615dc017850304fe2e1c28f84c3011e2894081827b02fe09c409181c10dc509ee2cf855704c309bc5f541c384c213d4014850311ea01a424988f500d2098427a80290a06127460981c284c313d464e40338aee00bc13d84950aae15441308033182623d40348503038509ee2a784cb0939088613d872a805f13d414284f112ea00dc3cb824504422cd400e802e850b143c179427f907e23d40028bb284f300dc27a840083eb07d419c833d0646267a131c5710ea100de17b8036842b0ca4395403784c6250c10a803704cf136c20340378aae098c30683b30c3a127c2a0803704c1098e281850f06be2f4a130c59f0b0909766ba86a904ad) (q (ReplayFast.packedGroup 6 0x1be00e874080c7131c39540598aee0a34409850903ee167c1358c3900c6047421482130136037a021c01d0ec1003608180430a1200340008135026e05f402c857710262ddc5de80a680a300740178516809f0ecc3a24025805217bc0ec401d803a013c012401d804a095c35b8675003a143439c401d803a009412b86b50cfe0084515800502f21cac3a687450a060bf43a9401d803a1d2a012c02500a2007407f874a804b0144037801d0e9604640124051812616f423582a9004900d621f8124804f18343a2401d804e095c35b8675003a1cac0288035000a1d143a48738806b01446b4803480a3009c027c2570d6e18bc0da401d8042009c12b86b70c5e0074028804f03690146056857b048a039200ec02101ae009c12b86b70c5e1af400e803500a2356c32c84d7170a042c6458cef05021c5a028c0210af60b24013801d048a11cc08680ad08f608c45294035840600d401382570d6e01442328c8680a3014401382570d6e18bc0278c8b0dc100d6028802704ae1adc346801d00de11ec6468035040602bc028802704ae1adc27d86b516fe1a7c076826903ee1cdc07886ee81db02bc3a2802704ae1adc27d86170dc102be01382570d6e18bc23d8005015d02762a4809c819310b43a240b99a1e1d12028c47b00a2009c05c825680a311ec028800501f61d1401382570d6e03241fa80270b4e095c35b8c8701da04143c040ed84ae1b0432986b70c0e007407641058d6a2dfc33d40fb800a009c12b86b709fe054a076c0fb020e03b415240fd862e162c43889750b16167c29082af1822008c1e8876c81db0a7c07640f9965a2c9c20b8a9e8007000c0a68a4a81d726ac20b89e2816f02dc1aa872a811f03ac04740ef81d61d8a073c0eb0301036e0758250815703ac077409f81d6186204ec0eb07d9026e07581fa813303ac222409581d6045a048c0eb0c9501ee075812c80f303ac25e403d81d6223a018c0eb0241008e07585b480430c1c03c802101361d42010c0eb05d6110c010872d05c2027c0b180310c4a008c1ab84c307fe0fa402b837d000200f45bc8361015604fc063809900f609140868009049e2a4c2bb83c30a6a116454c8155072211dc294407b81d606245e389a703d500f6010872d02c60bac22180310c4a0ffc02b80151ab215243458175002a058c122810d017e1132018c03105d6110c1be82e10a023492018c0eb00421cb402a805708860bac1be85a30c1a0ecc15b82df06d20e4c00d83e70d1609140a1809d0129008608d82eb0ede0084306872d17a2168c06383c301d600c42bb8509042100860108141119d008622182eb007a0f741d5872d02c603e4010809106fa0d7403d85030a6a036c057403d81d61cb40b182eb08860df41b6803101fa0d54279809f0b420f3c2a9857708b2156c1ab84c307d22ffc07c80210122356401e88df00f60bd407381550bb61c4a07ec0eb01fa36241ad83cd06a503e6175844306fa0db41fd893907fe03e2010c0eb020a0bac221872d02c6168408a802107ba09141f684390459008608282eb08860df41b6872d02c600841e680f981f20f3a010c0eb0e5a2ffc175844306fa0db404f81630b42139418b84f3038a154c08d8d4d04a619dc010411b89ea04ea08ac4430b4203ac342402195662aac4d8802115690416175844309ee0df207cc0fd06b5036e3a2862d0c6e1a04360841b04ae055204fc55116ee00c467f409597ea343c04f80dc807b335c05f83b707b900de008801308f100b6330872a804b04542bd872b006e0094021802d01ae0fc416480f910921cfc32386e6804b1cac08a803707e2035c2bd846b004a021400080db092e140411f8295029e305459181b11671009601280370e56130c08240258a0203ac08a888d08d6168401b872b07e2305401e8521004a046c04a403d81ae1e4c44682d9007a16043a286b70cea33ec39c4037822a00dc0ae84cf02b211ac48f8c13062212542bd8443055a1cac12084070d7500de08a8159006e110c02c8c1d15b900de08a8159006e1bdc0aec0eb022a2c3c0ac82e311be059c0ae854d0a8e15041b2805882bb187408a4159822a15ec021800102cd03a607580e90da1054e064874482a303ac5e34115804e359c5fe8114829f130c476812f0e56140c0a784c90e4a1d9439485d50e31053e26188ed025e1d7400e861f0e0504f61a0872a82730b6c395411d81d623da081c03702060b8a066c23b0a960334113411b911a0dd45c4411989ba172415484d305da0b9423581530d6501462bd80930a060142049c093022b009c38040938416009c40b809304160892049c093022a128464b856306b215fa08ac093041616f428985010416009c10b886c812709dc35584c304ee158c0494111865a1caa07ec39d0fe903ae2ac80ad0aaa101468288cc81cf271c55780c3151d038621e820481b702140b9804281af1ce411283f5003a03e2068c2630aee0892067c22901a103362578c6c814328a40c583a3145901be0378085014103262cd86488143140c01683f500de00dc05040a9873e1712037c50300de02a412b807d01731adc31780ae81531424016806f004e090c05c86a705ea02a205cc027019a15f435b862f1ad902be17a8186815300b41fa857d0d6e18bc057406f81520a0c134806f0a060e5407080df002a2f62054c06f0f0a) (ReplayFast.packedGroup 6 0x37661b8c0507b9027e049809f0187037406180df16b9030e0618041008627b206ec0dd00ae011403789e081bb03744f5807513e5037e5b3806513f9030e4f28a9b01862b12049c4150b9a01142ee407d80fa1052043c087014a037c0728041012626b2072cb55082e2a9206fc057008a03aa052c0a500ae01144f440a593f601045ad4087810e195c02c80a481bb016402f8b5281b709ac0d940d788fa353a06ac4d5015d034e05784d5062503462fd80ae819f138405740cd80ba02ba064c5f100f7013c03d405b83e6016a059c05f14e1020e04180f900b2182a04bc0390b16058c68d8bc11a06012415e800f012e2922055c215159502a632e89b700da26d2053c0830c16017c59b8aa1082e2cc2052caa916e2105c5b640a193422a1c02a8a7e812727d420b89fa812300dc4e7408381062cea047c3150dd2005c00981468113022453b408d933a01945384089811229bc60a8a7100de29ca044c04514e5021e500833f135d02160428acb15aa01544db4085810a017c03789bc810b26d402b8ace81072cfc20b8aa280fb173c03785dc80f700340644077809e00341ec401b803601da03cc3030e5501d618c872a80df0c8c395406d86421caa032c31f0e55017e192872a80b30cc43954057867a1caa02ac32b0e55014e19a872a80a30c9c3954045865e1caa021c31d0e55010619b872a807f0fe4395403b86361caa01bc33b0e5500c6182872a804b10c43a2401d88661d1200dc36f0e89003621f8744800f004431e40058106092a001c35107c100060018007000a003405784e10a1225d4057805d0006001c00e85030b8601dc00684e10002006c2c58025005f1cac09d8c9d05ea03ca012c58b0e560d042e9837e803702bc2b88003003625a200ec01d01a2171200ec0d10152115a00dc003000e140c0008395050609a400280d100f61da2001c001001a1424017801d000603342714003801a006c2cf8023003a0004017850904de138c41f81f7051a003400e8503000200bc28885770a12167c4ba80030b1609340dc842901290076281800d09c2130c000802f003a039428480ed00a2241c338401b8a060004017800d098610dc00d84e1008600c400e401b800215dc28185b300360034284802f09c6162c3478b87027625d4395859f0a3e100c113810d03c60f442e180cf0132174c05081b30345006e28489750a060004017800d00071cac2718039021a006c2e98049178200440078037041a01d406e8002803704ec17a86d68003140c00085770ae2009400340018002001c135801b01ee23d2000c03f007601040068001003a110400684c311ea01541c282730701010601f800d000200ec00e84fb0a1203b42cc84c301ae010416c898e808300340008059098600ec00e803f01ae2eac097851f0a1214442cf84e30042039c5f4865f034d00ee02c800d09c21cac284807d12ea04343a68811007500fe02c807d001a142402184e10e5625d4086845f10c200ee1f98305006b2ae42c58acc80670294395400d8076001c28885770a12167c28780330a0623d4006852103a607243d581e103ce00fc122858d016602644ba876d07aa0182006c00700ba00bc091800c806700ec290850f0a221eac01a83e911ea021c28480410eda0b6401940418dd20aca01fc58f04aa010c072818f012500ee10f803a806b142428780348077034401d8045008200fa022c5210ed207a45d0403f8b1e02ba01dc577107e02ac2d98521007614442bb828d0152140c0368087003200f60408380807715dc14685030a2207dc284815717b208e469b85ae806b0b04110403181ca2eaa003c031000e02bc2b8817f052606fa018c0af0ae2142401c803111d21cac01a80fd0b1d00d60578571006223a406080070b3e00d442881e10a06023c01d82a7022500ee01c858b00ba262c1be81990c86113201ac06911e900c6057828509c20222003c441006200d428180af0ae2143c02e8509007a144410c813b008a23d401d88e100a608dc003805f00f210ba01dc03d015e15c422080450a4200e42c5803f0a12104402e859f00761cac281838504b6015c03c842f0b8608dc68d8cca80af0ecc2014045806209bc077403d8a3e02bc22085710b3e00f42c7403f888202bc2cf880b0c5200f601e823c806302bc220859f1ac615c401a85030a1e0174288804500da06fc02a8381070a06a46eb8d1d0062360201dc0db062100d628180af0ae202441d98b871a3e00441dc805d088203bc0ca819d10160bfc1c240259ad2009200dc26b007e001468e80d300ca020400d8057007500960878025014e1cac042801d04da10243cb808d0bd6008c056806f03260b6c097810914f900960c480a701aa00d403e845901be09b42e8826d010a17b401285a881ab029c0f280850caa14840e884e30a12110c0a8829a814f029c0218101014e010c042895900aa040c0e740a7810a007413681e50a42130c053895901aa03da053c0ff07320e7c053800508e1029e07f81e501f609c42878085003a1484261865901e203b436e856b01be18c4053410385de0a4207fc0f109ca047c07dc10b19dd03560af80d481e3135c6ad403582a202144a7828102da33bc01a8baf05a9007600e875881db00743ae40e5803a1ae206fc01d02a9035e00e86a0815f00743a840a7803a21aa049c01d0de5))) (q (q (ReplayFast.packedGroup 6 0x3c0618013001a013c013808f006a032401b800507aa01040308d370039010606180c9004e00141ea80b91a6e018201bc5f1008201ea01ac7530e26004c013804f001a005c1eb807f006a037406d8275013d00d6006804f002e1c2c01a80768027023c05780ef024e2b4c0098047158e005c08880590886075c4dc401381de049c5698c9d002626ec00b803715ad004e00780c3019202bc64e8127009201340098b6500ae27c2026cb711402017c5b54049873a235a023c04716e22d6c05280431a022d92023c047008a02940378d0116a1011e5b0805900ea28046808b6a80830e6c22e40359abe02e2017c20b001d007e2b385b8800704a40014019818a000a00bc05d00050056061800e802701bc02a89fa802300d4055400f812e000a004c0ad011e03340c1813b01de0bd45284005800602dc02e812a80070004049801f018603dc00f80050026100c0618003001e002400a801903f20c445f2813d07960252007c0130806000c00f8005005611ec061806b0d460c4c00785070131003e009847b027a0664226400982ae002400f8157013a004c2018003000a00ac23d80c31a6e02fc00b80a3013602341888915005e04f2004c01f0186040a002c01f0186012c02480670022003c0ab80bf014e2f92001c01f0a9216ac0048005000603e2015c0cd0e95007e060801e804b021c012401f8026007c059808f005600a45e08049004e003c6ca8a488057024c009801f016600ac07183d5062204f2015c08f0899007e056808f01de294a009c0d100fa020c015801f00260134045401f808e00a400980eb01a2035c020808300e6030c036808b116201c436d80670f8e039c59b80a902b604041c680f5003e06f40ea408b80da044406b8b250212034a023c0d1020a035a015c0910441004e06880eb00fa035c02080c300262c542568083166a0e2c0488075165622c436d80e7157a00ac590401381ae01f40418091011601340238b2b002601d42ce410581060246085810500e2024459a410b8216044401b89cc82172cac02c89d4821301b41ce8b24820b01b402f89d4820708d4053c22f03ee029a080cb1f00da2c8206dc10101b600dc03689da820327745a382151695036e4ef805f169102a655e806d157100d626180a9006e017c01a40af88921d4a055c9b701562b4201cc0d10071002e056800a800f001c06d4035806a02ba054c0a9015d03fe003863e81fb05ec05740fb800e06ca07ccc55015d03de5d380ae81e7001c11840f1800e14c2077c007102103b6003881e81d72e5405740e7800e24da072c8e9015d037e34b80ae81bb001c5fa40d997ce02ba06bc593015d03262c680ae818b161c05740c38aea02ba05ec573015d02ce1ff80ae8163001c39040a7800e0a5a050c4d9015d027e003871e80bb162c05740418b2202ba01dc613015d002e057803b09c2001c05780410076020c39c83ad00ba0b2411e867717ce0fa41e0867d0c6e06d404f81f704d614840f3800b041e097c28588d48017001c057804100ba0b2401d80830cee2f9c1f48739075a0f0404f852103ce19f431b81b5047a32543c383b5073a002a04fc13b05ea2982029c47f01ad010605783fb007702bc0208a87016200ec0298a7f042a190c4d0405380763054057804109aa2a1a01dc0af0106010454380b10b1629ec029803b134229fc01485fb127e0dfa020c041098629fc050805100862a0c6138a7a808318d453d80411a02268204bc0070479023e003810c803b1e3400e408d815e001c00a8157052e297a044c0010ea5020e0038083011202343aa408997322aec0448b3d018a023454a4089815e02241ff80ad14e5023666b8a7281132f045394083821a2aea03fc82b019101f63b380ae8073110c60a82d0804f32745e08026805b02bc02e873a800f02bc02e874b000e00b401c82c900fd00e6057800705920174000874311e201f42cb8cda805b02bc0168083007101fe057802d0476175c37f402d800e02b4049802d00fe029c00f80891ab629dc3a684a314e237341ce8017029202f452e808f03b628fa044c0af09c201fe057802d000e02b4049803907d2025c044899d013e29c4046803101b100b60578007015a024c636807f012e2674539809f005901fe03f80ae814f024c0e6409f80e229bc02c8a72812f3274025804914de29cc034801300ea0c3c538407d8dce13fc39d402d81662672003c0af000e08ec06080af00720ffc003823b005a1b0c5d782b1038e044a016c0af00fa00b401c83ff000e32742c583d502de0182041c58b1ab501f6057803907fe00b460a8007193a162c03e8083055e044a041c0af000e198c01c4007815e00e401683d107fe024c60a80070052020c68383771af600043e388a9014e01ea041c0af007200b41e8826d012e1f2a003c0070105025e057802d00720ffc64e8008800f02bc01c802d07a21034136805d03ca0c2c0a880068127220c0574083815e00b401c83d500ba04ec04f402d815e00e41ff802d012e02bc0498027005a135401c858b07fe0004093813d0be20c4400b8d950105024e057803907fe00b426a80e30622162c09e402d815e00e41ff8ce9015e00e41ff80930b1200b204fc2f514b9024e057803907fe163c04982b10b6631b413480dd013e030c2f8839b00f622a40434093815e00e41ff80930ba1) (ReplayFast.packedGroup 4 0xf1c33c86730d0e1a445bf8489094a129c0998079083e016c2dd4011816212dc38a400d800a1ce2003c6ad0a5614b45c14005800e0034280800508860b8401e4007800e004c00880050886047467f86f91a0d001e008800d017a032400383d5018e038c1e980050a0202041c14007801a00ec5e08011001a02f406483d500321d1c047803b07a600740e5803301e2001400381310b4a004c13580e901c60004280808101da117403d844900350076006803b00d2300400e40198022003405e80c907a6006200ec00d0076004405e80c901c60f543b685f10a3620540438036801b00840068c11001a00840a58029003a0c4c0088005004a03fc011803115e628dc58c818d1c3a03ea012c021003a0c4c006808f004a009c565805100862b446138ac4804f023c022806f193a2b0a012c08f00222b54567806d00ea2b646138ac88047018c06680f0803b00840068069009500360108975011e0044042800d0002049c0668021002203fc07880af0062018c5b5400d801a0e7c000845c803300142d280228027004c02780110a86000409380c9079202cc1db80df0eda17c46ca8024802700442a180c9016633a2008c01901ca023c008801700710046009801701de004200dcaeb138e01945784013802e02ea006c005003601ea002c0010042)) (q (ReplayFast.packedGroup 3 0x2962004c0050e72001416480d107d2140406a808f0272002402980e080130384001c005015a03cc52d400180120004250800f0112033405880130e02030c0058011087a041c13581f7000633742fb864f0196230c1514013819a15a40584009800a000406680090dd9003e002802d0003003400282c90001002e1f480d9007d0006007801500021d4c017801301b20fa40038053000a002c067852101b20fa400087530aca118c66e80070d2a1b6425284a7003e16ec180838b08a2006416c84830eda211465b8a66803306f4138814519ba17dc6a7841f1a2607b464c823918fe02d46b040138aca118c0318139007e) (ReplayFast.packedGroup 2 0xcd001200ac00080a10a02001407e83e9011e0034003805300050006000874c801303340044005800a0b22004c74b000a002439c813900160fa400b808f000a0b240008739015a03fc102805314b5002e00280010e7202b404780ff07de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23503 : (runProg 6 (evenMask 217) (s23503,get4 s23503 0) p23503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h48 h64 h76 h78 h79 h84 h90 h102 h104 h107 h112 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u10 := (R u26 (R u14 (R u12 Z452 12) 14) 26)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s23503 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5568 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1282 u90 90),Z6881,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2289 u107 107) u112 112),Z3447⟩,⟨⟨(R u7 Z344 7),Z5978,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1580,(R Z7154 u10 10),Z1580,Z1580⟩,Z2576,Z3733⟩,⟨⟨(R u7 Z725 7),Z6302,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z7590 u28 28),Z1765,Z1765⟩,(R u120 (R u119 Z2852 119) 120),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R Z1075 u69 69),Z6632,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1378,(R Z6899 u10 10),Z1378,Z1378⟩,Z2322,Z3530⟩,⟨⟨(R u65 Z424 65),Z6040,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7355 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2613,Z3805⟩,⟨⟨(R u65 Z847 65),(R Z6382 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z7737 u28 28),Z1823,Z1823⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z6743 u10 10) u104 104),Z1114,Z1114⟩,(R (R Z2052 u38 38) u48 48),(R u126 (R u121 Z3155 121) 126),Z5303⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5772 u48 48) u112 112),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z7048 u10 10) u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u126 (R u102 Z2382 102) 126),Z3594⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z6130 u10 10) u28 28),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1663 1),(R Z7451 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z3864⟩,⟨⟨(R Z915 u90 90),(R Z6456 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,(R (R Z7761 u28 28) u104 104),Z1846,Z1846⟩,(R u121 Z2955 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z6799,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2159 u10 10) u58 58),(R u119 Z3255 119),(R (R Z5447 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5843 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1496,(R (R Z7090 u10 10) u104 104),Z1496,Z1496⟩,Z2507,Z3651⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z6216 u104 104),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1740,(R Z7512 u28 28),Z1740,Z1740⟩,(R u120 Z2709 120),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z1032,Z6528,Z1032,Z1032⟩,⟨Z1888,Z7815,Z1888,Z1888⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨(R u120 Z1217 120),Z6856,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u43 Z2194 43),Z3359,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5580,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z6887 u10 10),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,(R (R Z2294 u76 76) u112 112),Z3454⟩,⟨⟨(R u71 Z365 71),Z5988,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1588,(R Z7192 u28 28),Z1588,Z1588⟩,(R Z2584 u58 58),Z3763⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z6316,(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1794,(R Z7594 u28 28),Z1794,Z1794⟩,(R u120 (R u119 Z2856 119) 120),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨Z1080,(R Z6656 u104 104),Z1080,Z1080⟩,(R u7 Z1981 7),Z3107,(R (R Z5270 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5680 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1385,(R Z6972 u28 28),Z1385,Z1385⟩,Z2334,Z3550⟩,⟨⟨(R u65 Z431 65),Z6068,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,(R Z7390 u104 104),Z1637,Z1637⟩,(R u119 Z2640 119),Z3833⟩,⟨⟨(R u65 Z854 65),Z6404,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R (R Z7743 u28 28) u104 104),Z1827,Z1827⟩,(R u57 Z2941 57),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R Z1125 u118 118),(R Z6769 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5421⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5785,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1461,(R (R Z7058 u10 10) u28 28),Z1461,Z1461⟩,(R u43 Z2413 43),Z3611⟩,⟨⟨(R u12 Z564 12),(R (R Z6150 u10 10) u104 104),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1692 65),Z7466,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2674,Z3874⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6468,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1854,Z7778,Z1854,Z1854⟩,(R u121 Z2959 121),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z6808 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2163,Z3318,Z5472⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5849 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1530 126),(R (R Z7097 u10 10) u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2535 121),Z3689⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z6240,(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨Z1746,(R (R Z7526 u28 28) u104 104),Z1746,Z1746⟩,Z2738,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R Z1049 u5 5),(R (R Z6552 u28 28) u104 104),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u102 Z1899 102),Z7828,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3031 57),Z5212⟩,⟨⟨(R u120 Z1228 120),Z6860,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2242,Z3380,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1359,(R (R Z6891 u10 10) u28 28),Z1359,Z1359⟩,Z2304,Z3500⟩,⟨⟨Z387,Z6004,Z387,Z387⟩,⟨Z1597,(R Z7217 u28 28),Z1597,Z1597⟩,Z2590,Z3780⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),Z6340,(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7648 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u120 (R u119 Z2860 119) 120),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R Z1102 u30 30),(R Z6684 u104 104),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u7 Z1992 7),(R Z3120 u128 128),Z5290⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5688 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,(R (R Z6996 u28 28) u104 104),Z1389,Z1389⟩,Z2345,Z3566⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z6092,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1644,(R Z7413 u28 28),Z1644,Z1644⟩,Z2649,Z3841⟩,⟨⟨(R u26 Z882 26),Z6416,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1831,(R Z7748 u28 28),Z1831,Z1831⟩,(R u57 Z2946 57),(R (R Z5134 u20 20) u84 84)⟩,⟨⟨Z1129,(R Z6783 u28 28),Z1129,Z1129⟩,(R u57 (R u43 Z2095 43) 57),(R u126 Z3206 126),Z5426⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5819 u48 48) u112 112),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1475,(R Z7068 u10 10),Z1475,Z1475⟩,(R u43 Z2420 43),Z3616⟩,⟨⟨(R u14 Z603 14),Z6172,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1700 65),(R Z7479 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2694,Z3878⟩,⟨⟨Z958,Z6484,Z958,Z958⟩,⟨Z1864,Z7800,Z1864,Z1864⟩,(R u121 Z2963 121),(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u119 (R u71 Z1175 71) 119),(R Z6842 u28 28),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2173,Z3326,(R (R Z5490 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R Z7130 u10 10) u28 28),Z1553,Z1553⟩,(R u121 Z2544 121),Z3696⟩,⟨⟨(R u7 Z710 7),(R Z6256 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z7549,Z1752,Z1752⟩,(R Z2745 u55 55),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z1056,Z6576,Z1056,Z1056⟩,⟨Z1914,(R Z7846 u104 104),Z1914,Z1914⟩,(R u121 Z3045 121),Z5220⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6866,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u43 Z2250 43),Z3386,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5633 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1373,(R Z6895 u10 10),Z1373,Z1373⟩,Z2313,Z3519⟩,⟨⟨(R u65 Z415 65),Z6020,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u79 79),(R Z7254 u28 28),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R Z2608 u118 118),Z3789⟩,⟨⟨(R u1 Z823 1),Z6368,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z7716,Z1819,Z1819⟩,(R u119 Z2866 119),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z1107,(R Z6731 u10 10),Z1107,Z1107⟩,(R u119 (R u71 Z2019 71) 119),(R u62 (R u57 Z3129 57) 62),(R (R Z5296 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5761 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1393,(R Z7027 u104 104),Z1393,Z1393⟩,(R u62 Z2354 62),Z3572⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z6115 u10 10),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R Z1656 u128 128),(R Z7446 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u119 Z2656 119),Z3860⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6432 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z7752 u28 28),Z1835,Z1835⟩,(R u121 Z2951 121),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u7 Z1141 7),Z6789,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2126 121),(R (R Z3232 u55 55) u64 64),Z5435⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z5838 u48 48) u112 112),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1481,(R Z7078 u10 10),Z1481,Z1481⟩,(R (R (R Z2450 u79 79) u107 107) u112 112),Z3642⟩,⟨⟨(R Z625 u5 5),Z6192,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1712,Z7484,Z1712,Z1712⟩,Z2700,Z3882⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6508,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1869 u104 104),(R Z7808 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z6846 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2185,Z3341,Z5497⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5968,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1566,(R Z7141 u10 10),Z1566,Z1566⟩,Z2556,Z3712⟩,⟨⟨(R u7 Z719 7),Z6272,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1756 102),(R Z7568 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2770 u118 118),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R Z1070 u69 69),Z6596,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u102 Z1959 102),(R u121 Z3059 121),(R (R Z5228 u48 48) u112 112)⟩,⟨⟨(R u121 Z1276 121),(R Z6874 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u12 Z2257 12),Z3437,Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5571 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6884 u10 10),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3449⟩,⟨⟨(R u71 Z361 71),Z5980,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1583,(R (R Z7163 u10 10) u104 104),Z1583,Z1583⟩,Z2579,Z3737⟩,⟨⟨Z758,Z6304,Z758,Z758⟩,⟨Z1768,(R Z7591 u28 28),Z1768,Z1768⟩,(R u120 (R u119 Z2853 119) 120),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z6636 u104 104),Z1076,Z1076⟩,(R (R u102 Z1975 102) u118 118),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5251 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1379,(R Z6949 u28 28),Z1379,Z1379⟩,Z2323,Z3545⟩,⟨⟨(R u65 Z427 65),Z6044,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7357 u28 28) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2623,Z3806⟩,⟨⟨(R u65 Z849 65),(R Z6384 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R Z7739 u28 28),Z1824,Z1824⟩,(R u57 Z2938 57),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z1116,(R Z6744 u10 10),Z1116,Z1116⟩,(R (R Z2053 u38 38) u56 56),(R u126 (R u121 Z3156 121) 126),Z5308⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5773 u48 48) u112 112),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7049 u10 10),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u126 (R u102 Z2391 102) 126),Z3596⟩,⟨⟨(R u12 Z551 12),(R Z6134 u10 10),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),Z7461,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,Z3866⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6460,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1847,(R Z7763 u28 28),Z1847,Z1847⟩,(R u121 Z2956 121),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z6801 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2160 u10 10) u58 58),(R u119 Z3257 119),Z5453⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5845 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1497,(R Z7091 u10 10),Z1497,Z1497⟩,(R u57 Z2509 57),Z3661⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6224,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1741,Z7518,Z1741,Z1741⟩,(R Z2716 u84 84),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1038,(R Z6536 u28 28),Z1038,Z1038⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z7823 u104 104),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u57 Z3022 57),(R (R Z5189 u20 20) u84 84)⟩,⟨⟨Z1222,Z6857,Z1222,Z1222⟩,(R u43 Z2198 43),Z3372,Z5509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1341,(R Z6888 u10 10),Z1341,Z1341⟩,Z2295,Z3456⟩,⟨⟨(R u71 Z366 71),(R Z5992 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1590,(R Z7205 u28 28),Z1590,Z1590⟩,(R Z2585 u58 58),Z3775⟩,⟨⟨(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112),Z6324,(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112),(R (R (R (R Z806 u76 76) u78 78) u79 79) u112 112)⟩,⟨Z1797,(R Z7595 u28 28),Z1797,Z1797⟩,(R u120 (R u119 Z2857 119) 120),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨Z1082,Z6664,Z1082,Z1082⟩,(R u7 Z1984 7),Z3117,Z5271⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5685,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1386,Z6978,Z1386,Z1386⟩,Z2336,Z3551⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z6076,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1638,(R Z7401 u28 28),Z1638,Z1638⟩,(R u119 Z2644 119),Z3835⟩,⟨⟨(R u65 Z856 65),Z6408,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z7744 u28 28),Z1828,Z1828⟩,(R u57 Z2943 57),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R Z1126 u118 118),Z6771,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2083,(R u126 Z3198 126),Z5423⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5788,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1469 u30 30),(R Z7061 u10 10),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2415,Z3613⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z6152 u10 10) u104 104),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R u65 Z1694 65),(R Z7469 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2680,Z3875⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6470,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1858,(R Z7787 u104 104),Z1858,Z1858⟩,(R u121 Z2960 121),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u119 (R u71 Z1171 71) 119),Z6835,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2164,Z3321,Z5487⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5852 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1535 126),(R Z7114 u10 10),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2538 121),Z3690⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z6244,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R u102 Z1749 102),Z7543,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R Z2740 u55 55),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z1050,(R Z6554 u28 28),Z1050,Z1050⟩,⟨(R u102 Z1902 102),Z7830,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5215 u48 48) u112 112)⟩,⟨⟨(R Z1229 u84 84),Z6861,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u43 Z2244 43),Z3382,Z5519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5625 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1364 u28 28),(R Z6892 u10 10),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2306,Z3501⟩,⟨⟨(R u1 Z398 1),Z6008,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1600 u79 79),(R Z7249 u28 28),(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2596,Z3784⟩,⟨⟨Z811,Z6350,Z811,Z811⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z7692 u28 28) u104 104),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u119 Z2862 119),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z1103,Z6704,Z1103,Z1103⟩,(R u7 Z1995 7),(R Z3123 u128 128),(R (R Z5292 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5691 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,(R Z6997 u28 28),Z1390,Z1390⟩,Z2346,Z3568⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z6108 u10 10),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1649,(R Z7424 u28 28),Z1649,Z1649⟩,(R u119 Z2651 119),Z3854⟩,⟨⟨(R u26 Z884 26),Z6422,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1832,(R (R Z7749 u28 28) u104 104),Z1832,Z1832⟩,(R u57 Z2947 57),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6785,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2115 121),(R u126 Z3209 126),Z5429⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z5821 u48 48) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1476,(R (R Z7072 u10 10) u28 28),Z1476,Z1476⟩,(R Z2425 u48 48),Z3619⟩,⟨⟨(R u14 Z609 14),Z6176,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1701 65),(R Z7480 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2695,Z3879⟩,⟨⟨Z961,Z6488,Z961,Z961⟩,⟨(R Z1865 u104 104),Z7801,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u121 Z2964 121),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z1182,(R (R Z6843 u28 28) u104 104),Z1182,Z1182⟩,Z2175,Z3328,(R (R Z5493 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5956,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R (R (R Z7132 u10 10) u28 28) u104 104),Z1554,Z1554⟩,(R u121 Z2548 121),Z3707⟩,⟨⟨(R u7 Z713 7),Z6260,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z7550,Z1753,Z1753⟩,(R u119 Z2757 119),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z1058,Z6580,Z1058,Z1058⟩,(R Z1923 u69 69),(R u121 Z3046 121),Z5221⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),Z6867,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u43 (R u12 Z2251 12) 43),Z3388,Z5550⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5634 u48 48) u112 112),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1374,(R (R Z6896 u10 10) u104 104),Z1374,Z1374⟩,Z2316,Z3521⟩,⟨⟨(R u65 Z418 65),Z6024,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1605 u79 79),(R Z7267 u104 104),(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2610,Z3799⟩,⟨⟨(R u65 Z840 65),Z6374,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z7723 u104 104),Z1820,Z1820⟩,(R u119 Z2868 119),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6733 u10 10),Z1108,Z1108⟩,(R u71 Z2021 71),(R u62 (R u57 Z3130 57) 62),(R (R Z5297 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5768 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,Z7031,Z1427,Z1427⟩,(R u62 (R u14 Z2358 14) 62),Z3589⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z6118 u10 10),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1657 u128 128),(R (R Z7448 u28 28) u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u119 Z2657 119),Z3861⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6440,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R (R Z7754 u28 28) u104 104),Z1836,Z1836⟩,(R u121 Z2952 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),Z6790,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2128 121),(R (R Z3233 u55 55) u64 64),(R (R Z5436 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5839 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1484,(R Z7080 u10 10),Z1484,Z1484⟩,(R (R Z2451 u79 79) u112 112),Z3644⟩,⟨⟨Z644,Z6200,Z644,Z644⟩,⟨Z1726,(R Z7491 u28 28),Z1726,Z1726⟩,(R u120 Z2703 120),Z3883⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6512,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1870 u104 104),(R Z7809 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3018,(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R (R Z1208 u20 20) u56 56),Z6849,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,Z2186,Z3351,Z5501⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5972,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1568,(R (R Z7147 u10 10) u104 104),Z1568,Z1568⟩,Z2560,Z3713⟩,⟨⟨(R u7 Z720 7),(R Z6276 u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1757 102),(R Z7578 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u62 Z2777 62),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R Z1072 u69 69),Z6604,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u102 Z1968 102),Z3071,Z5233⟩,⟨⟨(R u121 Z1277 121),(R Z6875 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u12 Z2258 12),Z3443,Z5565⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5573,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R Z6885 u10 10),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3451⟩,⟨⟨(R u71 Z362 71),Z5982,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1584,(R (R Z7164 u10 10) u104 104),Z1584,Z1584⟩,(R Z2581 u58 58),Z3756⟩,⟨⟨(R u14 Z761 14),Z6308,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u43 Z1773 43),(R (R Z7592 u28 28) u104 104),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 (R u119 Z2854 119) 120),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨Z1077,Z6644,Z1077,Z1077⟩,(R (R (R u102 Z1976 102) u104 104) u118 118),Z3105,Z5254⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5665 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1381,Z6955,Z1381,Z1381⟩,Z2325,Z3546⟩,⟨⟨(R u65 Z428 65),Z6056,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7372 u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2634 u55 55),Z3823⟩,⟨⟨(R u65 Z851 65),Z6392,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z7741 u28 28),Z1825,Z1825⟩,(R u57 Z2939 57),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1119,(R Z6746 u10 10),Z1119,Z1119⟩,(R (R (R Z2054 u38 38) u48 48) u56 56),(R u126 (R u121 Z3157 121) 126),Z5309⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5774,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7051 u10 10),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2401,Z3609⟩,⟨⟨(R u12 Z553 12),(R Z6144 u10 10),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1672 1),(R Z7463 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,Z3868⟩,⟨⟨Z917,Z6464,Z917,Z917⟩,⟨Z1848,(R Z7764 u28 28),Z1848,Z1848⟩,(R u121 Z2957 121),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u119 (R u71 Z1165 71) 119),Z6802,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R (R Z2161 u10 10) u58 58),(R Z3260 u128 128),(R (R Z5466 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5846 u48 48) u112 112),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1498,(R Z7092 u10 10),Z1498,Z1498⟩,(R u57 Z2512 57),Z3663⟩,⟨⟨(R u14 Z654 14),Z6228,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u102 Z1743 102),(R Z7522 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2719,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R Z1044 u5 5),(R Z6544 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z1895 u5 5) u38 38),(R Z7824 u104 104),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,(R u57 Z3029 57),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R u120 Z1223 120),(R Z6858 u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u43 Z2207 43),Z3373,Z5511⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5586,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1352,(R Z6889 u10 10),Z1352,Z1352⟩,Z2297,Z3458⟩,⟨⟨(R u71 Z368 71),Z5996,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1592,Z7211,Z1592,Z1592⟩,(R Z2586 u58 58),Z3776⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112),Z6328,(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112),(R (R (R (R Z807 u76 76) u78 78) u79 79) u112 112)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7633 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u120 (R u119 Z2858 119) 120),(R (R Z5103 u20 20) u84 84)⟩,⟨⟨Z1088,Z6668,Z1088,Z1088⟩,(R u7 Z1986 7),(R Z3118 u128 128),Z5272⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1387,(R Z6982 u28 28),Z1387,Z1387⟩,Z2342,Z3563⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z6080,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1640,Z7407,Z1640,Z1640⟩,(R u119 Z2645 119),Z3837⟩,⟨⟨Z859,(R Z6410 u28 28),Z859,Z859⟩,⟨Z1829,(R Z7745 u28 28),Z1829,Z1829⟩,(R u57 Z2944 57),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R Z1127 u118 118),(R Z6774 u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u57 (R u43 Z2086 43) 57),(R u126 Z3199 126),(R (R Z5424 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5817 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1470 u30 30),(R (R Z7063 u10 10) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2417,Z3614⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z6154 u10 10),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u65 Z1695 65),Z7470,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2689 u20 20) u56 56),Z3876⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6472,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1859,(R Z7798 u104 104),Z1859,Z1859⟩,(R u121 Z2961 121),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z1172 71),(R Z6840 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2166,Z3322,(R (R Z5488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z5856,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u126 Z1541 126),(R Z7124 u10 10),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),Z6248,(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R u102 Z1750 102),(R Z7547 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2741 u55 55),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z6556 u28 28),Z1051,Z1051⟩,⟨(R u102 Z1903 102),(R Z7835 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3033 57),Z5216⟩,⟨⟨Z1235,(R Z6864 u104 104),Z1235,Z1235⟩,(R u43 Z2245 43),Z3384,Z5520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5631,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1369,(R Z6893 u10 10),Z1369,Z1369⟩,Z2308,Z3503⟩,⟨⟨(R u1 Z404 1),(R Z6012 u104 104),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1602 u79 79),(R (R Z7252 u28 28) u104 104),(R Z1602 u79 79),(R Z1602 u79 79)⟩,Z2602,Z3786⟩,⟨⟨(R u1 Z814 1),Z6352,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7693 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u119 Z2863 119),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨Z1104,(R Z6713 u10 10),Z1104,Z1104⟩,(R u71 Z2016 71),Z3124,(R (R Z5293 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5692 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,Z7018,Z1391,Z1391⟩,Z2347,Z3569⟩,⟨⟨Z493,(R Z6112 u10 10),Z493,Z493⟩,⟨(R Z1654 u128 128),(R Z7434 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u119 Z2652 119),Z3858⟩,⟨⟨Z897,Z6424,Z897,Z897⟩,⟨Z1833,(R Z7750 u28 28),Z1833,Z1833⟩,(R (R u57 Z2948 57) u58 58),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2117 121),(R (R u126 (R Z3210 u118 118) 126) u128 128),Z5431⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5822 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1478,(R Z7075 u10 10),Z1478,Z1478⟩,Z2441,Z3620⟩,⟨⟨Z612,Z6184,Z612,Z612⟩,⟨(R u65 Z1703 65),(R Z7481 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2697 120),Z3880⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6496 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1866 u104 104),(R Z7803 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R Z1203 u20 20),(R Z6844 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2177,Z3333,Z5494⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5958 u10 10),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1557,(R (R Z7133 u10 10) u28 28),Z1557,Z1557⟩,(R u121 Z2550 121),Z3708⟩,⟨⟨(R u7 Z714 7),Z6264,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z7557 u104 104),Z1754,Z1754⟩,(R u119 Z2758 119),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1064,(R Z6584 u104 104),Z1064,Z1064⟩,(R u102 Z1955 102),(R u121 Z3048 121),Z5222⟩,⟨⟨(R u57 Z1248 57),(R Z6869 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u43 (R u12 Z2252 12) 43),Z3390,(R (R Z5559 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5636 u48 48) u112 112),Z35,Z35⟩,⟨Z1375,(R Z6897 u10 10),Z1375,Z1375⟩,Z2320,Z3524⟩,⟨⟨(R u65 Z421 65),(R Z6030 u10 10),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,(R Z7322 u28 28),Z1606,Z1606⟩,(R Z2611 u118 118),Z3801⟩,⟨⟨(R u65 Z843 65),Z6376,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z7727,Z1821,Z1821⟩,(R u119 Z2877 119),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z1110,(R (R Z6738 u10 10) u28 28),Z1110,Z1110⟩,(R u119 (R u71 Z2022 71) 119),(R u62 (R u57 Z3131 57) 62),Z5298⟩⟩,⟨⟨⟨Z141,(R (R Z5769 u48 48) u112 112),Z141,Z141⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7038 u10 10),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u62 (R u14 Z2367 14) 62),Z3591⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z6124 u10 10),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1658 u128 128),(R Z7449 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u119 Z2658 119),Z3862⟩,⟨⟨(R Z913 u84 84),Z6444,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R (R Z7759 u28 28) u104 104),Z1837,Z1837⟩,(R u121 Z2953 121),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6791,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2131 u107 107),(R Z3234 u64 64),Z5438⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5841 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1487,(R (R Z7085 u10 10) u28 28),Z1487,Z1487⟩,(R (R (R Z2452 u79 79) u107 107) u112 112),Z3645⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z6208,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R Z1735 u38 38),(R Z7502 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u120 Z2704 120),Z3884⟩,⟨⟨(R Z969 u67 67),(R Z6516 u104 104),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R Z7810 u104 104),Z1871,Z1871⟩,(R u57 Z3019 57),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1210,(R Z6851 u104 104),Z1210,Z1210⟩,Z2187,Z3353,Z5502⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5974,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1574,(R Z7148 u10 10),Z1574,Z1574⟩,Z2572,Z3715⟩,⟨⟨(R u7 Z722 7),Z6284,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z7588 u28 28),Z1758,Z1758⟩,(R u62 Z2781 62),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R Z1073 u69 69),(R Z6612 u104 104),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R Z3092 u58 58) u64 64),(R (R Z5240 u48 48) u112 112)⟩,⟨⟨(R u121 Z1279 121),(R Z6876 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u12 Z2262 12),Z3445,(R (R Z5566 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z6886 u10 10),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3452⟩,⟨⟨(R u71 Z363 71),Z5984,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1586,(R (R Z7165 u10 10) u104 104),Z1586,Z1586⟩,(R Z2582 u58 58),Z3757⟩,⟨⟨(R u14 (R u12 Z770 12) 14),(R Z6312 u28 28),(R u14 (R u12 Z770 12) 14),(R u14 (R u12 Z770 12) 14)⟩,⟨(R Z1788 u3 3),(R Z7593 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u120 (R u119 Z2855 119) 120),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1079,Z6648,Z1079,Z1079⟩,Z1977,Z3106,Z5256⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1384,(R Z6961 u28 28),Z1384,Z1384⟩,Z2332,Z3547⟩,⟨⟨(R u65 Z430 65),Z6060,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1635,Z7375,Z1635,Z1635⟩,(R Z2635 u55 55),Z3830⟩,⟨⟨(R u65 Z853 65),Z6402,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z7742 u28 28),Z1826,Z1826⟩,(R u57 Z2940 57),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R Z1124 u118 118),(R Z6754 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R Z2055 u48 48) u56 56),(R u62 Z3191 62),Z5419⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5777,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1447,(R Z7054 u10 10),Z1447,Z1447⟩,(R u43 Z2412 43),Z3610⟩,⟨⟨(R u12 Z555 12),(R Z6148 u10 10),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1689 65),Z7465,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,Z3873⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6466,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1853,(R Z7777 u104 104),Z1853,Z1853⟩,(R u121 Z2958 121),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨(R u71 Z1167 71),Z6803,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2162 u10 10) u58 58),Z3317,Z5467⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5848 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1499,(R Z7093 u10 10),Z1499,Z1499⟩,(R u57 Z2518 57),Z3670⟩,⟨⟨(R u14 Z656 14),Z6236,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u102 Z1744 102),(R Z7524 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2729,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z1046 u5 5),(R Z6548 u28 28),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1897 u5 5),(R Z7825 u104 104),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u57 (R u43 Z3030 43) 57),Z5210⟩,⟨⟨(R u120 Z1224 120),Z6859,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u43 Z2210 43),Z3375,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5597,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,(R Z6890 u10 10),Z1358,Z1358⟩,Z2299,Z3498⟩,⟨⟨(R Z386 u104 104),Z6000,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1594,Z7212,Z1594,Z1594⟩,Z2589,Z3778⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),(R Z6332 u104 104),(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨(R Z1814 u67 67),Z7639,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u120 (R u119 Z2859 119) 120),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z6680 u104 104),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u7 Z1990 7),(R Z3119 u128 128),Z5275⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5687 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1388,Z6988,Z1388,Z1388⟩,Z2344,Z3564⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6084 u104 104),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1643,Z7408,Z1643,Z1643⟩,(R u119 Z2646 119),Z3840⟩,⟨⟨Z864,(R Z6412 u28 28),Z864,Z864⟩,⟨Z1830,(R Z7746 u28 28),Z1830,Z1830⟩,(R u57 Z2945 57),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R Z1128 u118 118),Z6777,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u57 Z2089 57),(R u126 Z3205 126),Z5425⟩⟩,⟨⟨⟨Z247,(R (R Z5818 u48 48) u112 112),Z247,Z247⟩,⟨(R Z1472 u30 30),(R Z7064 u10 10),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u43 Z2418 43),Z3615⟩,⟨⟨Z599,(R Z6158 u10 10),Z599,Z599⟩,⟨(R u65 Z1698 65),Z7472,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2693 120),Z3877⟩,⟨⟨(R Z943 u3 3),(R Z6476 u104 104),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1860,Z7799,Z1860,Z1860⟩,(R u121 Z2962 121),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u119 (R u71 Z1174 71) 119),(R Z6841 u28 28),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2171,Z3325,(R (R Z5489 u48 48) u112 112)⟩⟩,⟨⟨⟨Z334,Z5858,Z334,Z334⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z7129 u10 10) u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u121 Z2542 121),Z3694⟩,⟨⟨(R u7 Z707 7),Z6252,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1751 102),Z7548,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2744,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1054,(R Z6560 u28 28),Z1054,Z1054⟩,⟨(R u102 Z1905 102),(R Z7844 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 (R u43 Z3034 43) 57),Z5218⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6865,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u43 (R u12 Z2246 12) 43),Z3385,(R (R Z5525 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5632 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1372,(R Z6894 u10 10),Z1372,Z1372⟩,Z2310,Z3505⟩,⟨⟨(R u1 Z405 1),Z6016,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1603 u79 79),(R Z7253 u28 28),(R Z1603 u79 79),(R Z1603 u79 79)⟩,(R Z2607 u118 118),Z3787⟩,⟨⟨(R u1 Z817 1),Z6358,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z7714,Z1818,Z1818⟩,(R u119 Z2865 119),(R (R Z5111 u20 20) u84 84)⟩,⟨⟨Z1105,Z6727,Z1105,Z1105⟩,(R u71 Z2018 71),(R u62 (R u57 Z3125 57) 62),(R (R Z5294 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5703,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1392,Z7020,Z1392,Z1392⟩,Z2348,Z3570⟩,⟨⟨(R u12 Z499 12),(R Z6114 u10 10),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1655 u128 128),(R Z7445 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2655,Z3859⟩,⟨⟨Z909,Z6428,Z909,Z909⟩,⟨Z1834,(R Z7751 u28 28),Z1834,Z1834⟩,(R u121 Z2949 121),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6788 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2119 121),Z3211,Z5433⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5834,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1479,(R (R Z7077 u10 10) u104 104),Z1479,Z1479⟩,(R (R (R Z2449 u79 79) u107 107) u112 112),Z3633⟩,⟨⟨Z615,Z6188,Z615,Z615⟩,⟨(R u65 Z1704 65),Z7483,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2698 120),Z3881⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6500,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1867 u104 104),Z7806,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z6845 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2183,Z3337,Z5495⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5964,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,(R (R Z7135 u10 10) u28 28),Z1560,Z1560⟩,(R u121 Z2551 121),Z3710⟩,⟨⟨(R u7 Z716 7),Z6268,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1755 102),Z7561,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u119 Z2761 119),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z1067,Z6592,Z1067,Z1067⟩,(R u102 Z1957 102),(R u121 Z3057 121),Z5227⟩,⟨⟨(R u121 Z1274 121),Z6872,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2256,Z3433,Z5561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5637 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,(R Z6898 u10 10),Z1376,Z1376⟩,Z2321,Z3527⟩,⟨⟨(R u65 Z422 65),(R Z6032 u10 10),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1614,(R Z7354 u28 28),Z1614,Z1614⟩,(R Z2612 u118 118),Z3803⟩,⟨⟨(R u65 Z845 65),Z6380,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z7734 u28 28),Z1822,Z1822⟩,(R u120 (R u119 Z2911 119) 120),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z1113,(R Z6741 u10 10),Z1113,Z1113⟩,(R u119 (R u71 Z2023 71) 119),(R u126 (R u121 Z3151 121) 126),Z5301⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5770 u48 48) u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7043 u10 10) u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2380 126),Z3593⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z6126 u10 10),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1659,(R Z7450 u28 28),Z1659,Z1659⟩,Z2659,Z3863⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6452,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R (R Z7760 u28 28) u104 104),Z1838,Z1838⟩,(R u121 Z2954 121),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z6796 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2157 u58 58),(R u119 Z3254 119),Z5441⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5842 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1495,(R Z7088 u10 10),Z1495,Z1495⟩,(R (R Z2453 u79 79) u107 107),Z3649⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z6212,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u102 Z1739 102),Z7508,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2706,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1023,Z6524,Z1023,Z1023⟩,⟨Z1885,Z7813,Z1885,Z1885⟩,(R u57 Z3020 57),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨(R u120 Z1212 120),Z6852,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2188,Z3357,Z5504⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5976,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1579,(R (R Z7153 u10 10) u104 104),Z1579,Z1579⟩,Z2573,Z3716⟩,⟨⟨(R u7 Z723 7),Z6300,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z7589 u28 28),Z1762,Z1762⟩,(R u62 Z2790 62),(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R Z1074 u69 69),Z6620,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5241⟩,⟨⟨(R u121 Z1280 121),Z6879,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2282,Z3446,(R (R Z5567 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23503 ok23503)
