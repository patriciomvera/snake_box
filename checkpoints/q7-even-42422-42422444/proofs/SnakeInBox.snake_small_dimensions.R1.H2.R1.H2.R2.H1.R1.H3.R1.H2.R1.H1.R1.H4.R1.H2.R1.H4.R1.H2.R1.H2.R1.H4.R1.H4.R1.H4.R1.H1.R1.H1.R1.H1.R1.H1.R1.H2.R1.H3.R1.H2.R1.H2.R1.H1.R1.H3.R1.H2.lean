import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105560230395968) (lf 155653) (lf 155653)) (node (lf 1351106279510458404) (lf 130855843856494) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1603345245796859940) (lf 7113965575)) (node (node (lf 42333143965709) (lf 5534653800828964536328) (lf 42333143965709) (lf 42333143965709)) (lf 11437512784544503578646) (lf 8121147479) (lf 1026906483658752028)) (node (node (lf 47832447049751) (lf 127557308612620) (lf 47832447049751) (lf 47832447049751)) (lf 106115557105825) (lf 3244321) (lf 105558888153128)) (node (node (lf 53330676293661) (lf 936856485370560544) (lf 53330676293661) (lf 53330676293661)) (lf 1695823) (lf 3424615) (lf 105561169854516))) (node (node (node (lf 1597579) (lf 112156629106760) (lf 1597579) (lf 1597579)) (lf 3288719403) (lf 131407277777095) (lf 102262634921991)) (node (node (lf 647215) (lf 7305631303900850290696) (lf 647215) (lf 647215)) (lf 1414162721943142426) (lf 2105533) (lf 864776896133988380)) (node (node (lf 828750302433935496) (lf 8191246162823429537812) (lf 828750302433935496) (lf 828750302433935496)) (lf 55530236715075) (lf 3391797) (lf 126450951569448)) (node (node (lf 11476983971) (lf 828759099599880230) (lf 11476983971) (lf 11476983971)) (lf 16040845519) (lf 3408249) (lf 837769591081353270))) (node (node (node (lf 11074084997) (lf 112157300359244) (lf 11074084997) (lf 11074084997)) (lf 35737416622125) (lf 7449960495) (lf 112157300195339)) (node (node (lf 7600842271574581133446) (lf 127555697967112) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 35738356244527) (lf 3178761) (lf 85769960816668)) (node (node (lf 18143888187405) (lf 936856484699471894) (lf 18143888187405) (lf 18143888187405)) (lf 98530627489893313900199942) (lf 3473729) (lf 7527136367765052981292)) (node (node (lf 125355399856260) (lf 1071971071664439334) (lf 125355399856260) (lf 125355399856260)) (lf 1818826) (lf 3383707) (lf 918834387595395126))) (node (node (node (lf 1630343) (lf 8053932128) (lf 1630343) (lf 1630343)) (lf 3691421747) (lf 974947) (lf 918820090991149084)) (node (node (lf 1543675923) (lf 8781343810401557757964) (lf 1543675923) (lf 1543675923)) (lf 864796144299262110) (lf 3326223) (lf 105557411659816)) (node (node (lf 4228112411) (lf 936838893184253984) (lf 4228112411) (lf 4228112411)) (lf 927853687049044106) (lf 3490125) (lf 1026915281094344748)) (node (node (lf 26940786647049) (lf 936859784979234864) (lf 26940786647049) (lf 26940786647049)) (lf 193520556802080) (lf 1035913685262712860) (lf 918836585008037946)))) (node (node (node (node (lf 548883) (lf 8412634137495366893632) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 127557309022270) (lf 97318390292621) (lf 97318390292621)) (lf 130307497435301) (lf 100064618414134)) (node (node (lf 81000834017446539126980612) (lf 936830095480487944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 9076653869361651925158) (lf 974903) (lf 7527091322972686172188)) (node (node (lf 12282159251) (lf 936838892378947604) (lf 12282159251) (lf 12282159251)) (lf 9445602264933327044768) (lf 3162407) (lf 7114129448)) (node (node (lf 10805813393) (lf 127557308776480) (lf 10805813393) (lf 10805813393)) (lf 6375989319) (lf 3441003) (lf 112156629106740))) (node (node (node (lf 7158066364012550996100) (lf 8053768264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3154468903) (lf 1908966) (lf 105558888153099)) (node (node (lf 1302673) (lf 828753600028393480) (lf 1302673) (lf 1302673)) (lf 855787295844221098) (lf 210014640652350) (lf 864776898415689756)) (node (node (lf 102815008792731) (lf 936836693489877014) (lf 102815008792731) (lf 102815008792731)) (lf 125907840311491) (lf 3359031) (lf 864785690750517292)) (node (node (lf 1351717) (lf 882806693175001126) (lf 1351717) (lf 1351717)) (lf 114912791199888) (lf 3506553) (lf 837769594302578742))) (node (node (node (lf 13221601413) (lf 112158239965260) (lf 13221601413) (lf 13221601413)) (lf 4362477613) (lf 7449960551) (lf 8053850119)) (node (node (lf 3288473613) (lf 936857583271591944) (lf 3288473613) (lf 3288473613)) (lf 4362592311) (lf 3293449) (lf 85769960898588)) (node (node (lf 10478164982626875817996) (lf 127557308694550) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 126457193447558) (lf 3162439) (lf 864785693569187884)) (node (node (lf 30239724216359) (lf 114361558712362) (lf 30239724216359) (lf 30239724216359)) (lf 6510321741) (lf 3506559) (lf 100062672453686))) (node (node (node (lf 79791760605864921497911300) (lf 114359276576790) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550856883) (lf 679987) (lf 85769960357916)) (node (node (lf 10403094675) (lf 828753600296828940) (lf 10403094675) (lf 10403094675)) (lf 35738356162593) (lf 3277077) (lf 125351036878888)) (node (node (lf 10805829787) (lf 936839992695898144) (lf 10805829787) (lf 10805829787)) (lf 1495245658989871116) (lf 3318163) (lf 918834384642424884)) (node (node (lf 90067113590792198824411146) (lf 127556101013566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6778806339) (lf 9060286504) (lf 102261695627322)))) (node (node (node (node (lf 1204357) (lf 105560230510656) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 130857454665838) (lf 130304007577741) (lf 130304007577741)) (lf 1062977070777794724) (lf 100063611633675)) (node (node (lf 95118293049477) (lf 828744803935240200) (lf 95118293049477) (lf 95118293049477)) (lf 9076653868811560468630) (lf 16577773750) (lf 819740902141902876)) (node (node (lf 1237129) (lf 8191102047635353419796) (lf 1237129) (lf 1237129)) (lf 5033746499) (lf 3244331) (lf 112158239719464)) (node (node (lf 1335331) (lf 828759099465662500) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 3375473) (lf 7114244148))) (node (node (node (lf 2483101701) (lf 125352379449416) (lf 2483101701) (lf 2483101701)) (lf 11879702699) (lf 1630363545428901930) (lf 105560230330375)) (node (node (lf 1433739) (lf 828755799051681800) (lf 1433739) (lf 1433739)) (lf 12953559227) (lf 3162371) (lf 85769960620060)) (node (node (lf 12550643867) (lf 7305658333195195957270) (lf 12550643867) (lf 12550643867)) (lf 125907840311429) (lf 3391803) (lf 819749695013699628)) (node (node (lf 55528894341157) (lf 999900283486847014) (lf 55528894341157) (lf 55528894341157)) (lf 1605780) (lf 3375485) (lf 918834384642572342))) (node (node (node (lf 1105927) (lf 125352379449430) (lf 1105927) (lf 1105927)) (lf 106114751783085) (lf 16040902830) (lf 126450951569419)) (node (node (lf 9731940489) (lf 999913475613114376) (lf 9731940489) (lf 9731940489)) (lf 106115691405495) (lf 3260685) (lf 864785690750451752)) (node (node (lf 846764701413228684) (lf 882806692369694746) (lf 846764701413228684) (lf 846764701413228684)) (lf 180324806475844) (lf 3490121) (lf 94566053642284)) (node (node (lf 88859811084653856798556166) (lf 882806693846089776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332690001999) (lf 9060122635) (lf 864793387868880954))) (node (node (node (lf 221195) (lf 114360618754090) (lf 221195) (lf 221195)) (lf 12550824083) (lf 1859763) (lf 8412490002516081475612)) (node (node (lf 1220629) (lf 882806691430170636) (lf 1220629) (lf 1220629)) (lf 106115691421881) (lf 3227927) (lf 100062672109608)) (node (node (lf 12819095707) (lf 7305703374689027883040) (lf 12819095707) (lf 12819095707)) (lf 130305886871749) (lf 3490145) (lf 100063611633716)) (node (node (lf 783720904639398026) (lf 1071964475802632260) (lf 783720904639398026) (lf 783720904639398026)) (lf 15369789603) (lf 7113867275) (lf 1026922976736215098)))) (node (node (node (node (lf 1204359) (lf 105561170116672) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 13208400242012121219142) (lf 102263641784378)) (node (node (lf 7526974222789667537028) (lf 6051252706886319079432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 34638576050203) (lf 25233924212) (lf 8486340029205837201436)) (node (node (lf 1515669) (lf 127555698065428) (lf 1515669) (lf 1515669)) (lf 15235375299) (lf 3522861) (lf 7114326056)) (node (node (lf 11208532131) (lf 127555698196516) (lf 11208532131) (lf 11208532131)) (lf 14966972619) (lf 3482023) (lf 8053850164))) (node (node (node (lf 2483200005) (lf 112157300277324) (lf 2483200005) (lf 2483200005)) (lf 16040452267) (lf 15906480301) (lf 9060483144)) (node (node (lf 1695879) (lf 1044931879700398088) (lf 1695879) (lf 1695879)) (lf 12953559197) (lf 3318163) (lf 85769021210652)) (node (node (lf 1286173) (lf 882806692101259286) (lf 1286173) (lf 1286173)) (lf 56629748359235) (lf 3309887) (lf 819749697295401004)) (node (node (lf 125905692565637) (lf 936857585284857894) (lf 125905692565637) (lf 125905692565637)) (lf 12618104422856248672326) (lf 3473789) (lf 100062672257078))) (node (node (node (lf 581639) (lf 125351439925344) (lf 581639) (lf 581639)) (lf 97318457409680) (lf 3014766) (lf 9329115242)) (node (node (lf 11879456905) (lf 1071984263790706696) (lf 11879456905) (lf 11879456905)) (lf 105015911309487) (lf 3211535) (lf 94565113888808)) (node (node (lf 2214846487) (lf 936857584479551514) (lf 2214846487) (lf 2214846487)) (lf 12175328513094792527882) (lf 3342667) (lf 1026915279752134700)) (node (node (lf 8486322024707295297670) (lf 7305766433879904206896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 193520556818524) (lf 9060679691) (lf 864793391090106426))) (node (node (node (lf 1269899) (lf 114362766237770) (lf 1269899) (lf 1269899)) (lf 1387172460461588500) (lf 958517) (lf 85766739230748)) (node (node (lf 10537312389) (lf 936856484028383244) (lf 10537312389) (lf 10537312389)) (lf 141300197744825) (lf 3277083) (lf 102261024309288)) (node (node (lf 1318945) (lf 114361558630432) (lf 1318945) (lf 1318945)) (lf 1062963875027697860) (lf 3424613) (lf 918839882200645684)) (node (node (lf 1417261) (lf 1071965575314260038) (lf 1417261) (lf 1417261)) (lf 55531981545509) (lf 94566053412875) (lf 918839882200711232))))) (node (node (node (node (node (lf 286725) (lf 105561169920064) (lf 286725) (lf 286725)) (node (lf 1351106279510458380) (lf 127558248497246) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 125909316706469) (lf 7113965579)) (node (node (lf 42334217805837) (lf 6124949611188743929864) (lf 42334217805837) (lf 42334217805837)) (lf 11437512780695877238806) (lf 8121147447) (lf 1035913683047710748)) (node (node (lf 10256632915856606773254) (lf 1071984264059142156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 141300197695665) (lf 3277089) (lf 1026926274868150312)) (node (node (lf 10625612834976808796176) (lf 8191246169420499304480) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5302214727) (lf 3457383) (lf 112155286896692))) (node (node (node (lf 1335443) (lf 112157300195400) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 135805324288199) (lf 102262634921995)) (node (node (lf 81605370723245044590002182) (lf 936836692550352904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 105015911276715) (lf 1941693) (lf 864776896805077020)) (node (node (lf 1269787) (lf 936859783100186644) (lf 1269787) (lf 1269787)) (lf 55530505183301) (lf 3424565) (lf 126451891093544)) (node (node (lf 12013887651) (lf 936845490656772134) (lf 12013887651) (lf 12013887651)) (lf 14027440332) (lf 3424633) (lf 7527109351664846848054))) (node (node (node (lf 13221568645) (lf 112158239883340) (lf 13221568645) (lf 13221568645)) (lf 4362477615) (lf 909415) (lf 112158239719435)) (node (node (lf 1187857) (lf 1071957875511640072) (lf 1187857) (lf 1187857)) (lf 35738356244511) (lf 3211529) (lf 1026906484061798428)) (node (node (lf 51129505521685) (lf 936857584211116054) (lf 51129505521685) (lf 51129505521685)) (lf 98531217821735768226848774) (lf 3522881) (lf 864785692227010604)) (node (node (lf 1026915284114751620) (lf 7305703380186586021930) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1818778) (lf 3408255) (lf 1026920777310191670))) (node (node (node (lf 40134925950981) (lf 1035953266674679908) (lf 40134925950981) (lf 40134925950981)) (lf 3959857203) (lf 974899) (lf 85768349745180)) (node (node (lf 1812111379) (lf 7305631306099873546252) (lf 1812111379) (lf 1812111379)) (lf 864796144030826654) (lf 3178773) (lf 112155286732840)) (node (node (lf 4228112407) (lf 6494001599448057430048) (lf 4228112407) (lf 4228112407)) (lf 1679437) (lf 3359063) (lf 1035922480349102124)) (node (node (lf 1400875) (lf 127557308907568) (lf 1400875) (lf 1400875)) (lf 1859683) (lf 85770967531548) (lf 8486421110491804434490)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918839884214009920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1071971073275052094) (lf 95119232770189) (lf 95119232770189)) (lf 1062977070778040516) (lf 100064886849590)) (node (node (lf 81000834017453136398098442) (lf 8191020976244990836744) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 9076653869361651925142) (lf 7986798679) (lf 819740900531290140)) (node (node (lf 819742003734659206) (lf 828753600833699860) (lf 819742003734659206) (lf 819742003734659206)) (lf 9445602263833815416992) (lf 3227943) (lf 8053653544)) (node (node (lf 12953329821) (lf 828753601907441700) (lf 12953329821) (lf 12953329821)) (lf 7449731143) (lf 3457387) (lf 1035940071326974004))) (node (node (node (lf 1089541) (lf 7114326088) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 1908964) (lf 105562445185088)) (node (node (lf 1433745) (lf 936839991085285384) (lf 1433745) (lf 1433745)) (lf 855787295844221082) (lf 210014640521278) (lf 918820090991411228)) (node (node (lf 10671595675) (lf 1044923084546768918) (lf 10671595675) (lf 10671595675)) (lf 15369543875) (lf 3408183) (lf 94563771777068)) (node (node (lf 29140078370853) (lf 891813892429758502) (lf 29140078370853) (lf 29140078370853)) (lf 14027440272) (lf 3539321) (lf 864791188845625398))) (node (node (node (lf 11074183301) (lf 7114326102) (lf 11074183301) (lf 11074183301)) (lf 4362477609) (lf 7449927759) (lf 8053850123)) (node (node (lf 2214731785) (lf 8191246156226359771144) (lf 2214731785) (lf 2214731785)) (lf 4228341815) (lf 3178765) (lf 94561490010152)) (node (node (lf 88521223397517) (lf 1071971070590697494) (lf 88521223397517) (lf 88521223397517)) (lf 126457663250566) (lf 3342663) (lf 864785694508711980)) (node (node (lf 56628540153895) (lf 127555698245674) (lf 56628540153895) (lf 56628540153895)) (lf 6510321693) (lf 3539327) (lf 100063611977782))) (node (node (node (lf 79174032212100) (lf 114359545012250) (lf 79174032212100) (lf 79174032212100)) (lf 12282388643) (lf 13651122103079349665842) (lf 774704901304713244)) (node (node (lf 12013707411) (lf 936839991353720844) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 3293461) (lf 8053489704)) (node (node (lf 12819112095) (lf 8191102054232423186464) (lf 12819112095) (lf 12819112095)) (lf 1495245658989821964) (lf 3375457) (lf 100061329932340)) (node (node (lf 96218878664867) (lf 114362364133444) (lf 96218878664867) (lf 96218878664867)) (lf 7181492323) (lf 112159246352424) (lf 102262635151418)))) (node (node (node (node (lf 1335429) (lf 105561170034752) (lf 1335429) (lf 1335429)) (lf 103915460010125) (lf 1892455) (lf 102263641669690)) (node (node (lf 112711552835717) (lf 936831194992132104) (lf 112711552835717) (lf 112711552835717)) (lf 12953526455) (lf 206716307161204) (lf 837755297430192156)) (node (node (lf 1515671) (lf 7231916391796985692180) (lf 1515671) (lf 1515671)) (lf 13356277955) (lf 3309867) (lf 125351037157416)) (node (node (lf 2617548835) (lf 936845490522554404) (lf 2617548835) (lf 2617548835)) (lf 14966989007) (lf 3408241) (lf 8053768244))) (node (node (node (lf 4630585349) (lf 126450951569480) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 1630361895557480490) (lf 105560230330379)) (node (node (lf 1695883) (lf 936842190108573704) (lf 1695883) (lf 1695883)) (lf 12685107373) (lf 3195139) (lf 8412634117704157593628)) (node (node (lf 12550660251) (lf 936839992024809494) (lf 12550660251) (lf 12550660251)) (lf 15369543813) (lf 3440955) (lf 7527091331768779194412)) (node (node (lf 55528894275589) (lf 127555698212902) (lf 55528894275589) (lf 55528894275589)) (lf 52232641470487) (lf 3391869) (lf 100061330079798))) (node (node (node (lf 73735) (lf 126450951569494) (lf 73735) (lf 73735)) (lf 106114751766673) (lf 131407076245678) (lf 126451891093515)) (node (node (lf 10805715085) (lf 127557308579848) (lf 10805715085) (lf 10805715085)) (lf 106115691405487) (lf 3293453) (lf 94563771711528)) (node (node (lf 846763051944411276) (lf 891813891624452122) (lf 846763051944411276) (lf 846763051944411276)) (lf 180324806459400) (lf 3162443) (lf 918828888426643500)) (node (node (lf 127005875298467) (lf 891813893100847152) (lf 127005875298467) (lf 127005875298467)) (lf 6510338135) (lf 100064618266635) (lf 7527136375461634375738))) (node (node (node (lf 352267) (lf 13960151157) (lf 352267) (lf 352267)) (lf 1387172460461703204) (lf 16510632114) (lf 774704904928591900)) (node (node (lf 1243008891726479364) (lf 891813890684928012) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106115691421873) (lf 3277079) (lf 100063611633704)) (node (node (lf 14966579355) (lf 936845490254118944) (lf 14966579355) (lf 14966579355)) (lf 112713566560397) (lf 3514795) (lf 864793387331960884)) (node (node (lf 837765199746654346) (lf 114362498351174) (lf 837765199746654346) (lf 837765199746654346)) (lf 15504007363) (lf 9060679720) (lf 1035930175990972474)))) (node (node (node (node (lf 1335431) (lf 1026926275271098432) (lf 1335431) (lf 1335431)) (lf 8707709974640019669132) (lf 13208400242012121219110) (lf 1035930177937129530)) (node (node (lf 7527046280383705464964) (lf 6125039683181291503624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1414164371814629418) (lf 958557) (lf 837755300651417628)) (node (node (lf 1319049) (lf 936856484565254164) (lf 1319049) (lf 1319049)) (lf 1017924579749298371) (lf 3244337) (lf 8053850152)) (node (node (lf 11476967587) (lf 936857585150640164) (lf 11476967587) (lf 11476967587)) (lf 16040714443) (lf 3359091) (lf 125352379449396))) (node (node (node (lf 4630683653) (lf 112158239801420) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 1957999) (lf 125353386082376)) (node (node (lf 1433759) (lf 891813890416492552) (lf 1433759) (lf 1433759)) (lf 12684992669) (lf 3449251) (lf 85769960734748)) (node (node (lf 18143888236565) (lf 114361558548502) (lf 18143888236565) (lf 18143888236565)) (lf 47834058006599) (lf 3350935) (lf 8412553061706957799468)) (node (node (lf 94569074278532) (lf 8191246172719034187814) (lf 94569074278532) (lf 94569074278532)) (lf 12618104422856248672278) (lf 3506557) (lf 100063611781174))) (node (node (node (lf 1122439) (lf 125352379449440) (lf 1122439) (lf 1122439)) (lf 105564995960976) (lf 24696963120) (lf 774704900767809564)) (node (node (lf 14026940553) (lf 936830095748923404) (lf 14026940553) (lf 14026940553)) (lf 105015911309471) (lf 3244303) (lf 94566053412904)) (node (node (lf 4228128799) (lf 6125057710773940551712) (lf 4228128799) (lf 4228128799)) (lf 113813212455107) (lf 3375437) (lf 94565114314796)) (node (node (lf 26940786663461) (lf 936856486444302384) (lf 26940786663461) (lf 26940786663461)) (lf 1585320401457348640) (lf 85770967253020) (lf 102261024423994))) (node (node (node (lf 1400971) (lf 122059750285406) (lf 1400971) (lf 1400971)) (lf 1499191) (lf 2023543) (lf 918820090991247388)) (node (node (lf 1286293) (lf 936857583540027404) (lf 1286293) (lf 1286293)) (lf 141300197744817) (lf 3391773) (lf 1026922976333217832)) (node (node (lf 53328528793629) (lf 127555698163744) (lf 53328528793629) (lf 53328528793629)) (lf 1062963875027697804) (lf 3457381) (lf 105558888153140)) (node (node (lf 26941055131685) (lf 114362766786634) (lf 26941055131685) (lf 26941055131685)) (lf 1603345245797105732) (lf 9060286516) (lf 105558888218688))))) (node (node (node (node (node (lf 286731) (lf 918839882871832640) (lf 286731) (lf 286731)) (node (lf 1351106279510409228) (lf 130857454469230) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 130307766132933) (lf 8053489675)) (node (node (lf 80999653353768227677749252) (lf 828739306377019400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 135802102669479) (lf 974951) (lf 85769960456220)) (node (node (lf 10256777031044682629126) (lf 7231799298206673846292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 141300197630113) (lf 3195173) (lf 105560230330408)) (node (node (lf 106113677910173) (lf 1044943975939096608) (lf 106113677910173) (lf 106113677910173)) (lf 6375989323) (lf 3359083) (lf 125351037042740))) (node (node (node (lf 1597587) (lf 112158239719496) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 9076870067985174806694) (lf 105562176553024)) (node (node (lf 1187979) (lf 828752500516749320) (lf 1187979) (lf 1187979)) (lf 105015911276699) (lf 17181802684) (lf 8412580074508629049372)) (node (node (lf 85231410240267290920763402) (lf 127557308678164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 11953832472922519257092) (lf 3473717) (lf 8053932072)) (node (node (lf 15235113123) (lf 1044931881713664038) (lf 15235113123) (lf 15235113123)) (lf 114912791199888) (lf 3449251) (lf 837769592691966006))) (node (node (node (lf 10000375941) (lf 1026932872340865100) (lf 10000375941) (lf 10000375941)) (lf 35737416605737) (lf 909391) (lf 8053768199)) (node (node (lf 1140957193) (lf 936853185225015304) (lf 1140957193) (lf 1140957193)) (lf 4362592315) (lf 3227913) (lf 1035913683316555804)) (node (node (lf 51129505521677) (lf 8191246163922941165590) (lf 51129505521677) (lf 51129505521677)) (lf 127007486173379) (lf 3547567) (lf 864785692898099244)) (node (node (lf 125355869642884) (lf 882806693443436586) (lf 125355869642884) (lf 125355869642884)) (lf 14899822746) (lf 3441023) (lf 100063611895862))) (node (node (node (lf 9740061023700435124228) (lf 125352379498596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3557187603) (lf 811091) (lf 1026906483658653724)) (node (node (lf 5570207763) (lf 936836692818788364) (lf 5570207763) (lf 5570207763)) (lf 860289795624386718) (lf 3195157) (lf 5771788328)) (node (node (lf 6375596055) (lf 828753601639006240) (lf 6375596055) (lf 6375596055)) (lf 42336231399437) (lf 3408215) (lf 94566053920812)) (node (node (lf 58827831877675) (lf 1071971072335527984) (lf 58827831877675) (lf 58827831877675)) (lf 6913040483) (lf 85769020735499) (lf 918836585679126586)))) (node (node (node (node (lf 1106053) (lf 918839885153534016) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 127557309071428) (lf 130303739125901) (lf 130303739125901)) (lf 1062977070778040484) (lf 100064618692662)) (node (node (lf 95118293082253) (lf 5903633718300100444168) (lf 95118293082253) (lf 95118293082253)) (lf 9076626847213796245654) (lf 7986798647) (lf 8412535038512355262492)) (node (node (lf 1237141) (lf 7231871355800711905300) (lf 1237141) (lf 1237141)) (lf 1597507) (lf 3309863) (lf 112156629106728)) (node (node (lf 106113677893777) (lf 936839992964333604) (lf 106113677893777) (lf 106113677893777)) (lf 7449862223) (lf 3539307) (lf 112158239719476))) (node (node (node (lf 872488965) (lf 8053850184) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 1630363545429098570) (lf 1026926274868150283)) (node (node (lf 1695889) (lf 8191102041038283653128) (lf 1695889) (lf 1695889)) (lf 855787295844155546) (lf 210014103650366) (lf 85768350007324)) (node (node (lf 102814874558611) (lf 936838892513165334) (lf 102814874558611) (lf 102814874558611)) (lf 15369609413) (lf 3424567) (lf 94564442865708)) (node (node (lf 55528357437477) (lf 909828290939273254) (lf 55528357437477) (lf 55528357437477)) (lf 14027423888) (lf 3187075) (lf 864791191127326774))) (node (node (node (lf 13221666949) (lf 8053850198) (lf 13221666949) (lf 13221666949)) (lf 4362477585) (lf 7449927727) (lf 125351439925259)) (node (node (lf 3288473609) (lf 1044943974328483848) (lf 3288473609) (lf 3288473609)) (lf 4228341791) (lf 3195149) (lf 819749693805658152)) (node (node (lf 720662262378037388) (lf 7305631313796454940698) (lf 720662262378037388) (lf 720662262378037388)) (lf 1035941177349128326) (lf 3424585) (lf 1026915279751938092)) (node (node (lf 30239724199971) (lf 936857585553293354) (lf 30239724199971) (lf 30239724199971)) (lf 6241755165) (lf 85770966892555) (lf 1035927977907241014))) (node (node (node (lf 1138699) (lf 101165808132128) (lf 1138699) (lf 1138699)) (lf 12282388627) (lf 2023651) (lf 7527046286976412385308)) (node (node (lf 10403111059) (lf 1044926382410612748) (lf 10403111059) (lf 10403111059)) (lf 175926223028256) (lf 3162391) (lf 100060390408232)) (node (node (lf 14966595743) (lf 7305676353091263610912) (lf 14966595743) (lf 14966595743)) (lf 114912724082885) (lf 3408225) (lf 100062001020980)) (node (node (lf 102816082665643) (lf 999906881764573252) (lf 102816082665643) (lf 102816082665643)) (lf 15504023779) (lf 9060401192) (lf 102261695709242)))) (node (node (node (node (lf 1597573) (lf 1026926274868412480) (lf 1597573) (lf 1597573)) (lf 130303739076749) (lf 61029808365639) (lf 102259413696523)) (node (node (lf 112711552966797) (lf 828747002958528520) (lf 112711552966797) (lf 112711552966797)) (lf 12886417590) (lf 206716307161204) (lf 7527109337371195686940)) (node (node (lf 1319061) (lf 936845489448812564) (lf 1319061) (lf 1319061)) (lf 13624713411) (lf 3391789) (lf 8053768232)) (node (node (lf 2885984291) (lf 1044931881579446308) (lf 2885984291) (lf 2885984291)) (lf 16040730831) (lf 3441009) (lf 125351037239348))) (node (node (node (lf 1409392645) (lf 126451891093576) (lf 1409392645) (lf 1409392645)) (lf 11745452199) (lf 15906676941) (lf 105561169854475)) (node (node (lf 1302663) (lf 828759097586614280) (lf 1302663) (lf 1302663)) (lf 12685107357) (lf 3227907) (lf 918820093004709916)) (node (node (lf 12550627475) (lf 8191102048734865047574) (lf 12550627475) (lf 12550627475)) (lf 1026932878448541828) (lf 3473723) (lf 819749696624312364)) (node (node (lf 88255274378863047984037892) (lf 1071957877524906022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 47834326425623) (lf 3416479) (lf 100062001168438))) (node (node (node (lf 188423) (lf 126451891093590) (lf 188423) (lf 188423)) (lf 864788446912544912) (lf 16040706222) (lf 126453166309478)) (node (node (lf 11879456909) (lf 1071971069651173384) (lf 11879456909) (lf 11879456909)) (lf 106115691405471) (lf 3326221) (lf 94564442800168)) (node (node (lf 846764701413179532) (lf 114361558581274) (lf 846764701413179532) (lf 846764701413179532)) (lf 1663051) (lf 3195211) (lf 918828890037256236)) (node (node (lf 819750800901554310) (lf 114361558761520) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966964382) (lf 102263641554955) (lf 864793389479493690))) (node (node (node (lf 614411) (lf 114361960931390) (lf 614411) (lf 614411)) (lf 1387172460461703188) (lf 991349) (lf 774704905868115996)) (node (node (lf 1220755) (lf 114361558466572) (lf 1220755) (lf 1220755)) (lf 106115691421857) (lf 3293463) (lf 102259413696552)) (node (node (lf 14966579351) (lf 882806692772347936) (lf 14966579351) (lf 14966579351)) (lf 114912724033677) (lf 3375461) (lf 102259413696564)) (node (node (lf 837764100167843978) (lf 999907981276201030) (lf 837764100167843978) (lf 837764100167843978)) (lf 15504007331) (lf 8053391371) (lf 1035930176930496570)))) (node (node (node (node (lf 1597575) (lf 1035933475465379904) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 128108608643271) (lf 102261695397899)) (node (node (lf 7527046286980775231620) (lf 6493974564656153624584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1414164371814629402) (lf 25502318684) (lf 864776895194464284)) (node (node (lf 1515681) (lf 1044942875622146068) (lf 1515681) (lf 1515681)) (lf 1613893) (lf 3309873) (lf 125351439925288)) (node (node (lf 12013838499) (lf 127557308809252) (lf 12013838499) (lf 12013838499)) (lf 14966972615) (lf 3252619) (lf 126451891093556))) (node (node (node (lf 9463472261) (lf 1026932871938179148) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 7449960551) (lf 126452897726536)) (node (node (lf 1695903) (lf 114361558433800) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 3482023) (lf 1026906483659112476)) (node (node (lf 18143888236557) (lf 999900282413105174) (lf 18143888236557) (lf 18143888236557)) (lf 56630151028807) (lf 3408193) (lf 837764095804915756)) (node (node (lf 125355869642914) (lf 936859784308146214) (lf 125355869642914) (lf 125355869642914)) (lf 12618104419007622332438) (lf 3539325) (lf 918834385984782390))) (node (node (node (lf 1237127) (lf 126450951569504) (lf 1237127) (lf 1237127)) (lf 105564995944592) (lf 3014704) (lf 85765396955164)) (node (node (lf 14027071633) (lf 936831195260567564) (lf 14027071633) (lf 14027071633)) (lf 864796144299327662) (lf 3260687) (lf 100059182432296)) (node (node (lf 6375612447) (lf 6493992592248802672672) (lf 6375612447) (lf 6375612447)) (lf 13893214411) (lf 3391821) (lf 94566053838892)) (node (node (lf 22542605918217) (lf 936857585955946544) (lf 22542605918217) (lf 22542605918217)) (lf 1585320401457348640) (lf 85766739034123) (lf 1026922976333332538))) (node (node (node (lf 1663115) (lf 130855843307630) (lf 1663115) (lf 1663115)) (lf 34638307581975) (lf 991351) (lf 85767678754844)) (node (node (lf 1220741) (lf 1044943974596919308) (lf 1220741) (lf 1220741)) (lf 141300197744801) (lf 3178785) (lf 102261695397928)) (node (node (lf 53330676293663) (lf 7305766425083811184672) (lf 53330676293663) (lf 53330676293663)) (lf 1062962225558880396) (lf 3506533) (lf 105559559241780)) (node (node (lf 26941055131661) (lf 127556906319946) (lf 26941055131661) (lf 26941055131661)) (lf 1603345245797105700) (lf 112155286732811) (lf 105559559307328))))) (node (node (node (node (node (lf 286739) (lf 918839883542921280) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 936857586895470654) (lf 97318390292645) (lf 97318390292645)) (lf 128108474179749) (lf 9329115188)) (node (node (lf 81000833945388945089052676) (lf 936825697433911304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 7010591510958326464662) (lf 974935) (lf 819740898920677404)) (node (node (lf 84023517546408279781031942) (lf 936831195797438484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7121298999747529801888) (lf 3309861) (lf 105561169854504)) (node (node (lf 12953329823) (lf 936859783905493024) (lf 12953329823) (lf 12953329823)) (lf 7449731147) (lf 3391851) (lf 8053653556))) (node (node (node (lf 1597603) (lf 7114244168) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 15638249700) (lf 105562176667712)) (node (node (lf 1187975) (lf 1044925282630533128) (lf 1187975) (lf 1187975)) (lf 105015911211163) (lf 210014640652382) (lf 864776897476165660)) (node (node (lf 10404098780955983101962) (lf 7305631311597431685142) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 13758931139) (lf 3522869) (lf 819749693805723692)) (node (node (lf 8338730055520019054755) (lf 855785095410728998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912791199888) (lf 3473785) (lf 8412553067204515938358))) (node (node (node (lf 11074117765) (lf 1035940072535146572) (lf 11074117765) (lf 11074117765)) (lf 3288703017) (lf 909359) (lf 7114326027)) (node (node (lf 2214731789) (lf 936856483759947784) (lf 2214731789) (lf 2214731789)) (lf 35738356211743) (lf 3260681) (lf 1035913684256079900)) (node (node (lf 51129237020685) (lf 936859783234404374) (lf 51129237020685) (lf 51129237020685)) (lf 113263053914246) (lf 3195205) (lf 8412580083304722071596)) (node (node (lf 30239321546787) (lf 891813892698193962) (lf 30239321546787) (lf 30239321546787)) (lf 1654938) (lf 3473791) (lf 1026920777310273590))) (node (node (node (lf 9740205138888510980100) (lf 126451891126374) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959873587) (lf 811059) (lf 85769020833820)) (node (node (lf 1812127763) (lf 936838891842076684) (lf 1812127763) (lf 1812127763)) (lf 1581121) (lf 3227925) (lf 6442876968)) (node (node (lf 6375858207) (lf 7305658338692754096160) (lf 6375858207) (lf 6375858207)) (lf 1495245658989871172) (lf 3424599) (lf 100060390408244)) (node (node (lf 58827831894059) (lf 114361961480254) (lf 58827831894059) (lf 58827831894059)) (lf 7181475939) (lf 85769960259595) (lf 918836586618650682)))) (node (node (node (node (lf 1138821) (lf 1026926274868330560) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 127557309120586) (lf 97318390243469) (lf 97318390243469)) (lf 1062975421309026468) (lf 100063611633671)) (node (node (lf 112711552868493) (lf 6124994647185017716744) (lf 112711552868493) (lf 112711552868493)) (lf 9076653869361651826838) (lf 16577781943) (lf 819740901202378780)) (node (node (lf 1319063) (lf 936839991890591764) (lf 1319063) (lf 1319063)) (lf 4765294659) (lf 3162411) (lf 112157300195368)) (node (node (lf 864779649745649808) (lf 1044926384021225508) (lf 864779649745649808) (lf 864779649745649808)) (lf 14027448523) (lf 3285391) (lf 6443155508))) (node (node (node (lf 1409359877) (lf 125351439925320) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 1630363545429098538) (lf 1035933476472012864)) (node (node (lf 1302667) (lf 1044926382142177288) (lf 1302667) (lf 1302667)) (lf 846779546229620890) (lf 2105536) (lf 85769021095964)) (node (node (lf 10537361555) (lf 828753600967917590) (lf 10537361555) (lf 10537361555)) (lf 13758931077) (lf 3359035) (lf 94566053478444)) (node (node (lf 55528894308389) (lf 114361558679590) (lf 55528894308389) (lf 55528894308389)) (lf 1613973) (lf 3219847) (lf 864791192066850870))) (node (node (node (lf 13221798021) (lf 125351439925334) (lf 13221798021) (lf 13221798021)) (lf 91880723694654925561987088) (lf 16040902862) (lf 125352379449355)) (node (node (lf 3288604689) (lf 936859782294880264) (lf 3288604689) (lf 3288604689)) (lf 96111964126363120197550110) (lf 3244301) (lf 837764092583575592)) (node (node (lf 846764701413228692) (lf 828753601236353050) (lf 846764701413228692) (lf 846764701413228692)) (lf 40136939708425) (lf 3457353) (lf 94565114118188)) (node (node (lf 88858040197222780681601030) (lf 8781541985277836836906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1826911) (lf 9060024331) (lf 100063612059702))) (node (node (node (lf 106507) (lf 114359947665440) (lf 106507) (lf 106507)) (lf 12550824099) (lf 2023603) (lf 774704904257503260)) (node (node (lf 801725406134829203) (lf 828759097855049740) (lf 801725406134829203) (lf 801725406134829203)) (lf 175926222913568) (lf 3211543) (lf 1026920777309929512)) (node (node (lf 10671579287) (lf 828759099197227040) (lf 10671579287) (lf 10671579287)) (lf 114912724082829) (lf 3440993) (lf 1026920777309929524)) (node (node (lf 102815948431523) (lf 127556503666756) (lf 102815948431523) (lf 102815948431523)) (lf 15369789635) (lf 9060483112) (lf 102262635233338)))) (node (node (node (node (lf 1138823) (lf 105560230592576) (lf 1138823) (lf 1138823)) (lf 8707709976289488486564) (lf 61029808136231) (lf 102260353220615)) (node (node (lf 6346382602072256233604) (lf 936833394015420424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1531963) (lf 206716307161204) (lf 837755299040804892)) (node (node (lf 1220745) (lf 114361558532116) (lf 1220745) (lf 1220745)) (lf 13624729795) (lf 3457325) (lf 125351037239336)) (node (node (lf 2886000675) (lf 114361558663204) (lf 2886000675) (lf 2886000675)) (lf 13893198023) (lf 3457393) (lf 7114326068))) (node (node (node (lf 4630618117) (lf 8053932104) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 15906676909) (lf 9060401224)) (node (node (lf 1433735) (lf 936845488643506184) (lf 1433735) (lf 1433735)) (lf 12953559213) (lf 3285391) (lf 918820093944234012)) (node (node (lf 6862900449933387776138) (lf 936845489583030294) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 47833655337027) (lf 3522875) (lf 8412535047308448284716)) (node (node (lf 125905692565667) (lf 936856485773213734) (lf 125905692565667) (lf 125905692565667)) (lf 52232641372183) (lf 3441021) (lf 1026920777310076982))) (node (node (node (lf 319495) (lf 8053932118) (lf 319495) (lf 319495)) (lf 105564995961004) (lf 131407076245678) (lf 8053932043)) (node (node (lf 14026940557) (lf 8781650052977196253192) (lf 14026940557) (lf 14026940557)) (lf 106115691372703) (lf 3162383) (lf 1026915279751708712)) (node (node (lf 2214846491) (lf 127555698114586) (lf 2214846491) (lf 2214846491)) (lf 12175202411205714526218) (lf 3244363) (lf 94566053756972)) (node (node (lf 1035923583015338118) (lf 127555698294832) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332690051105) (lf 105562176487435) (lf 8412580091001303466042))) (node (node (node (lf 1155211) (lf 114362497802310) (lf 1155211) (lf 1155211)) (lf 11363716796102272647188) (lf 958565) (lf 864776894657495068)) (node (node (lf 10537312403) (lf 127555697999884) (lf 10537312403) (lf 10537312403)) (lf 106115691389105) (lf 3162395) (lf 918836583665713192)) (node (node (lf 14966841503) (lf 891813892027105312) (lf 14966841503) (lf 14966841503)) (lf 130305886822541) (lf 3391845) (lf 102262634922036)) (node (node (lf 837765199679471754) (lf 127556637884486) (lf 837765199679471754) (lf 837765199679471754)) (lf 1876069) (lf 94565113888779) (lf 102262635315258)))) (node (node (node (node (lf 1335435) (lf 105561170198592) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 135805726957799) (lf 102263910383674)) (node (node (lf 385055) (lf 828750301493461000) (lf 385055) (lf 385055)) (lf 1414164371814563866) (lf 2105581) (lf 7527136358968959959068)) (node (node (lf 1515657) (lf 936857584076898324) (lf 1515657) (lf 1515657)) (lf 42336097181763) (lf 3375413) (lf 125352379449384)) (node (node (lf 15235063971) (lf 828755801064947750) (lf 15235063971) (lf 15235063971)) (lf 16040714439) (lf 3375481) (lf 8053932084))) (node (node (node (lf 10000343173) (lf 1035940071327137868) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 909419) (lf 9060679752)) (node (node (lf 1695919) (lf 999900281473581064) (lf 1695919) (lf 1695919)) (lf 35738356244535) (lf 3383707) (lf 85769021292572)) (node (node (lf 15944730714125) (lf 127555698081814) (lf 15944730714125) (lf 15944730714125)) (lf 56630687899719) (lf 3440961) (lf 837764096744439852)) (node (node (lf 1026915284114751620) (lf 127557308825638) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966939803) (lf 3359103) (lf 918834386655871030))) (node (node (node (lf 1368199) (lf 126451891093600) (lf 1368199) (lf 1368199)) (lf 1466419) (lf 958547) (lf 837755296490520604)) (node (node (lf 14027202705) (lf 7305604284502109274124) (lf 14027202705) (lf 14027202705)) (lf 864796144299327646) (lf 3293455) (lf 102258474123304)) (node (node (lf 2080595991) (lf 7305649331493499338784) (lf 2080595991) (lf 2080595991)) (lf 13758980291) (lf 3457357) (lf 1026915280154820652)) (node (node (lf 26940786663433) (lf 8781541988576371720240) (lf 26940786663433) (lf 26940786663433)) (lf 193520556818464) (lf 85770967367708) (lf 102262635036730))) (node (node (node (lf 1155085) (lf 1071978764957499486) (lf 1155085) (lf 1155085)) (lf 11437512784544503578662) (lf 8121147495) (lf 85768349843484)) (node (node (lf 10537312389) (lf 999913475881549836) (lf 10537312389) (lf 10537312389)) (lf 106115557171377) (lf 3211553) (lf 102262634922024)) (node (node (lf 53328528777233) (lf 7305793446681575456800) (lf 53328528777233) (lf 53328528777233)) (lf 1062963875027648652) (lf 3539301) (lf 1026926274868150324)) (node (node (lf 26941055082509) (lf 15570960568) (lf 26941055082509) (lf 26941055082509)) (lf 13134604253569890156580) (lf 9060401204) (lf 1026926274868215872))))))
set_option maxRecDepth 524288 in
private def p17063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e1db8106948329040dd4ac189ce136a55cc01b03752a2e0fc809a951304e40794a619522170601784e48b7b150c24e45bb89ca01922dcc4cf09cf139c07945b5893a150c17645b3808e08541bb809a847b08f417145af8b6e15862b883d8851f15842db4287850e11bc14745ad80de2a220e2c057038916962418a608b3b031c545459982b22b3a2c7c159157114360ac850c8b1701bc5604581809606ea034c05300d10196029806480cf014c03343ff88ee0ffa092c0710249073e02b81ce811301bc044412780e2049a042c06f01090d0602c8340868701641a141d180ae0742083c055020d041602a810482070154081435780ea0d5a043c06f010d022e037808a84ef11e413b427588f209d213cc47904f109ce23c827286b301d41ac440188ee10021fdc47707f50ff623b83fc8af316942c045678b4a159a2a6c5a50a9914b62d2852c8ae716942bc455d8b6a16ca2a9c5b50ab914562da851489f716d427d400b8b3a002a273c59d09cd135e2d684d6896316b425845458b5a154a2a1c5450a8514de2a285368a4f151429345198a8a14622b8c5730ae115862b985608aa315cc2a845858b32162a2c1c5990b05157e2cc855e8a9f16642a7457b8b3215ea235c5c108d515a62e085848a0f15a428345038b1e140a259c5af0965151e2d785468a0b16bc282449d8b7a12722dbc5bb093916ce2d9849c8b3716e424e44b58b6e1272235c59b08d5002e25a800a896712cc00544b18962002a540c0e700aa2a0254dc4791535293603d8a4c945301845144a3381ba28ba04ec0770139026e03b809a83ab017c0ea436180fa0d820ebc05f03ad07de03d81f683e301ec0f841f380f607ca0fac07b03e9042e02e810a813301dc04c409780ee025a09bc079026d0d260308348869701841a54a2d862e28ca020c0411459076602f81d889cb130c2d784e501e52b5e1f7831a95ab07e40dd43a786ea0e9a569c5250a2f166428b4a91819a2a42568c439042d15662038334869b01841a6453982da0f52184c5690a710c1e18484a1060d14ee29d855889ef16b427b4a7985d229e2567c0e102052b360d78a2080d7016c020806a89bb0e7421240a389ba028a565c39301812a26544808889d3163c2744ac983160c2a563c2e9030515562d785548a3b028c28e8104958b02b405f82588b0f161c2da8ac38b86129a003c27d000d2b060168088957f13142884abd8736115255dc23908a9138627080a29573014c0824ab7857e060a26bc4d7014507160e281d0956b014c0ee803100c92a0e05e80bb08a929de262851a8a1b032c0ef8223000f014c54185690a1a073c003800314ed2a0e02984c909ea2a0a559c1f904a929f600580a314fa12ca289c5690a25152e29d854a95132a240514ab1808e082c557c19b0375136626c80a2955b131426741e980e607a2555c24505dd2aa616282ea954f170c298c5b50a612a8e02980cb02b2060c08184f10a010d1e06a8aa2862701841c88313068d2a3603b80d5041e2a32552c5a30a7d2a8e1078258892b125424e85a10b6a16ca550c32d081d168e2d285a289bf137c0514a9f88f2098c13a4a9d890e0f4c2554a9b84c609ca172c17105c92a6613382cb0539297e1ca84548b7f17042df8a5e94c311d41318a60952f0e8422a4a9388f2098c549450f8b5a143a54ac43f0e41142e2ce850a898b16742624a9180ae077c5484a9384e6295414e452f8b8214ba548c02f00c913362d784cc944711ac24e8a230b352a3e25f84aa951b011c04b4a8780ae2a1a545c157027a028c0438a8989ae16b426544db89b6028a543c19703a12a1607384b695070194000810294e701f4534c38f018112de25b80a289e31674278451d89e2167426d44b7896e137225cc4b90a3913b62d684ec89f301940518a69098113ce2c784f8896f12dc27981028a1329cc2844a8182be040a53fc5ad0a1115262d6854894fb16bc26c4a7b819e29e60c180a314d213f253bc10300ca29d62768a738b5a1302538c5af09c929be25c850c94db170c535c5b50b0d071628680a30972137a0dec1bd00260712534c5ad09ad165e22d84bd897a165a533c47d0952286650c849294cb0184189834894c7005401381ba8b6312a425fc5bf097e0b7e2d8849c85bb0b7c05d82dc94c30a7429784bf0b3e125252aca550a5d297e23e84aa94bb1684290c5b50a4112ee2d184bb0a7e0baa52dc19f0051296624484aa8a5317042944a57831203ec0a74a558b82147a51ac2750a47127451a852294a712ec29682808ac717042b14a5185560ab413781f0949f16942914a4d846a07c2525c435065a0de2524c4a7148f11642df85c10b21291624983ad87b2168c2d2856e87470e8c05683ac94871224164827e948306740cd82ae947f0acc1574a3d80c20d1a211c58f09e5107620e842308e528ee05980b9005128e623b8401146f12742bc8a358b4a16da0cfc19d033e11ca519c061072e0d1a518c0a7016a063a517c393075528b602d80d900d528ae02d806a94530e441a34a27893a0bac2d985b50a79289615d84a4944717042d84a2188ea12541fe8a1f8b4215de2da8576943b127428b85990b71286e21c84a49433167c50bc5c10b7d126623a8498892f11d42418496942b092422e4a1384ce0afc14d41d9834208d40ec436787920d9a249c4750925) (ReplayFast.packedGroup 6 0x24e408c8904867b02e4053833d075e17cc1d289248be70074006833d075e0cd45fb83ad0172029c02d8407074a222402f805d120e243c48483b717d90cf61d78bf7075a017419e83b7176a241a19ec3ad17ee0e2448b805f00ba2f9c2f98bb5120e243c0b2833d11b60dcc1bb89230606245403a805117d50cf65da8363067a24542d6cbdd06072eec17fc30305fd0cf6062802d00be243c028800d0036077c111833d0b5a24240fc8407037d17ce05c80a70be52f9e02d80b9014e2f9a5fbc061176a0ebc48f4bf5888610625f9c44305922d925f8c52704f1245e5da83af122d2fbe240849297db07742f648c980c2016c4644beb819a077c11184d70a3a1304000806497d30edc0ef85ec97c72d6c24c4b8f80b6222248dcb8f080116fe2df8498867b088c0c981ff0b5a022419e84cf0a1607420e2c1db0389222e05b80a704b10eb61d6888b0172029c02d8be302320eb2445c3af0172029c030811917b117be13e8a06875b01841d68bb5123d0eb605c80a70be6222c1d68bb5069e246c2f7894d121117be02f890f03ba17ba5f2c49308d6167a445c05b178a222a1d6c0b9014e016c1d68be517cf0eac4444be5875a02e4053805b02322f8e1d588bc917322e44574be1885610a41f6840e97bb02dc053842b086e09622cec0710b390eb61d6811917b92f7e1f283fa875b02e405383ad0be70eac49245eb8a4209e21d6c0b9014e01841d683ab123d0eb61a78bb5123610ac02f890f065a101c48481dd0be617ac24c83c907592f7605c80a717ba0eac48b4bdd80c20ebc5da8bd697b727bc1a789f697b30eac5ebc9f3176f0d3c4f5494d880e2eda2dcc1410b71237e46f894d027e238a46fc1410276237a1dcc46908c60ee25eac47d094d2f4e21c809506fd2dae0af8b6a85830b0414d4bd18b422f3e2908272979b06c420045b98b72021a2b2c5770ac92ef615a8bbc9797092c17749a380be016c455898d03c2268a5e4cb8f04e52f1e1878324978b02e405a83d49787110c2534bc18a86172a45cc1db11712efe006801b086a10e40e14b4385762d0a5dec131029d2eee05b80a704b52ee602f805b11a626fc0ee899c9323077c0ee8990976f003400d81c0976b02e405383aa95ef056c57b41c5844607125d9c2b3055508be0c9822f03a1032611380c909b52ec615a84a4854f01cc03888b3054e225a5d7c31908e5041e0b1810681a303445154bad8b3616142164b4585622d125d5c5a10aee0fea5d4c47f09252e9e2338276974b0f9c1fd4ba386460fea2c3c58708592e862c9845c9673166c2af836a86cf10fc1f38b3908590a3e1e4828f06cd2e7e21e83eb085927e615d8439012a08624f8c0490139230e4f888c3069e27e25c4c47917112e7645489a9069e26aa5cdc5730b29053603b8079031605325ccca1709512e5e0d88a9a972b09d45c9c5270b56124a5c8c47d17052e3e2bd8524971b098413a4b8b879a2e0a5c4c52315352cce2498b330b4d2e1e2d0852115352e162418b8388ea12525c0c07d00f20f1a5bfc59b097a11625bec5850a692dee2cd857b07f52de62c2842e96ef0f9c1fe45978b2e166a529ca530b892dd61d5837a96e712f42cd4b71846a06840eb44658092026a0d2c46108ca0ee20d1c1a3034a11ca5b7c0730442137a5b6c3d501520ea202bc057032612c25b5c0e70a392da603a838509ad05c60b88b67854e04da5b2c485095105b60b680c0873f0e7c1a54b63846209622dfc5bf0b3d2d8650f849296bf0f9c1ff4b5d88b62d6e25e85a689e713cc268808696b308ec0ea4b578966130a28ec0550a392afe55f81e896ab07f45a9c19703d12d461f98b4f891e11ca5a6c253056e10e404782189697103c21a84370139042e0b780ed02152d2621782e1857a078c15442a585c20a94571425d8422035404d425784ba02ac12b4b47949e14fa5a2c2d104d20aa25a1c09502a92d061f283fc8b9315c42e44b3f81d204da329c43f09511946328865285c716142184237846e0b8a59ec0d707512cee21b84a496730fec2b98588966f11e42cd4b358b362cce25e845c9663098429382728ca319442d08498853f0b1414f4b2f812a2cb6098815296570cb41d84b2984c20b241404b278b361614219465194d601d403986508a6714cc5278a9e964b0f3c1e146518ca210c621f84308ab715a42ad4b2387e200a2590c0ff07612c7e1f883ef00512c0e1e58b02963b04c41e14aa5954a0bb258dc24904052c6615984a4962f16142cd4b15857a0bb2589c2df04c614bc1504b1185621292587c28f16112c3613182a09617066c0f84b0980ea01bc1b44b0780ea01cc57f4b058b461622581c07100de06040a44b018b46124a57fc3e708650b9611b82a705c9001626d800503a12bf600881ba89ff060c27f8084959705b406e8aca95f713b42654af98282021257bc22505d20b3a57ac0c906ca00dc0444af381920d9401b85ac95e310e41be4aef815a02ac22a40d981b2010e0218a2a95db058c13e810295d70e4c1ea430184220c1418084a495d309ec171450983262ad428481ce95cf04f40c142ff85fe1292572caad010d2b8e17082e3056a09a415742d585aa030227fc4cd09fd2b861ce834a95bf098c14d4add805a019210ac13f01e5034e06983aa8427085410984a495b7104c2144ad985f2129222bc42108ad)) (q (ReplayFast.packedGroup 6 0x1c05c80b7059e0e2c22a88d4859f016c00281c9000e22dc06982cf06790c060f4851316dd0b3e08e890705d2071c11180cf02b2038402d8051118e2314187803b059e136448688b304b60bde02d8019027204ec0b88896859f092c2e7425b81c22b02114c007000a071c02d81c9116e088c069811d120e033c0ac833d01c20144037803502822b04107c05b017202d41c483d511a1082e28084fd09e2135c0ffc33b0209072600280d3023a0cf402d8bb5120e24140ac8bdd11162eec5f081f905ce083c44380350282031c27f41c780be016c455409f8172029c1d24005976a001c1a7833d005e034c08e805f0452032c04f8005137e26dc0e380650b5a25344d141c7869e017c4db802f01c2130426184ed0a8a29c42c781ff066e0cec1b1837306ae26f2002c0cb069e014400281c70392096c10585ad13b5096e55a82ce84170144002802f01c2130426184ed14e2163c0ff833706ee0dcc18189e1132601d402b41c981960d3c01780e100a228345dc899d00ca064c26084c3041613b41b9858f141e0cdc03a84b2838f0144002834f014e071c50685b313c6083c489400582b2032c0708a9103be088c26084c509da29fc2c7833f067600120e3c15901960d3c0708051129a16b44ed8a9103be088c26084c50b9e136c276833b0b1d027e1a7809f038e23e44a68900838f0d3c02f81c7137e25344db41c7828201bc065802f00a2003400d825b00ca071c27784cd15aa02120e3c159019600bc07085990b1e07240e38337067629f204fc0cb005e038402f805106020bdc4df809f13390c0606580b9016a017c47588e7156a1304276821107aa23fa17bc0cb005e03840a082f70b7616b44d142f7819600bc0708051013e096c54882cf8b5a264a12dc1410b81027e037809e84530d3c01780e100be01444c08969131208a4472806f018a25344b0809f8326027c55a833716ad08a6114894d12c108a602f8969005e01440ee819304160ddc1b98303130e25cc03a831116ae2a4204fc19303ba01bc0628ab5098213b453f8057020a0ce404f81d0842b14fc103c5a30931034e02d80d3176a22f2081c03500de03840ac88db018e133c26584f10016135c0e6810283e302e405383a681a707c406580cd018a081c4ea88ef01a625ba103c0b9014e0eac0f880c511ea032c10389788417029c00e800d066a026c0ff83f703f213ac28381b4840f02dc053825b060209620f8c06100be07c45da8bd7135e27fc55a894d132d07c6003833d005e02e405b80a700c2017c02e80510036130c266820717b626cc49f89ff01c20e941b1836d06ea27f447b8311011224340fc81f11395081e26084ed09860cf402f805d041624745da893b135e038457689e704520cf402e893b01c229c4266802f016a007400c800d059e0cd40ff840511ea03cc10a8139040d0b3e05a801906c60dc41b988f5010e04e409f82079462255417e820684530cf4003805d1276038402f89af098629c4260802f00a2007400689fb00ea0c4402b890d132e2724203833501e604e44878bbf06f508460b283b70209082e003834f176a27aa103cb11026d001e0308007176a27ca0ffc0a7001a2a2404c40d38172034a003c11d000d065e0ff808482c70924177400791920cf403085ef12ee082c4b8800711160844181400780c2017449380e100be259c01788e3018a001c0b184cf010a07e448a895f09ca2ad20b1c00700c2017449380e1005e139a003c06111c6031402e892701c2017c4b3802f016e02d405380190272237c09b8297045225f40b1822d04fa2bb400384f503ba0c244af82cf05ce09540fc8207032e25b2114c019016a04dc14b80b7014e018417b817112da2acc0cbc05f00c2259c0cb8229018a01bc028801d001a07a42888513098a002c2698ab50b16257c1b1831f130a15644bf420b867a018402e85ef124e038402f8967119202d400c8a910446130428784ed15da25f447d81390416238c46f8171026e25b414b8b5484170cf446485ef00c223ec09c805d124e038402f8967152213042768aed12fa132425c8a7f0446077c06680a7001a025c0fc824f05ce261402f806112ce14244af820b12da2b6c5434509816e02d4574850891f7018402e892701c2017c53089668bdf2ed447d85ef11920cf4030805f00ba26e44a189dd0b822a4248fc0e101e517be47d8bb511920cf4030805f00ba27cc4dc894301c22eec17382f70bde2a8a2e0c0e10b8123ee5da88c9067a032c05a80a700c2017c02e8019001a04e40a0813b1372250c47d895902b2025c09b81f9052e247c54682091336273455a819304522afa48fc019016a04dc14b805d00c2250c02f89b913ba247c54881df000e1304503850f02e22d4c4e6491f80c20064111822d045227640b889c2923b0cf4078805d00b6048248bcaad152124560068ab8922702dc05382ff04a9236e0a088da921f029c006820b012d243603981970965242601a88db818e021a10ac035042916e606385b8919302e405383ab11910cf605c80a707560cf402d88bd067a236a483c05b1145241602d88d291b704645c7488980ba016c449450d89322d6c22c433d976a0cf403089f30232247a1d6c27d0a190cf619e80b9014e01841d68bd88be72d7424c43ad875a0cf41a785f300be0464486891d0b5a2fa448945f380ba) (ReplayFast.packedGroup 6 0x10f61f5843d085d02ee15a80ba92770e641ea493785560ab403d826e84e301e403d82ac84df09bc138802892670f241ec492d88f228d2494c0d7075502ee5c08b1d02620f1c1cc80bb07a9249e1e485ae924b015454245b787a6121c21f84a68ac316dc1e98560924710fc5ea444987d611245a48b64923b0f4c2d98bd4922f05e418348b781f622da489c91308b1143e2218a4888d311a428748cf85a2233a48ac1ab04e5244e5808594921f124c486c5a7097a083a484c44308b102ee05d817714a1241e21a8bb0920b10fc286450f8a1e0ec2480c19f037523fe0d5888291f7120c2ec48f9979a2e6c50a48f5836223ae23e88ea91df0f2c1e486b491d7126451085a108ce2f3a271c0f109c61262473c2c9153923960d881af0da9238e5278ba691bf03ec1d843f5891e0fd423948dd836206bc36d483d832e0aa238bc1ab0e2d1af618e82a68d6f1e641e586848d671acc35b83c90d811ace1e683cb10851a8e067809e8cff19fc1e483cb0d651a7e34f8807079a1a8a34fc3c907961a7a331c3cd0cc519fe41e83cd0d7919ee33d8789079a19fa33dc3c9079619ea46dc04f00960ec2332c4790cc923561648a2691a311245cf8a6d16c9233e1498228897712ec24948c996c22e92445c23f1115231e5cf8a6d11551b460d881af0da1231651b8ba4916f062c0aa48b388de075421248ab8892121425348a384c22f9244bc1e30435224e1e984a688330cfc24985a70b0610622e0c179162912e61f5844909711046208840d06622c8a24bc5c1092d222e0bc82ee91130b8425448878362220e13082728d032fc424e467182460f0a335c1b104f11996598849c8c7f0ac413482d10555189602380988bdf09842f745fb830216d22f7c1a904e5176623c84948baf09a45a845d3862e0e5c1b045d187ce173e51b83fc8b8309845e845bb87ce2eb22dcc4e3092516ce2e483d88b5b0cbc590459988ea11dc3cd458f83020f822c5c0050c7d156600286248aab2f84208453f89021252118c23103ed144e0918b0c8a1f03c413a450989120b24254450782520542282ca5515bd13fe54f8a5d0931081e10385c489fb2e343e744f594d613be2c9845889d712145e144e787ce084a272cb4108b6076c20d44e38bd6168226dca1705f1134e00a81c084a7094c10e44c9961a295454d44b9867e1062259c43f14cd12c6218843f0b0a171c2544455954a125a228c331089f06e4207440588862d921e2c293050d0e9e1628a9286ef00142fd4375960a10c21a4c47706910dce0d0823503ed0dc655384a886930f9c5934103819e040a19ec48517e9032603780c886730e4c5b6431f806a2be2184c2b5165d0c0e01a88da85f30b2452c423d82ee08f2068c0550b3100f601e80d085ef04c41e242cf80e201cc58642a781e20ec212ec19903a9096e58b8430845b01d40398430845309a41444213835e0ff2107c43f08b1082e0d68b4083ff2f8c22e41f194ea019a0e6c48f0691071e5cd845a8327064c11681ce838b05cc59f41b587ea00a2050c47d0141065e0d08a4c81a7101c21540b7816e034c33581af0ce1034e0d581ad0d0102de32d86650362197200ec44f017e1142006c47f07ca2eac249400784c2288a002c00501a6001c05c80a70756017408e8928800f017400280d3000e0cf402f8197005e00341b1801d176a24cc4a488dd0b5a236c48b8936803b003405c80a707560d8c02e805f016e24cc1bb83730606251c49b838306222a44260854506ad0036065802f00ba02e4053805f003a00341d280b71266252419a83f7080e16b4496893703ba064c55a84c3099a141408181b5151623720cbc05b000a01745da8892820705040cb40f383be088c27c40b780ba22241a7894081432864253409f83260712002c007067a034c00280b70206047402d801d001a027c19a8363014203cc5da88cf1146221c1bb81c7019e07320e3c0e100b6071c0e6c303116d071e0ac8311070601d402881c681e7017c02d88ab03e2220a050c00d003a0cd41b180e100be016c01a80a10b72226a050c00d003a0cd41b180b9014e016c02880a10756228a04fc11d01c2017c02d805103fe01bc01a809f119e22ac4518383062205640a080c701e6096c27184ed096207342cc409f865a027a050c03500de03840ac80c70142236a0ffcbb503fd071e11181c70aaa0d5a0ffc11d00b6228c44381ff116e0034196825d060507fe02d88cf070601d402f88ab01c2088c0e483b7178a2342081c01d020602e41b04103816e034c1b8830303fd028626784cd09e2071c08280a1066e040a0ffc0b706e607fc002805b041601bc443420b816e07fc00280d3023a016c45180b706e60d8c0ff800500b6221c0ac8005067a0384003805f00b601440a080c7121213340e388ab044622da0ffc36d013d07260ac80cf0a3902de5da80b6838f13bc0ff84d8816f001c002805b039222dc069833d0452221c05b81c70446047448380cf02b2038405a805b0032082c576827d09ea13c4184850115ee060c14b8139027604dc44b420b80b6231c01d830f120a04744838159038e038402888c5041e0a4c17c842b08520fb410981830416016c46280710bb20a9c2e985d10b4a1752109c0a7001a04e404b82131695083e0ac80e100b601442eb820b03060bdc10788b3121a136205bc05b000a))) (q (q (ReplayFast.packedGroup 6 0x52e02781c2820f0f0c1e383191259040e21f84ef16ed03460c382d7060d02e62c185c6816b149c54d40a78526062c183408b87ce15ec2c2863907f901a627a842c80c30dbc59e405f88ee106a02ec16900f20374534405b85fa0bd4252402f86062bec068401981b60e92002c3c50a7900061bb80010b16176c0818019000a0f4c050843b00d10066045858b0bb6006405c80b507aa040c08c811d07a62acc002805f00ba016c1e980a100c224d44b588ad005e2442030c06100ba105c2ea8983128a2484017c0cb01a200bc0f8408b8002162c2ed810317de167c50b8005090211d405c80b507aa018402e826107a62a74050843b00d2022c13e84171289022e030805f00ba26ec49a8415076a11aa034c48100c2017c2f4863d084a0fb41f18acd0c7500660818bef0b3e285c05c80b507aa00640818bef0b3e285c02f805d07a62a7405082bd050e10fc306401980be0f4c00c8a9c80a3121c5298a9c803324f44d8400397822932000c58b003200041ed810307a6189a000c10307b6136c1e783c3024600040c08103079e11ec24985a10a620f4c0288ab5000500061ed83cf0786040c26d847b0926168427d85310ab2006400085cc80a30b14001c5df163a1862000c10308f6124c2d5854305de092c00083d10bd9000608184930b56150c177824d0496058c1e483cb05da08940b385a10a420014030805f00ba014405184e109b2137c211854b099a29bc0458001172a16e4130826503260f4c2888107068624c2000c05102ce135c26084df14de028c21184e900be017402d80690002000c01c802f110612dc0e7888e80d3059c030805f00ba016c03480a7111a228444d827d01c22b3a053c103079602d4053805d00b6063c0a5891f1101173623d8103092616a42b883e08ab32c0c2e644db87b6040c1e985fe87b7040c00c847b017202d4249859f142e136c24783d507b613ac31743db88f6124c2d4857107b6123c2cf8a170b7e0b142ac85e11156178a2accb1d0c35136e00286090ab211ec24984db0b3d156600c85588c2704c415a82aa8bb7001431b4019919602e405a83d5154a162c0818019024611ec00284930b4216a429885710bb6184c30445db963a176c1e583d880330064465461b89d6186a1e2c5311569006605a805d00b6006414983c505a204dc0c580fb0241232e05c80b507aa0f0a1e2c05f00ba0f122eac06100b6232c20b88d68b9b17341678b1d0ba92ad6131829c954b040c0028aa4956710ec050493d80ba09f449e4aad86c20f02552c3d30c6d184e54c861295471484131846908d518e64c081a903c6085a272c3e50b8617142e385770af212f427245f3848e17ca081c0050c7100d601a810295430254578445188721142548c43515410c7e063831e951b0f245844a87886e2a1a2ccc4790b31001e23c8006896f015425b41d180ca000c0e845c987b21724255496f88ee1572378c96f0de10f6e0c083cb07b5094e10e821b04a207da058c08d04a502be03b807d06f9005e15a807900f602bc0588ae3002d2a2e1f7832b0815273623e89cc95130f2429f4a8787e206dc206423787921b8a0b5c16b046d2a160f28b1294fb07941004a5d84c62972059c1ab016529d60fd82ea94e30cac1d84a6d83c62b7a530c17705552976162829c944704bc1e149c780462bf2082c0e102092716511872e91632714458834f138d273624389cc85230a24089829094af08ec0eb4a5589122ca2528c3b716d5293616282ec816702cc5a38a9a946f0d7c1bc412d825e04b451ac92d078d04b61e083c306c204bc51d40ef825a03bc087814e940f123c50c84728f5f281c3d74a0d858a1e824c8c7ef07a61faa452ca0d114a26444c54a3183562a6a511c77703ca1e7a50cc26b1445283650c8a0c944709b401443a587260e92510c3c907c11ebe3ec82cb0f5d287e1e783c0943307840ed88a8942b077c4d94a0f812a0dea506c9a1132222d2503c2c9058a1ea2075c0eb08e51f1623e87c493f7054408a81528a0b2a6c162850493d72e1c24c49e1811a05424eec5eb0b250b5616982d493b710fc52449d9857a194a48dc91b04e525f62d6813112f927561f38ba28867078c21949cd890a2152219c355086525f65c0897d078d272e1f3842c89df15dc27747c5890e12243e2453f88ea14fa0dac3f30369248e19383b0840f081c49149c9840e2a724decbc916bd26e623b81b1136f12d42b9c573149e268e13c827301e2119c4c383b08a8b1514265430184420c02451c483114526762498a1f16ed266e5cc8590907b09a441e8228932f048c0a749938a7a058a4c3c31d07fd261621f8487128d26061f3842e92ff10fc217497d86be09ba4bccbc916ed15061248a150a820baa4b9cb9b08b9106e2cd83e716f1072e0e5841a92e304c41e345d188ee17422a0c4bd0a8125be12581fe92db091c22d4969863a2f824b3c43f0be511265358a170891165e124859692c301240a9495f887e14224acc93b078d08de1578237055525560ae86a2929b10fc4a3c55d158524b61cc83608a2324245ad8ba883d30984496400b832a002c28881e892870fb45a74495893a149c1398463092909fe38581ab0ea10916130848304fd02ce12282ea814b01dc03e80a501662dd200bc079002e24da4a0c26f0551241e257890688cb03ec52b846502a5) (ReplayFast.packedGroup 6 0x28cc4fd83bf0be5222e5a1888b12c10bee17d8786813b0aec04e445b8fba20c43ff87b708b61e1217dc1b10ea1000600082fa8bc300042f0407d800201f20dac0010369281e0008a7289eb000427a49f98002281a02dc00100b527c60008b1e829700040a54941800225020c3c001030d0176000805c85ab000416a49e180022862137c00104dd1046000841093bf000456540c180020302014c0010051273e0c08162939306045e5474d85d6078c11f89f888b70afc2418263172a169425d845501e2048c12481790e4e1d3204ec439012a086a045c4bd0116116a022c09d13e201141d849c387420f524ddc2b5136f04c415649a5856a2cb24d1c53b06b1266e21b8a24932f0afc53a8a12887715dc290843b042524f6130893c92c30aec04a8439043906360c689e0809b01344b0498f87de298c195840e891b0fc40cc840c88d711ac246498391ee05044bd49819302277c11589c29303088411389ce924b01c449242a985660aa21fac07107e91b6e36d82490e0d25f624985a114d6235c0fd842e8cc70f243314603815a180a4b5c0cd00a6089c1c584f892c702a405e83aa92bb2e1c249492b82ba0594495495b85ea1bfa4a2c0df0755250e1538a9e800b048c00248c588ee231249ec483172924ee1628214926f0fb431c4005800a0bb210ac21505d924d621f8b7e8fc3031456e46958fc20f2c34a49318fde0f2c34d492184c6247e0d78978827704ec526491b85962a72449c2cb14b1178607a80fd0051156624985a70a9e0d4224ac1770bc10e6e243889280470d7c2ac40178046005a058c2b9016108d6062823480c30e3c03040d187362aea010c29301a1003e010800e84db09b42394253856e094a20cc479092904b62408418802f0044096400f801e005a3cbc3c906d10dee516831306f50bee0258a5a810b07f404242f385e60bec252423984722c2a2c7c3cb0b1d17261e985c88f2302ec21c8bb08c031e5c3c883d3090e1802488c355143d19c633881ce9133110c5bf45d587a617523cfc3cb0969180e05483d480a30b2c13380508c031e443cb86010c061e7c4e48bef014229142d48445088e0f2c2b881ff07be033c44c8a7889cb110c27284ea91cb121c1628aa9178212aa46bcb5d0925232e23a855c917309a430948ad81e2265a455c3ed1521229e1348942914710e458c48a1857e073c09d8454801b003418e8ba90b422a8c2cf489d887e110c433489b886a0d7c194837c913305740ad85be867b020c1e68a1d0409071e12381c681730f9427580b9067913be21f84ef1749223e4cd84588af306bc44641cb8b2a15e40e5488d88f226da440c1b10aee14844d147b3835e1b4a1ebc2c5172212642df85ab07ae150c52646f5878a1bd23cdc2c515391e56131891a8edf10fc4c044f382a201140a7420b8096011c0a940f380a603ca0eec42f16fa0a6a093c127041622740ee8962841707840ed889a824f257444c81df12b500de01b80c7027a13cc09341c78886071c105475988f2289a39bc32f07611c9e15d814e82db0f3425a407d80fa0e640b6471788f22a1234bc2b9056204da31ec47d0c770ec418e88c88c7310dc207463783f202ea306c46f0bfe1834317c4990b4e12f410787ec8c1b183430dc4990b4214c430d45238a4623fa2ffc2b50bfd189e18e835515410d360f2834c8c372a64165861982462c942df460d8932169c25e848f08b210fc3e4460983c20d4a2ffcb1d12e20ddc49d45fb82ee0f5204bc0d7012d17ce21c8a0e851311c423682888bdb03541048b62872b0e541d545e982ba2da21fac38914a109ae13583f480cb033403245e382b6089426b45e1872a0f5227bc31714510d0621b8be0811b0aec0468154801300241a044d185922832092c6e10da21c0a073c0e7099e132c26884f109ee140c5408ab7024902be21a80ae80f301dc03c82d6815f0cb405745df80ee01ec24f84a1043516ee23b85ba8a0b10e451243a7879617ea14cca9b0a4214f428283a705320baa2edc07b00f209a451f45d585962a3a2e6c07b00f20acc15645c785620ab2208c435082116e621f85f28b1710d42054559804a070e1e381c30781152e0c580fb168513d615984f503de250227ac029026a24da155c32706be2bc202dc13112fa0b5c02d82aa89d30f241e68696889f10dc199844e8133086c06a809889bf0fc40db8a9089b70cb45e98aa1071e02541598b1d026214e40a844b787961572246c6e70f2a06b4396446b91ca1c5c3ac4467835e19a221dc46704e510b6098863e8847098c0f282a0883706bc4f541cb891a072a045c23f0115105607884fe838b0f1c0e283c087b707bc51f43c5835e23aa1dac435065a102a1cbc43708190dde0b98a60803f007c45c88a6803f007c0ef81dd1329007e4c781e11349006e013801f0036004c15a8940850f01940f08286869b0b2c133829a8697110c2428a4883ef08e40fb434387220d2a17ec71f0dd606c436d42f5835606b43cd42ef85de1dbc0d5873685df06bc0d6872680cb00c40324085805a021216bc2b902a10a1e53b824e80cb078403241f183e22e0a11ac02d00cd07c624184810f65073e133829c838705cc09b414b809e00a4195814a834310dc2054193834208d40ea418f872e0c5c1a6418785620f0c1e38399062a0b5449b4169847e11720b3c4791145)) (q (ReplayFast.packedGroup 6 0x50c450858f0fd9050e241860104c22e545c280f11246050c14084548457120c24985a10a421b0c0c4c2450ccd059e300881b0906124c2d08521048a1c12080c101029e120c24985a90ae200e40b386b50b1e21020b3c101029e120c24980390b3e285c34483cd1709040601c814f09061a9c5c5880a8073053c2418189092616842d585210a8600e4507860080b704c408340398506120c0c484930b3e285c0a7822b0906062424985a10a42053c3008b8d092e00e413080fb0b3e14a42d3854f170a0f241d8884b10b2191c18e805b02020914489855902ce07fa115c84111ce20e20c4c14f1022205c0a786330c6204e424184930b4e16a425e85710312202c0a78483092616842908601166608fc2f7896083132884499845902ba11741e8822714f502360c4808c80172c1c4e58aff0456002a0a7c14f0906124c2cf8a1712bd036601e80d904390a862148a86850710dc2578a2485030af439b848a82cf25ac1a94101858e0404140414f829e059c1418483092616842908475171a03c4595869f0ab9059e0a78167050719dc3be877b079618920b3c167102a1abc352422f859612ca0a7c14f0906124c07d822f165618ac53885a7097a1684298801707620a1c1998123026200a43ea82670542078c0f28745057610dc0db8169042d08be07d8b2b045e29c41d8831d050e048c09884830926168429885210b4e2e0c2c583c911061f4c14184230e810a1e51a83c2850712f42a781f906a6116422e8441050d08be3fd8a890ff1053e24184930b4229ac2908577029e1ff440a83e7174a2ddc4ea831d0352201c1f4869c829f120c272814f01f617341d8831d0906124c2d085210efe220c5c6803904c218b4407859f0a52169c25e85830a9e10cc1a9855908b2117403281e112d613040808a7f045e0a0a2e6c4830c75139627288091512203a272c4830926168c272414f89261684535814f0ffe173405d41db91061afc0ed88ff0d151afe36c89970df909160d78882846303c459541db8906220c25d81db0489086e10d823104391ae607f80f713e11abe1e58b908d471b4409281ad0e511a763be88870e891a4e33d855c8bc70d3c46045cd933a0f9c46481a9063a0fa2272c47502ce162c25a44338866203a0c6c2b70319104624284e4810b0314042402583ae104200bc025002d075e1f781d689f311e455144f588ee12d20c3c05309f105865c0818681e7033407940e782c2039a25cc0cf0bc50a1e06682868917173427a427184e22502219c48b09710fa604e843315410c8619083e907f51a2e15f873c82cf12642d085210aee0f9c0b38ba48d131a3c35c88e70d7d11ae0e28361017a2cfc23545dd91de17741e688408b83170452f467181f61c9a11bc2370dcd0b6e05482da8943127c25082168cc70d5421846618f8e0f2c3464625887e247230ac61507960f343de46198cc61c341e586608c2b1a241e4868a8bbb23bc35f40ef857603ba2d2c5a5042d16b6091807f05ad162e3be83c90ef1075e194858a82ab2dc40eb404b808e012c0aa44bf865616b2119c3c9097e0e6a0ebc1d70466085a2e0c0ab017e0ea2178c2f115b116b61f6833313f10e5657783948b4b189410c428d88e211b4146828b091a295a268c4d1117106fe0138015037d13ce15c88b688d70f0c1cc81c485b7061415c812b09e6026c16b41218242010c1d84197832e233a05bc0b7079611aa16cc2d905b6030227fc3d502e60f1a268c5c11779116e15e88b8880b16b407b802886cf0424014405b80b6028424c85a7097a083c3a7821591ea1802045c23f1665016e02d84990b4e12f42d080a1029e022c15884750aba085421c8a130d5e0f2c4154215841e208c1e686ae80b712642d384bd0b42053c04582b108ea157410782150872025402d421590560f2441140a18932169c25e820f105d022e04580a1042a1a745c283cb0ff9085624c85ab0a86167c2948a170b42148424182c90a120be45f98b850ca60854175838d0c02057424b8b8d048a050c2ee86a281430284045814f02620ad424184990b4229ac1b38405057a25c4156835503c62bfc40044058932167c50b865310010d9e2cf8a1705f20f3c58e40a18116053c3ff82c9163a0f3c2df408b829e1edc05086870ece12645c888f50b4e0f3439887b105660d9c21c808b0f7102860a78b1d079e02841b3c43f0f7107c615d809502a1053e0a788310f761f7c23b81f10d620bec16f83cb10590bee1658a170a5e29641e7867083e3053c3c387df106211dc3dd848901f60ec4414882d063a17541e4879503e2209417d8a0d078107c61aa8367106d053e0a784050c361f6c0f844058d2607c20a7c40508b6053c30d86ec829f0ae43db87850596169427f812301e2062c0a7445b8fba1bd43ba440589a2116c24c85a10a62101430a8619039d185624c85a10a621d9c3d588f509fe2ad40bc873101e2048c39344058932167c2948a1709a218543d087750fa2299c24188eb048a16fc2028455097611144aa46ed8ece106c3764a13887e022a3d5c7bb042a1eaa268c4d10f56134416587d088ff0f2c5c1400d87ca11fc23a800c8fb71a1c1e587b48d271a4c1e587da9043079457f46ad8e6e00a2355c6ab079a0f2c41046ab8d5a0f243554a0f91062e340d480f11115059e18e846902cd283615d8b43012a) (ReplayFast.packedGroup 6 0x169c11580ee831312642d085210c020624163824517220f2c38c42db857a245a163c6af0f9106263478601093216842908188854312642d384bd041e0a8424c85a10a42180439c82450db10a8624c85a10aee23d430083e716ee11f421f897c81df03bc0f981a911d503be0778769090607cc0d48493051b16842bb8b770c0103be0f981a901de0f340f981a9093216842bb8401064623ac33c42898cfe2e4210ac475042a11845bd4285848e0cf2096c4430259094e24385d482bf057c4924237890e172201bc157006d069e0a6800f093216842bb8237050a0a2412981a6851312642d085210aee0a2420d8a9f0e3203c431e42898df2139c3f642858932169c25e828504a6083c42242858932169c25e820f10b108de0f9818b01f62ef20f9c1f3003f2e4400f861883e711f4007867f1705069e0d3841b035e2ddc3f241a78932169c25e820f0e1d065e1bb83d4829b12642d384bd01e7083c30040ef8a362e0a031c1971689007e5c883c50cf5003e031800f0762237c23581c5022e0e8c08c862d062e0f42007c01f001e0fb4199832b017f2e044fc4063803e229c007c063046e12bc4cd8b8100c608dc00f800f01f629c41d18017058e0a1c01489f113c204ac239814d017e07cc0d38429050a27fa007c0bb001e03cc199832b054203ba11bc06309321684465869f0966092c30c422f8bc20ec20fbc135058102460aa828880c707dc00f8063086e15541958333045e005c5c0809113f208da031c1f700c62b1416d814d81f629c40a641f780c608fc2598b90829b0f54556410186e607dc212406384e20ae403181010aaa127c5644101803e040413880fb029a12fa138cb91093224342ee410180c609c400f8429051a127c2aa840d020211c4236833301f604240a6862a851b09c415c8063159109c600e806308522e442ee843f140908de214839682030a3420640638526007e031801f00720ae41798437046e08bc5c080f3058209c424c81230b4214c458681e3020108be21b82b9045d0bce031801f046e02ec46f849917220b042d081230a620bcc3d183c90f490bce17983c90f7e108c39942f38f92108c39a42718f461e94129c3c9172108de3b4876d15121daa117ca250bbe03cc195833301de07bc10b82f304e103be1378029075e03ba031c237003e005c01c82bb1676177c08380910c72113c1958029072e018c24184930b4210dc23a84290aba0aec1a083c90e1e08bc37b41078262041c1608638846f007c031848309262e0c2d0852104a60ec40788b8d046d094e24180bb0926169c25e85a10a620b040918a99041e1bf2079c63901171ae41d840639702007c163801713e200e415c80630906124c2d085a70b3e154c25e8253086e18e41cb832b058210a401481310682022c17d80f281170f2404543418c1a068c08042538906124c2d384bd0cb602ec30d820f0e79024621b83f113e2024412940f3841e1f92031c483121e180200fc5cf086e00e415b8555066602640c9831d074618c424c85a70a9e007c03187b106a607fc0f081df1319007e24c85a10aa6173c21b8039056e18c40318615003d018e03180f30d5623ea079c5cf00c610dc2aa84990b42169c2a78521063a18c424188830c122cca031c6310072173c15b867b00c61da41a08498803f07fc11f801e80c7173c21b8039056e1554199809903260c741d1863b0906124c2d485710b4e153c33d863106d617f43c18a450ab20f841a9815d0712018c0ff80f303c226321b5c5cf090619ec3188039086e124c2d08553056e022e045801f843a085c03f803d03260dac4b4801e8c77120c249867b0c62173c01c82b70f120d062d08553086e07fc11f821d042e01fc01e819306d6007c18e83408b9f18c42e7863a8cb7120c5c988fe8b9f12642d085210cb6199c2e78b908ccf19bc39a8753079a23ea2e7c6150906173a32dc1ab11fe185420c463b8cf62e42318c619172118b63558b90894b12bc25244e989d21a52312c6250db518ae4f884728c4b092c123874a8bdf196c1e586d48b9f1abc5c183c90cd9173605e81368b1f1b241e588608b0719d41e5875c8a531b1c1e688468a37118427244f5913e13d44ba40998132085a285c85f07a6215227ac34f12ed139623b85ce86b721841e98856860b25641e142d7860a0b5a18dc35b063512ce2ee89670d651156041820488830e441d5433d835a0cf2127c9a309c1088e4e989d1069e22d20e8c0cd0446093c28d84c50a160742219c43f111d0f464f98bb711790c5654189c28397072c22c42c786662c82160c287062a0f1a0dacb51036a27e20f3c1e705810a060f081868277297409d8a9e807300e448286f10f5908ae21c8a1283b702bc5958a9101ea03f44f8414f865a237a080c217047e07fa01cc101029e00e430084830926168429085ab0a86167c294853103b61d2447f87048203053c01c8601090609845ca80f1020202ec5c28b2b0bb904060a78039020218041158483092616ac2a180bb05021b0c3af89cf10b10a0624184930b5215c447a875b0b1e19ca115c4830926168429085310b3e14a42d5854303b504060a781011035085624981678b4613d2080c14f007208543a440398202053c300803904c2120c0a1c231172900e60a780390202059c300822b0c02098424184930b5215c42d08531172a)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c08489ad092a0efc4d3894f05d22b9a004c4c100de12e44d3849513620024086892e809f036c45480d711d200b4061804f01da2e7403380ed13560e2c06489b101be268411380db1152014c06b88e900de03744b280c30982022426b8157129d03b606489b1009e26a406f89a1044e036c454805301ae23a401680dd12ca02b451e8a2d061a26b41c383650b3a0d5c4a7853b011213543f0824715e9032606e896502ba035c47480db11520e3406180df1342089c02789a900a6032426280ed173a09f45148a2d135a2bcc0fc8a6281db08d4454408989861334260804f1352037c4d0822701b622a402980d711d200b403780dd12ca030c0df84b909ae269c0ac892f01da02241b281868113022404381fd027205c44cf41bf870e061e1df89ac809f0c4c4d5838b01be268411380db1152014c06b88e9005a01bc06e89650186081426c84cd04fa061c0278a15080e07740df81f9063e0ebc485427d80de22a401688a5030d081606e896502ba07ee30189b083bb0cd41d783630606242a034c3e700d1076621f829b03ba14dc23085cb0ca504a603e89df0be503560a981e30a25029e15f80048093029c3fa81290566035450d8049095d0356102886701aa14a416f8569142e029c3fa8049103a257c3e68269087e04a44e68653094e0af41e782a90782078c331412981aa1b1c2ac87230092207406a86c70ec604a4555818110bd04a63ce84790b79035605387f501aa02ea083c4af0a090356083886308ee217c0ec88470252035414741d9812a029c3fa82b5026227ea094c10710c6211c1918834820f04a40fd81d9014e1fd408380ba83f7029c3fa80bb09b60d020ecc049103a029c3fa872304961e740d482050eb2127415e8527110622e43e64129814e1fd4024890681ab029c14e4005800a03c454f851f0a4214bc29e874d15bd001604a82bb1686054c0bc8004817b08c454f40a78f3a012440e82c5014e2a6c549851f0246285c06a40a78092207416280bd15be14dc05340bd825207ec05e87628253012440e82c505d6150c0ec40bd8092207416280bd057604a405385430a6e293412cc1790455029e024881d058a172c44e80a683b3172c024881d058a0bac29e8531156a048c024881d058a0352094c049103a0b143ce851f142e14bc55a812301ab2c941b340bd80922074162879d0d8e04ec2e5850b06cd029e4e684a88093153c12c80a7009203543fa81ed056e26da024c2fd017a258c22980d50fea096409485c7009207643e6889d1382282c13e894b02ea2c7217ec0d50fea04c4182429d8fea0a161aa897084b301243e682bd0912219c44e8a470ca5035610282590d8e156402480d50f9909663ce80490f9a11e405382590caa0354202834084b3218c43380490f9a227424482cb0952170c2988a6b13960d541e38123156a1e72128c4770509029e44e8763014e1b1c42f83cb0e46108c102c4790f39035624482cb113a16c2053c76300921f3443380bb0fea2274244834c809311ec3fa854f0f3a098c23c818b0e46012405382bd01aa1d8c338812315260a740d4853712c20d0424e40d584c606ac48a824704090126391879d08f61fd411f804904a21d8c28d88668093153c149865509e603542f6834704b2027402482fc8ab30f2c42f454f8f3a219c21f86c708f2273442f850b0796251a23dc54f08f6219c28589da8a9f2d145b888ce87370f4c2d9839a8a8b151404342fd8746109c4ff42f585fa153c17a88dd0e5d153e38f82f50ec1000e001879a8a9306a40d344d3835e134a1b8c2470a350d361a682cb06e11436413843f0a1a20a228dc1ab14fa2b4c518408d811a1c0c12387468277150c2938537027513b640182c50fbd139e0dc81b7005113761e988e485171c1c16286fe824b0a2c092877f03561d1a269c24b0531101604a889b1656137c20244b388f21a02236c1b104c626f21cfc421073d10360d483f19522003a004c4ed0a920edc1c48009042105ae0b58bb2874323cc442834f11e108a602980591175086e1c6838b13e905561d084dc821326ac1c489b0811b092c12486d6809310a45438049086e2a2c01480f50212062c0468120809310a454382b7086e06e42aa840d02aa012423682290435009654380290372009218dc34506350b6e21b83f1036e103a0b4c16905b5063e570818f0781128e0c7834314ca0de20ebc1d707e20ed20ebc1d70bc22caa24fc1db001d0f861af83e087bf236c48042db893216a42b885bf05b60f7a235c44308472dcc4b643e1946e2bac1e0439784ae10ac4ca437b8e360f2c334437787ce10fc2c3406989de189c0344373835e17421b5c601035e18040d886d8840b149428f85170a5e08142d68ab48617127c251830a86cf2734255434190be0f2442340b9930a20da04bc3d30171011e023809685e728b41bd837c848b06c423b824485230bcc14885d704d61782148c2f30e6e09a40da428b87ee1a8a03dc43f0c0101de03d80770431074e24789e105220a2c0e98366867b00f403580db06fd006e0f7801a811b03ec04642f3804609ac2f086ac858f1744300422985a208a2150c0ef0071091625a88e309c903be07782450a960a82122c1a7035223ac122428d804e134a122c1a703520a3424c422b953e22b455a418991da105c47e40ef807212640c482a1056e) (ReplayFast.packedGroup 6 0x1d403981490b4229ac0ff4149814e124c240862881ff126405340f788ee1272053c0a702fe179a053c07500e6195c053853d14d610c2053c0a70c2203dc31181c10c6a03ec26840f7838218d4302847901ee17e4325807100e60b3c0e984c90a6214bc07881a90a7a222c0a4864281ef01c403986050c6e188c26481ab0be9029e302864b00da07942fc80a70c46073c1e48643012a0c24155813101fe03dc0ba41cf88f201d403986570692193c0a78b0f0c85029e0e0863508f201c405382bf039e190c297814883cb070431a806f00e607940fd852483ff10c431941fb8a2e2c6a0f2c8ff0be9074e29982ce838301d403986050cae070431182cf05c614d20e0c65702fe179c15c864b017610b43088489026201c403a806f00e610fc0e084b10c860af404a8971055a034447041c180ea01bc03987970ab610c20bfc6050c960f2c23c807500e6096c32b417b87ee013a061c3070616030a0bac02904de0f6a00dc01b017505ce1b081c282bf091c22a40bd9536043a040c3d30022249c00883630382111c222848707a60f2c05e81d3067202040bf817b03ca17ec1ea887502e605d4165886b02be21a20f2c399073a21e443b807500b20c44127408183a600441b1833908be07042238445090e0f4c1e580bd07ba21bc2b6856f0ad614e427d85530ace285c1cc839d151a12ac449887910ee0b3402c831106b2155c29d84f109c2020454083ba83a700441b183d3074621ea0e0c3d3090e292205ec43f128e02f419c831510f902f643f85c110f500460e081e503ba0f2c09c829707a6121c0118b81017a11dc547894704a60af4162843f0f9e207c14882930022074a05ec0bd03ba07b6432843f148e16da0e0c1c103ba012205ec1e507960f4c07483d90ada148405e860083cb07741e580e9109107761e5853e82930f2416f4081810205fc0a441d788f21d645c4849d047e06a429b8a6d042d07461258966813f15742e1853d096a14b416488d505da093404f41c1890e0f4c287408582b602120dfc3f3063506b605781d68313176c4fc403180620a020c3c1df03a105be46d833482cb1c2c24c85a7097a083c3844159900609243a84157814205640b787b102ca1a1c3dd800f09321684290815682df02843dd842907da1034196812482b3182c0eb87b102b20f243da4165879a05665c887ba82af06a454d87a1056a09e413980f104be04c44d28ab1055d02860508830813f098428482f90cca290c1c6815d013d04f609e8600806729ac01941418f32180439685b90dcd04fe46d81c0827b10fc3cc891309021e3a092c4e30761043e31787ee821309cc12f8472820b092c22e40ed8312240a074c43f0735037e16a82d9007103761f7840e81af1a644f5868281ab012438a833f0e15034e17786dd0d9a06c437740c985ea2662062c43f050a272a034c43f00d1030e172821881170ed419680af011502a60f281d8813b0ac40f682d30559009621a863f05a204d40998025011b122c19483e0804b0054228802507da10a2044c3df1521019620183b080bb0aec04a80d50139014e23c8522809f014c02e803b009e23d40328b3308c225cc1fe40658492091c370405d837a00ec027805300ba23ac394824b072d017647586ca80a70494029824b0492013c01d86d317de16842cf84810492092c02e86cb063a0fe45c885ef09f202ec367405d91920daa029c05d009e00ec02988f50f65017601d84811665014e37281ad0e55013e04681ff007706f431282f5072d00de44682c68067164c4b6402d88862a52004c009079e00b41e040099362002451789ae805b28b401b88e900ba2594019890b028226bc02789a90076014c1b1802d11522e740324037811200da02ec00900ba23a44d7838f06de0ea202ec04f023601745168b9c80bb00cc027890b00ba253c09f811b115226a401d806506c600da02ec06f0066242c087892f01c20efc4d88165135e017410f8a2d135604241db851d018a046c454404f809e26ba044c36f135d013e1b68052806f002402789ae805b0d8c1b6836f011226a447484cf099a01bc06384f1006e253c27b802c806f00cc48580e3006d00b61df89ab00b200cc4858009136204240ae802d09b2041410f892f02de281a044c03312160d8c1b7830311d102160678ac680cf0384108402d876e00b2032c235018a2b92019c9af001200cc03283a50781019601980538012013e1c783a880670d8c08a89650012045c1d788a9135200cc2208b9c8067032c01980670986151c5e3832513560c345144009801226ba016c111125d002606180df01ae036c4d088e9115200b4004806500ce1f844c58a15009e034c5ce404f809e26d406f89a101b622a406b88e900121f841cf8a148013013c4da80db115203744b280d711d2037c4d080ad01560024042890b00a6115c4d94053875e2e72004c009135a014c0fd400981be268406b88e901ba259406d88a9009e26d40448085121628b4004405381ba259402789b50112030c06f89a101ae23a406d88a9010a242c26385030982014c05485e9044a08844d3899f0192060c09c813d129e03a45b340c981be090c4d04085898613340a08035063e02144c581f90472267a044c15d02b626c424a89a6801326ac2638503009e26d406d88a900a603744b280d711d2037c4d080c30012)) (q (ReplayFast.packedGroup 6 0x2a6c54f81a900b900fe4dc813c802710d44c7400981a6002405b811f0026101c08b83b0801302dc03c8b2b007e10d4004804785e60e444944009816e01e40258b2b007e0cb44b18aeb022a043408c80d301ea02bc21a800509ea036c00488bb008e2242004c005016e01e4196804b1656046401f896315d60e54461821b022a13d408680d301ea00e40d680af086a032c03383e107860f041ae85e1026e1a5c03089450756066c14b898101560022033c32d15d6036c0578435069e24e4023c3b7008e0f8427340478352011c1d081251722051433e4009800a088c1d084f505ce10a412e84130012026c2c081f90186061c03388bf11760fd4448409b845206440cd88b103fa061c180815d117d00fe1968005149628b401f407981fe012c05b80d30136101c01c83a3081201e408e811305fe0bc44c4894913c6282408288d3075a26fa082c48d032607540dd80ab056e169207fc0b701a6026c20383a313fd026e05b809b07de03fc0d08429074600141d8811907a228b41a2813a81ff026c53180d281370e8c06980050762029c0cf8119033a12441e8841d13fd01e646d80d2809702dc069804b01fe00e40c580fb00f229c400b84e6809700e415c80ff01a602dc0c580fb09e6012c538809b015b02b41b0813a81ff053c05b40d3893e02de01c80ef029a03fc06980b7029a034c47d80ef0d1a1f1c0ee87c281a703bc23e80ff029a124c2d085a70b3e148425e80bb020a034c10782fb0fe103fe07f814301de0a220a1c14301fe03bc35789050d8505260ee884e8287053407787c7090624f424c80f10b3e285c49182fb021e1cdc24589d910b103fe2a581a7051a03ec07f413b89fe0f0208dc3d10009001e23c800682230ad40c28506804b06a420c4007800e0092084c415165503960d7843a81c3076c0f940db93da22fc1a789f4818b10fc3fb40b9858a16d2059c13b01ed021e1d18a00800f11dc24e85270aba170c295848507ca001c2848b8d0592295417c85b511aa0394226844b0766021a050c881048e2e82036c16709310016002814d000a02cc03680a0816700140a683f7120a144441980db0146038203ec43f0211010e49d8179008501b61e2816480870b14115403b8656139a002c787000a028403e86b10a1a121c01d8b1d12e220dc1e7835506ed00ee00280a10086200c3ef84d302c9001603e86b10086200c01d82bb086e01b400287df09da075a002c07d0d62001409880b880db00140368824807700144128043100611e43a8803b02f2058c29e855d00db0f24416403b80da03c402181590ea200ec03e86b10086200c5de82990fbd01b602181590ea201f4358827f04f2149429085170a7a080403684ed03c60af44dd403b83560592002c07d0d6200143ef8043100602cc050803b02620c240f8883701e205e406285890b1a293c2a18b8d05da116c3dd403b8166010c01d40b3808601f43588005120e1f7a045c4290115001603e86b10086200c162800501661d42084c5890b8a22243b7407d905a010c4018479096e14f44e48164808720b441b80430d620f2c3c384790aba170c2db850c8087010c3ef80bb00fa2c72021c82d0f0e20dc084814f104a10fc021410982ca098c48f80a0816702cc0b240b98582237a03ec50d079e20b405c813112e202740c6807d03e220941e480e9106d02e63c386b108f220b41e580b8819306f406440bd817a04f2082ca9b092e1e9a05bc661016e125a07fc16f0761039e051842880df298c4e3806f0b9a0a1a071c52115361a4a070c1570ecd037602484990b4e12f4107885281b7098424184970352050c007408583562e22039c15b044a02142818072818f0cac06e40a7970208ba051c14d07da123c24c85a10a420fc40d48108813f1b7c0828772804b009404f4031804a00c2043c025039101d601284e080e70094051406d85d6200a033c95312a20d3c44a405793de178c4fb404388f20f245bf403f82320f4201ac1c5076100be0d5815e805706040364019862e0c64212401585fe095a009c01301b627fa009c025007a23dc515806b007e266448c8013140600544fb838900ce133c2808111023624fc495897b130603841db80c7006a0c7c0c1851d13ae07e4173821f04a900565158015145227fa009c03d145600fc00989190236260a009ca2b002a01cc0098a3d13ed004e515804313de00ac01e88f7061e046c4bd80c70026255c1df89fd07060d942a283568027009401e88f71456004c02189ef007e24644ff811b12f6031c187806b133200ac0718111003224fc1b1802f010e09ec26580e700ae27a45ac800880e70e4c4ff406789e20444033893e80e322bc466841711b101be53189c702e50176078805c80db12dc4c9402581fe1684036806f0ca2029c0bf802508fa110c46b824b0be101be053817f0c9a0094173803900e201cc24c85a10a620a7c453861c804b029c012849308fa029a012c149004a16840e080a701de19342d081c10b42154c2d180a708ea01d403786470f2e073c3cf85e4839f053c32041c194d608b2012c1490b420094036ca6b160e029c30083c50be100960bf802502fe1802012c5a10382073c0e985f70c8e154c036807500de1e5c012864083a7168428a806f00e6080c12385f0839f14c4167861c838319340bfc0a700ea01cc1ba84988293) (ReplayFast.packedGroup 6 0x24dc048401580120054430860106b611e40158927109100ae2a58010802b00243fb86c910c2020442b4011801218043b280350022005400488610792053c4244015801218043b2802b002a1fda008c00900721b24300802b0fee1d9459b8517002221240178724802300243648363002100e6004858e806b00b405080aa805b0024392402b80120ac43b280bb0b1e00ac1688293107a123c02486010e4a11e4235402b8c0200243e78725001202ec2c780530ec9007e300801b88f200aa00bc5790e490056042872480230024430801110ad003e004843f0ec9003614989fe8017033c039400980160024051800f02720032007c009001e002c00a8b450c7e04d40708b8111b6066c5578029086e015200ac4990b42002c00b801501c211f40d4814d12ba13a446540178016127c005808b00dd003e01c800b095e005c1418079086e003c0d484990b4211d4071855d163213a200bc4990b4e12f4079800b1722005c0078b81138e00e424c85a10a4211f400d83b102960664203833300ca298c0d48279001a0f7c05f8139079a11fc0a38045039a0074076883e8037002c5c88017001e06a424c85a7097a168429080f104f204f42c5867b01760f5c04f4017807201e4005400d801a022c005401580120cb426f80a3031e029c1af8ad6801b002c007800d036e10dc0d48b810012028c00a83a3003a10a454584e7045e07dc06b8443142100565c080170076237a006c00b001e236c0d484990b42148423e801f04e2010c1ef8a630376066446f8409080e00240e683a3091e02f44ff801d015a00545c1806b0792032c038800c8017241400d800b0d8621640058148803700b405b842d003600b4005804b0c0200d43f8404b803600b424c859f142e002c02b80350096043a02bc4990b3e285c005813d009716dc02e403589321684298852113d6012c2a4401b803e12642d384bd0b42148405d8035041e002c3008a310ebd0066098809d0c2625c400d85c708de11c406881d5163a055400c853903e224b201ac00b0fe216e439d402d803e12642d384bd001600d423e8039093216ac2a1824b09762aa415e88b9005900d6107881a805b002c3f881d10fad007e24c85a7097a116400f8057005a229c004401f803e018400580350df612642cf8a170b4e12f438983d30f361c0c00f829302d1018600580350df612642cf8a17003e1bbc48d8712806b018403384990b42148424f81a904f203c401a865f0b4611d4595816d0ded019e033800f0352018400f84990b42148454d86f707921062030c06100fa053c036407d803e1abc32e406d8dc6007c54486e480c3002c37440578932169c25e800b041e1c7202ac4291515010e09882b50416290201aca9b03520424007401f920a1c62005c00b006a07cc07d80ff093216842bb801f07620c745d283fb0c0211840d785d907921c6201ac01f093216842bb81a90802008e1918004803f002c1fb801f0046007c07784990b4215dc00581a70352066c5bb8b450069008e09f81a6803f002c00f800b0086037415d89050045010e06e82b3007209a424c85a30086002c24c85a10c020394387404388fa01f201ac7e50c02106c38740238932168429885210fca1804021880a801b1f8c54d878a8017002c18e800d0429002e06e800b0542008c0a684990b4200d40d482a70bd500d606e843900160acc15082690bb60fdc56881ef0762045c2f0800516a204642518054801b0a84005826901ba00140a684990b4215dc1fb88eb0352003401a80570762045c0308b510232063c02a406181ba0acc56881ef093216842bb80570762176c2f04057856610e410e809312c20c7419383fb17be0f8c0c48104806b00340a682a1078a037400584990b4215dc011831d064e0cbc1fd8bdf07c60624390402388722c6401182090069008e1be837f071e2512006c2a10932168453580dd029a23ac0d48577174a0c7421c800b04d20acc2ed800507ee0034011837d01260ec408b80f5023206d41a18055884e015a01acb45095d008e21c835506de225c57f400d81ba10e41bc837f0126023c06f400b800a053424c859f0ac6168453585210aee03740fc832111d606a40d9800d07ce2e9418e83e900460ec401a846901e20d5413a846304ca002c02a8059077a185a011c00d093216840a68577174a0c742908942801b0a8424c85a10a4205340118a9f01e203742bb853100da23ac073800d00c2123c082c6c507962172011c0dd054212642d085770a4214c40a688eb01ce008c002861f0fd204143f983e502590416247826b0bc20182073c04b01cd03fe475814c81bf10e451b848b06ba037a073c1af0df9037624c85a114d6037421f82071222272a06ec17b01de0a4c1b583f7037a036e215899880c32e041d889230e6e0c744f0806107f5034e23386848197278c0ef89be81870b041d8405180aa183c324864500a21882055c85103da216a04dc1230e2d01861f1847280bb2414428402590261dec02e86a100c220140f983cd0049018604d880f1026126403085a08137204c045c00900f3039c0d6405d9026017403c8067101d01e6409805d0ef623d4083874280cf0024051808a80bb017440240618ef60394380405d80ba16842bb800500c2203c4ea881080c3204c004805d0b4e12f4051890901b9017624c88128097))) (q (q (ReplayFast.packedGroup 6 0xa4c064400980f2152c03680ab002200dc1b98009008601cc040804c80cb01940394097816e028c065825300c100b606e813d011a00b40454049816e15840514035806a00760248429035a110c00e810c811f023c05e40358092166401a806d113100d6024803500f2022402480ab07ca025c10980ff082215fc05a811e812f0124021807301aa025a01ac0ab07ca047401a83fd09ca15d42bf806d142e149c0448a9b023e13aa04cc07107a6011200ac099002a0282071c6530021023e061808f019502e6162849d0172149c29b8258815f092c026409f90420042029c1af009900560368053002901de2bc804c808f28b41bc80470745009e03c8011004e10fc23c806d16fd017e036809f0736005a003c111015600440038269087e0f9c23b802700da0acc0fc829700f2166c16f855d096a16ec02f8585142e14f452781e3015e0aa42318487057a09cc01280e3095a1d641768195070a093403b40078022044405583e708ee009c036859b0af601e4109800682230acc2578b3a81db0b7407689e681f3047451c40db938e22aa05dc11d01b50276061804b017a0dc4030409580ce014c0394089804e02ea03bc15d0601009e15a8131004e10e404a8791095e0b5c03b8110804f02240088131078e0f0c0138355079e04b2044c131056a12bc58c8089055a08344fd408982620ad415e809d03de0834151815102a602241e3801106aa2344024848f175e24b41b08a2301f228ea04ec2bd002204c415a82af08de11c413483c707860d542e98133047a234411d84250091009e04e82b50c7e0f1c1e185d3157a24b41cc802707e622cc0cb4111812a044409881f1013a063409480c106ba0bda099c2b5055e0ab40bb82a4825b231c024410d8746104c2148a10806b00d40e3803a82130d541b44105803209d2019c033007503fe05581af00f2047207ec0bd1372030a002c351000903ce1a9800481d70cdc00240cd86760012044c2b302d500c6066803080f3022403c80e58022166449a408980da00140088079015603ac03480bc80f301e404480e5114e022a072c0110912037409e83d313b5022603c82b3002200d402483eb0886072c107808b0b261644134844880f3023403c80bd027a0f2404480dd07a608dc165808b07920a4c1d188730b5d022609e808d01220a0c01c8181011101e607284df165601e42f0408980060372019c011021a050403d808d01e6022c07e803501120124019843c8113017c05583ed04d6123c0fa8089074621c421140fd879202f422c859314d61dbc21e842f015601241f1848f011103ce13382cb03b103be1e4807281d70c8c073c4ef0021034e0b1886d0b7902be4bf82e10ca502b6017802a812716dc008408f80a6012a042c8ab07da02bc27380eb165501b603680e700222cac078843f03b603fc0d489dd08b101b600880ab00da0ec403ec31d09dd01b6073807d00222e0407880f501fa0214077843900f22c642458175095e0af40b88b45086612240364085802203fc05581b116ee15fc293866a80fb02ac079810901fe2484008406d80da019a03cc43906be0aac19383c1011e28bc51b406d8796005202dc8c500210066131826100b5001e00c80070055019600c804d04a6010a016c3c904a5007e05380d107921582008c07900220214082801f00ca2394125802c803f007c0368437002212bc58c406d803e01f403680ad057610e400884a480fb02ac23b8011010a024c0698065058a0e9c03e40d380da02b400f88a3002212ba036c0ab0c0201b41e4807c80db15e4016401f8022021400f809300da0b1405d806480db01b400885410109007e03e806d0022007c04240098012034a028c00900a102ae00480aa818b002406241258012256a064c0090191047e004899081ab002406a40498012012208ec00905e9044e004828a821b00244e2410980120dea082c00906b503fe00486b681e7002449840ef8012160a076c0090f5d039e00486b281cb002430340e380121912070c0090fd5037e004884c81bb00243c940d780121f62068c0091031032e00487c0818700243aa40bd80121e3205bc009107502b60048848814f002440640a38012210a050c0090cd1027e00486c08133002433a409380121b22048c0090f0102360048776811700243b840858012207a03ec00910c101e6004885680e7002438d407180121d72037c0090e9501b6004876480cf00243e5406580121fda030c0090fcd0176004873e80b700243d4405780121aa202ac0090d35013600486fe80970024388404580121d5a021c0090e2900ee004872e80730024342403580121baa015c0090e0d006600486f2802f002435d401580121a42008c0090022163c30080090056005c0554011802a25c40048011002a04c458e83cf031a10b432c839905aa0d2c00c80488057002400a8011005600d4098842d00b602743e7848900720b6c0ea8b1d12e217fc1ad8a970ba611bc5248425113900e6098818d056e01340b04035802a00d44538009002200d430082b7086e21840158849079211e425a8a4f07da00543e781e9110603c40d480c3089e031c04c82e5091500d60048861005621241e4889d08b212f459b86008057002400886010462053c21b858f08f212d452784fd0022005431f8133168a07bc16882b7052602340dc84510662) (ReplayFast.packedGroup 5 0xc055805301560054044800101ae000c2b98595015e1172001c00300f200ea001c015011202340008091058a03740558059001604f41e4800309ba2a74067817d0482170c06680eb00ea29ac29d8357013d00560008009000e01b4055847705be285c00a8079003201dc05980aa80330004003801700aa121c16280e2802b0004003802500ae035c04080d0801f015c05382510055002e4b785c3153a00fa002c26312f2237c18e8ba50aea15f42bf85770a5e15442a1859303ce0014079845d019a00c4161817d05d900260278001802a000401a800b004e01b4004801100660064007831d065a2314055400f80da11e424e852700220ec4078827701ea06a40e188ab06aa02ac2dd81b1001d0026013800b0011009e00a80010016009c014802f006e048c01680b70146032c54c8aa7123500b600a802f093600041e4802d00ce01c41658a930356003201bc8df05721192017c10f07920182014c01111be0cb403e80aa804f237c18e8027065a016c0554027802a0004013800111be0c7400a8097167201fc279402788f2037409e808d01160b2c11b400b804e0adc00a80010f8a01b446f854b07462e040178437167600340288029036e2a1c06c80b1027200d40c580fb0ce2042c095812105fe12840c981a303d6049c008841f018210fc219838100162792014c8df06560ccc014818b025e19c2017c06d11be0c7407380aa804f00540008079003211e424e84b50a4e1534032810504e603c41d8831d01e6078459a4015804e0052010c06d009210fc02f8947079e02641e0808302110056010808900da0054044806d000200bc09e809500e100be044806d0ac20224036849d0a4e00dc05580dd008a06c451c86bd005d00de044806d006a22ac59581a901e209e4009402f8b3202ac5bf824500f50086044800980da0004004801588f2004e09e80dd01d20042004c06d011e002400980dd027a01ec119401380da15742e1849d0a32025400a802f0126010a004c04500e2003c1194001806a123c000802700c500060008009086e00cc21a8011002611e449a4013813a00341e4813d021e0dc403840098002004c21c81bd0011004e05580e5001a03fc0818010801b03bc0254009852602ea000c00105260e8c004842b13fd002601a83ed001215540638333017d002601a83ed091e002401e804100d613cc010860304da04dc1e1400980020e8c004840700190026000803507da102c14983a3006a046c2108011087e021a000c035091e029400483ed11560cb4023833d0526046c000808509be06fc0808b4d0755000619680351156123c06d801300020ec2004c42b0012)) (q (ReplayFast.packedGroup 4 0x2441e68b370a2e02b2002c00b00da004c00480050022002c03684790b36157c2438020800b002c002804480170024044803308f200440058263001a003c16280a8801b11e449a801080170174062802f0b2d0026001832d11be01b40018b2b01e2076c08c8115035212cc01d813d00720604069400581ba037c00d80168007000400180ab000a001c044800a800b0024055800d11be0c7407c8009001a237c18e8003000a003e03883c90185001600280ab11f200ca006c0030156002e03680fd004603e2004c01511be0c7403c80e5000602ac017801900190016000802501a20f4c00180a70792001400380d70156121c23b809101ee2a3c2938a9b035e044a002c0ab0002000c053806f000a022406b80d1079203dc2938b9701210016000806f0156003c001c0150112000c019807900070024055801100d202ac1f3808900060014070805d024a047c46f831d137a0ffc2b283b8800b237c18e846d008a001403840098112000406b8263004a000c05580d107a6002c03781b104e6149428f857b0ac606944c388de8007005400480030017000408340038016000c0558011124202ac001801508ee009c00080090576007c005800d0171009e000800b002a002415d8003015611dc01280b701be0f2405c401981fe1e52005c0150112) (q (ReplayFast.packedGroup 2 0xec2005c001000a001c07d83af01ea046408b811b145a070a004c0050006053c595806d01e201e40ed81a9096500160008005012211e400480a700060cb4000802501a2158446f806c80130014000800907920342004c011000a0004037800900ae0094243809108f225341e780890786026c06b40098002) (ReplayFast.packedGroup 1 0xb8100120e8c0008003003a002c002800d052900160008005000e000c076800d897e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17063 : (runProg 6 (evenMask 217) (s17063,get4 s17063 0) p17063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s17063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5594 u100 100) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z7762 u28 28) u40 40),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2586 u52 52) u54 54),(R (R Z4297 u90 90) u117 117)⟩,⟨⟨Z262,Z6714,Z262,Z262⟩,(R Z1364 u28 28),(R u57 Z3021 57),(R Z4946 u90 90)⟩,⟨⟨Z512,(R (R Z7029 u40 40) u52 52),Z512,Z512⟩,Z1646,Z3471,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨Z774,(R Z7463 u40 40),Z774,Z774⟩,Z1977,Z3787,(R (R Z5350 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5656 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1132 7),Z2645,(R Z4413 u124 124)⟩,⟨⟨(R u7 Z316 7),Z6786,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1472 u30 30) u61 61),(R u126 Z3203 126),(R Z4982 u107 107)⟩,⟨⟨(R u76 Z593 76),Z7155,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1715,Z3564,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z7578 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2023 71),Z3859,(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5734 u112 112) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1184,(R u56 Z2829 56),(R Z4539 u117 117)⟩,⟨⟨(R u71 Z333 71),(R (R Z6846 u28 28) u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1555,Z3351,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨Z663,(R Z7267 u40 40),Z663,Z663⟩,Z1787,Z3617,Z5236⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7626 u40 40),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3881,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1239 57),(R u57 Z2939 57),(R Z4910 u84 84)⟩,⟨⟨(R u1 Z389 1),Z6931,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1603 u127 127),Z3390,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z7406 u40 40),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1920 u117 117),Z3677,(R Z5301 u124 124)⟩,⟨⟨Z982,(R Z7718 u40 40),Z982,Z982⟩,(R (R (R Z2480 u40 40) u44 44) u64 64),Z4102,(R Z5535 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z7789 u40 40) u52 52),Z1105,Z1105⟩,Z2605,(R Z4322 u100 100)⟩,⟨⟨Z270,(R Z6743 u40 40),Z270,Z270⟩,Z1389,(R u63 (R u57 Z3031 57) 63),Z4955⟩,⟨⟨(R u76 Z522 76),(R Z7090 u40 40),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1657,Z3498,(R (R (R Z5134 u84 84) u100 100) u117 117)⟩,⟨⟨(R u76 Z795 76),(R (R Z7481 u40 40) u52 52),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1995 7),Z3805,(R (R Z5366 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1141 7),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4435 u107 107)⟩,⟨⟨(R u71 Z320 71),(R Z6808 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1495 u125 125),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4989 u124 124)⟩,⟨⟨Z628,(R Z7197 u40 40),Z628,Z628⟩,Z1744,Z3572,(R Z5195 u90 90)⟩,⟨⟨Z864,(R Z7589 u28 28),Z864,Z864⟩,(R (R Z2080 u112 112) u120 120),Z3863,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5748 u117 117) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 Z1197 56),(R u63 Z2836 63),(R (R Z4665 u112 112) u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z6864 u40 40),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u63 Z1560 63),Z3357,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R Z676 u30 30),(R (R Z7285 u40 40) u52 52),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1815 u100 100) u107 107),Z3642,(R Z5243 u117 117)⟩,⟨⟨Z922,(R (R Z7647 u28 28) u40 40),Z922,Z922⟩,(R u62 Z2362 62),Z3885,(R (R Z5490 u112 112) u117 117)⟩⟩,⟨⟨⟨Z164,(R Z6213 u40 40),Z164,Z164⟩,(R u121 Z1274 121),(R u57 Z2947 57),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z6961 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1614,Z3417,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z7418 u40 40),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1948 u40 40) u54 54),Z3756,(R Z5316 u90 90)⟩,⟨⟨Z1044,(R (R Z7739 u28 28) u52 52),Z1044,Z1044⟩,(R u57 Z2515 57),(R (R Z4142 u84 84) u100 100),(R (R Z5555 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5621 u107 107) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R (R Z7848 u40 40) u52 52),Z1118,Z1118⟩,(R Z2612 u122 122),(R Z4363 u124 124)⟩,⟨⟨Z290,(R Z6754 u28 28),Z290,Z290⟩,Z1393,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4964 u124 124)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z7104,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u1 Z1672 1),Z3521,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z811,(R Z7512 u28 28),Z811,Z811⟩,(R u71 Z2010 71),Z3826,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5696 u100 100) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1158 71),(R (R Z2743 u54 54) u61 61),(R Z4453 u117 117)⟩,⟨⟨(R u71 Z325 71),(R Z6819 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u126 Z1530 126),Z3317,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u109 Z635 109),Z7220,(R u109 Z635 109),(R u109 Z635 109)⟩,Z1757,Z3591,(R Z5210 u100 100)⟩,⟨⟨Z882,(R Z7594 u28 28),Z882,Z882⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3873,(R Z5443 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5805 u107 107) u124 124),Z88,Z88⟩,Z1210,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4695 u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z6875 u40 40),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1580,Z3376,(R Z5060 u84 84)⟩,⟨⟨(R Z702 u110 110),(R Z7354 u28 28),(R Z702 u110 110),(R Z702 u110 110)⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),Z3658,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z940,(R Z7689 u28 28),Z940,Z940⟩,Z2406,(R Z3911 u90 90),(R Z5509 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6473 u40 40),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1280 121),(R u121 Z2962 121),Z4931⟩,⟨⟨Z440,(R Z6993 u28 28),Z440,Z440⟩,Z1633,Z3425,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u71 Z745 71),Z7437,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1956,Z3762,(R (R Z5325 u90 90) u124 124)⟩,⟨⟨(R Z1072 u117 117),(R Z7747 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 Z2542 121),(R (R Z4175 u84 84) u117 117),(R Z5573 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5636 u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R Z2634 u52 52),(R Z4386 u107 107)⟩,⟨⟨Z295,Z6779,Z295,Z295⟩,Z1461,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4974⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z7135 u28 28) u52 52),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u65 Z1704 65),Z3534,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z7529 u28 28) u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2018 71),Z3830,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5721 u107 107) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1171 71),(R u126 Z2818 126),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u71 Z329 71),(R Z6837 u52 52),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u126 Z1542 126),Z3326,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨Z652,(R Z7249 u28 28),Z652,Z652⟩,Z1768,Z3611,(R Z5218 u117 117)⟩,⟨⟨Z909,(R Z7613 u40 40),Z909,Z909⟩,(R Z2210 u44 44),Z3877,(R (R Z5450 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5839 u112 112) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1231 u84 84) u120 120),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z6883 u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1590,Z3384,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z7378 u40 40),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1897 u45 45),Z3670,(R Z5292 u112 112)⟩,⟨⟨Z969,Z7698,Z969,Z969⟩,(R (R (R Z2475 u40 40) u44 44) u64 64),(R Z3967 u124 124),(R Z5519 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6653 u40 40),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1314 u28 28) u30 30),(R u62 (R u57 Z2972 57) 62),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u76 Z477 76),(R Z7011 u40 40),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1639,Z3446,(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z758,(R (R Z7448 u28 28) u40 40),Z758,Z758⟩,(R Z1971 u110 110),Z3778,(R Z5341 u90 90)⟩,⟨⟨Z1076,(R Z7753 u28 28),Z1076,Z1076⟩,Z2570,(R Z4247 u124 124),(R Z5587 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5596 u100 100) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z7766 u28 28) u52 52),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2596,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z267,Z6718,Z267,Z267⟩,(R Z1365 u28 28),(R u57 Z3022 57),(R Z4947 u90 90)⟩,⟨⟨(R Z514 u12 12),(R Z7036 u52 52),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1650,Z3472,(R Z5121 u84 84)⟩,⟨⟨(R Z779 u12 12),Z7471,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1990 7),Z3789,(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5659 u100 100) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1135 7),Z2647,(R Z4415 u124 124)⟩,⟨⟨(R u7 Z317 7),(R Z6788 u40 40),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1484,(R u126 Z3208 126),(R Z4984 u112 112)⟩,⟨⟨Z599,(R Z7158 u40 40),Z599,Z599⟩,Z1724,Z3566,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z7583 u40 40),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3860,Z5420⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5736 u112 112) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 Z1191 56),(R u63 (R u56 Z2830 56) 63),(R Z4547 u124 124)⟩,⟨⟨Z334,(R Z6847 u28 28),Z334,Z334⟩,Z1556,Z3352,(R Z5043 u117 117)⟩,⟨⟨Z665,(R Z7273 u40 40),Z665,Z665⟩,Z1790,Z3619,(R Z5238 u107 107)⟩,⟨⟨(R Z915 u90 90),Z7636,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3882,(R Z5475 u107 107)⟩⟩,⟨⟨⟨Z157,(R Z5855 u124 124),Z157,Z157⟩,(R u57 Z1242 57),(R u57 Z2941 57),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u1 Z392 1),Z6939,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1604 u127 127),Z3412,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),Z7412,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1924,Z3716,(R Z5305 u124 124)⟩,⟨⟨Z1023,(R (R Z7725 u40 40) u52 52),Z1023,Z1023⟩,Z2507,(R Z4106 u117 117),Z5537⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5604 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z7790 u40 40),Z1108,Z1108⟩,(R Z2607 u122 122),(R Z4324 u100 100)⟩,⟨⟨Z271,Z6745,Z271,Z271⟩,Z1390,(R u57 Z3032 57),(R Z4959 u112 112)⟩,⟨⟨(R Z545 u107 107),(R Z7097 u28 28),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1658,Z3501,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R u76 Z796 76),(R Z7491 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u7 Z1996 7),Z3806,(R Z5368 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5689 u100 100) u112 112) u117 117),Z35,Z35⟩,(R u7 Z1145 7),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z4444 u112 112)⟩,⟨⟨(R u71 Z321 71),(R Z6813 u40 40),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1496 u125 125),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4991 u100 100)⟩,⟨⟨(R u109 Z629 109),(R Z7200 u52 52),(R u109 Z629 109),(R u109 Z629 109)⟩,(R u106 Z1746 106),Z3574,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨Z875,(R Z7590 u28 28),Z875,Z875⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3864,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5798 u107 107) u112 112) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 Z1200 56),(R u63 Z2842 63),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u7 Z339 7),Z6866,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u63 Z1566 63),Z3372,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z680,(R Z7286 u40 40),Z680,Z680⟩,(R (R Z1816 u100 100) u107 107),Z3651,(R Z5245 u124 124)⟩,⟨⟨Z926,(R (R Z7650 u28 28) u52 52),Z926,Z926⟩,(R u62 Z2364 62),Z3886,(R (R Z5492 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6273 u40 40),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u121 Z1276 121),(R (R u57 Z2948 57) u61 61),(R Z4921 u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z6966 u40 40),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3418,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R u71 Z739 71),Z7420,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1950 u40 40) u54 54),Z3758,(R (R Z5318 u90 90) u107 107)⟩,⟨⟨Z1050,(R (R Z7743 u28 28) u40 40),Z1050,Z1050⟩,(R u57 Z2518 57),(R Z4146 u84 84),(R (R Z5557 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5623 u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1119,Z2613,(R Z4374 u100 100)⟩,⟨⟨Z292,(R Z6759 u40 40),Z292,Z292⟩,(R u76 Z1426 76),(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4967 u100 100)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z7120,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u65 Z1689 65),Z3524,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z7517 u40 40),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2012 71),Z3827,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5698 u100 100) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1161 71),(R (R Z2744 u54 54) u61 61),(R Z4455 u117 117)⟩,⟨⟨(R u71 Z326 71),(R Z6824 u40 40),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u126 Z1535 126),Z3319,Z5006⟩,⟨⟨(R u109 Z641 109),(R Z7222 u40 40),(R u109 Z641 109),(R u109 Z641 109)⟩,(R u106 Z1758 106),Z3593,Z5211⟩,⟨⟨Z884,(R (R Z7595 u28 28) u52 52),Z884,Z884⟩,Z2202,Z3874,(R (R Z5445 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5807 u107 107) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1222,(R (R Z2874 u117 117) u120 120),(R Z4703 u124 124)⟩,⟨⟨(R u71 Z362 71),(R (R Z6876 u40 40) u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1581,Z3378,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R Z703 u110 110),(R Z7355 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),Z3661,(R Z5261 u112 112)⟩,⟨⟨Z958,(R Z7690 u28 28),Z958,Z958⟩,(R u63 Z2407 63),Z3915,Z5510⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6549 u28 28) u40 40),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1310 u28 28) u30 30),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4933 u117 117)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6994 u28 28),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1634,Z3427,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z7439 u40 40),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1957,Z3763,(R Z5327 u90 90)⟩,⟨⟨(R Z1073 u117 117),(R (R Z7749 u28 28) u40 40),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u121 Z2547 121),(R (R Z4182 u84 84) u124 124),(R Z5577 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5639 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1127,(R Z2635 u52 52),Z4402⟩,⟨⟨Z296,Z6780,Z296,Z296⟩,(R (R Z1469 u30 30) u61 61),(R u62 Z3189 62),(R Z4977 u124 124)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z7147 u40 40),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,(R Z1706 u105 105),Z3547,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z7547 u40 40),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2019 71),Z3833,(R (R Z5406 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5723 u107 107) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1172 71),Z2825,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z330 71),(R Z6841 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1546 126),Z3333,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z653,(R (R Z7252 u28 28) u40 40),Z653,Z653⟩,Z1770,Z3613,Z5229⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7615,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2212 u44 44),Z3878,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5841 u112 112) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1233 u84 84) u120 120),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4904 u84 84)⟩,⟨⟨(R u71 Z367 71),(R Z6896 u40 40),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1591,Z3385,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u7 Z713 7),Z7398,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1898,Z3671,(R (R Z5294 u112 112) u117 117)⟩,⟨⟨Z971,(R Z7707 u40 40),Z971,Z971⟩,(R (R Z2477 u44 44) u64 64),(R Z4074 u100 100),(R (R Z5525 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6677 u40 40),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1341,Z3018,(R Z4941 u90 90)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z7017 u40 40),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,Z1641,Z3452,(R Z5109 u84 84)⟩,⟨⟨Z762,(R (R Z7451 u28 28) u52 52),Z762,Z762⟩,(R Z1974 u110 110),Z3780,(R (R Z5343 u90 90) u107 107)⟩,⟨⟨Z1077,(R (R Z7754 u28 28) u40 40),Z1077,Z1077⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4266 u90 90) u100 100),(R (R Z5589 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5599 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z7768 u28 28) u52 52),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2598,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z268,(R Z6721 u28 28),Z268,Z268⟩,Z1376,(R u63 (R u57 Z3029 57) 63),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R Z515 u12 12),Z7045,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1652,Z3489,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z787,(R Z7472 u52 52),Z787,Z787⟩,(R u7 Z1992 7),Z3801,(R (R Z5357 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5661 u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1137 7),Z2665,(R Z4422 u100 100)⟩,⟨⟨(R u71 Z318 71),(R Z6796 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1485,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4985⟩,⟨⟨Z620,(R (R Z7165 u40 40) u52 52),Z620,Z620⟩,(R Z1734 u42 42),Z3568,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z7586 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2078 u100 100) u112 112),Z3861,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5739 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1193,(R u63 (R u56 Z2833 56) 63),(R (R Z4613 u107 107) u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z6851 u40 40),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u63 Z1557 63),Z3353,(R Z5047 u117 117)⟩,⟨⟨Z667,Z7275,Z667,Z667⟩,Z1803,Z3620,(R Z5240 u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7644 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3883,(R (R Z5479 u107 107) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5858 u117 117) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1245 57),(R u57 Z2945 57),(R Z4915 u84 84)⟩,⟨⟨(R u1 Z396 1),(R Z6941 u40 40),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1605 u127 127),Z3413,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z7413 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1931,Z3718,(R (R Z5308 u117 117) u124 124)⟩,⟨⟨Z1032,(R Z7726 u40 40),Z1032,Z1032⟩,(R u57 Z2509 57),(R Z4107 u117 117),(R Z5538 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5606 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,(R (R Z7810 u40 40) u52 52),Z1112,Z1112⟩,(R Z2608 u122 122),(R Z4354 u117 117)⟩,⟨⟨Z287,Z6749,Z287,Z287⟩,Z1391,(R u57 Z3033 57),Z4960⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z7099,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1659,Z3505,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨Z798,(R Z7496 u40 40),Z798,Z798⟩,(R u7 Z1997 7),Z3809,(R (R Z5371 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1146 7),(R (R Z2740 u54 54) u61 61),Z4447⟩,⟨⟨(R u71 Z322 71),Z6815,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1497 u125 125),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z631,(R Z7210 u40 40),Z631,Z631⟩,(R u106 Z1755 106),Z3575,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨Z877,(R Z7591 u28 28),Z877,Z877⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3866,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 Z1202 56),(R u63 Z2843 63),(R Z4679 u117 117)⟩,⟨⟨(R u7 Z340 7),(R Z6867 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u63 Z1569 63),Z3373,(R Z5058 u84 84)⟩,⟨⟨(R Z700 u110 110),Z7300,(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1817 u107 107),Z3654,(R Z5252 u100 100)⟩,⟨⟨Z928,(R Z7668 u40 40),Z928,Z928⟩,(R u62 Z2368 62),Z3899,(R Z5501 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z6309 u28 28),Z194,Z194⟩,(R u121 Z1277 121),(R u121 Z2955 121),Z4926⟩,⟨⟨(R u65 Z424 65),(R Z6969 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3422,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u71 Z740 71),Z7427,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1951,Z3759,(R (R Z5320 u90 90) u112 112)⟩,⟨⟨Z1051,(R Z7745 u28 28),Z1051,Z1051⟩,(R u121 Z2535 121),(R (R Z4154 u84 84) u107 107),(R (R Z5568 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5632 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1121,Z2625,(R Z4375 u100 100)⟩,⟨⟨Z293,(R Z6769 u28 28),Z293,Z293⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z3093 u28 28) u52 52) u64 64),Z4968⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z7123 u40 40),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R u65 Z1692 65),Z3528,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z7520 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2013 71),Z3828,(R (R Z5397 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5700 u100 100) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1167 71),(R u126 Z2815 126),(R Z4463 u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z6829 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u126 Z1536 126),Z3321,(R Z5008 u117 117)⟩,⟨⟨(R u109 Z644 109),Z7224,(R u109 Z644 109),(R u109 Z644 109)⟩,(R Z1761 u100 100),Z3594,(R Z5215 u112 112)⟩,⟨⟨Z887,(R Z7596 u28 28),Z887,Z887⟩,Z2204,Z3875,(R (R Z5447 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5809 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1229 u84 84),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4704 u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z6877 u40 40),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1582,Z3380,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R Z704 u110 110),(R (R Z7357 u28 28) u40 40),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1871,Z3663,(R Z5266 u124 124)⟩,⟨⟨(R Z964 u84 84),(R (R Z7692 u28 28) u40 40),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3919,(R Z5514 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6581 u40 40),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1311 u28 28) u30 30),(R u62 (R u57 Z2966 57) 62),(R Z4935 u124 124)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z6996 u28 28) u40 40),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,Z1635,Z3428,(R (R Z5103 u84 84) u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z7445 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1963,Z3775,(R (R Z5328 u90 90) u100 100)⟩,⟨⟨(R Z1074 u117 117),(R Z7751 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u121 Z2548 121),(R (R Z4183 u84 84) u124 124),(R Z5579 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5645 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,Z2642,(R Z4407 u117 117)⟩,⟨⟨Z298,Z6782,Z298,Z298⟩,(R (R Z1470 u30 30) u61 61),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z4979 u100 100)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z7150 u52 52),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1712,Z3550,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z7559 u40 40) u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2021 71),Z3854,(R (R Z5410 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5732 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1175 71),(R u56 Z2826 56),(R Z4494 u100 100)⟩,⟨⟨(R u71 Z331 71),(R (R Z6843 u28 28) u40 40),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1553,Z3335,(R Z5036 u112 112)⟩,⟨⟨Z654,(R Z7254 u28 28),Z654,Z654⟩,Z1771,Z3615,(R Z5231 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7618 u40 40),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2213 u44 44),Z3879,(R Z5457 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5843 u112 112) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1234 u84 84) u120 120),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z369 71),(R Z6912 u40 40),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1601 u127 127),Z3386,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u7 Z714 7),Z7400,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u109 Z1899 109),Z3672,(R (R Z5296 u112 112) u124 124)⟩,⟨⟨Z973,(R Z7713 u40 40),Z973,Z973⟩,(R (R Z2478 u40 40) u64 64),(R Z4075 u100 100),(R Z5526 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6685 u40 40),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1358,(R u63 (R u57 Z3019 57) 63),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z7020 u52 52),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,Z1642,Z3469,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z768,Z7454,Z768,Z768⟩,(R Z1975 u110 110),Z3782,(R (R Z5345 u90 90) u112 112)⟩,⟨⟨Z1079,(R (R Z7757 u28 28) u52 52),Z1079,Z1079⟩,(R (R Z2582 u52 52) u54 54),(R Z4271 u90 90),(R (R Z5591 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5601 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z7777 u40 40),Z1103,Z1103⟩,Z2602,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨Z269,(R Z6726 u40 40),Z269,Z269⟩,Z1388,(R u63 (R u57 Z3030 57) 63),(R Z4954 u100 100)⟩,⟨⟨Z519,(R Z7048 u40 40),Z519,Z519⟩,Z1653,Z3495,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨(R u76 Z790 76),(R Z7474 u40 40),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u7 Z1993 7),Z3803,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z6804 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1487,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4987 u117 117)⟩,⟨⟨(R Z621 u45 45),Z7195,(R Z621 u45 45),(R Z621 u45 45)⟩,(R u106 Z1743 106),Z3570,(R Z5193 u90 90)⟩,⟨⟨Z859,(R Z7588 u28 28),Z859,Z859⟩,(R (R Z2079 u100 100) u120 120),Z3862,Z5425⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5745 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 Z1195 56),(R u63 (R u56 Z2834 56) 63),(R (R Z4659 u112 112) u117 117)⟩,⟨⟨(R u7 Z336 7),(R Z6858 u40 40),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1559,Z3355,(R Z5049 u124 124)⟩,⟨⟨Z670,(R Z7278 u40 40),Z670,Z670⟩,(R (R Z1813 u100 100) u107 107),Z3633,Z5241⟩,⟨⟨Z919,(R Z7645 u28 28),Z919,Z919⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3884,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5864 u117 117) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1248 57),(R u57 Z2946 57),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u1 Z398 1),(R Z6954 u40 40),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1606,Z3415,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R u7 Z725 7),Z7416,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1945 u40 40) u54 54),Z3719,(R (R Z5315 u90 90) u100 100)⟩,⟨⟨Z1038,(R (R Z7736 u28 28) u40 40),Z1038,Z1038⟩,(R u57 Z2512 57),(R Z4115 u124 124),(R Z5540 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5619 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R Z7835 u40 40) u52 52),Z1114,Z1114⟩,(R Z2611 u122 122),(R Z4361 u124 124)⟩,⟨⟨Z289,Z6751,Z289,Z289⟩,Z1392,(R u121 Z3059 121),(R Z4962 u117 117)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z7102 u40 40),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u1 Z1663 1),Z3517,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R Z808 u112 112),(R Z7499 u52 52),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u71 Z2007 71),Z3823,(R (R (R Z5383 u90 90) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5694 u100 100) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1148 7),(R (R Z2741 u54 54) u61 61),Z4450⟩,⟨⟨(R u71 Z324 71),(R Z6816 u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1498 u125 125),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u109 Z632 109),(R Z7217 u28 28),(R u109 Z632 109),(R u109 Z632 109)⟩,(R u106 Z1756 106),Z3589,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z879,(R (R Z7592 u28 28) u40 40),Z879,Z879⟩,(R u108 (R u106 Z2177 106) 108),Z3868,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5803 u107 107) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1203,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4687 u124 124)⟩,⟨⟨(R u7 Z342 7),(R Z6869 u40 40),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1574,Z3375,(R Z5059 u84 84)⟩,⟨⟨(R Z701 u110 110),(R Z7322 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1822,Z3656,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨Z938,Z7672,Z938,Z938⟩,Z2401,(R Z3903 u84 84),(R (R Z5504 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6329 u40 40),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1279 121),(R u121 Z2957 121),(R Z4930 u112 112)⟩,⟨⟨(R Z436 u105 105),(R Z6982 u28 28),(R Z436 u105 105),(R Z436 u105 105)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3424,(R Z5096 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7434 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1954,Z3760,(R Z5321 u90 90)⟩,⟨⟨Z1054,(R (R Z7746 u28 28) u52 52),Z1054,Z1054⟩,(R u121 Z2541 121),(R (R Z4162 u84 84) u112 112),(R (R Z5570 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5634 u112 112) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1124,Z2632,(R Z4385 u107 107)⟩,⟨⟨Z294,(R Z6774 u40 40),Z294,Z294⟩,Z1447,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4972 u112 112)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z7132 u28 28) u40 40),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u65 Z1698 65),Z3531,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z7526 u28 28) u40 40),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2016 71),Z3829,(R (R (R Z5399 u90 90) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),(R u126 Z2816 126),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z328 71),(R Z6834 u40 40),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u126 Z1541 126),Z3324,(R Z5010 u124 124)⟩,⟨⟨Z646,(R Z7243 u40 40),Z646,Z646⟩,Z1767,Z3596,Z5216⟩,⟨⟨Z897,(R Z7607 u40 40),Z897,Z897⟩,Z2207,Z3876,(R Z5448 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1230 u84 84) u120 120),(R (R Z2876 u120 120) u127 127),(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R u71 Z364 71),Z6882,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1585,Z3382,(R Z5067 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z7360 u28 28) u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1893 u45 45),Z3665,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R Z966 u84 84),(R (R Z7695 u28 28) u52 52),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2458,Z3923,Z5515⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6633 u40 40),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1312 u28 28),(R u62 (R u57 Z2970 57) 62),(R Z4939 u90 90)⟩,⟨⟨(R u106 Z473 106),(R (R Z6999 u28 28) u52 52),(R u106 Z473 106),(R u106 Z473 106)⟩,Z1637,Z3441,(R Z5104 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7446 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1969,Z3776,(R (R Z5338 u90 90) u124 124)⟩,⟨⟨(R Z1075 u117 117),(R (R Z7752 u28 28) u52 52),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2560,(R Z4239 u117 117),(R (R Z5582 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5648 u117 117) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,Z2644,(R Z4408 u117 117)⟩,⟨⟨(R u7 Z314 7),(R Z6783 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1471 u30 30) u61 61),(R u126 Z3201 126),Z4980⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z7153 u40 40),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,Z1713,Z3563,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z7568 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2022 71),Z3858,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5733 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R u63 (R u56 Z2827 56) 63),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u71 Z332 71),(R Z6845 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1554,Z3341,(R (R Z5038 u112 112) u117 117)⟩,⟨⟨Z657,(R (R Z7255 u28 28) u52 52),Z657,Z657⟩,Z1773,Z3616,(R Z5233 u124 124)⟩,⟨⟨(R Z913 u84 84),(R (R Z7625 u40 40) u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u109 Z2336 109),Z3880,(R Z5460 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5845 u112 112) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1235,(R u57 Z2936 57),(R Z4907 u84 84)⟩,⟨⟨(R u71 Z370 71),Z6925,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1602 u127 127),Z3388,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7404,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u109 Z1902 109),Z3675,(R Z5299 u117 117)⟩,⟨⟨Z976,Z7717,Z976,Z976⟩,(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z4086 u107 107),(R (R Z5530 u100 100) u124 124)⟩⟩,⟨⟨⟨Z247,Z6705,Z247,Z247⟩,(R Z1363 u28 28),(R u57 Z3020 57),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u106 Z484 106),(R Z7028 u40 40),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1643,Z3470,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨Z773,Z7461,Z773,Z773⟩,(R Z1976 u110 110),Z3783,(R Z5346 u90 90)⟩,⟨⟨Z1088,(R (R (R Z7761 u28 28) u40 40) u52 52),Z1088,Z1088⟩,(R Z2585 u54 54),(R (R Z4278 u90 90) u107 107),(R Z5592 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17063 ok17063)
