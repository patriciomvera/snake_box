import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182333963) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 7114276904) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960177) (lf 792710507210866700) (lf 16040960177) (lf 16040960177))) (node (node (lf 221195) (lf 126450682626072) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 112162400469046) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 972859989864153110) (lf 893021) (lf 893021))) (node (node (lf 3422773267) (lf 136347495645208) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 14362034262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962530504) (lf 6493884492663606050824) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162407) (lf 7010528450110397169700) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020038557708) (lf 1026906484061798428) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 117111478853765) (lf 954875278302806092) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 855758702970912776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 118759604682840) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 524299) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 9150404810258172526636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 1130514567077117972) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 855771900063236116) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 918834384642424856) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 900819987072614454) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 1130514568553513002) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014640521278) (lf 7453340374375221149722) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 83418980732527781374738436) (lf 6715389547731715719196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592287) (lf 954873077803057216) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 7231817306008113594376) (lf 761933) (lf 761933)) (node (lf 3211569) (lf 828755801064947750) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 963870381587218472) (lf 2080595991) (lf 2080595991)) (node (lf 15503909065) (lf 1035944469373599828) (lf 15503909065) (lf 15503909065)) (node (lf 15504007335) (lf 5534689831825006821388) (lf 15504007335) (lf 15504007335)) (node (lf 3441003) (lf 936856481612562500) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000343173) (lf 1138794) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 7527172396562072010796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14966989007) (lf 1130493676758532122) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 8191210134026410508308) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 16643981336) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 1035927976699183158) (lf 1499315) (lf 1499315)) (node (lf 14430134423) (lf 138003206307928) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 855777398426681386) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 117653784674368) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 828752500516749320) (lf 6376087631) (lf 6376087631)) (node (lf 3342661) (lf 855775195645329446) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627843104918) (lf 112155286831144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333810761) (lf 1035953265735155812) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196222757367775272) (lf 6051207673089068548108) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 85766202163224) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 954857686116761644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 12349341813) (lf 14027432081) (lf 14027432081)) (node (lf 16577781975) (lf 6272631657866327261206) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 112156226453528) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 125357748158536) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 1130525565817438282) (lf 5973385241) (lf 5973385241)) (node (lf 3277079) (lf 972881983854805054) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 900805694495195164) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 954873079279550536) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8781415865796572561416) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 855785096081817648) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 1026932871938015272) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211803272) (lf 138001058430984) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315693613) (lf 855771899526365196) (lf 7315693613) (lf 7315693613)) (lf 85771235328024)))) (node (node (node (node (lf 155659) (lf 9328656424) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 1130514566540247052) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906513073) (lf 101164465848332) (lf 15906513073) (lf 15906513073))) (node (node (lf 1269899) (lf 94562295316504) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 1130496976098770982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105595) (lf 765699907918315546) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 819740897712603164) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 630578721601978376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7010555471708161441828) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 94562295316520) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1035940071327088716) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062975421309026468) (lf 8191237149027105013768) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424613) (lf 7969876249829001691198) (lf 3424613) (lf 3424613)))) (node (node (node (lf 873787397950750852) (lf 13691347020) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 137999447932950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 87970863185940) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6346382602072256233604) (lf 1026920777309929496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 138000118644778) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 972862188887408666) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 7822194192156302082076) (lf 10537312389) (lf 10537312389)) (node (lf 12819284142) (lf 109958276907072) (lf 12819284142) (lf 12819284142)) (node (lf 6241755165) (lf 747685508200841224) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 8191147093527231856678) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 1116992771199516712) (lf 6375596055) (lf 6375596055)) (node (lf 117661570236610) (lf 1026937270387376212) (lf 117661570236610) (lf 117661570236610)) (node (lf 1108016365720846502) (lf 6124985642184786214924) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 8781623064364780814404) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 6040322059) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 8486403088396713525292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 138001058578458) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 972858890352525332) (lf 991351) (lf 991351))) (node (node (lf 1433739) (lf 125351036977176) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 13422362688) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1130511271360757822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 855780696961564720) (lf 3260685) (lf 3260685))) (node (node (lf 100066162565266) (lf 125354795368476) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624713411) (lf 7114276928) (lf 13624713411) (lf 13624713411)) (node (lf 14966964382) (lf 738665112659066888) (lf 14966964382) (lf 14966964382)) (node (lf 3162443) (lf 972868785957175334) (lf 3162443) (lf 3162443))) (node (node (lf 88521290514576) (lf 125351036977192) (lf 88521290514576) (lf 88521290514576)) (node (lf 12101532535098123517960) (lf 138000521404464) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030076604459) (lf 7453160222693544607756) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 963856087935844376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1026915279752085548) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 138001863934020) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 747680008495218710) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940557) (lf 963886874261880856) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 116561923440716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 138002668781648) (lf 8120901705) (lf 8120901705)) (node (lf 3522841) (lf 999906880153960516) (lf 3522841) (lf 3522841))) (node (node (lf 85232590831888008332066826) (lf 8412634117704157593628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115941660810297348) (lf 9150548940839411433544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 8191147077034557440008) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 972874283515314224) (lf 3490135) (lf 3490135))) (node (node (lf 12013887651) (lf 963886874261880872) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1130517864806744072) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 7010501415318493364236) (lf 1941677) (lf 1941677)) (lf 109960491499544)))) (node (node (node (node (lf 548899) (lf 11543863340) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 1130534357749841932) (lf 121510062301387) (lf 121510062301387)) (node (lf 130857723101360) (lf 972854492306014220) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 24740152582149) (lf 963864884028997656) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449600047) (lf 900819985864589366) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 1130514568285077542) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105565) (lf 972865490777735194) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 918820090991149084) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 16643981402) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955624935450) (lf 828743704423596040) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195179) (lf 855785095276511268) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682637) (lf 1035922479140667432) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 1026932872340865100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365607) (lf 7969930263337716285448) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359079) (lf 8191291221909447508030) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 14362435670) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 126455380754476) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1130500273559961622) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 13422362648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 9150503894947532996662) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564384979) (lf 1130514568956166192) (lf 14564384979) (lf 14564384979)) (node (lf 3449251) (lf 972867690203643940) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 774704904928591900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015575691422) (lf 112157300195392) (lf 105015575691422) (lf 105015575691422)) (node (lf 121510263619740) (lf 882793497022201864) (lf 121510263619740) (lf 121510263619740)) (node (lf 3408193) (lf 909828290939273254) (lf 3408193) (lf 3408193))) (node (node (lf 12819112095) (lf 14227767336) (lf 12819112095) (lf 12819112095)) (node (lf 126458200178882) (lf 117654858448982) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755017) (lf 7010429357724455305228) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 972888577166475338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 1026937272601968724) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 918828888023990316) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1130522264061280282) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 747685509140365334) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 954873077803057176) (lf 1695919) (lf 1695919)) (node (lf 12416491669) (lf 737344) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603545) (lf 1130522266477199422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 107764488863812) (lf 3211535) (lf 3211535))) (node (node (lf 963870386419851410) (lf 918820090991345692) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1728707) (lf 918844281186779208) (lf 1728707) (lf 1728707)) (node (lf 6376071249) (lf 7010510420318724866056) (lf 6376071249) (lf 6376071249)) (node (lf 3178833) (lf 792726999885283370) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 954873077803057192) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1130484879457419272) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535279146) (lf 828747003226963980) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539325))) (node (node (node (lf 9664798852) (lf 85769020735512) (lf 9664798852) (lf 9664798852)) (node (lf 130303739076749) (lf 8486529189186280128556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 138003206111320) (lf 14295916739) (lf 14295916739)) (node (lf 141303956299961) (lf 972878684648833046) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879587985) (lf 116555346771992) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 13691076684) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048106303450790821912) (lf 1130534362850115672) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277083) (lf 1071975469308297304) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 954848888949997596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 1026930673317609544) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 882806691161735176) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 936853188446388286) (lf 3440987) (lf 3440987))) (node (node (lf 55528357437477) (lf 116555346772008) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385855918090) (lf 1130534357481406472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 747674510937079820) (lf 1957999) (lf 1957999)) (lf 136348770959384)))) (node (node (node (node (lf 1335429) (lf 12214255627) (lf 1335429) (lf 1335429)) (node (lf 100067236438178) (lf 7822239236948668891180) (lf 100067236438178) (lf 100067236438178)) (node (lf 121510062301381) (lf 1130494775867523092) (lf 121510062301381) (lf 121510062301381)) (node (lf 974965) (lf 738678309751390228) (lf 974965) (lf 974965))) (node (node (lf 81000833945388945089052676) (lf 94565113888792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 1026920777310011446) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 137999850209318) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986733119) (lf 8191120065332397817882) (lf 7986733119) (lf 7986733119))) (node (node (lf 1220629) (lf 1026906483658653724) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 15435907174) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 7010438362724686807048) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 936838889426518052) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489084556) (lf 100059853537320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430052547) (lf 963886874530332756) (lf 14430052547) (lf 14430052547)) (node (lf 13208400238713586335782) (lf 972852293282758664) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3228009) (lf 7674755369545411149892) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630618117) (lf 15301640203) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 918828887084367916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 1130525562327777302) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 792714905257377812) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 737304) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 954863183674900534) (lf 11879702701) (lf 11879702701)) (node (lf 14564384919) (lf 1130525564072607792) (lf 14564384919) (lf 14564384919)) (node (lf 3211529) (lf 101166211137574) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 819740900128636956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028284) (lf 1026937269984591936) (lf 175926223028284) (lf 175926223028284)) (node (lf 778327) (lf 1071944681372106760) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 101166210678822) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 15435874344) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 9150621006130030886998) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 7969660049559096819724) (lf 66527500738601) (lf 66527500738601)) (node (lf 3449251) (lf 999917871512141912) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 85764591550488) (lf 319495) (lf 319495)) (node (lf 59926672416811) (lf 7896161321232462676012) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396576851988690042896) (lf 137999716450340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 882793497961725974) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 1035937872303685656) (lf 3288473613) (lf 3288473613)) (node (lf 11946721428) (lf 16643981376) (lf 11946721428) (lf 11946721428)) (node (lf 66526426882121) (lf 1130514570298343492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 122058140024926) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 85769021030428) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 9150503904843137646664) (lf 1613893) (lf 1613893)) (node (lf 193520355475536) (lf 747672311913824264) (lf 193520355475536) (lf 193520355475536)) (node (lf 3375445) (lf 909820590197129258) (lf 3375445) (lf 3375445))) (node (node (lf 6644129827) (lf 109958276907048) (lf 6644129827) (lf 6644129827)) (node (lf 119311039013061) (lf 1130493675550572552) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742821) (lf 8781343810401557757964) (lf 7315742821) (lf 7315742821)) (lf 3441023))) (node (node (node (lf 13422952585) (lf 109955994943512) (lf 13422952585) (lf 13422952585)) (node (lf 1062944631225090188) (lf 9150620983040286703660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 963886882651390098) (lf 1130494776941264932) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754200477880) (lf 7674728322658879438870) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 117654858416152) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 125358553464916) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762026697) (lf 5460866824533992112136) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391773) (lf 7969741127546529169444) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 963856088204754972) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 1117002666804592712) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 7231979435594699227144) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375457) (lf 936856486981271620) (lf 3375457) (lf 3375457))) (node (node (lf 125905692565667) (lf 1035945568885194792) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532298) (lf 1130488178260787212) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040911055) (lf 8191120057635816423436) (lf 16040911055) (lf 16040911055)) (lf 900805696709787676))))) (node (node (node (node (node (lf 155653) (lf 100064886702120) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 136347495645224) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936145) (lf 855785093665898508) (lf 17248936145) (lf 17248936145))) (node (node (lf 352267) (lf 136347495235608) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 1130525563267301412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 892989) (lf 999881587628425238) (lf 892989) (lf 892989))) (node (node (lf 5570256915) (lf 1035953265466703896) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006221000) (lf 7231754255613330292744) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211559) (lf 7969759141945038684196) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 9150620974244193681436) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571875973) (lf 9150539935839179931724) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741859012) (lf 7453367386077380771848) (lf 129757741859012) (lf 129757741859012)) (node (lf 3514795) (lf 122058139566174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1138752) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 11543248940) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 1130525562193559572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 882793497827508244) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 954863182198259736) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 8486403093894271664182) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 1130517867088445482) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105593) (lf 7674728324857902694426) (lf 2105593) (lf 2105593))) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 4228309039) (lf 109957203165248) (lf 4228309039) (lf 4228309039)) (node (lf 761885) (lf 7674539163777948139528) (lf 761885) (lf 761885)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 100061598367784) (lf 4228112411) (lf 4228112411)) (node (lf 14430101699) (lf 116555346821204) (lf 14430101699) (lf 14430101699)) (node (lf 16577847527) (lf 5682263784414951669772) (lf 16577847527) (lf 16577847527)) (node (lf 3457387) (lf 8781587035567761784900) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074084997) (lf 16643981319) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 7822320301741961707564) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040730831) (lf 1130494776270176282) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 7453367392674450538516) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 116553870213144) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 8486529194683838267446) (lf 1466531) (lf 1466531)) (node (lf 16577716439) (lf 138003608961118) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 972870988738527274) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 116558702215196) (lf 100615985488019) (lf 100615985488019)) (node (lf 5570650179) (lf 1026938369496236096) (lf 5570650179) (lf 5570650179)) (node (lf 14967029966) (lf 7010501413119470108680) (lf 14967029966) (lf 14967029966)) (node (lf 3424585) (lf 7674728331454972461094) (lf 3424585) (lf 3424585))) (node (node (lf 88521290514576) (lf 116553870213160) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852041) (lf 9150621013826612281444) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757233557544) (lf 6272568601973985820684) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 900805692213133336) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 9150539918246993887276) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399313) (lf 16845832352) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 6493992586751244533782) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1026932871938015256) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 138002266128458) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 999903581619077182) (lf 3293463) (lf 3293463))) (node (node (lf 50029859676187) (lf 9150485866255372320796) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042021381) (lf 9150539933640156676168) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 828759097586614280) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 972878686393663536) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 1035940071326973992) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 882793497290637324) (lf 7315497005) (lf 7315497005)) (lf 94567328481304)))) (node (node (node (node (lf 286731) (lf 136347495235591) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 126450951569448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 1130517865075179532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248690353) (lf 7453340366678639755276) (lf 17248690353) (lf 17248690353))) (node (node (lf 1400971) (lf 900814488306286616) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237843) (lf 1130500274633703462) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056429) (lf 101165808435226) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 10469310492) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 15301640282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 720657313366704136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 7969786163542802956324) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 900814488306286632) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 112157300310092) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741613220) (lf 882780300735184904) (lf 129757741613220) (lf 129757741613220)) (node (lf 3457381) (lf 8191237178713918963774) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 14227767307) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 117659287601196) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 1130493676490096662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 6272631656766815633428) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 1035927976698888216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622121) (lf 918834385582129206) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856315822162) (lf 1130534359763107882) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3260675) (lf 747687708834709540) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670533) (lf 774704903854850076) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819284126) (lf 1117002666804314176) (lf 12819284126) (lf 12819284126)) (node (lf 14832804045) (lf 792721504474628104) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 792724800862027814) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 524328) (lf 6375858207) (lf 6375858207)) (node (lf 126457663258818) (lf 9150611997831264501844) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 999906876395864132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 9329000512) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742090) (lf 900814490588217388) (lf 95669055742090) (lf 95669055742090)) (node (lf 1827023) (lf 1130507970409906202) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 999880488116797460) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 126450682822680) (lf 1695883) (lf 1695883)) (node (lf 12416606373) (lf 13690830912) (lf 12416606373) (lf 12416606373)) (node (lf 1777753) (lf 909831586185822270) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 972874287273410608) (lf 3293453) (lf 3293453))) (node (node (lf 117658348609682) (lf 10469851164) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161584323) (lf 136347495645248) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 8781388844198808289288) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195211) (lf 1071947978162110502) (lf 3195211) (lf 3195211))) (node (node (lf 10805821584) (lf 126450682822696) (lf 10805821584) (lf 10805821584)) (node (lf 99135754527527676485861384) (lf 138001460928574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 58830516477995) (lf 7674521151578461880332) (lf 58830516477995) (lf 58830516477995)) (lf 3441021))) (node (node (node (lf 79791760605869319544422404) (lf 85767946993688) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 1035922479141044268) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 138002266587210) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 6494019608349008805910) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715081) (lf 116554273030168) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 13690945612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973286937) (lf 1130534362313244752) (lf 5973286937) (lf 5973286937)) (node (lf 3162395) (lf 114359947558992) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033204142090) (lf 8486421093999130017820) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 97926681115943860034904068) (lf 109958277054536) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 792708308187611144) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 1071953475720249392) (lf 3277145) (lf 3277145))) (node (node (lf 15235113123) (lf 116554273030184) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130522262853320712) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 7969732107153134878732) (lf 15906676941) (lf 15906676941)) (lf 116557561364504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814492802809900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 819749694476828716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1130485979774369812) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153052362329948336) (lf 999876090070286348) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 42333143965709) (lf 94564040146968) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702699) (lf 918834384642506806) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 1130517866820010022) (lf 121510330785941) (lf 121510330785941)) (node (lf 1941725) (lf 828753601236353050) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 954848888546983964) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 126459138850916) (lf 16644513974) (lf 16644513974)) (node (lf 12765561280206010400794) (lf 666607518621007880) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244331) (lf 101166076461092) (lf 3244331) (lf 3244331))) (node (node (lf 121506572181645) (lf 94565113888808) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 9150611993433217990732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391780391) (lf 8191291192222633558024) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408231) (lf 936853183077679166) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 737287) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 11543593004) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1130507970141470742) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7010510426915794632724) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 13690830872) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 7896161326730020814902) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 1130517867491098672) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 999889287967916068) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 35738356260913) (lf 1117004865827602496) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826911) (lf 972865489569775624) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 936849888703545382) (lf 3440961) (lf 3440961))) (node (node (lf 14966595743) (lf 14362001448) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 1117010363385856086) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 7231790286609372577804) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375481) (lf 972891875701358672) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7231862348606289805445) (lf 116557561544788) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 1130525562596212762) (lf 44535523156041) (lf 44535523156041)) (node (lf 974935) (lf 792721505414152214) (lf 974935) (lf 974935))) (node (node (lf 927837191354318986) (lf 963880277192015896) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12349489316) (lf 15301640256) (lf 12349489316) (lf 12349489316)) (node (lf 5973401673) (lf 1130525565012131902) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 111063023747146) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 954848888547180572) (lf 13745439023113) (lf 13745439023113)) (node (lf 1859779) (lf 8412634141893413404744) (lf 1859779) (lf 1859779)) (node (lf 6241853521) (lf 7674593206973476683784) (lf 6241853521) (lf 6241853521)) (node (lf 3211601) (lf 855785095679164458) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 963880277192015912) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 1130485978969063432) (lf 14564335817) (lf 14564335817)) (node (lf 13355929156955920744490) (lf 7010456379322219577356) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359103))) (node (node (node (lf 109960827576452) (lf 1116978477548142616) (lf 109960827576452) (lf 109960827576452)) (node (lf 792728653582860428) (lf 1026915280154820652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 138003608764510) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 101165136936982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027071633) (lf 1117009263874179096) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 138003608305758) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293467) (lf 122056528953438) (lf 3293467) (lf 3293467))) (node (node (lf 86871888846986) (lf 8412670146501176623132) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111747289283) (lf 9150611991234194735176) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971941) (lf 936849886690279432) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473755) (lf 972881985465417790) (lf 3473755) (lf 3473755))) (node (node (lf 10773348921001831055364) (lf 1117009263874179112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 666609718516678668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 828755799320117260) (lf 7449960551) (lf 7449960551)) (lf 85771235426332)))) (node (node (node (node (lf 1597573) (lf 12214951990) (lf 1597573) (lf 1597573)) (node (lf 126455515504802) (lf 819749696221659180) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724033677) (lf 1130496974890811412) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 747685509006147604) (lf 958515) (lf 958515))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1035927976698970166) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449862207) (lf 8781415875692177211418) (lf 7449862207) (lf 7449862207))) (node (node (lf 15944596496403) (lf 1035913683047612444) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 7674521149379438624776) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 8191327236412815376420) (lf 3391789) (lf 3391789))) (node (node (lf 990878240020267148) (lf 900819985864507432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503794371) (lf 8412679184486756958292) (lf 15503794371) (lf 15503794371)) (node (lf 13208400242012188368934) (lf 8781623031379431981064) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3309929) (lf 909834883848290372) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630683653) (lf 15301959780) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 94564040310828) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 855785094202769428) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 15301640216) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 963870381855916086) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 138000521297968) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 855775199403425830) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 8412535038512355262492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028272) (lf 1035944469373550656) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 6125057697579801018376) (lf 778319) (lf 778319)) (node (lf 3195205) (lf 1071957877524906022) (lf 3195205) (lf 3195205))) (node (node (lf 12819095703) (lf 868392) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 1035953265466703962) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 8191020978444014092300) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473785) (lf 1071975465952804952) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 774704900767711256) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 954857685043019820) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 137999850668070) (lf 14027448525) (lf 14027448525)) (node (lf 16712130791) (lf 972865490509299734) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 1117002666804314136) (lf 5435957261) (lf 5435957261)) (node (lf 12349374612) (lf 116561655005256) (lf 12349374612) (lf 12349374612)) (node (lf 66526426882073) (lf 1130525565414785092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 12349341800) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853262868) (lf 7527172387765978988572) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 46734412161093) (lf 7896161336625625464904) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520221225040) (lf 8781397851398063046664) (lf 193520221225040) (lf 193520221225040)) (node (lf 3391829) (lf 936842187961401386) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 1117002666804314152) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 1130494775062216712) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 738678309214519308) (lf 7315742797) (lf 7315742797)) (lf 3473791))) (node (node (node (lf 109960827576452) (lf 116553870016536) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 1116987273641803820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (node (lf 1153058410315055288) (lf 7969876227838769135638) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675923) (lf 1117010363385823256) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117012018962530504) (lf 720652915320127496) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3490077) (lf 8191102056431446442020) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 1026906483659063324) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 954875277229064268) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678058756990325784612) (lf 7674701293364533772296) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408225) (lf 107764488405060) (lf 3408225) (lf 3408225))) (node (node (lf 15369281699) (lf 117654858416168) (lf 15369281699) (lf 15369281699)) (node (lf 113263322349706) (lf 87970326421516) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040911023) (lf 765688909446594572) (lf 16040911023) (lf 16040911023)) (lf 954848892238331932))))) (node (node (node (node (node (lf 286725) (lf 327691) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 1035953265466703912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1130500272888872972) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936113) (lf 909828289194442764) (lf 17248936113) (lf 17248936113))) (node (node (lf 614411) (lf 819749693805658136) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 117659958689846) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 137999715991588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 761917) (lf 738678310154043418) (lf 761917) (lf 761917))) (node (node (lf 10134659219) (lf 126450951569432) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 126458199326806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006204616) (lf 7453115184498247565320) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 765702103586127908) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 819749693805658152) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 129757741858980) (lf 7674728314962298044424) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375461) (lf 130854232637544) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 13422911560) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 1130534358286712852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 909815095591780372) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 963870381587218456) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 900819988146356278) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573102740) (lf 1130522265135022122) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3187075) (lf 882790196339834906) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 7379472334386467536924) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732417495893667069982) (lf 1026930672914726976) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 693629116385280008) (lf 6241820749) (lf 6241820749)) (node (lf 3309873) (lf 7010555472807673069606) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 15503909059) (lf 1117009263874228308) (lf 15503909059) (lf 15503909059)) (node (lf 16040911015) (lf 720657313635139596) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8191327254005001420868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 7896107278036934131756) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695947) (lf 1130496975293464602) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 7674728321559367811092) (lf 958549) (lf 958549))) (node (node (lf 1695889) (lf 117653516058648) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1026920777712959542) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 16845832296) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 999892586502799402) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 6644392003) (lf 125351037190208) (lf 6644392003) (lf 6644392003)) (node (lf 122609909481630) (lf 7969732104954111623176) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457353) (lf 936839988938145830) (lf 3457353) (lf 3457353))) (node (node (lf 88521290514576) (lf 117653516058664) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874249) (lf 1117018059967381604) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084331) (lf 6493929530858903093260) (lf 61030211084331) (lf 61030211084331)) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 918820090991050776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307602444) (lf 963864884297777196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 941365585509941392) (lf 104464343015486) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577650871) (lf 6494001593950499291158) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 112157300195352) (lf 10805715085) (lf 10805715085)) (node (lf 65425170161703) (lf 13422641224) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 1130534361910591562) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424537) (lf 104464342908990) (lf 3424537) (lf 3424537))) (node (node (lf 50029725442067) (lf 7822338307344378200092) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926090784102505085681668) (lf 963880277460566088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 7010555456314998652936) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 101166881767472) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 112157300195368) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 1130511267736879112) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941733) (lf 909815095054909452) (lf 1941733) (lf 1941733)) (lf 196619)))) (node (node (node (node (lf 286739) (lf 11543085063) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114897932) (lf 1130525561656688652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753462198480) (lf 855760901994168332) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1663115) (lf 918828887084204056) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 12214681654) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 138001058676774) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 855771900465889306) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 85766202261532) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 15435874394) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955625001034) (lf 6124985639985762959368) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424553) (lf 792723701350400036) (lf 3424553) (lf 3424553))) (node (node (lf 88521223348365) (lf 94564040146984) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167502018) (lf 1117004865827717196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 7674755336560062316552) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 882809987549134910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 14228217940) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 11543461932) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 1130494776001740822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 100062672109592) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 8412634131997808754742) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 1130507971886301232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 792723705108496420) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 8412490002516081475612) (lf 14295474325) (lf 14295474325)) (node (lf 12819218590) (lf 112156226453568) (lf 12819218590) (lf 12819218590)) (node (lf 14832803997) (lf 101165808287752) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 13422362664) (lf 10805829787) (lf 10805829787)) (node (lf 126458200129730) (lf 1117009263874359380) (lf 126458200129730) (lf 126458200129730)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 936859780147445834) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 112159514902604) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 9150485875051465343020) (lf 94569476931722) (lf 94569476931722)) (node (lf 1958095) (lf 1130514567479771162) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 720660612841160726) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 7114063896) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 14227767360) (lf 12416606357) (lf 12416606357)) (node (lf 5973401685) (lf 1130514569895690302) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 96767761514544) (lf 3326221) (lf 3326221))) (node (node (lf 117659959222418) (lf 136349911810076) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235326147) (lf 1035953265466703936) (lf 15235326147) (lf 15235326147)) (node (lf 122609909481630) (lf 6494001586253917896712) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342667) (lf 7010555475006696325162) (lf 3342667) (lf 3342667))) (node (node (lf 10805805200) (lf 136347495432232) (lf 10805805200) (lf 10805805200)) (node (lf 14027399365) (lf 138003608412254) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164705535475786) (lf 720660612170072076) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3473789))) (node (node (node (lf 79791760605869320014209030) (lf 1026906483658555416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 94565114265644) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 138002669240400) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 792716004769005590) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 1026937269984591896) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 125358016593996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 1130525566756962392) (lf 8120901657) (lf 8120901657)) (node (lf 3195163) (lf 999917875270238296) (lf 3195163) (lf 3195163))) (node (node (lf 10404368998033136959498) (lf 918820093004709916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 112713432342723) (lf 1117002666804461640) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 882809992917844030) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 1026937269984591912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1130525561388253192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 738667311682322444) (lf 15906676909) (lf 15906676909)) (lf 125353654517784)))) (node (node (node (node (lf 1138821) (lf 94564040146955) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 7379517379178834346028) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1130488178797658132) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753461969072) (lf 720658413683654676) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 42334217805837) (lf 1026915279751708696) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 954863182198341686) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 1130522264866586662) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754267504860) (lf 6494019610548032061466) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14161240211) (lf 963856087935942684) (lf 14161240211) (lf 14161240211)) (node (lf 4362575917) (lf 15301689444) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 720658412878348296) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 7969849213937586257956) (lf 3260715) (lf 3260715))) (node (node (lf 720662262378037388) (lf 1116987273641295912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 1035940071595622476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012188368994) (lf 936823496263729160) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424615) (lf 972881980096708670) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 737291) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 136350985551916) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 1130514567211335702) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 747678908983590932) (lf 2056403) (lf 2056403))) (node (node (lf 385041) (lf 14227767320) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 954863182601158710) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967054551) (lf 972874284387729456) (lf 14967054551) (lf 14967054551)) (node (lf 3383707) (lf 90170691747876) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 819740898383806492) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047702576) (lf 963886874261880896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376087639) (lf 999887087334047752) (lf 6376087639) (lf 6376087639)) (node (lf 3506497) (lf 972878685722574886) (lf 3506497) (lf 3506497))) (node (node (lf 10671579287) (lf 737320) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 8486529212276024311894) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273269289) (lf 7453151215494289850380) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408249) (lf 999913473465630800) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 9329000538) (lf 73735) (lf 73735)) (node (lf 33538393350187) (lf 918828889097732140) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465229) (lf 137999044902938) (lf 5436465229) (lf 5436465229)) (node (lf 974903) (lf 101165808402454) (lf 974903) (lf 974903))) (node (node (lf 1187857) (lf 109957203165208) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 15435874368) (lf 12349489300) (lf 12349489300)) (node (lf 8120901719) (lf 138001460822078) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 114361558630480) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 85767947288604) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 8486421118188385828936) (lf 14161633475) (lf 14161633475)) (node (lf 1585318752055656528) (lf 7969741112153366380552) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3244369) (lf 972878685991010346) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 1130488177992351752) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164155175485482) (lf 7453178237092054122508) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3383707))) (node (node (node (lf 109960827576452) (lf 327704) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693907620) (lf 9150611975841031946284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 16845635688) (lf 14430134467) (lf 14430134467)) (node (lf 141303956054201) (lf 8191210135125922136086) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027202705) (lf 117653784674328) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 1130534363252768862) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 6494001601647080685604) (lf 3326235) (lf 3326235))) (node (node (lf 85772310036618) (lf 954848890023739420) (lf 85772310036618) (lf 85772310036618)) (node (lf 125907840311491) (lf 1035937872572366920) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 972878683709308936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 104465953521726) (lf 3539291) (lf 3539291))) (node (node (lf 10773348923201055662084) (lf 117653784674344) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 927853687049044106) (lf 1130484879725854732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960527) (lf 7010528436916257636364) (lf 7449960527) (lf 7449960527)) (lf 10469212171)))) (node (node (node (node (lf 1204363) (lf 100064886784054) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 8412535047308448284716) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301325) (lf 1130500273425743892) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 792721505279934484) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 12214255640) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 7527172402059630149686) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217476) (lf 1130500274902138922) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652382) (lf 909828290133966874) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46731190542357) (lf 85769020833820) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592311) (lf 16643981418) (lf 4362592311) (lf 4362592311)) (node (lf 6241869853) (lf 675614717875765256) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 972867686445547556) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489035404) (lf 918834384642424872) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14430101705) (lf 9150548947436481200212) (lf 14430101705) (lf 14430101705)) (node (lf 16040911075) (lf 999873891047030792) (lf 16040911075) (lf 16040911075)) (node (lf 3342697) (lf 7969930296323065118788) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630814725) (lf 15435874315) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 1026915279751872556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 1130534358420930582) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 972878684514615316) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 15435874328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 8412679167994082541622) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967038163) (lf 1130534360165761072) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 972868789715271718) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546404981246148614) (lf 10469507100) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 175926223011888) (lf 116555346772032) (lf 175926223011888) (lf 175926223011888)) (node (lf 778271) (lf 6272631650169745866760) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 7969849215037097885734) (lf 3227973) (lf 3227973))) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 125351439925338) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 666609717644263436) (lf 66527500509225) (lf 66527500509225)) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 819740897712504856) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964965) (lf 8412670155297269645356) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 138000119103530) (lf 14027448521) (lf 14027448521)) (node (lf 16712130775) (lf 87970997403670) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 954875276826345496) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1130534361507938372) (lf 5973385289) (lf 5973385289)) (node (lf 3211543) (lf 882809991307231294) (lf 3211543) (lf 3211543))) (node (node (lf 1261056275853262856) (lf 7822320292945868685340) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 55530505183301) (lf 8412670170690432434248) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 972870984980430890) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 954875276826345512) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 1130496974085505032) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 747685508469276684) (lf 7315742765) (lf 7315742765)) (lf 3506559))) (node (node (node (lf 1138699) (lf 117653515862040) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 12214337590) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1130500274499485732) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708208312) (lf 7674755344256643710998) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1812111379) (lf 125351037190168) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 14227947604) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374647496) (lf 6051162634893771505672) (lf 119311374647496) (lf 119311374647496)) (node (lf 3522845) (lf 747687705076613156) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020038606868) (lf 1035913683048022044) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 112713432342661) (lf 8412670172889455689804) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076771388835266596) (lf 7969849198544423469064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440993) (lf 111063023288394) (lf 3440993) (lf 3440993))) (node (node (lf 11611185285) (lf 1117010363385823272) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 137999447851020) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7010555458514021908492) (lf 131407076245678) (lf 131407076245678)) (lf 85771235835932))))) (node (node (node (node (node (lf 548869) (lf 1138728) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 125351439925288) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 1130507969470382092) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040730801) (lf 972878683977744396) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155211) (lf 11543085080) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 12214550582) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 1130534359360454692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711431637323710524) (lf 747685509408800794) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 14362165334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 7674476113383164837896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260711) (lf 828759099465662500) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682651) (lf 11543085096) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289221) (lf 1026932871938129996) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909249589412) (lf 7969876220142187741192) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391845) (lf 7674728344649111994430) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 13690830859) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 1130488178931875862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 972865490375082004) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 100061598367768) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 9150485880549023481910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1130525563669954602) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 936833391868379162) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 7527046286976412385308) (lf 14295408787) (lf 14295408787)) (node (lf 105015575691422) (lf 1035937872303685696) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820701) (lf 738678308946083848) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 7969786164642314584102) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 100062672109608) (lf 4228112407) (lf 4228112407)) (node (lf 15503909071) (lf 8486529211176512684116) (lf 15503909071) (lf 15503909071)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927)) (node (lf 3309935) (lf 972885278631592004) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 8412616112101741101100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1130500273828397082) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 6040322072) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 9150611981338590085174) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 138004682702958) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 101166882226224) (lf 3244301) (lf 3244301))) (node (node (lf 118209782210711) (lf 10469720092) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 126450683035712) (lf 1614019) (lf 1614019)) (node (lf 14967029918) (lf 8191093033839028895752) (lf 14967029918) (lf 14967029918)) (node (lf 3490121) (lf 8191327237512327004198) (lf 3490121) (lf 3490121))) (node (node (lf 10805821596) (lf 6040322088) (lf 10805821596) (lf 10805821596)) (node (lf 57730333745161) (lf 137997837049864) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564976683) (lf 7231799293808627335180) (lf 59930564976683) (lf 59930564976683)) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 954848888546885656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 8412679162496524402732) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 138001461280830) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 1117004865827602456) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 136352864600136) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 1130525566220091472) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 972885282389688388) (lf 3490073) (lf 3490073))) (node (node (lf 10404098780955983101962) (lf 918820091930968092) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926681079912863791333380) (lf 963880278534307912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 7969786148149640167432) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 855780693203468336) (lf 3424599) (lf 3424599))) (node (node (lf 15235080355) (lf 1117004865827602472) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1130514566271811592) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 972865489838211084) (lf 1941709) (lf 1941709)) (lf 1138712)))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 136347495776296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 137998105378828) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753462198448) (lf 936825695286984716) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1155085) (lf 954857684640038936) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 1130507971215212582) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 882793498230161434) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 900805692213231644) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 868442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955625000986) (lf 6493920521460625080328) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522857) (lf 8781442902787499622436) (lf 3522857) (lf 3522857))) (node (node (lf 121506840682645) (lf 1026915279751708712) (lf 121506840682645) (lf 121506840682645)) (node (lf 7822338331541218279556) (lf 8486529206778466173004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 909801898499457032) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 8191264200311683235902) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 14362001419) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1130496975025029142) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 6494001592850987663380) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 524312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055115281) (lf 8486421108292781178934) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104419557713788950) (lf 1130511270421233712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3318163) (lf 101166076919844) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 8486276978811053899804) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 1026932871938015296) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 855771899257929736) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 882806693175001126) (lf 3375425) (lf 3375425))) (node (node (lf 10805829783) (lf 13690830888) (lf 10805829783) (lf 10805829783)) (node (lf 126458200178888) (lf 1026938369496268886) (lf 126458200178888) (lf 126458200178888)) (node (lf 57731273498665) (lf 828743704692031500) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391859) (lf 8191327257303536304202) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 1117004867103031372) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 7822338316140471222316) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 1130517866014703642) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 738678309885607958) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 918844280247222296) (lf 1695903) (lf 1695903)) (node (lf 12013838485) (lf 14362001472) (lf 12013838485) (lf 12013838485)) (node (lf 66526426882133) (lf 1130517868430622782) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 104465953980478) (lf 3162383) (lf 3162383))) (node (node (lf 117659959279767) (lf 900805692213428252) (lf 117659959279767) (lf 117659959279767)) (node (lf 1663171) (lf 125351439925312) (lf 1663171) (lf 1663171)) (node (lf 6376104025) (lf 828753600028393480) (lf 6376104025) (lf 6376104025)) (node (lf 3457357) (lf 7969786166841337839658) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 918844280247222312) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 1130480481410842632) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164705535475754) (lf 6272586616372495335436) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506557))) (node (node (node (lf 110510650499205) (lf 1035913683047514136) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577741) (lf 1116987273641672748) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 118757994176600) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988130267224) (lf 855785094336987158) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940553) (lf 1035944469373550616) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 126457528238156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426767385) (lf 138003205652568) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244315) (lf 118757994070104) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 9150503880653881835548) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 8486529204579442917448) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 855785093397463048) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 909831590682116158) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 1035944469373550632) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 137997836943368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301)) (lf 9329000472)))) (node (node (node (node (lf 1204357) (lf 12214255623) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7527091331768779194412) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 137999447916564) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753327751344) (lf 828744804740546580) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 80999653353768227677749252) (lf 1035922479140667416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 100061598449718) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 1130525563401519142) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986864191) (lf 7010528444612839030810) (lf 7986864191) (lf 7986864191))) (node (node (lf 7748434236364146507923) (lf 85767947091996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 136354743648356) (lf 4362575901) (lf 4362575901)) (node (lf 761947) (lf 828744803935240200) (lf 761947) (lf 761947)) (node (lf 3309867) (lf 855774096133701668) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084564) (lf 12214255656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172896167501956) (lf 1117004865827848268) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 8191327221019652587528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457383) (lf 999903577860980798) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 1138778) (lf 2483134469) (lf 2483134469)) (node (lf 10920688686960707141640) (lf 900814488306450476) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6375989323) (lf 1130517865746268182) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 6494019607249497178132) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 14362001432) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 8412670160794827784246) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577667287) (lf 1130522265537675312) (lf 16577667287) (lf 16577667287)) (node (lf 3178761) (lf 792724804620124198) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 7822239228152575868956) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047702576) (lf 116554273030208) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778331) (lf 87970057879560) (lf 778331) (lf 778331)) (node (lf 3522881) (lf 999900283486847014) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 15301640232) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 1026938369899003990) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 7674512144379207122956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 1071971067906293840) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 136348770959466) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 9150503889449974857772) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 1130534358689366042) (lf 5436448841) (lf 5436448841)) (node (lf 7986798679) (lf 855771900197453846) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1026930672914726936) (lf 1140957193) (lf 1140957193)) (node (lf 101167016476820) (lf 868416) (lf 101167016476820) (lf 101167016476820)) (node (lf 5973401625) (lf 1130534361105285182) (lf 5973401625) (lf 5973401625)) (node (lf 3293455) (lf 118759605141592) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 1026906483658850332) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 918844282260521032) (lf 15235375299) (lf 15235375299)) (node (lf 193520355475544) (lf 8191102041038283653128) (lf 193520355475544) (lf 193520355475544)) (node (lf 3342673) (lf 101166479114282) (lf 3342673) (lf 3342673))) (node (node (lf 3422904355) (lf 1035937872303685672) (lf 3422904355) (lf 3422904355)) (node (lf 14564270217) (lf 137999447818248) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 8191048000041778364428) (lf 1941613) (lf 1941613)) (lf 3408255))) (node (node (node (lf 13422895236) (lf 4295295000) (lf 13422895236) (lf 13422895236)) (node (lf 1062946280693907596) (lf 1035922479409578028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 138004682506350) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477912) (lf 7453367393773962166294) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 7674638256168252833928) (lf 1026938369496236056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 14227816532) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 138004682096744) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 86871821664394) (lf 9150539909450900865052) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 9150620998433449492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 101164197412872) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 11611185315) (lf 1026938369496236072) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1130485979237498892) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 7969759128750899150860) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10470121500)))) (node (node (node (node (lf 1335435) (lf 918834388870463542) (lf 1335435) (lf 1335435)) (node (lf 126456052433063) (lf 819749697295401004) (lf 126456052433063) (lf 126456052433063)) (node (lf 130306155323533) (lf 1130507970007253012) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 101165808386068) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 100059853537304) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 7822320307239519846454) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217428) (lf 1130507971483648042) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 210014640652350) (lf 101165405372442) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10182728842672787832836) (lf 1116978477548240924) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362592303) (lf 918844280247222336) (lf 4362592303) (lf 4362592303)) (node (lf 761941) (lf 720660611901636616) (lf 761941) (lf 761941)) (node (lf 3178801) (lf 1071946878650482724) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 954863182198259752) (lf 1302559) (lf 1302559)) (node (lf 15503843529) (lf 1026937269984641108) (lf 15503843529) (lf 15503843529)) (node (lf 131407143526567) (lf 1071931485487693832) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 8191291225207982391364) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9463472261) (lf 868363) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 94565114052652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712335) (lf 137999447965722) (lf 1712335) (lf 1712335)) (node (lf 1126035161941164210) (lf 101165002719252) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187979) (lf 868376) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1026920777310224438) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 138001461477438) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 91270203375654) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 109961632350236) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1597507) (lf 1117009263874179136) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 6493992579054663139336) (lf 6376087639) (lf 6376087639)) (node (lf 3260741) (lf 8191210143922015158310) (lf 3260741) (lf 3260741))) (node (node (lf 14966841503) (lf 109955995140136) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 136347495776346) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 8781316788803793485836) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 10469212184) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 8486457131592242069548) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432137) (lf 138000521756720) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 1071944682311630870) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 963882476215304216) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 13422510152) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 1130517869235929162) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 936853186835775550) (lf 3227927) (lf 3227927))) (node (node (lf 1261056275853246472) (lf 8486403079600620503068) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55531042054213) (lf 8486457146985404858440) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7674611221371986198536) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 999892582744703018) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 112156226453544) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013001) (lf 1130500272620437512) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693645) (lf 101165808320524) (lf 7315693645) (lf 7315693645)) (lf 3539327))) (node (node (node (lf 106507) (lf 125351036780568) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1130507971080994852) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200232120) (lf 936831192845123606) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1812127763) (lf 7114276888) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 136353669906516) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354006221012) (lf 6272523563778688778248) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195173) (lf 8781397866791225835556) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020038606860) (lf 1116978477548650524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377215173) (lf 8486457149184428113996) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304034852) (lf 8191210127429340741640) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473761) (lf 114361558171728) (lf 3473761) (lf 3473761))) (node (node (lf 15369347237) (lf 125351037190184) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 1130493675819008012) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960209) (lf 7969786150348663422988) (lf 16040960209) (lf 16040960209)) (lf 94567328481320))))))
set_option maxRecDepth 524288 in
private def p34330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44725ffcc7b17fe300a8a3d01d19411aa602c82850d51451680e8c6aa287022c14e824f039e424a8a0c7b10e0944fe6178c1b17ba44f60a98138a277037406c8bcea273088c1148bd898f7098412b8c7aa187430c3468017007e010c02090a521722ff40cc8c59182e30fc0bd82610446241a35dc7b10d7544de80e8be6a2370164114911aa26b433462d91338362429c06181caa2631724648512f81c601c2896c43922574074648512980ae02f48708140a24f038405e512581e6072a891c0cf0661448606e8bd6a23f06c40e5511d8d161a243074bff84a62ffa88dc02f00c944663e186c4a0ef41dc15a511785ba41f27eac6290d0e3f543d651158d421f4e3438fd50fa5444e7e48784a22303a4887c049015144363e18710a2170f5403950dfa1be1c12884c05921ed40562259014a20f32445f390f701ba406a882c6cf0f821b0a881c087007e02a2880c07321ff1a3487ec03f0082066a848c43d212143ee36980bca1f3073c12750f783aa0832848c087212143d631b862b06160ca2879c023049d43c614e824ea1df431c62f50ed887243ae80e8cb0a1d3407462650e780ca000c09c50d1808201c2866c2a1219a076c868909b0362318a872d0e101791c9639280bca1c71ec436f50e18dbe437e3d886d28e4b1b5480681388d5f1abc39250dd9fc6184a86dd0db18a606a461350db8342069461c50d98b9230d286bc08101063112839c087031a41ca86ac7c10db541d603280bd20ea1ada869c2a121a30bd410c50cf8f4a1bc2866c63706520bd416950cb932617cc4c850c983c6093a862c3cd072142f617a8328a12f0a7419646a9817a1b4c354870521891a9635290bd19791a9635290970d160aa413a829d214e31da849c28100b202f436986a906521c1416e820a8d4b424c35250c5a0fa42fe16e8328a1370a841964701a1361c02663c2a106151a9619482dd217e425c1368cbd218a2fc406e805518ee09ac655827f20c60cb40e182a1031a326c612822920fa00bc38086a50d6e0194663815305ee30f2863c1852155431685f80492187418c03850c18f821c0285fd097217242f68578c76a1771f0c37650b98d1609dc13d808b053a42d2831c0c120c542de13d90b583ba093a859c4470a9142c605e86ed0f861b42857c1b1215b0a5c1965097a12e331a855c08902e542a635286b700c9429e0d8832ca14b06dc19550a3820a0522850c6e10f4a1c1a84fc13900ca427636d909b8f821ada84bd09b212e4204655868d065a030406381b703620af465e825304ae321c60882d10092065c054509b86520bd464d82f7187a425c8408cab01860a5c65e825304ae321c60882d1009230940388bf102a608a443a50998f861b6284bd093065a261c06182a1052e326c65e822904462fc46439095808601c2849c1b118ed42060459080a123104c1fc5005811a4012847c6af0e114236284906ea11700fc03850898fae421e3e4879ea10b0bdc0a450838e1202f435786d6a1030a74125507f85ee0ca21eec3dd00ed41ee044907aa0fb0754105507b821a05da83cc2b320ef02f438f90758f821b3a839c047015141c621b906fa03a3392836c0c101860cc2835c1db043141a61888678a0cf0a84832c1db0435418e061832ca0c301141ed432b811205da194c32b019a0ca282fc0cf065941761bc905b8a56127282cc4f50cf5415e0f281e70c7d415624287610cda1ace35987bca0a7148c2ab46b58f661ad43e990518c921a82819c2c105a91566343855920661f1a826c65f2099413e32f86a3209b0c4433d504b8f021acc39a8338a0931f4c35a87790aad411e3518676a08b077c01450438e5e1ad43e9903ea08307740248204a07711bc27a903aa07f1954350503d88de14b481dc12d093d40e639787278faa1c9a81bc555206b1d6c819c7c90ef540c6320866c8ebb1ee43ae502f82be1b9e35986e68edb1f543b646b181e20af2176c6b10e520bb23b2c7d50ec940b631f8023004a15ba123c29d048d40ae14d82488efb1edc3dc877ca053160c349849ca04f195418e82eaa04b005c012838ea047131425e8116a04303b4038501f869e0fd280ec08d088a0d3c1fd4b7d93ba2e0c2dc8b7ca0370ad438087c10e3d4066801867ca02f112c0de9015898a1512809c0c5019e0712808c3ab0cc20ea2807c0eb00e540363d286e0a017032c01450098d0e1e243dc87ca83bf077c0f0863ea00f11141d45005888e0fea801c65d0a85400633b865b0cba0ec27ffc0f307be01ca7fec44f01a53fee08584789ff318b431c84c89fef11047fac1b30a893fce32d867c9fe314dc2ac4fef81d606bc0e24fed81d601c20e6c0eb07ba01ca0e3c1cd0182071a7f5c0cd03913fa6076807487eb023422283f49fcf2f9c2848bec9fcb06cc0e24547887e0f341a383aa8a87151c06785429fc706cc22085489fc310fc1ea83aa87b703bc1ed80729fbf10fc1ea83a89fbb1a1c19b87c70f921cc27edc20303f600a27ecc64f09da19b27ebc52f0d293f563ea87c49fa7190433585791fa31ed43c3c7c90f0d1c76343871d0f561f327e7c63d02520b527dfc5a51f7d3f3634f8fcb8f663f263ea87d29f8f190432684db0cd93f1632085bd09d219ba7e1c6410c9e19b27e0c47108e600a27dfc1e3053608827dec5170a6a11b42864239841208e2334c6410cd1) (ReplayFast.packedGroup 6 0x25c12d82d118b105ce8d491d7239606dc0cf805502e6000c87a8139051243920b9d1a923ae472c0db819f019a031c02a817302ea008c07c81390dc21e9436a80bd05120a2c10d85a519ad46a60d6805b2242035c8d48c5e82e706b402d8173239e06dc0b991e923ce067c02a91d3017947a6144827f195905ce8f381ad036e067c02a81732352474c05e828918cd474e8eb91cb033e015436987b10dbe474a8eccbfd2196305a8d4c1610cda06b406f8c6d17fa42448ec8c6a82e705e40d691a904a205ca8d4c0d723ae472c0db819f019e015404b91a90d8e1b141d987b10f861b7c368813f017a129c144828b19ae16941d751e7835a06e463951e5819e033421c91d519e9478e2e48ce0a3af437c0d691d718b54786016802f1802432c60c51df80aa00cc1df8066a0e310ec8ea9070a3bb0a4465551d98b92181c63b51d7a3ae47628edd01d1999476616e81ad019e03340638219004e0fec63551d7a36a058433681ad23ae172462e51d7835a033c0668c7723ab16942fe51cfa242317a87cc0cd018e41f410590f918b9427e02a90e70eee1c24105800d000a427a86fc1ad0372437c63950e780aa1afc37190e6a38b10ec83850df8a6e4712108d0df042147168e791c520f606dc31b862b040e0c3c4d151d38a7204fa8e7c22d239d47461338ca8a39f06b463a51c5a38a472a8e6c22d19a9472e0d6907b185147268dd8bf6a38f10dc80e8c34a38b06b40db82e318cd470e65682e31861470687186eea37f1b5c11e87178eee1c5a85ac08b216946f614c85fc84cf0774133473d8f621cf28ddc08704d2092a8dcd105017946de36880bc8db30a64306411f8db2047a8dac08b233146ce8d1833ca35f039c15e42678116099c126518982a630a2869c1db21a531c68c48c70a353015406b91a8a35b035c62f8c59221e2ff28d4c09700ce469e35d86c6a30b03fc09c4c4981e231228bac1b7215931260d6832b004641ec04486370c5642bc8c2830e8d67020c11e466da2d2305433691a90d66312483d80890c6e18ac34581ad218e45d4187919904ee03c48c2c29501a61edc10d4c138c8246123dbc5f90d121a2c8d6417381121a3414a82bd0182039c0b9832b020e0672336cc15234e305404491690c6e46bc35982050cda31240d6817303060b541888b1c8d6741ec31b862b0046076c852830e8cdb31244dd8c150c9241ec04486330d1606b40b981830b061acc39987b90f6e19b2359c6b3146519b632486410cda22fc0ac815718251ace1ac8641117e018c8d88b4916520dfc59e84e708d6146433686b3090546c618a82ad067946be044868d002e0134024817502ee06b40ce51ad887e18328d5c295057946a660a91a7811218dc62481ad02e6060c16c51a58d1609ec13c919b8526093a864c7a50e29312660a907b22d218dc3158c4906120c2c0db909a989330548b489bb117e41ec624907b011218dc315868b18be30a40a98c17220e432c083830f02ee0a5406090c9057a0b4413c4c49845e30a462c815305a2305a60acc3f233630546248bd5234301047f646cd8eae1cb43664c4998923152365c7170eee1b2a8c3c0e704da0af2624d19b182a26ec11991871891443e04380e704da443a8ced0af188d466e624919d188204648d08bd52336010c8978fed2186252a8d0d1691376468445f51a3a2f61cca8d0c153184e30fc0d782fb188608a4623919f81e2072a8cec1190c6e07bc16c519b8d1a066c87f912ea333078c14d824ea32f1c5c00987770d59465614a8218a32719ac8c8c6870f6a1f243e3518f80860b628c6c017007e462e0ce8174a31330a40ab8bd6a30f0b446205171818243428b4d17122d22b5a82ac64108d6139c28c90548d671acc3b05183852a41aa8bfc77d0aad45c68b8917f05a20ca48c1517f8c6e0b641949177183e45fc45f51858c9219aa8c1c63705b226ec6258c7f0112041c0ba832b025203040388be3046633528c0c7d70edf1f243b7517fa2fe054c0218be2a2e318dc8b88cbea2ff054c6338fed17c545f68718712a2f71ee43db51798dae02f28bbcc4b20f630ca8bad0af217145ce3b487830fb91d6e3e4875aa2e30b548838c48a2df03b4868516d849e327a8b5c69b18a545a618e8a8c8e43090c38987110f621f0c382872122cf41f418e82b6a2cb194c29c86a0a2c302248b05163836e0cc28b0c24d0496008c066832aa2bf0efc0198068a2bb06b4863507b836a41ea865c089219543d6044802d005e301c60f90cb820e06240ba507381ca41ca36cc6d90f861ae2849c6330c5643d435290cd212616a4865515b988a17246265093a19a424c646822b19893f9e7f38bd4a1eb0a9487a832ca2b31a243458fe30c2d43d61529093019e06ec2fe85a521e9455e22180d2a2ab113c2a45153886e44aa8a8c2a5229f06dc196514d845e31e28a4d0a7187d441e08390a4a127424c89a50c3982e30fc0bd8bfca127424c63d82a5214e0aa4861508583764212849d081220e429486b8c7b054a429c890914918ba424c1148bd6a1270a94140805903aa424c21785fd0b1a406c87b510798f60a94853912122920a041038059210218dc31a801d004a453406781bb0bfa0fec2c681b721ae045c168913918ba26344c9907707d2441a8a6cc7b22970a94196514998f60a940cf832ca23b03ac0e14c7b8552)) (q (ReplayFast.packedGroup 6 0x5cc02e91b521ae067c06780cd00aa0b840d781b10366482486c920723ca02f436887c30dda1c443a5920b203a0b9c846914501fe059a8a2c1d70d2f1a6c67041d78a3a1724284850b23b2090412183ef179a1a5c18c81d6a11b30e42848c3485cf423467a42e180ba033c0669145037e436417391d505c1436686c82890516475466b50d9a36a327c8ea91dc85cf0b9c8a281bd02e601748da90d7033e033c0668055017a1b443e186ed0e2240748ea91f902ce003407f824321b230f2173c2e724160b861708c7685cf45140df805d236a482c17391dd24050b9e8a2920b02f205cc02e91b521ae067c06080c700aa02f436887c30dda1c443a591f9203a31dc1738c6b23b217241f7824107fa025412880af17f9451663985092289479606780cd23aa47148f290e4a417017406780cd23a94826669901d0a123332903d1470a12329a902c5c91999480e64f828b19ad318e85e8c62a403126427e51ffa39232aa8fed18305a20c228fdc4990a0947e602e91b518b9076606080cd0579075e0ec81d70bc63f528fbc05d236a05cc8fac66d23e7456c62b43f38b920fca8eec28923b947c616e8218a3df06bc6354cc3a17a330a8f6c6bb0ea947ae18c8fd4a3b30a24007801102da0fac12151c78d3632e2170c43905c210ec8e351c98d36329a8e3c1b321c92f2e36780bc866b47a41418c9e80bb01740d78c5b00ba06bc5e5833518e5452680e843119c10cd602e81af02e60cd461f50dfa1ae31140ea9082868b10dc8744335a292437c06780cd066a17f42c6805d035e067c02a8081068a461484184372289461606e80df18be181c6364345819a031c0e781d50689452602e81af23d544ae21b91daa1bf01740d781bb21be0a3463350df80ba06bc62d433580ba06ec19a899d933a0a3c1488c8e933b326c1468cd6866b01740d78c77133a2f2c86f8c97066a43e621c90e4866b0cd465381d502e6314c040819f00aa02f436887c30e22090c2e490e5a03a338219ac17318a602040cf80cf019a031c02a824f004e073c0ee83fb1906338411280310872420c05e858d0d9e1f0435b8334a1bf01740d781bb0d36319a172c2e505be3f52615c5c9161d267602e81af179605cc06680dd01ae037c61f8c7318ee317c5fe8c6d2376424462e86d798d617242848b0e80bb2f2c02e8173033e03340638055184e30b461c8081133a471c36b8c2f049e0774615822521be30f414790e52106037406b91c9186143962c78c3aa1bf01740b98c27179630e406380cf019a1b5c617824f185a07746158225238e2674040819f00aa17f42c6912b21060a348725083a106083236bc05d179630e48e38c2d133a05cc6138081033e033c0668055050e43e461e85fd0b1a437c10687090eee1b5c05e912b81ba037c6188607186d43e602e8bcb1872033434d90e59866429c61450df845a30ea5e5c05d037a06cc614499d819a031c0e781d5049e30ba356c19f21f10b8621c914480bb44ac170805d05c604cc31b862b06360c3c4cb822d18ea06cc8f7853715a10176895805d239a05cc02e8c4b019a0b9c8f682e10d591ebe2e48c9e8d5b40746668509138d017606682e723da44ac0b990a7187e47ac02e4345849e3172170c173019a476417382e12292312a173c1b3037e319a170d1d922560334170822d19aa429c63a42e1819a04cc8ec91ed2256033c063868d0c6e18ac345805d061e26741708281050e0a3c8e18c9f19ae093c8dd8027180e181c1fd8ccf08523334200850913bd0b8687280ff0102067c067805505c2333c06f8433017a1b3c36886d30f821f0c3d886b70d4e1bb43a58705041a163480e8ccd0a1205a40bc82e7067e001c19ac3ab076601a2173c0c1018e015400983ed005600b41fe80ab180d0b864ce82e705c2439407f8055068a08343848777203a333421b850906690d1606780cd0b1a17f466b858f19a90d0e09684a2866b2f2c040819f00aa1b5c35686f3017a05a406e8179062e437c19a80130e620d0c1a287c90f5e18a24ced0e501fe067c02a899d041643e638487770dc614e40a0499d819e0334063868d0d160a04143828f195a327c66b824f2376009c603860707f6333c2148ccd0802267202ed12b019a1a3434590a706520b7480e8c6b0a1201741408287051e317c62e8c7723762ff43038c6d085210044ef405d80aa03fc80e8c6b0a1210dc0408133033e033c02d90f90e121ddc36b86ad0dc61bcc05e9185028205a489080df00ba31c4253817918da46b41e981d107520cfc00951ed99a6429c63951d9a25604cc0b986370c560c6c171830f23b2479c8f6899723df08b467951ed85c60a340d980ff033e01542a184a702821b843d2870721f247ae1168c74a3cf314c0d98c3ea3b30b8c8e7c537150d44ae0998173019a18dc3158c4318b6429c0d9830f191e325c8e7912b23a5475e18e8a84a3a70c7454351cf98b606cc64b817318862b44895c5092255472e11491a9845a32ea8c4c055044a00c4032516d8d761c8a86fc0c1018e00ac0168033180e437c66450e5819a031c0e781d522d9437e20d80aaa0e332ac1338c8682e706b486f8c5b035a033c06691b523ce305c8388172982f020c62e4173a36a06b462e81ad036e41ec0cf80c700aa46a40b9918918c6319c8ec8c17051200b408380bd02ea1b3c0bc87c10d86) (ReplayFast.packedGroup 6 0x15405e86cf0f821d4422c9211045a08946718c850802461c607521180aa02f436787c10d6e01a40029082a3a3068c0408055001e47446449211051202f290ac08b0496484e15d80d2a4230274040805d0da21f0c376816918b605e48fec0f10389474600881a30102015414680bd21061b4411682250f86338c64286ed0e2247648e851f7813a020402a842f23fa334c0d2901d089a33344ce8721017a1b443e186ed0e9647dc903c3f307da327c20081d7180d473602a8007239a01a28fec42f013a020402a81a3089a267405e86d10f861d2c80e91fd240e483434bc3f30d2d483634d8ce1194e0fb40eb84011819481e02a809d089a10bc04081a3133a02f436887c30dda47da8fec6d10f861c4437681a3010241bc2c891d923f9481664b869b193547f636887c30e961bb40d1842f018a032c04e808120de0fb41fe83ff080205ac66e8c1102f2012c05551f98da21f0c37681a3013a02048fbc00f02d9479606281caa32f02f4870813a813b027402e91970a91472e344868b0c2546ee6678fe318cd46b60739090a33302341fd5197813a113c22091858d121a2c30650d985c617245465091852a034a838cc0b03ae328a7eac2a323a933ce02e842f0a9133a602a858d2396420a0b2c1a3010205920b1c0550bfa181c2c6816319d11e7e3cf87c90fae1a7266dc441089e33aa661c05d0a91325602e8055202a112c616854d01fe129c25a813b02ae3252641c055238632dc6188157027d2f36225854896330a4404081a300ba322480a844b185e153407f82e30b27129c89445918da61ec43828cab0116466464d831b133a017402a9071052608940e8824f0416008c16e82e3029230f2285c2e3213d141e141828d19150b7e344868b053e0b8430b416581fe0b8c894409da03a027429b8cf500ba33840b280d501ba035c06f8cb9181a339c04381d7194e172416f829507cb10fc06942df99ea325c16f858f19e50b7e319862b0b522c620ebc2932375059604e853719ea33840b28cd303ae329c2e482df1986325a16fc53704c632e411489ba84c7017485641d780ba425a0b2c09d0a6e33d421c808100aa068c14880bd0da21f0c37687110e9605948da8ca70b92075c121800d02cd059604e853719ea10e404081a300aa0a4405e86d10f861c4464b8165194e17240ea824282cb14dc64b809d19ea10e404081a300aa0a4405e85070a16059465c822901160a4405e86d30f621c1436787c10e3e2f3415b90770666094412681cf03ba420c1058c830b26164416f82631fa9059604586d10f861a9c36787c10d8614dc0408055052646ec125824f181a09440e7802d05ca025c1f2816500252b960468ae499af0d24073842c95cb10f407a80d28e431a9466b46a98ae20812172c02d0135095611486a8813b407429b808100aa338404e825504fa0a6415182a5053e32e464b8cd3194e03740ea822903460b941f4872085cb015405e90830d9e16343e085470d6e336c8af8cf284ab0274221853700ba181c65c8cf3046a31cc079880701a5027629b8ce10a0e142c5e6808100aa339c06f8431013a09f414c82a3054a0a7c65c8c9719a6329c11481d5034602f436886d30f861ec4388870520ee090c83e825904aa172c172409d8a6e3384673843100ba113404e8ca72122068c57250918bfa163429b8ce10862037c040805523aa325c679828703aa058e1169082813b14dc67380df0102017402a868b01164664125824f192e09440ee80d319060aec1128cb904f60a0483b809d02c6242a676c0dd01ae301205ac0b5017931a63e0875108b130de344868b0c2d0b86345808b0496093c06981dd05c12b961968cd28daf094c84942e181d209ea0b9c08b053e093c013844907f502d636986bb00d101760b982e101ba035c06f805d188e2fe462790910c0e47da02ec05d019e033405a81b3203a1b5c8ea8ae5186e33846158cf4986f2b9436b901d016a06c45878c370d36481261bc6d7186e318e29c8b00986f067c0b9805d236a435c36b80b5035e033406782e101be475490586ef0f621b7c61e80ff19d606cc02a862b0c6a129c264813b07a6018456f4ae5819a033c02e91d5016a06cc0d891b522891b5e067901d016a06cc0d8805d019a48248ea82e70d2e02d40d980cd019e017417080d701be475417391b5240e06bc36b85090b922b946768157117d2b9617080df0366339c06b8c0d019e03041e98ae508ca106c66d83bf19e52fde34b8ce48daf42345fb9091186d02d602e8c6305c2035c5fe80df18da4244635805d236a317486c8c770b9202d41a08b0f18d20f9420d8af0816b0b8406b8bfd01be31b48488c6b00ba46d462e90d918ee172406e8c5f016a05cc86b868d0c6e18ac36b8c73037a30a407f9185235a31648fe8196a30b015401881d3232e090a86cd18505c3017406780cd05c240748ea91f685c305cc02e91b521ae067c06780cd00aa0b848fc81af036206cc86c91e5017a1b443e186ed0e221d2c8ea901d228a484c905d211187947e690582e123f22c3c2fa8c76a3f347e490580cd019e017490681bf21b206f41708173236a435c0cf8055017a1b443e186ed0e221d2c63b901d2427483c908c0ff02d9483e6198c3523b20fca906d20b00ba0b848da8c63228a31dc6338b0f240740748f1c69b23c545168ff8c9e85c3))) (q (q (ReplayFast.packedGroup 6 0x171a2e5c09d00ba18dc31585cb1632027438f8c97179308a44da4b1982061c7c8a98229013a26d2500c25714591c7e081842f1faa058c6568103013a017431b862b21d610dc65c85cba02a0c3c2c843f399ea3f8c63b43f18206471442a8cf319cd0ace8768cbc8207027408182b3226a26d2170c05d22950ace081885502c60274040805d00aa320c15991b5066a02f436887c30dda1c443a582e10e3e28046678721203a33342e585c907e60fc4007801107fa05a411f817904a2095c60380e9015d280619a8c83010220dc0b6816b2396003407e80ff02f208f4128825704a64074500920f0d3640546154a01984a3044643804d21f11c7e17088551906020402a810302c60acc8da8335017a1b4c3d886df013a01746558c9f241a1c7c2a692068e3f32ac04e8ca5240d16468e98ad085c30acc0b18c3708863f52159c8551906040c04080551792267405e86d10da61f0c3d886ed0e0a0acc04e899d161e4074170913119350b8642a8c83010202740b680f900ba0154114907d21ee0b7466e814924150ace42a8c83010201545e4899d017a1b443e1874b0d9e1f0435b810302c6027402e82b3199e16446478c9f203a0b841148ccd01861c7c2a38cc900660d0403483ed07660ff4232471f8116163465d42b390aa320c04080551792267405e86d30f621b7c1598c9b192a47e2159c8551906020402a8bc9133a040c0b1809d0452472c38f808b14020acc068858d163233762f98b0e9633040c114808100aa02f436787c10d6e41bc8fe854700d233741d983bd075e485c678471f979202746558b19240d0ace04580bd0d9e1f0438f821121060b740e791d3049a09441594a018116280408150f981d202a265dd08318f3073c126825120ed28061278a0104952f2642a8c830206058c0408055179247a405e86cf0f821adc65d8c79191e08a40ea8ce90a8e33248af8cd498f3020402a80bd0da21f0c38886ed0206027441b816d02d600340bc823d04a2095c1298c7920f3015405e86d30f621c1436787c10e3e08a48b34cbb90aa320c040805502c62f248f480bd0da61ec438286cf0f821c7c081809d1926333c114907d05ba474c15b4bc9979211340b1805d238e449462e4c83834646ec3d74c799802444463c4bc9820621546498ca3199e0a34045829f049e092c0d18a01839e094483c410390aa058c04e805d1966040c5e48cbd219a322c875843f190632742e491a91401320e14e82e09793040c42a81631966020402e805508860a9465d82e1066217f464e82dd0b1a47546458cc3045a0a1c65c81a50421040e0b1810310aa32cc87c84411985040e0b188551966110c7ea885502c632cc2218cad03462f2404e808100ba01542838c8b017a1b4436987c30f621bb4388874b0dbe43ac16f8c83193a040c65c521985c62a1a89ac2292269485e25384b902ca30f28fec08100aa02f436887c30e961bb404e802b000e000c002802d07da05a483c8c1107fa05e412880b0a3f31a6c64b50798102015405e86d30f621c1404e822920f2082c16e91d2990701742a684c5094e12d464151c780ba0b7a87cccad238e32f242ac451186e058e0b1829500ba0cb442a8163052a46d404e805d241a47548fe90f923f147f6667872101ea2b948fe80d2a41b112c22692050b22481e34d8c2aa40b113421f8ceaa3ef10fc65150f9906e1a6c06980f519d5215687c885502c647dc7ea91f8a3fb172c66651f9a36a027402e8549185532962538055098a12d46178ca501fe055c09d4c2b994e33d480e8c2b19c147de0b191b5013a47e48fb8c9f0e4240746158ccca3f321547ea8162a3ef21540b18295013a01748f580f1106e034a8f5c69b18ed478e200884ca3a314e45d850f982c6017414a832c90ab113422891848f5f068c0d28cd282c7017485681628d3310bc2a48c0e8423084405e4697850e41f22e3d1bb19a5058e34b8163199e03d404e805d0b8e181c390901d199a172c06982931856327a2e5c08b0f5e21522e3c69702c6164621f8cce82c71a5c02e8163085e15242c891c521f233d22c8d01d0c0e339c21b8cde82c747440d186970102171c0b192050346020434b85c702c6267404e901d0b22172c8f18b0e8b97017434d8ce7194e03d48e645918346020402a80bd0da21f0c3a587110dda0274675859120de03d40ea91d907da20dc0b5823d07fa02540bc8251015e30420b1c05d0532181c90a8c9319460a340ea81628b8f1a5c226843f19ce1a6c675410383aa4764587816b02da08f4080c3ed0b8e172c34c8529020604048f551d180ba2f32668c7c30e951a5e34b805d19a215228e6c08b0526034a8a4c08d07f133462258697813a020402a91f7181e1a5c6698c8f034a40746669149133a1c8405e86cf0da21b4c3e087c30f621adc3a586df240e0cfc0078011239a0ecc1e183a907563344253858d0972420c61980630275452602e82990bfa48542c68cd5193e0f141438c84981f10cc8a44697a3ee303c4ce80810346015405e901d0da21f0c3a586ed0346027404091f923a205ac0bc869700ba47f463b51d1a03a1b443e1874b013a02049068590981f027402e82990bfa40742c6921523a2303c64b8c99078a2b7c1d08c62981f068c04e808100ba015414680bd0da21f0c3a58c85078a338c1f68401181e20dc07380d2990b) (ReplayFast.packedGroup 6 0x54c04183f30bea02f21f9c0550d9e1b4c3e087b10d6e1b7c033813b02720ecc25382dd0b950d1616f8163236a31a4044805d02ee041c07c802500460acc1fc907b00be19b41fd91dd00aa02141a283f301790d1602f866d236a171c02a805b0d9e1b4c3e087b10d6e1b7c1a285c9183644fc017815305ba019c09d83b3094e172e10c80d107510d1636787c10d6e0154612802f02a6019411a8cf682c70b7c159805f0d121a2c4ce85cb20f60d140d3816321ba30a21a2c2b305be26742e5808900ba05dc08383f920f60d1434c90ea868b0b7c4ce82b30b962c641a283f3886e10e421883f319d50d168b08251010a022402e8177020e03e4855817907f241ec02a80bd0d9e1b4c3e087b10d861adc36f871f068a47846168c19012e054c600806504d645321a2c08506891c7e02a8c31183a1c7c6454b19811201740bb810701f241ec6418c748b97017c02e8c5718d2311c6268c43010a10e42e58855834e058c80a8c268b9708a406e808b00be015405e86d30f621c142e58c2705c631e410545cb80be017480a916a8b8f2c6461e43fb996232742e48cbc868b0944114805520ed0b7e2268fd5089a0fec226805d0a920acc22682df011241ec02e90ab07f205dc0838c51053e141c02a8345191632248f08c2d1832325c041815322a602f464c86cf046a42a21a2c2b3089a0b7c044907b00ba42ac1fc8177020e314414f80f9004a141c1a2822910aa308c2e38c350b963082611c62b0d121a2c31a83ab076213241e986168b8f075404180550b1a33a487b84370e1230e4611877705c6054c8734345856632c48e18c310b8e02148948345094e0ec2628c05d0ea31a2434580d30c2e1a343a848559836172c6174345993a171c0ea8ce885bf141c02f805d188e313462180dd04520b7c2a684c5096a309c62881a705c6055c84f42df80be017416f8c45010a311c06e816318a60d1483c475181e603a40ce4699992230d461082290b970b8c0a9909e87f7017c02e854902c50fe602e80dd21de33b21f8c08900ba05dc083907b193a306c61783f119110cd68f4833519390fc60a9911a8567017c33685cb07e21c8415985c923b50ace1f882b30526327a1f8c5cb00ba1a3434583f10d3246d414a875110aa31a4228808d07f20fec66b90908d3340742e5899d07e2017c336805d00aa3204044907b02ee1d4407c810705261a642a684a718ea32142e48c91186a30840ea82e302a604f437087a50e0e084c2c78ce2990b41ec6508c2f034e320a63ac055187a32ac64d81a705c631d437087a50e0e41f41168cf68d330a4c02f81630d323214641c08900ba05dc08380f920f6017c3368055010a10e42e48c89183630bc0a982e302721b843d286d5017a035c62e90c718051a6602f8163011201740bb810701f241ec02a8cab19ea31d404191c50dc21e9436a86990179320602f805d18ae2f348b5469981ae1a623a8c68d0ea131a602f91f487e3017c3368c6907e246d490291f70b92407421f8cde90ab017c336805d189e315c572915a87e3017c6348c8102c6034406585cb00ba2674641907b02ee008c07c8107049e40741f8843f10a9320e21f8c4e99030344065805f0cda01742208cdb088e313c66f81770b92008c1278ca298d3032c2e5805f00ba112c0b18c81236a4774634907b02ee041c8da91dd00be058c06f842f0cda01548ff8083017a1b3c3e086b72406320a642c69b21c9320e06f8055187a309467b802f02a60f140334c8180be112c0b185cb133a037c06880cb00ba31a483d8177004603e4083824f203a0fc6217805f0cda01541f88083017a1b4c3d886df18ea17246488c350e3e308263ac055187a309438f8c9a87e310bc06880cb00aa016c1f88c89185e021417180bd21c244fa634c0df085e0344065805f0cda015462b901d22b6313413381d7049602146208bf904a202f40188401220a026a607c1a7187a30d458cc5c9185d1c7e171913c8d3331dc8638c108b97017c02e868d05321c7c303829900be0174346844d1632113402e8fd50d320a6422685fd0b1a172c303885500be017402a86370c562f3490a81630b220c3c83d8c4318aa0a3411690de98171a343458089010e02345fc842923c631325e4c28d1911172e14c805f00ba1a342e5871f989602248558177020e113438f45cb8c0e0a6402f805d0d1a11342e58b19989e1d4604490ab02ee041c38fc71f01a5172e2268fd50c0e017c336868d0d1640742e58089010e313421483e71051172e3038855089a407414c85fd0b1a172c144808300be017402a8bcd01a6058c60780f1017a1b3c3e087511632324467183c519092c66303885500be19b41f38459078a31d242ac05f00ba035c06f8c6d1816431c62745cb8c0e017c02e868d0b9646d46228089215605dc083844d21221c7e07380f103390ace02f805d1896327c04482b28b97172c14c805f00ba11342fe901d0b1a48548a38ca3191232a40428431051a0f145e681631909172e06b80df20e10fc602f805d189a3284159d0f302ed058e0d381ab187241ec6294103817a31a4367409d9942099c640405f813a26d4081809d00be22e2081c09d02c6040c1f885cb0d4a43341598bc92259172e17083f08b8f32c421b8cb887e3040c04e85c7238a0fc458785f507e5171e081842f1faa040c42a85cb2256)) (q (ReplayFast.packedGroup 6 0x313c2c6843102ca099c0eb824f18822fe40e7822705bd05966268607189e10c406680cf0bfa163462a8c4300ba2f540cf82e701b605945fc42e7851a016402e8bd521be089c1598c4085bf036c84140918056024402e8be3018218dc0389171231d0ace021902082cb00fc81040918c6e18ac048816519220b7c1878c3505c63394319862b151a17cc2d48a8a82cb024401580cd018e18cc315816503660acc127802707d60b9c13143eb81224612159c02b02ca06cc31b862b05be0c3c04880c1056646141ea83f10c6e18ac18782b30d1a066462e8c770b92252c8b890c282cb18dc31582df061e024401580cd018e18cc0b2824f004e46142e382e78b523f820b2d1ff02ca0b9a19ac2e123d630aa173ca8d150e172417342df805606f40d78091013b31cc34d82de812300ac0cf80cf019a18dc31585fd0b1a02446488ce323de0c3c61a82e3013a073467081b318d5027604e8227132d073617180ff051a01640ea8a87042614fc1f58708812318dc31583f9061e00ac30380910366073462d81b30182017419a82e321162f4a19ac6070d1a1a2c1f984230096098c1e88fe8839b1a343458429066a0fca048c6370c560fe418786070056033c02e868d0d1618d40e086ab0b223f9c048803f07e6108c1e88347039a13241d446ab8d1a1a2c214816507e51a9600c869980e2098a1fcc02b037a06bc06780cd0bfa03041318c730a12318c1d0807887e72a3454383e715010cd662d82e318510ace02e83f917b900ae015805d066a2f52015c02b00ba0cd45f1402b81020fcc015808b0526092c12881d704ce068c1f2833500ba0acc5f343e581ea0f9219ac02b01160a4c19a824e856701745f8843917b60164159466d81ea172e22080d2866b03b419a45c780ba2fc42a6c69b17d90fce015844d0526485219ac01900e10ace02e8bdb17d22f645e7828d006e100406d816ba372026a015c02b02d62154625416b834606843d79015186500ae86b805d02d60cd412a83f300562f8c63380ed023f0acc0e1402b8c6e18ac187811f0056324461a8ce500b2075407f82e3151a1a6c2f98ce10426112c2a68709094e0fae3bb86e3028100ae31b862b061e047c1fc80ed00560fac2e58b0f0b8e17241718c9a8b970fe4076802b0a9202421f5c6370c560c3c22581658b220246284908d05c6325a015c81710362a1c54683e90a12171c2e483eb01fe326c67a844b03aa1534253816502821b8436f87a50f621aac38a86ef002608f40b3802b012209440bc80a918210fee499831d12790fe602e8bdb17a643645f843f3866a327c6558bcd23910fc601f8074866b18dc315816b061e0174346868b0532181c1f88c15189631345ea8c43184e313c07682e3089a034c043833518150fc60b5844d179a181c14c86370c560c3c346868b068a03b4069808708520fc46669209199e478c60343f1903620dc4208829211a0f9c1718c90868b18dc315830f00ba2f6c5e98be31fce486219ac42907ce207a170c50918e50b7e8f58cf4856743fc0384255a3e630520b5c2b304aa0b840b582de85c30acc80a8c7323d6319a16fc05d17ce2fc42e48b0f202a3f9a080c10102910ace8cf82b282d73fbc87f8fec8203005c7f6405f8e961c44376850900ba2f6c5f18bc703aa4764121805f02da04040b542b3987e0a6402e844d202a0acc5f680ed01a6005402e807117d90ace159850918d50ace303829900ba20dc63180d3097203b45f5855117d1098e02e8bd684ab095480a914480f7011403d425580ba2f740768299089a17f40698015003a01cc1d0814a82c700fc897411f823e0a241438c8e823f2f2464f405f847a00340ea816d1922142464b405d82c60acc80e816300ba0b7c0448177004643c416f805d04c6058c02f866d05c21a941fd8335218e42e4849811f0b92095c604411f811201740bb80f9215605e40b1910720f6098c12a80b318360fc4617802f02a6047a19ac05f0cda31742e48c6a85c30b840b142df82c6017484b816300ba452c63442b380ba426a12ad01d02c6017484d816304aa0acc8ba83f8856703740b1805f233a30fa12ac16300ba095413e832c84ab09540b1805f0cda0acc2fa86a48567095421782b3011201748558163220e098c152875084ab058c16f829d04aa020c0428ca084ab017c336826302c60acc16f829d054a0fec3528055017a1b3c3e086b707e2172412a8c9085bf017419681628567098c02f8c47189a310c159842f086e330c62942b38452017c626808502c6017402a80bd22861b4c6348c450f620a9438291170661098e131816382c6476c02f816322ee312c044805d02ee041c60f815301f2008c15983f90cda021416f8c8f236a327c19a85c90e420a8c1f983450352334c8ac8c66868b01541a280bc87e710bc7ea434580aa1b4c3d886df23e204e216fc08500be058c8bb8c4b011201740bb8107183e054c855817905660fe487a8cad22361ae43e186c505be06a46698c672376431c603840101310b7e1598163195a017c8bb8c4b011201740bb8107183e054c1fc911b0d6e1f0436d86cf0502021407c8055017a04ec2178437094e15346694163a03a017c33682df02c646d4634907b181e0b7c0b191b518d2022402e8177020e03e4012802305660fe483d805f0cda477402a834520de30d46108ca1005e) (q (ReplayFast.packedGroup 6 0x1caa1edc53914c90956396874c839b117c2114177805642bc13140bd80560a5c19680c1018e42bc05e86a52335047e3e086ea817b00ac14b832d018242bc13182bd21161a2c159827880bf01fc06c8261006e025a015c05f0056022402e811f035a05dc00b8fed17ce2f8c04281ad2156060c0bc90c720f601745ef8bd322762f3c5e8828300ae069c01a81cd012e1b143e186d10d5602f45f484371fc62fb20e6c05d04a2095c8b08bdc823f00ac1318255039a1a34038912f0182047a12ac10722e20caa02fc2550056022402f81ad02ee008c624919485cf00941ca42558056022402f81ad02ee008c8cd802b0112017c0d68177002e03c483d86370c560c3c02e825500e22f8a12ac089035a05dc00b90c702c245a483d825485bf01745f0425581e201c402e868d0d162f6c5f38bd317ba0b8c2e483f317e2181c21441cd80820224346918c823f0674855405f8056098c07680890d1a01c484580170082462a015c02b236a017c08f825480bf017c01582e7039a32b402e8be301d646d464f8ccd0d1a1a2c0eb807118fe09d4020803f21fe01141298c1f180e0b7c66441cd80ba2f8c07583da80bf0b9c02f80eb0c6e075c038804105b1017e02f82e70056047c02e86890d162fc486e81cc85bf10ac0bd8403124d017e173802b236a1a2c07882df07d6075c02f80f123550fae02e8bf1039a3f8c8c243dba11603c414a91b50d16075c13c82bc868b06bc06942e785ce31aa19ac1db04090b9e13182e7066a1a343458041007e43fc02290c30856251c4a583e712810cd6077807085cf30dc1738263066a1104076868d0d160f5403a803f008a10ac232433585be4612173cc6718d600ac16f91b506690b7e015811f889a3f5202fd08b04f100ae16f805f0056310c623805d17aa1a2c0eb811f1882311413a822305c3094c4c342df987e017e01586890d16017c66682df05ce437417042e785c206cc8aa42e1991e334c2848cad00ba2f8c0eb8c7f0446047c6568c7f0d16327c13a825313190b7e02f8c66813b010c03a407381d6072a02fc02b00be027403986890d164372039c05f17ee027402f805d05be01cc34d8bed023f03ac04581d7023e01c216fc05d0c6e18ac5f88cf501d614242c8830f047b06bc0e541cd80ba153208fc019007e4694126407380be027403983eb0b8d01ce015809d00e6017c1ed914480e701745ef8c9d00e60fe204ecc6b039a0334063802b00be18dc315809d037a0c3c11e824b023e09ac62d8c5f185231641718223132d08f631b862b061e316c62e8c7721b230a20e6c02b00be02742a486890d16024204ec05f0139047e045868b216e092a048c4410c25017e0e6868b0056017c045829f0496093c0ee827b012203940e780270032141c31586890c6a033c0d781b30bfa163408f823d0c2e3ffc2648fde847b06cc0d7805d17b62fb489c8bd300b2083407f82e30d590736345802b00be022c14f824b049e077413d809101ca059622680d2812300ac048805e823f006402e86890d16047c5ef40918d16022c14f824b049e077413d8019225e098a02fc1a30c6e18ac02f80cd019e17f42c680911922328463581af03660c3c61a81cd19c1024602f80c100561a243458091035e06cc11e8165068908f6015823d07b60d1403982e6847b1a2c13b86370c560c3c02e8bdd193a32246538c2f0a120b8c16f8a1a8123017c060802b0d121a2c048826302cb00fc08fd10b0c2d0246015805f019e03342fe82e1037a1634283808118ba317c62d805903aa024487b821304560b8c61d409183aa1c143d8871302ca08f202fc02b0a0e068c040805d00be2f9c6488ca100b2075463583eb194232c402e8be70d1a1a2c13b8c0904ae0364516823d0e221f0c36880bd0a8233847f18cdf0852289c2298405144a0f4466c405f805602443698fe3023e01cc1ed83eb1fc600ac28381a3010201745ed8fe717da016421b805f0f861b4438180bd0b222b4416e82b120f90f6e015850703460204345827707b60fc412b80d9145a2034519850907d2325c05e81d5237d0f6e02e8fe714022f3a039c0f31fc60174345863517be32e4284883703ae09d463e8a2d04b6301401f80ad20e601cc1ed8fff20ba30746578cb709022bda08fc05d17ba03cc08f46d38122110c2a482e08d9f1b5405e42e18056098c0b1868b04ee317462f82e1145a059612b8bfc812300ac04881650d9e0fac6458c8919261a343458277085230042008257144d1b3e62d8165805602440b2915507f11aae218912687f30b9c1f5c03f1fd90b9e346868b04ee10a417383f107d632cc67382570a1228b21f8c68b04ee3014606850905be28b21f5c401144e2bac12b850919710b9e3458277193a300c6538ca30a12100452882df97fe075e0218fec82cb00ac048850702ca01640d1808118ba075416f86d10f861c4411e825103ad0b7e6368431017a038462f41d7807e038c043868d0d16440c056910107a2108a0b2c02b0d1a1a2c214819922aa1a2c13b8c730a12251c5758a2d012a2ff2048c5070346020402e8bdb17d22f745ef805901c210c40ea80bd0da21f0c3768711047a094412b8253179e2f64043804904c641cc0728bd1015203f40bc8166805700ac0488c4b02ca315c34d91e682cb310c1468059189a02140cf80cf019a031c30385fd18aa) (ReplayFast.packedGroup 6 0x29c0ce4cf59f921a72679c943062e2b32678c55f0af133b623484cd09091e163c8878499d714e4824916499d31e043ee4ce78eba1f62672c6a30cf1338e324905499c3041c0b84cdf86f2129266ec62b0d29336e24e8cd98c72160a66bc34f0755334e2f48694999f32dc24443978bca185a1c6c38d00360e5a666c6a30d29332607480ac9987012c20a8cbd86920e3a65dc6770c5a161265cc63b0b1132de3b087c4996717942c1862d0ced32c629b85170aad318e2ec8c62995f1d6c3c385770c46120a656c5e50d2932ae0ff82d8995307fc2c24ca7854617f2652c6650611328e1bf8ca188de128264fc37f094932763a887a30ba50d2e31c85850b0601441a5838e993711bc24f4c99870a162264bc6fb0f8932562b3858299270dfc8144c918ad200a2647d17f2061144629b851099171ef48184c898ee2321e3ae8484990b19248184c8386ce1cec3a94c818256128a63fc5690ace00a262ec52318b931f6228855498f3137c2418359085a31de228855a98eb0ae49094c73a3460ce2636c12d05b131ae8c886688ee71d3c3b94c6989f2411a633c1dd0491318e042808318ad317e8bd87a098bb020403f831702fd316e3b88c59a2f640c262bc5610ba5315614e916298a7021c07280d298a30d1c1e783a8989f012c05545cb836603cc2e546c3a1aa1b0a626c03301ba08d41df8068989700fc0554c49836a04340b84c478bde10aa622c1b50291310e0d382e30271060e08381ad030605c2620c20505860b525f0c347098a2f8261fc0db0072101404d46018c021a5261ec0f1047930ee1ef8078987312a40a04c2989720f4c0a68c2917b530de0188068986b0094084810b076230ce2ce85a30c7d30c62b7863e985f021c0cd4c2d819a072a615c52d0d2930a617982ff184f0d4c1a8863e984b1c041064bf183222fc2611c43f0755205e1e983ae84df09bc40b4c21a2fa090a60fc2970d613076380820a98370b041694c1987ae01d260ac1bb01a5304614b82bc981f00b41dc8405181b019c605d1a70131301e2f386050d29301628b86a68c170a6415e46098c16182434a4c01851643ea5ffc0f5057a2ff6068846497f314ac34a4bf78bd209e25f8c60b0d2919b614b81bf0cd92f8e0df8be297df04c408482d297db13cc237905c97d717dc396870a8d5b06ec3564be9829600941d44be7869a0e4a5f2c2810b1e17da5f1c2a51ff92f8622583a897bf101404c4bdd8a56127a5edc43f07512f66165863e97af106c5eac43f08c92f4e0d885c697a303a40c9841d01552f3e1a3838e9797009c1c84bc983be08125e3c2810b1e406c1064b1989020482500c34707612676253858d0761215635d80688f531ea4389481f887e0ec240bc41f0159203639b868682cb0a940b247d58362070a3e8c45f0c2d1f3e1ea809c8f9b02b429781968f9740242be47c981d2106c05647c78d0e1f0e39b8338869b0d341a5863e8f8310d422c47b9854a0cba3d8c6a30cfd0c360bd830c8f5f1f143c0855487e30fc40a547ab81e611923d4d1410d2d171e0c685c687e31994183430d81fa0fc2182c3050c620c321f9c1ab07e505ae03f816a8f4f0164841421180b208421f8c28907e10b9603f82e48f4b01747f3406980aa01a2032c05500c901ae02a806a80cf0154033406d80aa01b22bdc6430af515f6321857c82cf02040b3420b80b2082a04dc07f013508fe041823e82d302040b4416d810205b204bc07f012d0fbe04283ee841f0164107421380b2084a106c0590419050602b81408277015c09d413d80ae04f209fc057027d04e602b813887db02141f6409980fe0262244c6450911121e3228486890b191424242438106090a335c6410cd519be320866e890719142414241810609022bfc6430afd15de32185768af3190c2bc47958f721e523b3c7b90ecd1d0e3dc87428e531ee4394470d8f721c32372c7b90dc91e263dc87888f331f243d7471b8f921c6a37cc7c90df11e0e3d887988e931f045e547398f821d2239bc7390e6d1c3e39c870e8dfb1ce437e46e98e721ba23c0c7830f011da63c187688ec31e0c3b047478f061d1a37dc7830df51e8e3d587a28f2f1eac3cb474f8f561d3a3a2c7ab0e891e2e3d5878a8c531f5431447918faa1e42396c72d0f511e76396879c8eaf1cb43ab47418e5a1d023bbc7770f4d1e6e3bb879a8ed71e943b540138f86004a39dc7c30e751bfe3e186fe8d0f1f4434347c58f9e1a1a3d7c7c70d0d1eb63e286868ea31f3434346a78f961a1a314c7ad0c51004e35380128e9b068c14483248d2f016434b474b8a5a40ea395c65d20b11c86045902a848f022c12340b1810e02c2056c08701590fde04683f6849f022c127424981160922125c08b04950936045824c8157021c05540a9810e02a2057c087015d05c6044817082eb02240ba40bd87c602f238fc05d226d1c5632d90468e230d3c803470980ba2fb2382c05d17d51bc602e8be48ddb01745ef46eb80ba2f72370c05d17b51b7e02e8bd88db701745e946d580ba2f3a369c05d17a91b4602e8be28d8b01745f746ad854a455a355c1af21451a9607281ca8b8f03940e245918bde09d22a6c4f70cba19da2a0cde502f638921f8c08303460fc40b34101835e0402283c25120e5114e2f7842287f306340e343f38a7e150489443f18486432437843eb8eee))))) (q (q (q (ReplayFast.packedGroup 6 0x176492f5223806e488a8cdc1a5233530e60d48c38a03703a480d4bdf81b62f7a863c297218d144628b85108fa3179c3e84c0f81b6303a359c2890d653fc628b8ff0a4db0794936524f8862493a859c1b92165481e2979206a4ff06bc0a5508b8bb2422a866c0dd219941ce1519072a4fb0c7481f527b837e1ee2676c51f19d931160868c4484df03a413742e581ae0b92874c081010a43a293cc175004a42ac0679199036e00aa7ecc6411fb12f460238bd0a4ef112c25a8c50a4eb13cc24e52738b5e07c42f08cf0a4e30a5410f526fa4160e42936c2f1043949ae0ed821ca4d3035c04c91a700d1499e07480aea4cb113c931c1bf0a9118560ea861492cf14644b352619efa3e142e48f56a4bf0d8484549678a4e14944b350ef90ce218c27188729d2343bc748525d91d61474433525b8cca198c1d652598cca1314185525786c20d7c4e75059805a4162625c0e31895495631f834d24a715b40145251868e2f6a927c34107fe0fb2390c1e30e41416606b905900c9493608a832aa497043484252498bd20af2923c295043549160e8820b03e61bfc3815243809602a2920c07900ee031400d83a8a47f177c2bb523d8bbe3f4a91dc52f033948e616082d8a46f14ac2515235830a02aa919c51908d6120a918c69d1f9640c2917c75b09051cd63c08734991718bc31e830e8ed319342558769191548b6332830ea457160c914c6390945489e295846f0945489614082871ab9488e130809aa44317948b0521f8c9a40c290ed199214e00aa90dc1d50f4d442614391088daf1b5c3754d079b1a100c68351038a32440a90cc5610bb215e290bc5650b0947868f08d58a42b0cb418752138abe15da907c28d0a1548363018694a41714ac64d518b8cde15842ec918aa413192434e52078bde029c21652058a5a0d0a86fc1a121bd347e6858cfb99f605ec68f52038bce0fda8ffc75b0ef647f628f8556a3f317942c151f78066019c1b3c36723eb1cec35c51f38a2e44528f8c4690905359e11182251acd45b68b682b4a3df1cec1b251ed9c3e054c72a51eb842642840a04cf599ea1de28f4c65b19c9479e18e903f23cb0cdc8f1c7370fbd47861118d6aa3bb34a41158d2aa3b708b411a8eb69a1f38e4687822d1c5d3c1e11482251e0d47662f681ff19720b4a8eac0190431474e14087a6a3970744147820ca39314b424e485590aa1d52157c03f055d0f7602283dca38f006c0108027238b3f0425051c3a0160eaa8dfc44d075546ee76682291d7d46e606791e4a353031406185fca34b0d241fb519d81fa05ec0b446cba0ae0862001c257233a059c001800d0d95467637990cf0e2e1b243598005012d466e284816c8d9709fc3655179834203fc0a04e4d80ae06a48bc4ce186ae18fa30ac28704251846308868f0c292fae0c48ce08e33069c0a042af81c601d211fc0850b92075411f8beb041908fe157823f0e321cb42fb42af855e39342fb519798e619ba8c8c75d0e65463e3a887a30b99463610d801f01a52216442809510b9462e3da87870aed461623791818cca18fa40fc81f07c145de0208076a2d713e482e51698ac215da8b3c1b120551e7e3cf85cc8afb0d7c657447f8c4611fc2be515f8632457a8b0c5650b0532f62c2858300a232f28afc5e3012a10363a8874f0819456e162812705b1143628b85370a1945662f780a704ed45561b8838300510b9e00b82e6a2a7178418a81f1055a09928a6c31d2119451e02580b0a28b17cc2cb51439e423cc42e48f3aa27f082479c4c25984a01a289ec64109d2148c62c513b826e371a89cc5850c760b4a6e5c4f70cf5371e89c8dcb07fe371a89cc401080639e289bc65b0cf144d631e82d4a2633f2434f512f8a5e10a2896c79922571ed43375127810e022c87ac5ed21e9446e04380890a5a04b40cd4e4d8eee45e2710c0891c9a388262ccc590d4d37f612d82531bf937a66f482571e11445e2b0857886630324063808d066200aa888c6a7221745ec642510587ce1432881c46b0909440634981989c9b43e41718e4ca1f3022474350f78ea21e2c2bb50f583fe09e23e9c7d30d3d3a3631d82d89c43021c0448de19d1a38840bd8de085db0bb43ec50f3805a019c8d382e490a7137c429467b8cba19ea878c01d018e0522643cc870d4d32de65b848298d7190463550ef82f6379a876c29b03c6086a875c3bf046615d44ea50e7809602b2872c9ed13ba0d744e850c98bba17cc3cc87d7219107a60f481eb0c7d4386041827f22f1437e07f9006a1bb021421b8748a1b308d479c50d7851a06ac87d50cd81b233ea864c6510d3d431e07890c38362034a85bc0f10366034a854c44d075d1aa612886a8a14700947f48fc10261426e7e8866aa11b0c5419c508b8ac215f2841c05117cd41f620083ff1b6541e63208fc3062a4642310cdb902ae3682287d1810a1d0bbe07980e51b6d0ba6174862105dd1b2e12b80970d961aca839c5a5044141c60d080ff02cd0cbe14b832ea0df47b422c5059a34e025a81dc0df0862401a58cc03b163140ae045829d01a540a607d80ff1b45406e20f85e901594056089832aa00f015c8cb4fff81f605ec0d08167238204ea7fec05100513fbe0e9825b0d653fa62b58fe78cc618fa0a8c1b5021a054266bc44519ad3f5614e83269c4b039c056427184e2063416c4cf78a5e) (ReplayFast.packedGroup 6 0x4f3e1af9382a79b19842d453cb84760f8c2e953c9868e0eb29e3c12d27394e9632493a4a78b198c2d453c388d611a45a04ba586260b4a287c6530a7e11b4287869c971b2e3428c851b17052e365d2852517192d461b0835f16a14f06235846d17394efe296849ea77313549dc53bd874214129ddc66503d14ee627688f6a76f13545cd52818c824a029dac6610c7e494e2b59252839b179c1bc81cca7674cac01453b18c9e4bea9d7c37309454eb60138204a2e7194c09b927d095b45cc25653a58bb207c49d252fb8ac2176497d46b58c921ad2967d2cf0af1442e8b2910b0fb14d8618a9360a74317649d053ab89e6326a9d4c05117914bee2dc92faa5634ac491953a78b72267a88bc1f1222e19ba9d2c5b927414e8e2f085d914c14e8633491179fa2445a9cfcd3302a6396a9cec31305a9203618a880d21191dce958925e88171dcc205539b863a0cda9ccc3111fe54e5e27a8c9aa72b41243505393862a20348a653918cba13dc82350698d46197c834538fa06a48ca9c6c52f27094e2e27b867c99eb33d42ab53898ca6195455e43db8a6e0f6a9c3c5370a7223d29a2c53726894e162f38ccc8b9f15842e75383a01245a29c0c51726e14dfe075819c8b2f08242cb537d889233848cc537b8dca1cca5c8c4f50e291d1e3c687470795294e5298b90a6f328ec0f889c6a58f190c963536b979a13225add36b16b6135c4685191a32212227e6cfcd20612d8e2758b62a6ef033c232537588ea3f6a9b9c111029944c68988758a6e30c549758686a6df11d431f536d862240ca9b5c4d309d623a29b4c12904060b6281bc6790cfe197427e477186b6115c26e903724651d763b8875d24654d9e9ad804b03354d968aa8582a6c70e0c2c35361855a479a223c44707ed4d7e2f29216a6bb17942c553578a3e4d5a3a7c46b07ce13741ad84570906102c3a7875e949f293c2f185db14c1293e5c085dd149d4d6e0cb819b01ca02b29acc019004e0e3a9abc5210a2e2dea7f3c5651fcd316e1f38c5a93df27bc2d885b313a14d5627092a293df2d7c2de89eea6a70ab419b52a391b613744795287a50e4a8c5ce84d316c531663208c58a6a3140c24e534f8362065a1a1c52d0bca160c31c834291a713b426a84e911a5151606285449dbf3b8c2a88ede985f0224617503b810a40ea9a6c1cb03311a960cb86a503354d2e1c291a4a6934d242ed85dd14ad4d2653d85e3172d4d1e3478676a68b14e45a053438bca33328f2d1e50d3d4d062d4933f889a0ea2954c5eb25514cf6959831d23c94cee0b08512a6731cc419e51ff899a47fa99bc53920a54cd61a483f4a66717c430753318a4605f295ec53725794cbe18e9164a65b145c2908b8ca657198c2b6863e92ff145c291897ea653018c0af53278a56028c1c3842ca64b16dc4df53238a2e245a990c51712a94c7e1ac84a2a63b12741ac9088a6373f4433453198692013c1c851118c82444298bc6610c7d4bde2ec92f6a62b148c290896ea6271124308454f863a4a5c2a79043a0860ce2988c5210a4625a2987c5210a46254292ac66324a94c36028804d09454c2e18e8fdca6130ab47ee52dd8bca4b72983c5170a4625c284dd2490c2142262ec909b22d117362e6908926014c162f08798976711a45d953038f121cca980c5f30ca21a7297fc46b196d4bf61b08caea5f707c47e952f988be481a97bc5dd14791d863b0878ca5eb14e434e52f3857a18422cac5630be6165289ec5dd227932462c5858507123242978c5f125bd1b6636c8616a37b46f430b52ef8a724452976c66306154bae39b91b0a5d313f433b52e78cba411a972c7330dca057a94cc53925313fae0788feb057932de3228cb68ec7023c0c046e98ec61ba40af52e388be1832970c04901614b7e154861099c30d5467052dd8d461832529c5d914a517362b185f30b994b6e07a82bc97232e442f085df14a92e4653985e31721294e2ee85db14a54b6628f85230a42259296bc04901554b5618e8338a5a7176c2ec8b92a5a303a405552cf9fa219ba3b0c76109114b3621e83f6a597023c13d51ff8a7247fc67652c988d611a45d752c78ac21764962d0090af1463e2b085d9231d4b0e2de85b114094b06674855491af13a427688d6a57f155c3be8668a57b14e45d74c818a560e1c6405297863a4a5a940c64d25014aee0118025049e03448cc52ad819a033c95652b98e6a0cf295bc475005146ce8d9903098af176462b52b588a2481a959c655063a1a7a1abc357233131e629787b50f7a1d6c3c08c78a5631d843c652af86ae0d242c141eb83d607742c252ad849e4aae013919898b7192426f8c5b0a194a5694a87d8a5530dec8b052a78f6a19aa644c50d08d6137c6444c97992e0602952c2230b2d2e6629b853917314a162709284a54713542748b5a8a1b11ac28652a188ee18fa5dfc537177d4a7e3be866ea53b1df42ad46b58d6a40c294dc5630be6175294cd16519d247f21bec37d08594a5e6398fc2a52b45ec6095293835a034a948c7990f6a304a947c4dd09be2dca946c6491fa54a2e85a827aa5131ed4334528789ba137c2668b68a50b137426688d2a5071354474528189aa3162001c2830005457e294915ea3b713b48cb51bb81d601e26fed1db237537a66fe8de8a27f16cc89f50d780b2435a61ac44d18692f1e1158bc6a4bf)) (q (ReplayFast.packedGroup 6 0x32d69fc808b286e3d3a5c6c09f102628d45ff90250e9f2e349a487711e9a1d3c1568505196a4dc27a7c5051bd53d360ec832b2869381e7d28f889bef3d547b182571c0d204e04f8bff1f52204c53c85e51bee10ac214837508c23d340918fdb01123d3a7a6c19b033a3c060d681ca9bef027c2828fa9102650846fb82d122ee3e047aa8f631c0e35d412b8235130d37de04f8bff1f52066c0ce81ad197a409491091b903961eaca034cbd835a0caa53cc5e514f237fca184a79997a159c1fa48138bca485c2c2863b0ace15a49b4850505b237dc091917714f200a46cc87e30ffe018c4094de99bd23d346fa82611e014a8e05f8f4f818e4d32781c08d283537de6fb858494f329e4951932c9bff116c9894df78ad209346f5cdeb1e9e37fc12d8f0a9bd737ac12982611bed37ae6f582571e0550e618e8a108daf1b5c36f54338a3e156a7d4cbff013e1794a1390931f5200ac30481d9286a50dc2149433004a0caaa1ad19f033150cea1a9432a86f02fc06482bca86b3f6c091919f033950ce2c2858b0c764da41c74fa98bca3ea4a18d1990ace0dd42c14fa987ee159c65e4fa59f4a1a6c7d4542f8526092a849c0d121252ffe5ff852f0d221794a1791cf01e6185aa17cbff01e207640e5542b808a01da5ffc5e517fe14bca1582030a5a1a44a148bcf244150b616882ff250950ae5ff852f0d22179490b9428a6ef03049bb5429a39e46a430741b5836a052a5ffc52d17fe507ca085419858a409a5ffc1d9283214b42978bff0d22027c2f282d1032a0cac81292210c161832a0cc52d0d22027c2f292170c165062a13d0631821182e8d4860aa84b01442c154238bca1612849c0c505794206840909304ae1baa5efc03917bd50860ee824ca83f2b6c5b1541da50a4e1aa0dc34900512b6e26f8adaa83314bc2f285850b1618343078567204a03d4232838f019e013c813541781f604eaa0ac29d049d1d3e4f9874f141d1b5e84086d6a827009c011832b214a033ca05d19900554e7e2378502a6fb0c2c18381bb02954dd61f893ff26e94d4e18a93528a8b03042a24bb3971a2bfc5d9939f196d3256150821a8a1f0a942fe435788960eaa04fcc952816143c91085e5282614bc04f85830c76308c1ab52f382de065c0d7811686af18b4319842306ae4df406892f2a827504c024940b0a1e488466494090159504e287935ca30319048964c958a1e179464a43f185824602182c3f1060950462828ed6a817143c9fdc5e527e707fc2c553db984646fc30853c188ee045a5d9d3c117651d3e50189db0e9e279a996ca7913154a8e2d98a48a39f185c9f9860e980f276c22b89e68a1f4fec2f292170096021c2878c06a15f15942f292170cc23f6c9f8812308ee18fc34490af0c2d143e951825109764fec2b285e50096021c26585050a5a0e141bb8499091a439c07386110c2e17c4344935b02c24fc431f8fe70c8e19848e7932d0a1d473e81887b31f92473c9ed52a3a7f6179490b804b010e5044603cc0706ee07ec9324cc39fb64fc4a054c0799864fec2b285e5242e012c0438347071e3f6c09192a30a5e42bc8c38c0701a20a54a0952a3a54617949fd9217010e12ec2b283471fb6048c02593f105aa184430b85f90d120c4c9ff83a8a8274f341d45411a7f615942f2804b010e132c282838506ee123495184bb21ce039c30886170be21a249f8863f0cc228d41ed9230a81f198c3e4863ea81b17940ff9216951f2a3c56c540b82460b524f7c4df13dd50260739407a3521842a02c02f00cd500e1a393f09e0f4fb44cb4d639ac635047838ef695b713a456d540186164ff6088863ea7f7012c95193fb01ce02b415e837501a20eaa53cca790b7a4ff29ffc66525414ff62d88990a7f74a8c25d8611009646a40568375237d29e653c85b513294fe62c2863b0ace15a416c93f7824600a29f8c2c3058a00a29f3c37727cd1f2616393f08977012c3e444b3897612cc31f53e391162d8a6b1d3e31ac54fd67dd8f950d363ee29f9c44308c94fc61648028a54707fc95153ef8bfa1842794cf671b0208a47a04d699ad23ca411a8d569ad308ac1168d68a7db0c744d553eb8546086a7e6c6491f9908fe147823ea7d31a743288b1aa463192491853e7825a4f92951d2a327ce140c096852d0bca127c31c8584a7cf4a8c81e849927b14d5629084570ab54a8e02580a70bca0e3c2b3858496c74d545b192a2a15f00ac8579175032d4f968ad82d9058600a23a7c5db0e9d4f8e11782231a9d4f8609682daa7bf07ac1274f659aee3d941148f38a7bb199423b82c90c7d4f6e9a2869ca39f473c34e52658a5a3f040148125093d1dc69ab8770a45b49942a48543037a48b29ecc2db05b20b04189539fa73e2bfa8e7d2b3239d4e7e579835b15cd44be053912e9697137c541477196961dc2942d39f1c4d2d6e9428b5a93eb14e429b89f49ac73c8c7838d62a7af064434a4a8f863a2a3a5a5c5371695143e2878b1082130424085863ea7ab0b2418353d3a7a63c8c1168d62988f14bc623502786560652287c50f16112cfe0e5819496670824813477196662d2c59f877116554f4e11582351a9d4a5694a9208918b4f4c26793d309ce23129e9cb3509b6230a445d3d309c6139c44553d3948613bc44753d189be2d8427788f094b3296426784e71121296652c84db111d) (q (ReplayFast.packedGroup 6 0x34046854831845a08d471745418742196c06580c9017e021c045801f0e2a0f4c27c8c5119ca1a4c3488679062208642a08b3f10370b4413c82bd0c2d150606480c7064e007405f81cb002a04c43fb881b011a021c21280c7003a052c710854110621f9c89d882899cb0e8438a83d70cb635746724ef58192031c1968087011253446f04d5d900e0cc4064801f0622086406380cb0a9635746b44d01845a3402198c3110662032405f92491999357629c8830901303240638327010e022440487f31aba3782716c25b04ae38b2742c643231d38ee2f78fd69c33054c71d4ddb9bb63a140bd8e189a03007400a8131018e02fc0e180871a021fda6eec22d046a08cc77a4d01a1f2386c67fc17b1bb933f667f94d719fa094c68054d784ae096c69f54d59b4e15d46d954d39aa2089c6a154d19046357618e881a9a7b0324063832c99ff33fc69e82611ab932462f58c9099bf13e466f54cf8bd6160aa66c5e9199948a6295838524523262a65c5db0a521e624a9c52312a54c6e98d9168a993148c28f8972a98f145c2918946a643148c99054c584f2530e07380aaa9830c642918798a97f0d848b44fd19fa215eaa5ec0fb035204ea107c1d1044a083aa5dc6b700c9106e20d8c4ea973069ca0b54b78abe43daa21c0df28854e0e2ec9382a51f4a3c5ae54b589da23baa59c4630c2d52c6331830ea95f132427991be8b2f19642cb54ada8ee49c430754ab809e4f62a54c4b50e212f2e00c8bcaa6df17b42c251e18a560e1424e4efda6de00a2738c44f1ce1352677e91e11a913bf677e8229044a3c3277ecefd045e3caaa41c0dd046a520a350c537241112b632984ad0d41038e01f80e29993012466454a7a8160d2401554a5809e1272882c46d2209525ea4b8ddea94717ac2c554a18a5a128a93ac46f24e90d9e019834108060d9ca4fc0d700d1527614f824ea93710fc1d754998a5612928a6c35d247d3a3e95991e32299378e747817b1bc5525e0bd8e8aa91700c4a455495846a01b2a49c21f04360bf482b549180420e4204bc02d012d00de01680371a91523e07f813aa91b07a4124548b845e0192928c3cd24a152260168066a90b005ca425487837a053a6e7c0830102373aa42c0250721520e13f82b6987703bc61d54818bda160aa3fc0eb04793b7e76f8ee08537078c14d8218a8fb1a940cbc1af032d06d608681b4a8f711141a783b0a397163c8e5870b0f3a16fa223c349088d51e6082814ca8ef0a8c10f547589ce149c62c5473886211629c5c65d2715442e26a910aa8e31cdc19d546f8a4e0474244546da4420f3c38a546b825a40ca374c6e909114b5618b92d4a8d33f0424e47db8f2e1f6a896c6410a520c5c896545180a23c0a267c4cf28a232125e2cbc50bbe2e5aa33c0e108b102d602a80b48fff022c04382730ffd51961e68be0981b0ef42018c0ca8c7068409d546180360fdaa2fc0dd00d10bb632982ed22c9516ea2d830ea8bb14843cc545b86361ad291ec55f2479516623484aaa8af0dfc8fc5009a01248fa647c51f09be323aa2ac1531a6d173e2ec8787210e33c42e781ef047609d2a29c63f091e0b62a28c7b5289f1d6c8f8544d8bca512e1bf9160a89307a412754478b4a4faa998c3172661311e0538c468b9f17642e741cd8a560732983c51f260d488e35187d0a2d317648b44c998bd6326206cc0d9244507e62f681f8a88b041493f50a3a03a00aa392c0272145109e02b8724884b109c3498424a8870ee40198066a8831c1c35e8065000a083286fc08121bd4c16321930499d3155467486a0a87f146c353543d809e4094098543b808201d226dc64d09b619a2a1ac04f071d46f60f7857e9ce30a6485b4e3da37a18326bace3d1aea054c738503f8a6e40faa18c04b009e0652951c089010e4a8aa0dc087011a10aa9ffc14506ae13229f3c14506154dbe3e493fe967f022404380bf018e2cfa9a6c5fb0c21038e07180aca5ff159c1bb85828007036400147e98a324bfa3a7c4e909da1fa20f5c1bf0659027e04f874f03fe07aa9a5c38b27cd4a062909280a65b425c0d881b703314c4e18e91da83f315a40fc8584a54346d42d4923b8bf6093a616c0c3185947b68a4802a83d7179413c81eb17fd3d562b49422998719949b74c2f9e3a36641128f488c2746a43094bff84f209ec15c824e8f5f14e43d74b638406330a3aec75d0a191d3e5ff85e50e9e132c7aa9221242e01445b181fb025a127c6178fc08ee306740cc81230ee142be1d2838ea1030b047f44f559eaa2d8e3a78b6315b61d3a7d4c2ff0c7d2c9e2d98b269f4b47b46964f638c1a182c30b46d58dda420436a4f4f8bc61494984474f8e9e2ffc04f85e5025a30bc0cd819d035a3c047a7838b27ce3d540fd92650a0644948dc934b215d3d565ff812d1e02027c7aa819c9e9f128c31c8f4e9eab46e41d54f4f9e02128c2c48f4d88e63f6a780c3771bef11c42514cb58bc617745784bb38a2e14845754b8da126184253cc5e30bba2cc2409c66125411d3e5ff809f0bca29e43a7842b085a10f4a18474f94f2204c5ff809f0bca160c1a5863b0c5a1d3a3b8c08900511d3e2828a3526921dc43a783150246066c979810d26d62eca53cc81317fe027c2f28a35171a0e2465a942114f210a4830850508c21c143048df705a2066c780923a94f3179453c90932861) (ReplayFast.packedGroup 6 0xd128e5c3010c7e0d340888fc108f1263e8c78dbe83cb36f408080eb03ca36ec0d985410896034c151909100f20f5430841e5931e04040f29446931f36fc08091d50d3636c2080cda91b7a03ac0808dbf239636b4159807900e2369c1d98045044e263a8e5cdbd045603ac03c81d707660f4461ccda7131f53548e541019b5236f40758101187201e40eb83d129aa4d744c7410181d604046e2c3d700f104066d4810105ba36e46de85411ce236ec14c80eb0d6209442268c39218e535c1a28dab1b6206b46d081d51b4612a46e241019b7236f42a08e711b760a640808da109521ac4128844d1872431ca6b8dab1b6206b40ea82e31b8a368a8eacdaf05420bd48ea8feca01f12d47fa4c39889a03ac0459167053e36c40698345051a06cc0d68da11b76368c171902918721b8c84793d103a2082c1138dbc987345e461c84a71b720f5c807801b267d05962a0858f02ca36fa9e8c1d71b4d47ae004800b23d52eb610990a122f113766df843b087236ec6da84b51b7212d41d0901f24161c542fa93d116f213745d6423f887208fa9fec10f27f91c063808068a9b303c46d24fd58a9636ea0dfc1bf1fa9535e07680d2a9a3020c14490faa17f02dc05c8431086610d46da8dbb1b7e0234a3d8e71217e36b2a57c34f1fbd3ff61a68ffc83cb076c0f282d8931f36ac6d38dad04e6094c118898ea92f037c03454398cce4f62a0dc2fb1b5d486e17a8dae80f70f4403d508d8106486a828c22b1b792f1e6d2879d836636ea2e0c0b30b1e08ac884870b0e5a17042e485cba03a36d22e0c31b0a822f9421a843b1b6e36ec2e081d51b560a742e58da48b83163c1158281178e0834385879d0b8241443ef873722821c8c84682b69a77163c6128d3aa7a70bbc6d247cf888a163c115902b1b5607548848bc72182094c35b8da7203e103c6d98c4d0f9e33e295cd0bf1b493096000800b184942fe2c681b3089616946d48dbd050208ac2a085fb0b96034c6db80eb19f20f149e98db5257242fa9e9c0850862484295cc3a123bb112c7fa50bf889606cc6de85410bf6034c0758cf90b4a36a4115828129521c442628da10a16188484f90bf1b61142e6d086210a15470e1178da6a38336f411382b31b4d463e34d8dbaa0e345e48e09070a2fb219c26f8872a2770b4c8199101809a04c287cc46f295d43ce26f8b38a0fb08d41178f1c9ecb2b4c18e8a889deb2b5418e8a8a896f12dc258863e9d2350e451144c3897a130c82b4e639dae34b40ab8e549c8f2a3c722ce2f063a2d2a717c4df159938560ab81591c29389e0e3817503813716359917d22f137066e0825b04a637126e0cdc104ae398a710c7c9194937f60a38ddd8cca13226b4c52f08453576a4b8e1e9a9b41f47224d499a92391c2018db69a9310141ff8db490ab037c42a8d3e9a831134a2385a5004e0ec2668c05107291d4e06b90f287df0ffc69f85c90ea633441f74d3f87fe51ca69dc28f045a4842687c4df13a12ee65dc85b913f11b3636684589a1b34347898f39044a35da686cd0d045a089c6a04d0d9dee08cc6a74cfba7a63d92644cdfd23ba34da49fc227045a352a429cebf044a34da428c8511d5608b469348518466089c69448318a3e148c489481b9a1e206c68982291c69206e418822b1a1920466a4881b1bba20446a4881b1bba34fa41dc21b061d20b6077943a90470c7453f481b9a9208c411982271a9920461158d3a90130c5c49f48078bbe29023fed2b90aad1fee18a831712491fde67392328fe703b403c47ed88de4c5a3f0c6411fb91a862f58cfa8a83210435080151036021c00f80210ee214bc0448195025a04644288541105a20dc41483e719111a863508541107616e440346a18d42449c41b87f71022206c04680871052025442083e71bc91d6622f88088d43179c2a0808d010e007400a87f3085210942958359026235741bd86a10fda1f842a088530bb2206c42886410eb21d443c5908b03de0b641608ef48d43023404387f3084a179c214852b1aba005400e81311036022435087fb0ff91a860468087084a005400e85e7085214ac09886910c1a0d6440d80890d421fee1e78d008eb30c5c41146a18be215043fd92330eb23f243504d5d802a0074098881b0a82199c04380890e9e141468087f68fe7117c412854108be1d3c40d86670b7a16dc41d85e7010e007400a808919f604c428287f31a033a447134851810e008400a801f0a2a148c3b885170ff91f863f084e70ff51fb63f684e710a133ee29583852835339641b882907ce2102426c5210a2e21325fbc08701162fda40dc0c7017e072a2a0c541108d2026046808706f610923fcc5e725c515060658021003a005400f854123864e441d845418cb61fe440486790a8202fc3fc8015018e00840e58087003e02240ca88090ee214bc5ea91010192022c40d48098d224a8a3fcc0cb004215041d4865b018e00743fc84f508de4dac6b481488ff3005400e81310a8202fc03a80c70392032c01083a90192021c00f808919ca35a410c8d5d057a449c404883b1a0216ec67d87f89ad3196c16083111a7a0c2425c8ff29abb1c5406480c7003e08646728015003a04c42a080bf00ea072406580210752021c04484b5101234046b48cfb0a6e1ff2672c0150a8202fc03a80c7039241a4064801f0432007400a81311012)))) (q (q (ReplayFast.packedGroup 6 0x423c1ea86e319f21884621424187520eac253858d0e32428430a423f803a01945e3410f803a01940878dad048236a411f82a3a9b24242121cae521ba36fa120c23f021a368417181d5021e36b40d3808300ae0a4407c8025003a01940b0871321f6090c2fa8dbf05322f1a087c10d1b42069c0418057052203e4012901d1b6a043c6d482e3047e058487d8431086e36946db8fe31b75043e087823f889611344c7410f97ea043c6d18113022a169c80e8db50106009401183b10756110425383b3087208fc6df82dd20e508fe0868da1034e0a4407c87190dba1b8c806910d07d61af41928da503ca33e411f8243048200141568068847f17d46538dbe82c3438c8a08141133a1852087c5cb01f204346d081a7021e05b41488083054605846d482e307e636ec0ea8057004a08fc1d884a7225245e41f48c20847f163411f92b91b7d0a8e22584451b7614246da416181060a440868da1034e015c0b084dd0d9e40348708777004a008c1518dbf0882163480e8db50b9217da220c10d1b42069c14880f9004a008c1d884a722520b7410e42a38546169422044dd821a0094011842f09ba41cc2d282c927820ec226ed0d71b7d043e0868da1034e020c02b8291004a1bbc86786bb21c61b3c0878da90b7e0a8c6df84351b6e13742a38fe11b661bce67c86b3989a36f226ec2a31b7e10d46db8be5085e043401284dd1b7a3f7c1d48cf907661884a4a45bf885e04346d08025003a008c03280d3088216946df843527a5110611083b105ba129c8bc410f8de60fac38b86ef2282075417186b304160ab43a6410d852203e4012810d1b460204220879d0b7e36fc14c82a31b5a36a4a718059021e455c6dd907f1b6a466c21b90b0821f16fc6df8111021e2fd461945bf888216fc6d68293052a36ac6d48c390e0634ec2c6910923821e9c67c4d3b888216fc6d6810d052e36c408780d1004a0ec4811918e987311042df8dad052636ac14a8da903aa03441488025221a090c2e4941a8b7f11040688111021e00940118bf50b7e36a42d383b1028a08725f4c2351b7916fe82894e30b7e36ec21d94e10f3a110406880650d520ecc5f48dbd09721e6e1e38db88d5334ec6de45bfa9c60a440128017004640a421a8439231236dc6da858d098a2f6ca3294af076636cc67c8dbd189a30e435f86af0f360ad435485bea053538ca70879d021a368c04082910882034401284c507620ea42c683b324211e7622080d1018604346d1801d017206940d18dbb1b4a36c45f181e5218e0a846df8cf91b5a36a4114806502ca36f2220c441205236c2220c10d1b4603e4220879d219e474c2278449236e36ea8e9c4410222043c5fa8c3323a5506e8cc8db4a3a717f422051b7a33636d28abc4c529ad1e762209157021a368c0d1879d1b5201640408111021e0a4400e806517ea1b3c21780d3236e36ec8e984311b6a1314619947aa3a711040868da303460204148879d1b5201648ab86cf003a019421793d301a546de21993d2a2af007403280d50e16034c2218db6888300740328dbf22ae035438580d31b6e11048c75189821e043421d84391b7636d4811947aa2af36fc0868da303461e746d4805905220094011824f1b5607548ab82430b9236d4802918ea2af0204148910d236e435e21c85ca8f3b506c3ce45a78b42169c31f479d80460862148d0d704fa008c10c90d722ae36fc148879ca2af435c13e802321bb169410d50d79b5201941468db1050e425c6d5507f88924662814d07f1b5d3ea6032814a978f53640694ae5886a10e46db8ae51b691f3e114945e8b830b240888fa88b270a648ab410181de01e2032c06519f204041d9859280cb04040328db705c30f146de410180ca36dc0808433178d04066d280651b6e1c2c2e082e11b52067c08081ad036233e46d18db101020a3490887a7845a36f2385c0df29c11706a70858d05c236a40cf80cf019a36f469d85fd1b7d019603294e08b27030403c40659b7a019406e8dad0f9e181c6df406585c236a411694dd1b76539c0cf8bf5203a36d4042902900ca1f3ca5d8dbf29b636c486b91410b26368425c933f004a30a46d74593851a0b8c108820b0b1a00342c990a880cb40746da808505c236a411694dd1b76539c0cf85c11b7e1c2c8ef918900ca36cc6d380050a8e16343d391d3050e537a385c2e11b5201640cf86b70e164372814d01d1b6a02141708da9045a53746dd94e707660f4c6dc94bb00da1adc35d90d521ae36c40dd81b71b42368c254902928c51c2e140870a9a7708b41478d3aa9cf2f1c06784371b6a0d3c8cc54e58d26185aa71c0dd29c336940f28cf8a9b706c46d2479da43636c2170c2e10f9e36fa170d447018200640388cf91b4a1e740ed8da70062078c6d5808329b6067c6d281b11b620a2417086071b7a36dc1e280df086602d2170cdab1b4e36b413982e0a9bf36b41338daaa9b74f4467c87cf1b7e536c0ed9446a9bb06cc6d254db9b4e08cc6de54bb8c4206bc6d24be5887610d421c8dbb1b6e36d41e994a88f9f36940d88db10366463a396c29b010636aa385c6071b59170602a828f0b1e1e9c3a48005297505962a080d3205609f415082971b5636a46d6808303aa059410680dd23a61c2c2e0872d078a2f946db85c90f9e36d2a6bc44d07615356a6c8daca7a307946d251d581e2) (ReplayFast.packedGroup 6 0x33e402a81351b4236c40d3800521f6450487187490d6e031405a8db3001236a4171821102c216340068719094e2802004c00127a233e400480311b4e076c11f80c30431002600081351b4236c40d393d119f2015411f80d5000a1d2435b80c31b4a0bbc83580691b4d00160008db1026a368411f80c3000a020c042800b1b5636d40048da703ba51446d98139016a1adc860816120d636a20b0c2e3041504e611f80c327a233e411482191b5102d611f93d119f2090c9e94009800204d46d08db127a233e411780091b520b8c40040098e5a00066d8823f02c236a405a82931b664f4c00280831b56078c0428db5047e51446d3800900020b7409a8da1034e035406293d119f205946d681390c4201a435b90d50e32129c6284069a7a233e4117823f01aa0b84034413982724274a454293847e535405a80831b5608fc06a93d119f20a4c35f86af1b7a08d415a82510e410a4e9e886f2816b04d46d081a7047e03549e88cf900aa1d2435b81e502ca02d41928dac816b04d46d081a727a233e411f80d5017e00145fa81651b5a36bc17882fd0526369c018822f05c202d2149c1db1ff9058609a8da11b62069c11f80d527a233e40b087a7241d058616e81351b4236c40d3823f01aa03149e88cf90c42369417780f11b5a08a40b0829318a236ca149c03304860ee405a86b7001643041054161826a081c33282c1061d04d609a84c51b7612e46dc81610aa236da148c3470751090e01983b9292d09061658ffc847f01940e58da4844300cc1dc8854841f0a6c8c18278841b083c0188700837f415c10d416580ca467c6d24135800a3ea2087c0650896043c14a94d92319043e0878db90786112c5fa8dad026a0ec425384c50986368431082430d6e435410e821b05ba0a8409f81a71b6104d60878db907861c2c013833f068e0d3c6d98db5086243b49f58dab07de36fa087c44b24ee0b8425a8db3076251ec01980211b6a36f40878dad046a2152087c065054504366d081a70a1502ce1df887880db03d42c94005a7a233e40b2858d000a0b740868da10522009400e810f1b520b8c6d881bf016606a40d081351b7636946d1844b18aa431c6d58dad03aa08a410690c10d6e01b41d983a9096a1e6c6de41bf821a3684002810f1b520b8c6d893d119f206fc0b2858d05ba0a440328327052e0a746d68dab29c608a4846410f800a0b740119195053608646d68dab0542538c0878db0837f538400282dd021a36840118065044206fc3108be51b7e41cc6d482e30f7236c2110c42f000a0b7400e802300ca08840618dbd046a08b46d690911b51088610c8292837f06fc05b80b9085e05942c6810d1b420a4407c802500da0ecc1d484a702764034a208da90b4a36fc6de8be50f3506fe0df8db70862172a109d27b1b6106fe012842f01f202e40868da10d6e435409d84a7075201941e98db909523f520b2c10d1b4203e4012822107620eac25381bf1b6e0f4c1ea8cf90c42059405c80b7027642741204165804a08841d581bf1b6e0f5467c83cd1b6600cc1e9810d0c4236f41d983b1094e368407c801d00ca05946dd81a90276084c80680d501ba1af40698dad00d60a541168da882cb06fc6db8221000a04346d0801d00ca05946d6866d01ea36c484882e31b5105960128221075606fc6db83d519f236f40868da1003a0194a7182350426069c6d28db105de2f8c0b28dbe837f009411083ab0762001416e810d1b420a4400e823f1b7612d49e88cf90c420fa405c81a71b4a36c48638dad037e36ac67c8db90e160ecc5f98dbd292a08d435f86c10d5e1d5ca4182b508b2178c2a9880c87d3009411083b1047e36ec25a810d27a233e431084a71b420a4407c903b0b950a4e3d38da8847f1c2c0868da1035210cc109c02504420eac00282dd021a3684032823f1b520b8c1098db10f7236fa11fc0230439088600282dd021a368401180d1018a08846d482e31b62447c6d2421387664f443548cf8800b00142258dbb021a368421781a9087e36dc38580f9052211146da80850a7244a2002c00503cb36dc0b0c065224a3692002c02503ca0eac2c683a9021a0a44385823f1b7612d46dc93d119f20fa41498621078636b4371900d02c2423c35e8da900ce001410943e9804a07941d4823f1b7612d46dc810d0526403431083c30d7a090a11fc70b004a07941d5858d075211dc253810d1b420a4407c8bf5035210cc894808123d6368c6d481130b4d079608683b303ca403435e93d119f208fc6d481611b5a090c31083cf064b1acc6d94243a9c652546de424187a60f343108dbd23be36ca0b0c02300ca058414a8242847f4f4467c81e5201a1af4371908f07660a44120823f1b5a02dc0b0423f87660a443d3823f00d1090611487cf047f001410541e5821a368411f81a91b7636940f28cf904820a4e0868da101f2129c25a862102790906032854a847f09046d883b3021a368414880f9004a00740a08139094e4f441d88cf90b1a18841e98da51b6e36f4863870b217e08fa120c3b3021a368414880f9004a069c38c8139094e0ec42c693d119f218841e98da51b6e36f485f870b02c208fe11f8da90b4a184211fc22d184a08420b0c10d1b42015c14880f9004a08fc14c8295052e0a4c6df8da91b6236ac0d3808302c243ec3858db704820f4c6de858f0c2a)) (q (ReplayFast.packedGroup 6 0x2da646988fb09d62da2897c6310c7616a253ac4292486108a52bca571726178c53a4a578bc2177c52b511da3c218e464c4ccf999e0ce2884c643270544160dc90aaa1f713ac99450e589be440a870c015292143764af85b3121d05ae06d816aa1b3139c277895ca1af0ce48d18c12a19f051408b50c5a18a16e42de8b24a18b4c944e4504383f24d92663c0c90f92331a710c31d2085000e0bd8002998f19946638e20887310e4894416b880210c40b550c38a461f1a85fc11724a542e6291894098cb31943e350b19c52515472e49538a3e254a850c8ed0bb223c259dcb3b0be62cf284fc9b70bb226ea204c4090301427631886370c7a512229fc63b0c6218dc31e81e92541044e0898174895711b429f84aa85e314d422b82f09b5b177c6d64da981e636a238ec6510e390fae27683eaa123194c97a508d8a36441283fc0dd292941460d981caa08b10d4a3340038346000a820c22921b140ee1e98eb6a05709ac820500f8896403a814c1af2249408e29593ae8dab42e436a4cdf8a56337a7f0c08723593f7e06b94889fab00b4a4f4ca389e6328a77fc5e71dfd1d360c6874c9b9f01fc6e7441b81d2106a7dfc68b0d1218341ea87b70ff245240bb860e8e4b00843924fa9a4124fa27b9c2c928013d462f48bfe9e1b113c9164f05858e4caa77fc6a325c53bee2db92c29bef0d1c6fb4eb7887e1eaa5b2c53916c93ab60728c4e9d570f345ea4e8d81ca48d273bc04d208939ae0d0948e812f095c04b4e61836e40aa14fc29f18cd385e1e98bd49c0318b431d86330e5937ee095812524a5370e1a390c49b8313b494f90529b7f27c42dc8ba8993713d464d4ce98a7233a26dec65d09ea19da615c5e9185536ee8b5862f18d136e639482ea9b4b14e46d24db78bca52ca374c11d0dd11d1e22b87469b6b45fc90f4db38a6e33a23a3d14d06ba1d1a3bfc7450efd280650083e09b6313848fe41ed842a07b26d7c62505d5321e3228c869b5b149497e4dab8c824a422cbc55f0b2d36a622180689b4f0e149104da5a4fa478c96a4da38bb2178451f471d8ac64512132c319012a14a438e826496bb190c3228b5c9b4315b41274d9b83fe4f626bac5e32981356e1bd91f895cb2b946e08dc29a8f159498b42a186120c2c15081be9a771b1436f82270dc1345e1948f729a230c4460d449389261a5264dc46f1936127467cc04f068e0e4267ac2c126e9333e81c82ea99731e542cb4ca7899a4a6264bc54d1161310e02b805502b930e62768c84984b02d42d44165899a0592610c2c10c7d3066168830a8c0318143004bf58c760b241638bf3a2aa47e25f4c5d9279d24f61bd94a29247248c18a893c97cb0c6451a4bd98c8a333a5e3cd850802360a479cdc71ced214642888f313c12b960478dc11cc20984735499d984e0ea24c7c019004604c249fc023004e4d64648839291e74394428835b13a92156094812324a5214e0278be690a3495c8724801a33210921b4c2330aea01ac8fa83688f9f0134024819a8f9b042c95b47b985821e9e84093b28e571a8c395479d98fe52023cdc04725a11d360728749808e02aa396cc2707590b8634982e119720b6238ccbd90cf11c5e9f88713a81618fa385c53719e91c0e2f185df14d11c0626f8c6a8deb1bd43808d2b044a3ada380c22f044634a237acead1a4e08a475546f38046005c10246cf808601da364ceb10aea3b9a359c52b27091aa62ef85d9171518863108f4b1e3e08946cf4621927e356c1198efe8beb21442fa461f9df608b46a345f590a63ad22e5d3f105b1161e74685868b7f0d8491f4593870e48da2a9c56526c5152e0fe850b82520b6226ec3390e6e14a434344c38c3e149c64344598b7207c42f0857925d61e3a222c317128d1106276844084a7137ca5a400b801638046f682531bf5110626b84e11739102e0d6911c87e70fac47984cd11f50fbe6ba83ef1c2e056468b43ef82ae055468843eb89be4a0a1f4c8dd09be239a193c0cd04350c966cb8d9b0d3635f217ecbfb192d0bc628d85db07ce102c88242ef88de4782170c3770716126c9f242a386f25262149c37f094218e48fc427f8bda162212dc3cd0c1909562f892df066d090e18e9352847f0d648de421386b24be2105c31b1f990796296935083c74aa404f41698f9a06520b2c46906c214942414161a0c204e61598616826b005c091935a821f07f409782d8821b00a47e08373294103de07480a8817317bc89740b58c7618b41834069854a430a032c89d063a22ba006c0411831001e21980db080214240b486f5219e095436483ed000e0262005c00b1ea2096c786400b84c2095c78240098d220672002d01d084900066d2823f01e236b400082831b6209fc6d582851b7e0a046d4921b1f7d000609a823f01aa4f4467c8001001600146d282ef217e10cc21a80091b7636fc6d484b5021a084a002c1651b5a4f4467c82291b5205946d6800127a233e400291c2801708fca6c800105ba002c6d481e5086636ec22880b9026a368411f80d527a233e46d680f7045242fc84f84b50c41002e11f93d300134f4467c8433086a36ec6df85a5021d00160ed823f01864f4467c821b000a2fa46d64005847e030c0328ae50b4a36fa000c001047e030c032832c800308fca6a800127a233e4002822f045204e46d381db1b51001611f80d527a2) (q (ReplayFast.packedGroup 6 0x2c0a2dbc9c50b722d0a14cc2990cce140c46985b7089637f22dbc29911a6199c28185b71bfb198c92087052521343e31c856b095e127a2dbc5b723723bb2257c12f095d330692c929316e11ee629686391bf6127a389c90b0b7225222dbcb650b6e4af2180c60d018a492214cc2990be20c0468790c51f9a0c6c2d285f9058211bc33186410a820e94187940b028a1ee4097810f0b26294c8de93288d6b16dc4db4303862e248a14cc301074a0b04237829906060bd42d093d307e10c0e862830124de343c64287bf0e6e1ef43c082c1097252c418d833906761a141548c770c210a6618083a5053211bc6878303074e168425b940b05be0c968318078860733042d3429988de198c89783031e1a0c2c6fe814505310c0668783010e26198c25e82c10a661ad418d83248e270b0433193ce864b0e941d387128603343c18085a50649381e0e38ed6864b17e42f882c1074a3f3418d94b12816130461943019a1e199c18083250cce14140e38ed71de23bb417a9364864b08541d282c10cc6150491a850520664f6417d82f5074e13247fc940b08ee2cdc02481fd197a1a4c348852f23350c061d28d0f218a198c33393cd0c7218cc2b68505060245fc19281c71de23bb434d8ed705ee3b82192c017058219243338541246a40cc9ec82f70d9e3ff40fe83251c0e0efc95b91b3135a0ab4512509fa60e427c88853d3874e502a947d4cb287e25c2786c663225e12e41854d0f8a82132c687928f0bf217ec16093d30b4a3c329e9c46f1bfa0e9461980d320c6502a947cd0f099649be1d2854105824a3c937812724a648ac014526f88de49bc2504301874a198c2a08ddd028a0e9c92983010b514a3e237812f021e2da490586930d22466a92cd2930bb62d4a181d12f24b10c06331830106061c4e2d0871285330e9c2378541279a494c14c80d316d21a4c34893d1057614ac8cd4b69a94a127a14cc0c3053218449e88b6917a9343e33393d3251e16e468753d38b7a16dc27189eca7a31a4c348860ea79f14cc262945aa78b39dc25153c1887e2672612c5171b6909962f18264895f049c01441338cc6119c31e830f026612ba14cc663052e0a6461253b5825649929d9c5f11f9940be2768649187246cc3de8235205d4ebe082830aa73f14e49ca539d8a721354918447588ea4ed29c1c10702614e0628f852312b94dd64af831914914d9634d8ee0a6c702841c85351a69e2b9a5b2c53716c94d3e99d88b109da4d3a591c53716454d3e35a8adf8a6e2b7a176c13705d947ce29b91f2a53f4a7c24f527d8a5e49f299dc82315914cae0f4824ca1ef190c87b5329935a28949c08adea64b17849b853178a46460a97ec0511f8136d626a8db496df16cc5b752f58ac22ca2975c46f27694b8e349827a92b7148c290895aa5bf128c8e1847308e207f40fb80289013202456452d1a90a3ff2757c1af029d393e296849f08e632f2683cd271d62055c7274d05844a3aba5e3cbc71a0e0ffc2028d04997b32f40cd52c389464e7c8d652b583ee3f02352d2b50d494ae60da947ca56f2b2418a8a24a53f04b494f52b5836e4d3a94fc63d27391e3e4c782d88e1f039c057423983e249cc156878f0e1e08e294cc3170679137618b84dc9b6b14d46da47fb8ff6253c18c8a36900f178440352938bbe17645ab529185822672944cdad25114a0e1ac92b50ab5139e2738f9aa4fb029c623819b07c64cea93dc5e10bb2292a93bc5ef014e09e2895c64f2305275e2dc85ab13ad3e6e6d6912a9d4b3eac7cd85091d492da61c3849c91b7236c5b4504ba096156a65eccbd0339495e1b9905aa46b04a49fb522d814e14bc67b819b1ea2008c65e522b842a4f1290fc1050295340e9fe814a978f2f1c681521b88d2321a908c1ff0bda44e2907c5df287d439608c90e4a387470c16c4f47825a31b431e94a09e3704b4636863d093d365e78d8d97044a3d1a904c2291cd147f67968d6f045a3dd28fac64b230547ae32485292305478e2d792129d9734ac72981571d952b9667e8deb02ae2b928efc1cb1911474e2f0880ca38718f42514e15826e396a68ace151a2a055468551c1825a46b289ac63d18d9402605385ef04f5355618e8ca68e6b1cd419d4bc38bbe157c8044b77825a44d4a504b73845e3552506c4d50a7236d2504c4d51b69276e4ed8a09178616ec5bb4a098b6a16bc5b949db93b628242d68a0c9883014462051bd8b6e16f44db51b78bd60e14295922a99b70dfc27c86770d1e1a4466d42398b5e08e28d6c52d0949324e316862f09f2324a8cdc60d0c1e466c96d51a38212125473b519b8186034423286d8a17f15a40ed8584a10346d41394efd81124a4a73ec393071e17ac90b4dd580fe02146ea4dc98c8619145d54cc39f82128a59bccc31df90fce22083f288db11b459b435586aa42026e3c639217d23ce6e388f31cfa37228c9c04300e2030c83285a5232539f62028e7ca327010c03880ef056618428c7c31d062e1f1a8b8c10522e2052a8c4c1571de13af60ab8ebc9c3338646b751838c82464a8bfcff9279945b65aa8b7f06be2e3a626c0dd046a45b46264fcb9f863f2c95949839306247c2d5891a930716bc2dc8982a2af0d5c7fc4eeb9dd615447774e2d9c5a000283dd07b032945368528194a28b40cc19448db894e234c26b88da8ec314941b087610b7d) (ReplayFast.packedGroup 6 0x1c1461ccfdb0ace33d260ac5e50a822ecc8fc858528561c1467a495d92ba16f44894bb98a82162c1ba8c90976b199c03785e50a82141497f8385236e160c27dc569095d0c2e18584fb06112ece2b3915696ff0a54a49445b88c2116c06944fba17e325204ec66700de17942a0866324424d7c2b28051013a140c46984fb25fe4d0410a91930e0a46f227dc06f24424d7c27d8b6f80a22f3a27dc09d0cce01bc910935f00a21594331809f0a820e141ba84fb250e4d043e4821523261c142a18fe72396071c7fd8eec813b199c037922126be01442b285e50a820e9c04e90af25fe11bc1fb940f0d12529c83191cf00ea05da04ec3a724424d7c1c28505283e2dbca53870520c602725b7c5650a8233d2589c14b061124b618a83171259288e8a380e307c1278628f852116fd038662e80e08563137c476415d8bbe517208dcc390f7e1cdc3de87810dce0c5c8299299205e14f429d8539046a0aac158811b22520572070cc390f7a1b9c62187bf0e6e1e043248523062e414c62c855b23660ce429e853b01c20c7c08185e320ed01be03789d78b5626dc2d98b128b5716ac2dc89b88c07180c2d585b909da2202301c4ed0c0527164e285390bfd271629c849092472d342d989c88607248c1818319144526ce013801b040921fe2d585b90bbe278a35ac5ab0b72124494089e28c0721fc2d989028bff27dc2d98bb489272e3c2d989e08923199c2d58bb88547094c2d985ab09da21fa14ccefb13ae3bec5b789d484171ad44d64133894213cc2a1406f853201bc1d0854280df0b0403782990cc61504099820b08be118c151812f024e04b43cd807124a60f4c7df86030bfe181c36a84930c7d0a8e14c820b0266117c160806f0cce0f34151846f0922043ca1389c5235a071c16a93d905ea010c4d949c585320f4c105449180de0a64099820b08be150423183cd054611c423784730c7201c401482152456181c6d489b285470f4c250420b853201bc099820b0546198c1608541025e049c929812d138a40740e68490938b418c09944918e9201c41f0848f1b6a18fa151c66305821504097812724a60de424a93350c7e1a2c34490630c2e01c40bb420b84160a6403782a30265122e08792b48547199c83182a31a1e01c41f042a386360a8c2a084cb09164b7ca1393b30c21082e1058541053201bc16081330cc60e041bc83cf0b3e18d42488fc1042a48ac2fd83a107a2180485389b28b3f18fc346849e84170a640378133063618e4151839f04150a8e25084a309961a4c34893b30c19082e09982c100de0a641c0854120c6082c30885fb182a453c6e3420ba15a45d40dd8dc682670b0403786630546167c099848f214618fa099c06f053204cc0bad01d039904ce331806f0582167c14c82a309e6132c0ba8541073e4524015863f0916123496f820b0c223504099420b8cc601bc1608a53229200ac31f84730c92076468194b1042e3f84358832b032a082c5d98c5906064d124a2c3171289167e0378299054613cc0ba85a10a820b0414c86630cce0e7c18792910b3e1842151c175053201bc1d089c50582198c2a082a3025e417424a8fc107c208548b8830ea0bb417431f839f23d90a8e331806f058205d414c83a1138a199c2a082a3073e4524015863f1a1e3f0410a922b061e340c06081af00e20f8424886011365343e1c083e100864f624e2c2c100de0a6433186670a8215b42d08d0f073e0c3c34986912522185a0bac06f053205d4279926f0b3f17c49ce89c482eb150414c926f0bf636fc2ff860308ba117c160806f0cc64524015859f0c7e124c33182c10532117422f926f0a8217ec1d0860708c605d400c821500e20c3c1a289b282eb01bc33182c10532117422f926f229200ac2a085fb1b7e167c31f847108e60e8430386671f820e0486281c702ea0b549ec81c100860bec4d9459f8582198c31c856d0ad6167c257830f0942050c1c09254a4df0a641e9829900de3efe2a0866324de085c6df82151f7e0b041cd83cd0b4212bc8de84a5021e07649e8526f8a8216a431c856d0ad612bc9374db582ee1b52644c69f0fbe1cdc19b939d0b6d26ce6448bb3136a36d44d9519b8702466c1f0526f87a60f3425051bd9f82503a8cdc041094143169da91ac9b7f117423180d29b43513c3eb4769873611e42d342e789be0af42dc93b6857b13544f4429d853a3682105c5a708ce1da2037c299073e199c86284ff237a082c10b82150b423504331829905823efc308839b00de17a430686910576199c2a0829700e200a41f0810905ce46649ec9187085101be2a082bd00de00a4102810905b10a5e00c919a8417199c86283f3052e17c42ce820b026501be2a08019002e01bc93783e082670a641cd82c10c92198ca05863f20621ecc3b2813313890a5e33182c1237a4314324866709fe0fcc14c85410b5218442b682a9252252c418d9063052e453ca13919b00e2371c1f0811910aa0d64983864120621ed43df875b0e6e12246df8cf3066e1e642ec8b38a52315b4160929103b2050c8cd9252a523052c63a81050de64f62937cffd24b3013c16c51bd8532117c22890c50c92199c1f990310f7a1e049ab855a9ff73feca0e519b83fa0b648bfc0471ea143161d082989e1b11442658ef1a53a32126fec5e904f51c9600d87248ed31da44e2c9b30b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f41058d6896eb082c4ec85b316e936d6320903102721ed2505c5b10b7a282c4c8913d123535a603789a4982b027c14c4bf980de266c2d98aa296e314b40968f011e363d3424f4b6796ce29042ed8a4a96cf17742f18b5696430c743e3420b841635a2555d27b148e17745b84a9f8bde2fe2267c377058612ba105c4cf281a082a522c26d182928f6294851d1555133e10584cf0bca4bfc0378d41075217e4849843f0c21257618c8a3c8fd30c4c5b144cf9ab650346ad866700de133c6a09286899f356c2678667013e257432490310f7e1cdc3f487fb0b7a37fa3f4c06f136216f45908a9f14860ab49cd44cf9ab601bc3338d41250e01bc6ad8d4124420d64333809f0fd21a143fd85bd1bfe133a3f4c06f1ab63504324922106b2199c04f87e9206216f43da93811b6a1d6c8f88a450bba2d9a6a0d35f03f6488402885410aca19846a083a70652529c31f84771ff937fe18c8317131126ee783869e8fd3356c91083590cce027c4dd8987121626d42ee83190fd1379e18a8a2e9b6b4e0462c4d6980de4d3a6adc06f269e082e2de820a9a8315041d293f09a1f15942a092ff0b064d0410a840681c316040704d0386ea533a14ad0ed0529336615687e0989315941a3934097eb11bc2b283f0977329e451385db147d0d2e6ad837b0ace0d2a5c4c4770401101e1bb840696ab3f2484849e38bba31624b5c9dd0a52244a492c525122124562b384fa837717b482140b58c5a18ec3198639054204140a580cd037602d214ac21b052a09d215ec4df0579101e2b2838b23790ec628e852917110bfe25784a284bb273c2d98b5484b72dd42ee8a4882874bfc2a085830c7218cc31693c482731e64a6585dd144d04566da802a813b151c308406f813a01bc2f28541022a04e41bf945725fe4d7431c856903fe12bc25186911ec601bc2f2809d0272515c2b4837f0c72150497f84af0946145478684a082730454037809d0cce25ac48a85e50a82097410181ff03f6119c012825b09fe101c91a8b63027206d417f947d02861a346818581103e058c0eb8194827317941d889250272058c05680c5140124968dc81d7140104e6004813912490ec62f28467004a11741d849258a864a149c38eec880f01bc12e820303fe199c04e8915016204540e3825b09fe19244b58bb90606508462c8ef11d86379c12f840684b701bc2f281150cca150404e8bf504ba080c0fd8467028a07fc4b5891517723bc42288925019e096a233c541189109762a0806f0bca02742c5838327f20dc448a8f55022a09742e58f510f36119a12ec66700de027408a89e309fe19242a085e50b160e0c9fc81c7122a3d544b58bb901620c0c1268c591d86379c7588ef104ba101e2038a2693c701bc04e81150a8217942c5838327f224544f18f55028a151c23385e50b0a162c2a3862d0a822fd449280cd019e4f7c13c825a9893455463f85829773278428f85210b662772492c92501a2086c90a49258a822ee43088c7512492ee69f5914b061d2c9ea6b860c93c717942a0858b1eaa45524b5c2530b6621ee26f84ed10f52496a139247061d02d62b4821b0169119ea048c4e84b703340ec93ee822b199c037809d122a15045fa85e522c251349af835906e20f44a068fdb26ae25ac1d084ff07e61c147f38467022a04d4348825b0be2249212dc5e504b645824b5c66700de027448a854117ea17948b0935f06e23f6ca0683d1289a451c1d084ff07e6071c2b286630e0a3f9c0848111022a4a14680886510e2219c62d886a8bf7198c2fd82170b51257e26f8a4e925f321488887b5245e293a492cc8524621ed49178b98922b356c2b3837b08be24f495485e5040607fc1a582f3100340746b4434b884a20048498dfe85e702a48879406840319949ff411b925e178c4b540e1891a18fa04ec2f3013a199c037809f0bca0b74324834b0402220427690310f7a1e044f18b2701c2249448a85b3107a046c4af492580de336444084ed0e0a0b0497f8541230a15a45d984af028a3f6c16c40e18c9240c43df87370f6a1be4160806f05ba2ee4655892501c2317408d4bb98932253e168935c922b243c99b89d2840301bc1a5809d0c920bcc333809f1102071c10084ed1dad0806440806f0bca336416f81c725fe199c2a084cb0a0640c4332846f0f7a1efc3c0873713c624540a2894f1cee077c0148049040231246ae8924922b179497f8541061624547d291a323f1278e2de85b126aa278a1a5c09d05e6199c037809f0bca15041a589ef1772220466c81c70a0a0b0468785671a824a1416c8fdb028a38026a0c2d1286a162a687c2c10e0a1614a16863e982b106c3084bb9813a27bc333806f013e071ca084b27964e26fa5dac66508de167a185c63b0615253e2a0858b0b0a0e2c63f49158b16161424686330c7618b415042f3982a234c5da809d0cce01bc04f85e519b21c146878e0705e60bfc48a81fb04062ee401283ac924b253c49291b1121d2ee62a08c7f1ffa47e248acc151a1e199c03785e5013e2ed44698e0705e62ee408282d8899f133c48a4d0f80de179466c809d1102199c04f81c7176a30544698e63250a0b449e4858a99b31b3ca15858a910322042d985bd11b1220643c85b11101310e1c28cd923c10c2e316830a982b2ed404e866700de0bbca0f85e50a8230540a28bb90d9e) (ReplayFast.packedGroup 6 0x2fba4a2c945159d28c618a888694532b3418a8a289447288c8b4935515d9288e9aa8af0943f22bc18b885e943b218418c8888941324d418c8a1293df1a14341811b15fa3e6c657928315e1278e88d934a93af2b5c4a8c3151465249e4938951063228e2493c315062e249a4acc9d7147e0c644ac49d7862a0c5c498494192822b2a4e2cad7062e252a4a0c3171281269e9de8ff89323013c1ca497586be0d745744629959a0c74541423f847e2dda23ec6410ac2422423e862892bf07bc9d0495da2363d1c12c8c6c926f054c740492d83de0b4498f857e924714748c1491b9236149c28c893892372ad428e89368b2718f481185929223147c55b4593858612bc2c993f09103145c57b446d88da2cd243fc11b225521b608d8daa8ec70d6493e46b592920c5c56942938a5a0a4a301c52310d917fe2f98fca84db09b471245aba06246cc3da82a90df21d8c13d45538406154a249c5eb1885124628e8b7a85cf0b9c4ba852512d90b9e29385291701082e326864f1579046e105806f0cce150417389910416046c17386b5028617fc249849109e601bc33383130c0512462d586850921180e3018e06892312444e28a088fd313cc65047e186fe4d7235ac2e7041601bc333854113221ad23e9c1c71d9d1ad6173811b041601bc2f4944b0cce0c4c0e38a2306523b3a325c4af27b116ce31e86310d9644ba249c87f0926176c50385b3178117fe037866714150b9e08d806f0cce282c325806f0cce0c4c17384ff0bfd192e08d806f0cce282c4eb83a1041517fe0378a231a2d16ae24886b52502124a248c4910bfd13ee56a83151461119e1e784c885470a8c62c434b9c3633fc74341399bce2b4a08dc13902361794037820b0cce15041a5936927f207ec23380250fd10d2e31d82c3058a2fca09cc13913ad0a4e09693aa84b724b44ae895682872fb4a3d81cc8237096c09c820b0236132c30185410bca515c97f84fb0525046e12d81390c92082c2d585e528ae0dfc31c935d0696050c28a83030235050e0a184a28b5704e4324820b0b56248c496864b08be287c08d464b925a01bc3e9864b13dd0d2e22f834a8237444408d85b30fc236d44f285e313251f8648885db12390a8e48d8aee84b70c0c03781390416096c151888106964b644af87e11c5d2206037825b0cce04e472383030c92082c320845f25b2257c3cc87d70d3e22048618a1c9103137c59d425b860604e4105825b134e0d2c96c813900de44445dc87d3110216cc48d8aae86970d2c179893c934f082c228845f25b23bc2440c64113723c1c4d390c91309096e181806f0c92278c12d888093c70c0c105845f25b2294c88842f380920bca158c4ed0561046e08d891b1b6a2e5212ac12d253d04e603782550272082c333854113230c4c4c5c12d16ee25ae16a825987020dbc9f8425584aa082c954935704b10956105899104a924be2928a928b6f148428f8aa884ab0964105825508be4d5a12ac25914461a1410583a11f9a32143df873704aa442c2db48c585a60b6c09493f08b8b48d416c45b1a46a4fc416a425984b2082c037896b12be16c46a088c5057a296418a892e8b6316c42e2496b84b204e4105806f0cce15044b5922126be0dc43f4496b94a6262c32785b118b1249653e83151421220662c89ef0a7d1f8632087ad1f92199c32491111c8e1f84978869e84b3082c95482590b63292418a89e284b301bc10592a908be171429f896b09be27ba09cc13904160964a268175143d153e342854e84b304e4105825925524b6212cc1390cce16c449285b904b116c62d8813884b71a144a987d304b516c610585b10b72220212dc51f04b5287e98885b912d31484291891084b309645be852912e50966293852512d104e6181825900de350410592a924420d64a268139057a2964462895f125f391466c41398c8244444978c85149e11ac23487b5176204e44bc4a1d8f321cc41fd833893df1f4c3899110910b221445047d39f861efc39b8fcb25e24e6a389c713143a176450f47138bba1784562425980de199c18982588b8b2644888453f9b464bdc5a742598e260964037832906060aa429f820b0c92288c2e285f119121f4c5f68a528b8b50bc7a9830305523ddc32089e314923f742f085c5162914fe4f78259860614fc12c47d38c82192451187d28a7f508429f82d284b3288c03783290c82278c5248f611ea609648614a2380de288c7834a49935616e456949ef8606082c03789ef0586465489789910be229224f7c2d313de0b52524c06f213e3f34511c5b91ec927be379910093c7261c2dc8a2e8f1f0b0c3c7499187420b9a4c5c06f132e16e4544496ba74629742ee8ba8924b25ac293892491b32cbc2948956910305d4a64464b80de148c49d45b182ea20c212ed2671445096e03793a7156d082e1058667182a16c412d820b14ee190486e8bf904ba192c2d9898b1aea1ed47ec88808c97082c2d88bf904b6097486e8a770c8229246ba87b51fb2236212dc06f041629dc2d88d5b1322096c32585b32702262c86e8b7513de0c644f1425ba7022a8c12d937516be193c26f8c588b63082c53b85b10cce305253bc06f0cce0a64505c3132421264629585e7070a46dc9ae8143824e050a48dc5e30bb629da2d8c5b10b7a082c50589910632246a505cd690c9e082c5054d698b62)) (q (ReplayFast.packedGroup 6 0x19ac3da87870e2611bc3ac876120b60d648b488ba8ec3200c327811b14a61d848954803862e0c5442d4759899640f2389c213054616dc389811b0c9e1d623b0c66b22f61ed432087278e4e532c28e88e08e4f21aca1f88648e27084c301c4cb0bff199c11f45b78546095444488c9276221da12ac66704aa16dc18985fe8b6f16dc15182550426046c333917d0562176430183170a4644aa301c4df118516de33385b703fe449c3ce837707164fc45d245b78546095432782130996046c393875908de16dc38983170c0644ac2ec88d68c07145498e86028e2713a443145b78c9e2fb42db876117da16dc43285210e251d669dc85d90eb21d8618b93168eb31354434472790c2232429185d90e27193c50f91828e0307fc1bf879c89b3237c26c88ce8c3321a426c88628b6f17642ed88e284ab0a8c327811b0cd61ed484386670426132c11f8adb07e6095415885d90ac242247e9835903de29241f483611169095689381ff27b209545d242a389da084a12ac129176508fe296825484270a8c54682a3117e046c5f782a3042608fc4a885b6847f046c32786690f6a1d6c1518667062608fc8938c851b36476452c811906b20dd457e8af10a4a122211fc213047e4a5a2dbc11b262508fe151811b0c9e19a43de87810f6a21fc4f742138c9e0a8c33383130426275c2be8b3d147e199c11f8bc10eb229e211fcb4f0a7e08fa2becc850e4d084e15186670426282c5a742138546199c18982130bd20a8c425811b0c9e19a43338313047e177c59880a70afa2cf430c846b169115f60968593278d08fe08d86690f6a1e1c11f87011679084e08d864f0cd21ed43c386830d0a08fc59e8dad0afa32bc5988213165108fe11f93e085470a8c44e811b0e2619bc3df873705461d842db881d10060ab49a9929907f5200e08d82a30ec216dc4018712903b046c49089850bba2072401c9211d22465a389c11b05461d842db89351412284c2ee8c148b6f1d8415186670626046c49788030cce16dc2ee87130bb6285c3acc759013d16de08d8667121232144929181013e1d642db490982361c9c5088315121224448c048038cce200c4c283150bba460454a8a59013e009c012856717e52a56393851f133d24be1518a7c9213177488b481d982a24223b0c6670626046c51186671416046c3b082a30cce0c4c33787b50f0e207449786830bb23d948ed492f951219bc3da90870f0e1584967916903de0d645248a831b5a2a0240ed3e103de486454447618546199c189811b103a19bc3b087b515321d6c6428d9b23b2296454a811906b20dd449784888ec315842ec8667062619bc96787b503de1e1c84393d927c245a408c8a9506b21d845fc4c918aca1fb2644c6cf22ee4f62642cb7722360ddc52c4c7980f20abc8bb937e98871efc39b92d49883082438e4bef8cce2b561898a228547199c18982a30236288e0e38eda8bff449c0ff8d9b23b20b4c2678a2285d70ddc9f842a385d6199c04f866706260bac3ac898b1416193c5f7811b1f0213fc1d0926b1e722b542ff913f05451d66557875914b10a8e27d89e1054517fe2ff89b8981b0c544c34ad595aa08244d54bef8bca199c1899138975304ac0928c7e94474f643c7917f17dd25d618b919692bf481c78180b890ff046c32786670cd21ef43c087b50f0e0c4c88d93e1278e2ddc4c581fd27e20d641b98a23269d1c9e9f0812d18822dda175c2eb0cce0c4c08d83291eca3dd2175c5d902360bac3938303298e44aa393c2eb0bb2046c3938fc30f7a1e04a63912b19621112393c2eb0bb2193c3338313023619a43da87bd0f0e1b9c90c81ef27b20b4c08c82c31ea2011c5f7847d01564c848c18727143e2fb49a790fb13551c9e0e385431db214e44a2447d8bd2030c15d909d04e90bae333811b0c9e0bac9d081ef174a1c9c98d8fc30f6a0afc9ec811906260d645bb875b0f66176443f847d220641e4516487f8bb228a42a7887e8e4f199c08d864f274207bc189931b06b22ddc7e187b5210e2ea45fb8975118a4d447c0839909fd0bae32786670626046c33482eb0f6a1e1c3ad921903de4f6408c811b243207bc9f08acd22064de2175c11b0cce0c4c327895f0ac2176433487b50f0e421c90c916903de0d645d293d914920afc1618f5102c6063460683290c9e19a43d9872705d618a49448aca85d70bac6828d6e92bf257c9f04c158a464602606c9c3251227025fcca4915252e062908b809783046c28f89d7230527be4f78b1497730c545134bb387324fc25d4c5d917512e5689385ed0b0a18ec5ca4ba9a742158498d819783de0d645244151829e0544a3c8196972b4da49fc4933862e24ca490c317062a24825bacc990d422dd25beccb514652dd648a922896e30ca4368479da2b61e7413f863b021d24fe06b893e96c715945d949db89be3e6a14cc29913b512ae32984aa812f035c04b420d803e083259dcaaf1921278e4f183429317446c4c54b35a2362dc2577c56d24552ba60db90aa958b14b478d4aaf8ace340a551c0811ba929de3208dc8807f43fc00b92790d1a00fc0208cbc8c33147c63c436980aa41d2018c03106d1130e30c84c28e17145c38547018a3e1c0252ec2c1227524fe01c8c0c841b006449f41a5844a0832003c1a5000d1e76893879c94b32d8c4624a49a4ee4f2c6234a39809e) (q (ReplayFast.packedGroup 6 0x33fc1098b7d0cce32d41ba8389287204c4085850504010b9e1738bf9149e48cc52885db14d933fe333835916fa046c2809287287204640e3866f0f6a1d6c2a1930709122e647764cb58cce50f49ec4b7d82360c0c5ba8b7d18b3146c6d54b7d96ea0fae5be8cb507d521f626b93368b73460c62c93b90b7221f230fc61f0466089c6ab4cb78082207a56dc22d1e4d11b63798cb7197a012456d4253823611b412991808017031c04580bf0192032c8c680710015086e1a68c3083cf079c63f80c9043533f6045800a8fff021c7a8400b8a82021c0054253a3ea094a005c00b10221ffa441c34d13210b8e1718d8090fb21f444184d713f9336648f89e7012a2652668c317218530c60ef8c30996f1f3c9ad4c85a23604b496f838106de278e12a802884db012413640e193c6321459a8343059603825e2d2d3178926464c88cd105b132be18b890a993f18ec6e342498492319c3c74c9983e22872249c31309252f0e1b08bc298d7043c16981f70ec5310e27684d5116d30be0fd8bf290fb13b426a887c84473d2478e8c2f044645bc7b449df8a2e14844ef42bd857a27f426689f297f703d42324bf398fe2fca5fcca4f0bc617749198b8a97df04bc9754929997a24a49b3496792ce2b625f4d25328a52f9622d861097b317ac31d93f1071216225e3c2a925952f0605f80748f97190c3e5496b89e611bc4b584a09773378c7114bab8a0a507c9424967862e25323e6c0290f9a041426444919c3a34ac0a98e5285cf1904635866905ce259c3da917b09212e9614482871e792cf67168e2a8f23049c0978029069a2cf228ec7910f59146628c85270a3a296a494c04b15b5146649485191255216e291885a8b9f4c042f985cf0fad2e4e04a8bfa97071c0c5c34b818c8652da553cb2b154e463c4b14b6d96f22d641f38b6c91e734bc0ab8e5691b7236c5e3815311e52dce24c8b4a93c3278451a4b53a152526c3064b4f96ca3b8a5a5c85d10ed2d2676e83bf1a5d2cf6097946885d70e2c1754a8195022b2e18e8aca96771414a0f8f9495b732f405680c10655278618a8ad88c0727842f9860288ff1d445ec8cb70f1611fa54ac27903261a5251fc643147d29e65dc8aca94b3195434f8db90fb1291e8eb8ace900f201c5a985e3148d28e6a628274944f289c51c8baa947f191457c4a3986b60d7c5c94a2786ba0d7c5c14a1d8c864b12401c80314391c9e3938d2c942f4974293851910d528262a093f493df18dc4c2c6cf22ee0b624b2d44904e5231646281f703fa16c24a8ce191cdd2186346868b0056529c430493797ca2532167c2cf192124d679d8f2d0d363cda497cfdb25fe1a4c78049239c9224dc6cc492188de48122e4cfb10b923d72488ccab03fe18ec9b74909984646fc306400781fa001a47dc0f51d55234e31d88d286970d2c68f486380a2218a448c347202110562848d8e8787105495d827687770f0c44883c707760f046c240039ed23aa47ae8f951c92000c70848e3877a347a470c691285111d640984750051236e6a48d4d1c850f0e44883c3077a0ed46ca43c39b160f0c7d0489b80160f1c67e488b9116298c272889a85df00941c942e185c20bba46bc49d0d261622469c5e50b11233e461838d21c22f2c0968ac525fa127a05ac5650169224644888cf076e0ee46cc48cf9b220efc7d948c38a5a14bc1c648ad825a0e321f2d37707c9229e99f860c914317942b485888697376c112834a85c734741718d58903b207446d4763a7e21d8a40ec8d3103910ae295842a912f3cd40ab8e6691233e9c7ce83c51b0d21fe43f8d671a8a08a4785487f9e4e2dcc77c4877809e0e4a434c41907191c9e3938ed490cb0a1c1478d60882310449664863a75a0e4a430c42d229117262e48fba90bb009400d81309097309c805899c8a5314a442583c5076e35c2425cd7707723dea40ec4eb09a623ea3bed1770d9e0b6a3b1c4af05a91d864cf813713d11d6606891228e4f0ee476847138c862fa2294cf7f1ae60efc7bc4493a3b207fc51c82da89231a14249849112c9146e85c85290a36251a350c4e926aa1df47e2464f88fa02ac7a84619926629f2301c51f170117fe26f94328b6f440c91981190ec5153e045808704f11366237905a832f158484481972431124e2ed928e88db137c51443eb8bb6289a177cf0123860e2c9f242a3a78611b212ac1f70b9508fe5578fdb1675084e1098255047e13b4456423f84aa084c151823f09be23c211fc2550546084c2658667047e2334438864f0236310c3354255842609545a582550546227c10984cb02360fac24982ef1142176c301885d062e47aa249c2550546084c26a88a487d70954151889f0426132c08d88a90bfe217418b86490bb2460c28e88a684ab0a8c24982550c9e084c08d84d90cd61ecc3df8fc90e6e0fac2a7806526a621d22a7c88b256617cc1d0889687d7124c1f5821289b30a8c457449384aa084c265811b054616dc38987591006124c17784d90a9e44aa26cc5dd0bb62232249c64f023619ac3da88030996190435086192996124c26c46a18c9e046c33587b522f6200c265864106fe1d842ee912b0a2a127464f810b08e21c9c3508fdb22391d8626a88908eb31c4c15182550c9e046c4448861143a177449188c68e2716dc10984cb166916de15182550c9e084c265811b0b6e) (ReplayFast.packedGroup 6 0x2f2c403821d13a22754487899b137e273c321831d09b92746a1588111fd617d2173c2e713a2274e99d8329038e150c5a749d19e8e13f2173c2e71e8e270c07b839690f3274443c899b13a6214409b84d11cf50b9e17383130ce31a8c16c86310ced0b9e07b91770a862d940e382e682570b2c02881f7025619d43398e3b25a104ae46188cf025638ec3388be6978706745e1819a992b14b496f4c73924605540ac8d1c872f2d6c27e839684e70a6c9388272938745dc0b1807905b20304075941885df005c177494f9386272230fc61f1f2d24be79f8d7f045a3e5a252c4a1094a18bc25dc6910ced10ae0b180ed00f11046a4d83ba872f0ca499d8f951f123c548758d7c85cf3ba47598d3521d63bca07bc31301ee179435182e7271a2e54666852d09fa32ec168852d204a1a8c1cb84bb26ee3adc81342e7862603dc17386732402104427e434b86520d2c1fd885f00c6534c858441192221a8c175838b070a123431f8c7f192a0e5a173c3130d46179407b8cbb05a2179466686a3197607fc33b86310c5e0e5c20c8531192a24ba13fc2e705b21614318934681ef03dc1a184fd18e503de4a7827f062631cc33a858704060b2c2f28ccd23f218e42b38c7f072e03dc20884fd085632569bb814f2156045a5fec0c317f90e5e96e860b072d31ce18986a3196509fe65581ff0c7609fa62ccd152509315e164902c97e715040468bef8116498442b4bdd80e2464c83183068cd340cc02681fb0cd233d213bd097215a09da592c2ad04c90b5e160865f05ae40cc0938b2518350b1e1bf82c70b052f1e3e48029166e49e44a246698c7218cc2b38668881314dc20446698cca1f24334802896bf2d7c6584bc3835a467a5afd0352205299e3328a66928b0b244a2438986ea0e243e44b4386b21f2a59cc9cd062e247a598c12717dd257e331895e82bb190c0ae48d9a40e02e41ac83e30eb90c9e32f832709ea19f2193c65f11b10b5e16082d720660c9c0fb8c1a962733b481a887c95db36b43bd935488ff190c23f49c393860d7c4df42d785822c4c57682d70de62c969be906720ca0c24066814a96270b0460d90330252048c19a937c95db263c193c327192a4ebc9be432786120c1c193921e8003000471682611c6d299e16493e6870f190c2928bc282572fcc932838702561292506cbdd072212824c0cda1212125e62b8916d06c22d7a4b6c1e91471257e976810526f9251623b90ce9283022c0438276885b03bc21648d9858200740638d3d16251ad6091895e8d43033406785fc86fb14bc051837c87d3199c27683e88c9b178464c45d380920b622dcc5231b5516ae2f887f889cf148c99144d58a2e148c49544898d9a30fa204c53912f108ee085823b15da082e085823b091213549888c930476042c26a93110912102410586670b711356085823b0d69122620485e3091208ec085868109aa0b042eb86830c92139c16c93b9023216ac4a444d580de2d0c32684d50a724afa273c6810476042c5068a6689131024244810b04763d9410584e7277240c2273c68318e51226085823b08122d0c7b2910a88131024085823b2622046c244440984260b0408d84090476042c34185d70d02176c529898118260b643da87bf02321be439b84dba5322f1c0c044898d6a36aa204c10b0476199c4e484091192071c35084ed164a13cc76b831300de3bba204c23b02161ad4085823b11b2192459c8957119243cc08e947520621ed437c875b0812122211dc96d128225b410982c105b2139c09784db16620c0c50f89451f8e1ed484389c50bd228e411d8c5707ce111226dc96d04260b0416c84e7025e2cc4341806f0606287c4a284db0f6a421c4e285610bd228e411d85d307ce2b42598cb3109ce084c4b682c105b204bc237866500de0c0c50f89c509da19bc3da878722d20d6493a86930d1a28e40f486038c062ffa273c96d042601bc50f84e719e52cc6109896d00de287c40489c509da0d748c5448786c2121a4b6c96d042601bc62c496d84260b0465a810b0bae1a042ec8a53166225b4472864909da0b6408c85aa8d871b0c8bc4cb58a42084c2ef8c9380de36aa5fcc1f117f12d7e1ae8b5e97f302546f645978b5e165a12ac01904a92e260128b8883db15b40f64b9583fe2e523cec1ff0f392fce23892569753324c66d4b7da03a00ac22592628ed30e843b44b75a896343a527c65319d100c61df80308017005400545cb804a048c2e5470f86c215fa057c70f24ce501c0574669828a0a82301c0470c05165631985888927034482f430b842a0c3a163c63917525282129c52d002e04ac65e41ed858e07b2100c30b0b0903b6076827a8217094c89385c50cce042c1608253224e18ec13f82eb0925042e12982d926be199c3348b75127a0a5c109885d0262042c100825305b219a45ba85ed26be046c2c58c130f6a1d6c08c8359260e12242ca466984a60b642f6829703f23d44301ca390e92030c12742018996080494345c585ce508a129d35f04a50b9e31d85670ad21712129c2530cce084c160936905b2048c04f94231eaa2fcca1b800b18fd094e9af935d149e2df4333811b07060dec17384cb28460fcca1c8131020a3fe429992950c060fac12942e7949e046c5be837b06b20c0c32486690f6a1d6c17345958cde1eec3cb864915fa165457d4a4fa6ba)))) (q (q (ReplayFast.packedGroup 6 0x1e46a740d99bde10141ac845101b2095c75c8753080a036c14f825109110a7e75c8753080a036c14f81790d9a2f7a14fcfeb1d71095e0468425105103662058d4f1e4637bc61084050d8e1d5417280d9208a094412b8ef7053e3cea205cdef0a8a010c0208ef71c623ce42ba8447080a00e4205873d07ae0dac2408f3488173ae43638bdf02f205ec2058e92967b49fc7334753886a10cc79d8e711e6d15160758070888f03ac03c42618a823ce2075c0eb189237ba075c447017e031407580c31d7242dc7918bc11a9e2fa42a282610ea515160758bc11a9e151479a80c1112e056471884c5243d111e0758b3d1e660ff42008f31080a111c7974c4981ca3ae22a2c0eb096a1514075cb3d1e66031406080c31e6e10cc75c80eb18a603c46a78def1e4631245f48b3d1e6603548378c009893030406180c5167a3ccc75c8c531bde0ff4200901f1e610fb629a83ec84c3094413082571dee319c7904c218d7630068208fd497d32cf47998f39078a353c5e0c0eb1d712d7e34d8f2c969f0efc79c4b498ea6036412882571dee0a7e14f8f20967b03cc75c4a9fa17e41ca4ead30324e51ad622f86b493a70b7410948818366467a28fc51f1101274631b862b062234445ee82de939f197c97449bf8c6626fa195d2ad0655136e18b87370dfa136a4e1c52d025a4b7a4dfc1ff284526768f686949337145c6d942c7858e027a3fbc7f7207d26168a289509253084c547490f8a724b0484841178c7218ec08b48f38a46156a000c001167922b60418c0082d350c40b448a78802382207bc01b01ee22661578075018a03bc8368860911b13845af487982ae0ba481c833a904b07fc08548078622002a3dcc65b20d21b623d1c11b25191cb632d86d98d46002c33c430b8c7a18bc1854015802a2f02359c5e5255e0fd233ecf290cfa08d41168f248cfb35941158d508c6b0ffc69f8341190511c636789c288c33b241158eba86e70c5498441cd8236084c33181cc83cb14b49df91ad08e624a20e6c12d039a14b42b8866727b211b4333812d04264f640f782c1223607dc64a810f1f820d649df84cb07ba1b1431f855d06e507360e686390aba18cc31d8c8122361ee46fd84cb246e0d640f2922d03de0dce7e8866e83cb15c45e48c6c839b199c0e6847108be11840f2911b1902503c10941e586e60e940f2446188be320423080750d8911c60e68c810bce11c40e68c21042511c634486c52042185a0e6c5e70a5a11bc2388635264e193c1098fc1042a40740e693408c9f021c04684288c6b11bc31e863508be4f022c3c1571a6d15ae61183ba86673b341998ee4898f17643219109258e1d441ac81ef0f46292225fc37b013d11f626684118a72147c1a5d04921210d0e1bf8342866307c44d44301865200aa173c5af0abe166213fc4bf098e077a129c65d0cf90836351903682571ce4927411391e63b82005c00b06521c44015400b8626002c32d830102262cfc09580e10aca0b9c106827e82570c041898113167e002c2c38253167e196c165834b00a204ac102833503c20cc21a5d4a10c720b9a129cc6d1e8e456c16183470052012c129419383263c5c7b3822f1b01064e2088d6504663c22089c3130016196c0c9867502260b9c31c85650ad6161c1a5805107222a7c5e4434b8626064c180800b0cea044c17385870ad618e4165865b09461a4c9e088a685cf0b2c32d833120d603444ce4113a482161c18981930cea0c04005865b05b218f431d8113068e31449a080d10d95044e162814d0586470c4e98693022618f491b863b038e196c950832905ce0d2c21f8465018603d410c881108f90d2e19481c70db2185c10c91af069611f643a8f07169242c2173c64f08fa09d400d8bd505cd161e27e8192841b196c2c38c49041a08640688c508ce74f041dd43018602064c09684fc882308c411a8d42866318fc1a89340860345dc168800b06260c0400f8015003a032409882190e2a125c1988cfc86030b4416683130016196c0c984fd22b604bc5f442e787524cfc068830083270c4c38a800b801618dc4c280f7865200ac1f1871e801703dc0c98b3f05a2002c5fb9436832703dc063801d029a005403b8541017e070c0c9831301ee005403b82e705a2104424b83310015104618980f7002a01dc17386b3019602fc232842b10490b9e05f80c7038600740a68541002a04c40c9d0b10fcd03de18980f70d46064c16882e7271a1044615861f8a5a11b2208c4fd03260c4c173938d01ee0e34367841103261b3c935933b06522d6c4d68d7d1e7a08b47ca42e783260b2c18982e70ce61cb2173d3c903260b4417391c707590b9e0c986cf16b610440e3933b06523b820c9d2410626064c33982e70d46187c1d68b530d2637da30fc2cd0e59064ea4d819308574f241dd4397912622341f3889885cf064c18980f705ce4e344e1838d09fa1042173c2e7062613f433842e790ba0eb20c9c2e703260b6499d832924da09cc4d685430c3d09ce2f4842a8327201c18986a305ce334c07b947922ee0e5c9c688c303262d6c27e854316ca09cc6cb8878872f45dc40380f716960e5a403c3130d460b9c669852d13a50b9e07b831305ce50ac40389d3271a230c16c936724da26b440881d92029187e5b2861e900f0b9c07b8313100e4e34456480785ce03dc1898b4b0d66) (ReplayFast.packedGroup 6 0x3cc4042802d01d606bc5f08191068a3cdc13e843700be3cb40d5893500da3c8c67d80dd06d1017e21f8f390a82003c75c901d01d61ab48b390c72286015667d89d880773ce40078d4f078a2b7401d8e6717c212e402f403b805a003c6a78f39078a0034718802f01be019c35b90d50d7611442a083471d7203aca0b8e6b03523a4c79b844b06ae015477e400f80f607d479a811f1e664074798800d1c6200b4797803b06820ed41ff848106ca1cfc3b58f39023613c4253800e83eb03ac6e241f3889e143a0eec0eb01122f8c80e8c5522850336a2180df0199069e1378bf083230f1c79a84b924a105b607e8e92819b1b043ab8d3e812f12d42a14055819a3ccc6a780df00aa03ac04b8f2d034e4d343a991cd29a23c8204bc2a5012d03e60068e3101f203ec59e411f87aa111a05dc3bd016f1204468405f80be3cd202dc00d1c6200b425384b9297a399a01cc07f001a38c401680eb01f606a4803827d03b90046284919c801b00b411e83b3016e02ec797811f001a05e400883fd082637bc01c82e51fbe035c6054011a03e047a006c11f016e03ac00684130e9100360758191001a08f401280b7023e10f422f83f6801b016c006801122023432008cf391bde08f41d9802d1fbe1ae437f80d701763cbc01c800d0262013477b88590aea07d40f98095002247da08fc0bb1e5e08f41d9800d01d63cc40b6810521a2353c79c811f0262011c02682611bdd047e05d8f2f01d643446a780331e6208f41d9802d02f2047c6f78fdf01ae100c605416d9e6202ec797823d07663ce41298f3502da011c020804d1bde353c130cef71a1a15d41b34253816e0f4c11e416d9cce05b425384a91e6e132c006901907e505b605b823d07aa399c79880bb1e5e08f41d9800d005a353c019816d038a1adc86a8e6b27063a4a0e2cd4f005a01ac7ef8cfb1a1a443c6f7416d81763cbc0168179127e37bc08fc18d1d7102ee05b83cd047902de646816d1e5e013c08f8f371d7206cc05b81050d56511433282c1183609fc1a6900b0a9102de1308e67047a3ccc0b68f2f1d7202dc08f8f37089607142538ff4816f0ecc01680bb016e10d422a87531e763c8c1e88f3919f6353c83f86b90d7e44643578b49056a141c6f741c5823e3cdc0d9816d1e5e3ccc11e802d01d60f442258f391a9e150406f80d304fa437c0c18e92833f3cd42a88f32823f3ccc08f85511e6905b608f8f351e66017c75c91a101d63ae40d98f331a9e094c0e2411f9d723ccc11e811f079e3cba08fc11f2342353a08fc02d01d6510c35b90d5023e094c7f281c51e6e067c0d781ad1cce3a4c73580ff0a6a05b2129c02d02f20634129423d801a083411e4253981e37ba11ec23d001a141211ecf35001a507c1298f35001a2d6a06cc3fd17a9017e2a88f36801b003479a805f1e6603ac2a88eb920a23cda007c5511d72477479b400d80be3ccc23d80eb0932123c797800f09e603641fe800d032343446a7400d801a00b464680df0066510c35c86c10e761d5c1b2836b067e0d047988f39011a51ec3e085751e763bdc61a85a31ced003e02f8f33001e0ff40c8400f80be3ccc24c8f2f001a11ec01680eb2876353c01994430d6e1ae486a873b06ca003c1a08f310e2252a425384b91e6e14f409d8e66801b03ac1dc800d1a9d036606c84991e5e017c799802d01d613cc46f84051bde04b43a440d980be3ccc253823d01b1064624c81911e5d08f627c84991e5e3ce411e8191880a064211ec02d0236239a06cc4991e5e017c799847b005a03ac00687111a9e3cc41dc80330133510c1ff834123de1ae202fc0eb00be2f5406c823d1e6202641d98f2f068211ec016927517a237bc01c840306ca1d043608fdf05cb0f546a74099805a150c04c423d80be407a0eecefd1d71064675c874d1bdd036602f80eb1d5502ce86f8e6680bf3ae402f8bed005a3fdc04cd3871e6d017e295802d00be12642078f351e623f8c79b81831d26142446a84e909a6240439588f480bf20b46a7802d191a3cbc3048f3919f602ca016ceb90322353c01680eb047a225a016ceb9038e077475c805f1e6606446a78c8d1e7200b41df8f2f24a240ec25c852f0bce399c0a98e3109323334282402d82f23ae402f8f3301b237bc0c88d4f005a035c646903b07fa14bc04c86c70d7630043048f2283bb017c1e98f328323017c7998c3b1d7206448d08e3083233cd475c815528fe399a06cceb901b2063471881911a9e054c733805f20523cca0c8ceb901b206140c68e310322017c79982af07be3cd40aa947d1ccd036675c80eb038a058c6a78eb9035e399c0a983f91c61017e75c81c700be3ae4075818d1c6203646a78153047a399a06cc16300bd025e863861080bf3ae406c8f2f012e399c02f80c7019e06c40ee8d4f112e054c718804f09320d1c1e78c5110ee40441d584b10aca1c5a14fc18f0c01077606c8f2f00f703ac03d405f80be467c75c40979d7230f402fc0eb01b23cbc03d8d4f00be0f1479c405f853e05e46f780eb01b23cbc03d8d4f005a3c8c04b8ef71ac6017c8d39496812f0a7c0bc8def01d60364797807b1a9e3c8c02882e51e6202341a48c010d72446404b81dd1e410b9614f81791bde03ac06c8f2f00f6353c01684010862095a0eec1dd0b610a7e0e38eb884af036c366809881b303ac06c83b30772)) (q (ReplayFast.packedGroup 6 0x287c3cc93170a2e21aa1bac36706ca221a1b5c36706ca199c32083690fc622541b581c50a3e1e64518888886d70d9c1b283690c82216c401879886d3209445d43678c92046c95343658bba190445c85170f320c54457434983ee09ea1a0c9d526a50cd685e90a2866345243d242ff8c924afa172c5051f710b5e18882d6858f48841e7872c856b11bc0ef879084df2fd4137405f8caa017a145c11d11190a1e2928486850b00742e5427f8a5a321212ac01f04a909ce2f783c284df198c5ba4269840630ba130c3b31115097e176862722e5094e27085bf06c24ac211ec6a30e9630ac005857c84674e5c3488dbc841717640cb4201859612da0fac1ef09b5079e0378c1283bb1b3c139407b8eb61dbc03d41cd9dfe117c2fc80b9240e0db48cc413ba72204ea0e2c5e5058d06d61c2852b1f820bfa0d5ce6d1ad6054c71c41a7855e01e4a15842c83432e443dc419f89ea4b9a0c8d49b0a51050e2b2916100da03ac1d38375096204f6194871682771a8c1bd92a908be027205bc0b7144104ce093812f185e1f82058c5610f95025e04b84f9118102661fe820a812f046c09e8343027a1f84a2b863906fe513426582130cde13cc50f820303fe025ca10814305a202c404c81330a2a4e1c09d8f5f2302384c12f8396827b22ec109813d099619bc3de878109e6064447c933710e106462ec8a1f182a217a09ec13d08be0de42f3857106fa481c0b6c3790a5613cc4ae812d066a1bcc91b92b919164294352413d899619bc3da8787027a07344ae864903de4864472923d120904f633787b50f0e08ec0f7921911ca21c42ef912d119904ee45b87b50ede3ef445c412b8b2e1e1490941218be631043ed92b2823f047c86c90ee823f21cc4b184e512ed03e63198cac81d750942c240dd8ca2479206cc5670b11035e11f8392819b4c043ed871c8177039c30940b786622b1a05ac2c51fb62f62059c11b0d8902762f291f906a62c9a04cc6390b02128a04bd457016a40ca03dc46b0b6d01b68b08b6f242d01ae037851f1b55019e75e8d2880bf0c54156805b863a4792016c3a100aa00b416f866900b6003416e802d094e0224045807d010e02342a08e091aee3d5c7be8e9f01ae0a1c033805f1ce63e140d080ff0871019e0458541011a4e4402f8bf324c212e43f784ed1f01017e06580c9074217f202dc3a100aa00b4935906501920b7c3344055805a4d74a11935f0bca0e0c02a805b00be3434100814503cd017e02a94230ad24d7c9ae802d00be20449f5809c80bf01549c8810b26be2c6ca1186330c7200b45bf805f0192032c42b85fd0be6188202fd35f284618e43198b7f00b600b49ae838300aa18b431d8c7f028a0c3c1ce90c70be9016e0168055284615a49af821d1a1a4e44189405582164e444de4043a81e1b2a01dc03b0086367c1178f1e808708d41188d4a80773dac6b682331e1d00b601683d126b900e606480cb0bf900c67758ef2805f2a3c767402d8742010c03882b301de501a008c62909c20192007c4611dc90036007800d1e6d003e0188f2f00220f3401c819e801b3ae401d83fd00623cbc00883cd1e66407479884011bde3ab4025802d001e353c1d9800d1c6200bc06f80670d7242640bc8e8d1d2603f40908f390a8210c401c8f3501d606cc22580d3202e09f426680b2807700b40078d4f00220ecc0068e31005e00c479783cd1e66037c03386c10eae4074a398f30806300e479a801107660034718800f1a9e00bc75c901d1e6200b46468341090202647998f3900623bdc01d86b91fbe01ac0e28def19f601240d3403b801a38c401c8f35090200b40078d4f203a3cc41a08011005e0ecc79c80311dee3ae4075873b21320d941fe84031bde4b5c0bc818502da2c6201cc0110766003c6a7901d1e6200b41e983cf1e6603347974011801e353c0088f2f169e00ec79b803900223cbc0068e31001e353c0178eb9005a323402a805b201a1af4a2194051fbe3ccc06e8def20763c8c20f805e80ab00e40088f2f001a38c40168f35194202da01dc03900223cbc0078d4f001a38c401684b5097a3cd425080ba80733ae401d8f3300aa00e47fb8f3680ab0044797800f169e353a01cc03b1e6600e41d4801b001a38c40078d4f005e3ae40168c8d00aa50147ef80dd1bde3c8c80d805f97e2071202acadd203a3cc421b805500223cbc1a086b70e720fb202ac03b1e6603ac06c403ba03a3cc40088f2f001e353c01694430d6e1ce42a1924f0a6e3cda01cc0111e5e003c6a7901d1e6200b421f844b1e663cdc1dc944315ba1adc29a812a80230d1c00884a70752112c79b92511e664cfc9e4800f1a9e3ae480e8f31005a03e401c81b51d26142479c83c511a900e62258f37001e353c25392511e66037c79d842f0b1a40747988085005a399c0d4803b00723c8c142869b084e3cb416e87588077003c6a780df1e76407479880851e42450c1458e4d0eee17da01ccf3b08963cdc75c80eb16be033c0688c1f249209a413b4011801e353c80e8f31001a38c40758f3900763ccc21f925100be399c5eb8def01ae01541e38f35012e3cdc21b81a900b600e436e8e932176004202ac00d1c6203ec79c8541001e353c0168fdf0d6e435409d813d1cd652e40d482dd1d263cb479b866d03ba015202fc43f1e7215040068e31001e353c0178eb9203a) (q (ReplayFast.packedGroup 6 0x4a00ac2c1002a4614332801308de077c02a80ff00620514187852b021a00742518c9f036e452c2f78a4504ed04362f7852b0582049408640ff802a01542f7852b05824bac327860912810156018846f058200547f4866500260c9c1c880550946049c2f480fe80ab11bc16080151fd200c400986650d26015409380ff9cee0b440638941215a0c1a02ac0150cca0b04296846f1fd20c9c1c88031194201549758d3d09720c3a02ac665028a2514574830e80630054332846f064e0b040189184802b0174346801305ba11bc25383a5074e4074a058015094612749319107097243a436790db0db61c7c16f87090da60bd421b80ff022a1b840bb826b17a6489437691212251005602a8541002a1b1202ac46f00261a3498683270722407431982c118d607dca15811505a2029c5e3401380260a4c009810f09e62fb4160846f03a612745b4836f183607ac8c281e900aa15b43ff41eb8cca1a2c3018a39266a091401581eb05ee119a0f4cbed064e0b04332846f230a17a41de41d38026043c5f6866508de1a4c3468388821f13cc5f683270582199423793ab04e61fa45da93bf0d261a341c082a10a9e4bac1de4091a6c65282009c2c105b217a40094031984e415c2d3856e80270b0408780910a9e12bc01886650582004c8c28091069a11bc2b681e922ae335c611827904ea125c2118089298503b67d58fb507723672048c2c100260d4c8c24013806203b41a682dd094e1b7c37886db007a015c0488027067e2ffc86590e90da645e407f86dd002607440e986e1236a1baa048c68906ae0f1c802802b24c607cc0bb8090878f199487c901d18f605dc37643578db60b7c16e84a70b1a407401582f5220e1b840bb86d303a21bb41408bac869b153c160846f093237741a3844b06ae0154931940a80ab11bc8c287a71bf60152018c54f064e0ad4160866508de05140a383c70932013c07683c3069a1e9c1c8802903d249dc13c85c708360a641ab8030878740741e143c788de0f1c34684b909390f1e044866508de0e2425c905a87130e2430143c385be42140154327858232ac16089bf230a17b40ff854f122901d616f906300e90ad61e182c1272e13d42378b690cca27441888d11064e0ad21e1c4f50cca12ea1dec56f18620e2600c896c85931c9c5fe83e481db0abc076807484e70dbc3f4410d88de128c0538b3f19ee04349799125233e09cc21442a1828a01544a2866508ee441423340558712051433283d108ee0e84164805505a20b7c1504055871219941e88477074201540e3826318ad0ed64e68cd1123d0e260128389024e21da1ceceef0b0e39721cbc4770592299c16f85a68713005c03b8477028a0b2401286650712331c53382df1a8e06fa1c4c01708ee0b24012801d004619941c487cd17122df47f34389862247ea1bed19305bd0de61c48581166d0dd62a08505283e00e21b5c541011a33947be429b8abe16bc3264287853649c413a40ab8b7e188c14340a981521644055430d9772238c68042f18d1a31e4382403f8dc200fc44c428989ae293a11fc0f728150686408887482f707fc169416789ea13e4403406780ce39420abcee71a62055c72c41439a72462472f40fd89ae385205ac31118d213d4005408b89a61eba044d11b138500e67c084a705ba02240458087011a3aa47ae8e11016a3a0417d82f71e923e540ea81a30286392407e817b061a059c2e486ef228200e42c6861482873e0425380b51d02022c7ae82fb05ee2e940438e1105ba0b447a48f1d04461ea47f740b5810e38440458f5d01123aa47c082dd22f21b7488680b51c92050c17a8f9505123fbc1688f1c8287022475491790dc6423c0458f5d1e921a5c1688222816b0b740448ea9010e38440bd90708007022404580871a7a50dc0014097812e0da405a88bb0286068450f86a320d222e444e8065065240fc66a88bf0fae30ac9c685610f0e22d42df88b2834302d445d88bf0bb2190c1b49069113a019432a91f31171050e45780b51176221c2f088750c86050c1b48a31055a068444e9361261614e428f84f5116d06868348368816b02d445988bf05e222e205ac1a11b4e4aa40a184fd012e1f9c2f592170aca2abc95486cf0d8a08fc05a8812834322f40d086511172050c265870a834322f42f988be8287050c4438875012e0da482788af00ca0ca41568f6703b2467c7724143812e0da40a18691209a22e429b867700ca0ca48018f9682870da404b904f00ca0ca466a94cc8277069c362409782760da443a81431752025c45d85af0e2a22f20a1c87502760da445885b5034222f209dc143116a0dac45d84cd0a3e22fc1b4887506ea22c409d88b30bb60de445e85390be617344c083ff121d0de6a36836886eb0da43518143094e0ecc2da89cf0e5a22f20a1c36b11760da43f388b70cba21d49c888b10b6a17949739069028622f21b5c87506d21a8c45a85bb0b5e22c464b88bd116e147c1b485390e2a132c2ab865306d214e4351877b0ef21d6c7e481650d3a16ac45943699182065c45f436580de19aa178c19711821a8c2ed853707ce173445e87152442132c1ac875d116a2ea46de88b105e222da0cbc36706ca221c0cb85d906d1065e1b3908706d61e1c324811b06ea0de40cb921903de15842bb83591e8e22cc4ed88b486f3046c1b386490c82) (ReplayFast.packedGroup 6 0x7ec1018cc3238a1a4c348944b07a60272042c3150535020e18c829a80f701ec46c877b18f902065b285431f723ebc08d8b6c80ff0d64044407d80fa01fc10980a3107d01f641f807f042601f43d0917b03cd01f6072883d00fa20e403f82130aca4d7c2fd807f0236021404190b50d663d6203ec07f0426039441e8081010a020c04c861d0c460d943da876f1072369c03e851f0be2144c2e885dd00fe209440a409981ca20f404280830baa17c441c807d8bce01fc109866700fa15940f1935f244202640758aef06f2494404d82670c21039604280832535026e03f811b010a020c04d40d58cc604241aa80288147079c62f8c62813740747ac407f813601fc18b882080ff148c040808500fe028c42485110eea1bf40bf40a398ba03ec37b409b8fea211405183110146026c040808500fe38140928e9c8147026c06a8081010a01fc18083291042203c40c8315063a3a847058ccb0316021404186a3195a4e3441c8a53104e20fc2b085211939026e072809b0a660354051880e81cb039404d90b30cbe43a403e808100fe4db40918311058234446e88ce11fb640aa072c821013642cc06a880f0102020c40282ad1d12220474a409b8106026c07f80e500fe37e40c28ec481ff035440780ff107a04344108539105e2e4441f851f10561774322880c821b026c072810f021a2064092c18926d903fe07280ff03120494087936d1031049607280ff0312026c0c2808326da0ca476040ff81ca026c07f865d0b1a01fc041810d1bea06dc9268df32496132427b8cd6821b043c0868818821f0c74410410d80fe020c1888df281ff1634a3d409b8136039606a80e50496093406892aa81cb02040418e9901ca020c0408e9b0d363a5c834832881cb1a8c06a84491b9e43a404080831d1203949eb841728c202b206ac0d501fe021403f8aa3181253340c38de481ff035407f807f0106300c9c6901e81ff05cc95690970136043406a808100fe375c07f8dd8821b0354040807f179a06e40d98dcc81ff1a6c6e940d581aa43a43518c2b01f61de441a8537105636c43f240fb906a1db404080850a2103560c594cd010a01fc04190e901aa300c04d8c0881ab43a4a0980a722ba305ca0a824f005603448a440a3904220649b0880481374aec1954099a4f243a2048d069163651ac0e3806f1db502366218f8080af00740128c6b0de5013600982d6809701342f082510cce012c02b806f03ce1ed43c3808d0a5a15c409693d903de1bcc65e857f01460d648e0816d25850236026804b0a5a09442b88667025a11b49ec405780960134128866700ab0c4c2be404b8096242c324804b25f6252a026c213009a0c547178213009a0c544d58213009a09449d289d6809b01bc28f85e11b55012e10985e1063201bc2dc4035806a084c03785df0c9214841819182806b28bc2f183fd2622096c04c81ef0c821a1c3cc87370f6a00d44ab89190486079c49d40358c82099456982ad136d001e0038045038d001e0098313000e012c022801500263184026805515c2256c01a82130bbe2a9a02ac0152632023402a843d08ca03bc16485e906920d3c257404d8096377c003801500263b4c0268ed5080200d402aced519f23b441db8eda809b012c0038015002609445ea80f520da03bc2f48ec704f63b3c6968283009a370c7688c4d1db500d61098b58800f004c02a8313009601140e380150026129c12884b9096a407c72a8ed90352387c07d8ddf00fe3b4c21b800717aa035407a906d01de3b1c7678fa50506401a003ced31caa3b640d48e1f01f6015c6ef8035000e3b5406d816b080209f404d86c721c6050419191631d9d01560228015002611bc650805501fe043404840ff802a3284a42846f0026012c02a80ff029104363ac9013068e10fc1c8805104762a3c76f40ff819e4ddc8d28091188a06bc18980079aba387c76a8ed91bbe3a2c0038ed28123224426440558096004c2538bcd037a06cc0dc83131c3e3b5c6ef8e8b1caa05547ff404b80260c4c02280150026312c0e3804b26a21c9c0748bd48097021ca428bcb00960d1c014404588de04b4022852d0336029c00a80ff1bee0242022c12d0026311402a8013042614b49cb8a8f01fe01142f780a719ee2f0c616928b22b103fe2969397002a027a022c013065214b49cb831308de52840bc801504a20e44048930d008a2f0c70190811ac6254482c8d6e80ab11bc1a394a080633d147a183bf1aa500be194802e802b01541c084f3002611bc1498015003a02fc0638071029200c405f80c7038600740a483131cc6084c3f84015802a004c0fb805506de12bc4b580ff0625005602a838106de2fdc9f28bf7002900c632e936a802b00c40098293002a13cc5f6846f0626197433b868f0711015600987e924ea1a4402a810d062601345f681f707320dac3b1410d85a2372a02ac05501ff19746344055802649d434987e90a9e0c4c018c12f17660b4a00ac01317da1a3493a93350601004e237866505820c9c009801517da13cc018836f00aa18cc2cf83f500560e84332906718320144332814507860bdc5ee405580260b0419380150062199423783a1043500c6332846f24ea1a341d0839918610056237866505820c9c0098015056a00c48c28353186100c614c86cf0d89005600981fd006203fc00a8a6705a2))))) (q (q (q (ReplayFast.packedGroup 6 0x31b406280130a56179c53a4047804650ac1a3925b0582011c02784c1078618fa027c291019e052a023c023003e00641a3925b0582011c02783931fb6306c1888501096e407401581770dda26fc36b404f80460d1c2468499203a18fc12a802b022a42940bb86ed20c6124c63d924302d20a9490e4047809e011c0e3852d207a04b424f82912792124c1854047868e007c023404f812e00641a3925b0582398c6388c59062218fc16884950f1e027c1c940478046006406b935880733ff4018c04f247100860188027004a0b04010835100360d3c01c802b0f4e0d4c59b83af018a01e4a4d8c270cbe140c1dd403980620d4c1a8801b004a008401382c100ee00e403a8b370f4e064201cc34f00420b0417c8c2702ee418c24986ed18f601a4131403180a60c94023809d00a60bdc17a803905820b7424983ab0752163425384b1096a031c07483f1186600c414e80d300b239fc1df8d1a80b301841df8059035203b2030c8651abe07543088bad22ea348a02cc059077e03b47db8f5b087618543839141201a22b4030813e81a701f416e8fa11f4636147cf8e79051e10ec11681a9012e018410840c7808e014c24983a909620eac04e803906220b040638c330c22509c064c0130a09031e37883b70d89014e92d82c100a61c44920802b0ce6014c04e80bf8622140a029d25b0582011c25c84b1061e014c1d3940b0091014e66b83ab005603440df4047807202741888c89077500e604e925b058210fc5ed8c230202129c074804700a6012401c80c9042e52c426081451e0a30cc01482a7052e4caa024c2c1097212dc2d094b0807302745ed80bf087e0c4402480d30a8200e43a78846809302745ed8c23017e10fc08084a701d2011c16080c7028e52c410a85a10b4e4f7423a84bd020e0b44024811f038204a40e3411f82023bf409d41078582142c7134053813a2f6c1888053286e004c1ba4053808e027421f8c2317b602fc160805325b6076430382172962131425c8101062211940e584d9020d014e023809d087e308c0808bdb094e03a4160805307e24f74260830b052e00a2083d41f27ea3b9c1df8d3280a7308c5ed843f05821684a58814718e9011e04e8c2317b60c4469e82f505ee011ca1386070cda004c4d393cc808f02fc21f8d3d013a308c0808bdb094e03a4160804700a6047c0db8107028202a401190a4828317a413b4107887e02fc08f8e611a7a014c04e8c23062207b4014810727b1047e04e80bf008e34f46118bdb023e0504168923503da425c996852f26ed05064a291332299047e029809d017e10fc69e82f7184604045ed84a701d20b043ea811f05a2327c25b8148823f014c04e843f1a7a0bdc611810117b6129c07482c1023e12dc64f8b3102a9047e05f843f1a7a02740238dfd0faa0bdc17a8c2302022f6c25380e906220b040a48b31131e05b40d04053813a02fc023843f1a7a0bdc17a8c2302022f6c25380e906220b0400c811f02521f540a08053166205540d08dfd02db1bd418d824715ca05b4037899482db1bd45728261120e26544ba898882ab0c4428241418282027405f82c1087e011c5ed811f02521f54080831105a2052425884a30a09052617b813a8283027405f82c1087e011c5ed8c231a7a047c09487d50202129c074814101a60a949e841418d260b0400c82f705ea34f408083110282014c13d8b31048e1414a0f887f1bd6261a0a0c10105a24ddc18892271756025a094c1290a161f3c0ca852f0f55047e00b90a4808f0b0402381b7023e005c024850b02e1047e5ed8047036e2fac21f8d3d1846040425380e906220b045ea93d9214a008c05480a7215502a623a85650409011e21f8d3d05ee0bd4611810117b6129c07482c1023e05040a4804705a248d423a829d015105261608311020210fc6118bdb094e03a417a82f7023e050469e8945005201249ec414195de308a08fcd3d18462f6c6d4859d096e047c5ea901b083a483208fc049008e204462c887481d3163416e871f066a502c05e86e105ee1bb436d828101d21b4c5d68c7b039e075491d86ea81d3454463d40bf820210fc07480f5017e1b54a0540bf98462f6c1608141017e051483194b0817f02fc6118bdb0582047c01487a70982418c185411f828203cc07480c1017e04046118bdb013a0c44160814905a230e483194b1185241ec6508171061a047c777806f162e16ec4de414981e603a406080c3017e04046118bdb013a0c44160850b00a62cc4910845b04761414a0f8a271dcd050607a80f301d2030c05f810118462f6c04e8311058208542d082fb08ea1fb425b81410a16420412481491bd628d4037839d012d052644d826082830bec079810105a204ee62c8096813b04ec0a0925b18462f6c08082df013a34f41cb82c1042a16842d380290fda3f3c52e4141a4b6308c5ed810105be027469e839705824bb426091451cee0b4a09dd25b0a520abc03c80c507560ea409d9063013b0b04652809d060d04ee062906310c104ae9358286824f0ebca4d90a916a60344062909a824b17642f9812a821f1dcc0b2410d83f217949ef949d0572183a07fd21b157503ee2f3852f02763f5a075c16723d103960728229046a3d22072cadb1ed1028e1168e64813b13042d3409b934a27e409b82ed0a72189c2564099908e04cc1bf8ca305c2) (ReplayFast.packedGroup 6 0x512c1d089f314c64d8429c8b9c80a748841ac85e500c2014c28f944b1b4e027c98a4061a81a4d249548da700c217749f18a630fee29ba030d40d14f6283c5df936080a7014ca068a3480a70c543438737048626f2027ca0b163626544d48e8f0be6283a023c09f003a071c017c313005d010e8348053008e424c35185e5009e48842c1862d1c7a19dc1e9804f00a61a8c9108042809f014c023806103b20cbc84994a7009e151a030c053008e07641979093294e0184027c6a3009e1c549af8565040244da030c053008e182c96e4059a3720d12029c5e50d46185c307844300a632ec38a92e70cee19fc316865f0b062a7c168800b20c236dc28786a1029e072c62c887500ca19f2029c5e50d46185c61d860f20d22a7c029805900c20f6400584fd070a126475b9377029e33ec7d2887480c31a8c2f280f90b0501662f286a300a6183c8348617088613dc194823f1959014e2f286a30c2e014c27b84f500b201b420c916080b3179402c841911c101662f285830ace4f6a029c5e50d46183c8348a9f0c2e30ec027805319f6002c6db86a123bd014e02386a30bca183c834804f0a2a185c61d84cb08a2110c333857110ea014c1d98db70fa20f642c58583199218b435085fd0cf2053c0e5827d1e0e261c16890b10922170c86687830e460adc18a904a80a741a4a4d804f858e1c52023c5ed19521a8c2f68565021a013c89381ff0b8a4fcc02390f4809f1a8c08686330bda4fcc669842121e901261108d6e808f106c05d8c4e80871794093890907462abc5fd8e3c80530ddc06c402184da039c873858a8007159400194570039000e2b2806f0cce042c00e882503f6154c01082d109fe0fcc724800319de0e6c2a180291f7217049c38c7303ae3bba01cc5d9154900c603e8102805b01f483b402b9f4a025a010c56523f2198c60d83d105be0dc4010854107061f247f38565079e00ac7ed40218aca00841e791f88043008401692a9203e3df40188f7f198a198c2b285a51ee63fcc01c81bb010e229c4274039a44216341e88d77076600b42d2800d05ba00c47bf80df034a3c4c1bf8f811fe60e842b285fb08820af46338cfb1eae461c30a8e0921821adc7ef40318aca00c2016c0210aca198c2d48aef042e00b4018c3cd23f100b67bf839b0aca16a4954901f00620f3c1e8802c80633df495485652902160c7bd87210d1e0ffc9309137172d00b62b285a9198a3fcc1f0838317de010c8aa802b822204241f78096804300b4954839f073600847bf8c43076615c47c083cf07ae3dec6bb83f70066037c31a8f7c80430f4c046401d803a0084018802b20d21b3c45881c70072012476d8d371dde0b440ac8e28807303242814031803a00ac3fd9069004207bc4d681c700624b845b3895b19262cac4b18b59149a2e4c5924031803a00ac01881c7004207ec1019069135a2abc01c854100de06d45958a4d16f21414a0f851f0bba31bc9b84039838e288c16891b70a0a507c7774031a0d200840f7801d15c22aac57387a325ea00744d681e70f461efc2b087372362292a015d06900421b3c018906900de00745734021803a26b416080391a220b648bb804f008e17a40158c6d013e1414a0f8299044600848768fbb04ea181454a402b807217a402382c105b245dc688801d135a014414a81f9131e0a640154051838e17d2027c2c105b245dc688801d0d8a01260378ae6808f00e42f4854f003a503457082c105b245dc6888c1b116226b402481c704c617d439282fb042a12bc43b8505283e011a024c2c105b245dc688801d135a31b4282941f05e2012410a8aef102218040c785f4809300e4a06866305820b646368d11283e141417888530bd2153c42a850b003a2cdc06a8c470101011e364839c8073344400e8ae7003a042c570804b144900c600e88b10d8a26b401c8031103a40f4a0f40398a061414332846f0026248407093a8806336647c082d1167e248c77782fb185a46e48ea80e480430b041698d1105b20084015c01d11620b0416c8d1105a626b4009812d0a0620740e3822305f60e72010c01d116226b4282941f1b32088c83e82fb05ea3da41ce8b3b01e2072c0d9869b05c9007e9d482d8803b00ac00f802128560d1c92d82c1007200740188d3d1ffa4964014403180420d1c160925b003e00ac018804f07560074a158039061e0c2402485a1288e169c18887ed097a011c1208a09108e13bc27187ea808f0d1c1d594ab1cf900c600e8347285600e492d82c110960144018401d868e50ac01c925b0582007400b804705224f2499f80d1018a033c249830f0b4246f41c9838f281a46ac5f24047868e496c1608047009f034424983a71075011e1a3942b00724f7400b801d05820eac2b282ef002602a48ad4039a4b60b0416f8335061e124c1d583a9094e03a2015c021068e496c1608039008e051408882910e2218fc249802a808f50ac02784c107860fc201cc6330c7200841a3925b058200e414893c9009e124c2d38565002e04149ea82ef017e283201cc4b90042007c0a28039068e0eac2b282c10c7218cc2d3942b24b6011c82785650c6618e400993a90c9650dc67e4047a09e18cc160887721064f6201cc633068e496c16080cb0072402a00fc021068e496c1608019003e008c02386330ada31fc0f083ad19ae0eac6118be71796)) (q (ReplayFast.packedGroup 6 0x34c02d80c701ca01b40748a1b147a020a074c64300b6033411c831d09aa1f1a073c9ff168a2eec55f8b87063a082426e861b199d03860188c6900ad01b6018895500da41a449c406d922e016c49580d312f6015c9b0823912fa0e84204405b8062015c066806d01c2039407386a32722488c3fc8dbb0e2a0aa42f884cb00b6255449c840923cd016e02d80e9010f2b344638087168103a619e91e70e5e2d5455d405b8a3e47445cc93870bb2047464380ff0986016c15140e780da00c402b80e712aa231c9c88dbb1682021c56640e781ca01b40188057019a488c77f82a90be2039c99e8ac081cf194407280cd00b62a1a072d069006103860698b0a80db034c0368b0a81b72d146d283a1175d035e00d81fd132232dc16c406d8a3600c4351806d0c861aa406b84510062015c066939120d215649a2853916422aea06bc5e90c1a113471e40d58bd241a4666901f060101b601880570cb641a463485e90a62333418087b7229100c60188b1080af00c400e805714060c4c03d4061863a01f202bc057003a00e4069806d00c225ec55f8b4511fa2e7c03184e5023a057c9bd92d480c30354066805711d601b40308a1700721c4c47f40d580ae01b401c806301aa25544a980d71599035601c805700da018c00e80d51272246c55a80d786be139437440d5863a00e402b806d00c6018406683390e661d0c06a897106be13941e440d5807213ac02b851f0072015c0368063019a0c7419c87330dca057c08e806100fa296c0ee81c71a6d01b600e803901a6245c4ff89c713d620c44d1887506be139408e919125a9018600e803901a603342dd897b157e2d1447e8b9f063a139408e806325ca0ce202bc03901a601842a080570b7616d45dd806d23d1015e02b801d01a626344ff89c71346178432184e7272501863518dbd100e288a02bc03901a6015c47e88750b761a8c6de8543270e201c7c1405783ba007406986a30bd236f404088070db2015c66e81c700c101b600e800b046601b41668b3080af059c27a814d058a015c8ad40d38062010c58840d1927a117c06a403180620344109801d08be034c08580d5a5520dec179800481a700c4585804b1459034628d80d1019a21b2068c03115d6178c51640b3816632b2018c213104a2c2c0f387bd0f02199c0188013128e0da443e8b00806303440378667019a147c6d585df128e0da457b811d03ce1efc39b87bd0f021ed437c801d076601bc3249331030220cc4da8af7067a435c64785ff0346036c155803081a3079c3de87810dce1ed43ad86f905ba094406680d10a3e255456684df118e23cc43e811d28de05f40c0815b0d8630fa068c1e70f7a1e040098955118e21f45a040cf8b36166434d8dae819b111456840cb80c61d1a064c2130c92046c33587b50f0e48640f782c10bb21d6c03a80c90476257416c811915d602ac57b40c98c92046c33587b50f0e48642b090870192082c516937908b226d2064c9470c92046c33587b50f0e48640f7908906b201d40bc823b019214546d5831715a103262f3845f203a108a01ac035124d031e5c187030bc2294205fc0990039013e00e804f139902f61b0847e817707441128c1d186d023621a825680a713840294087823a2c4a03dc097007200743be8063151e0ca46b7406da03a0c0201cc01d0071014e29b807a807300e4564403f860203dc3db9198807329fc18e803f010e0ce401c87311c4214e456e806d00862e445ae8052810f1a1453f8655063a01b401f871509962b7c9ca403980da021c021803915c1021e043806d00862aaa043c03f281a1a0c57085d9017d00fe01f8ae280fb190c2f08372807f021c03e8731003a00fc552896125aa2ca2043c06d00862b8403e89ad0b5e1e4c00e8c4114fd01f601f880900da010c5708643003a021c3cc85d9018e2a9201fc01d01922a8429b806d00fa02340648aa1007e17cc4d6804315c216bc2af80bb0d0619443cf85cf07ce02f49c68a9c819300fc03689ad00862b842d7820902422c8c066403f80da163404689ad00862b842d7855f00fa04ac3518aa516d6082401f938d18562d5c5b08253116102ee4d680bb154a17cc2b1808d010e01b40218ae1154216bc74283e7098e2a7205dc07d0b1a023409589ad0412003405d80c7965202fe710853716d502ee03e858d011a04ac4d68209007e021c03685f3100e0114021938d15c233045ae851d0b2d00c629d8030811b01b402189ad010e2b840468085003a28542d78121149502360468ae1146e021c4d692b705350236021806c810f14540368087011a007450a933b013b0ca43518cd30c6e1b4414b8898811b0b7428a807d00da1a8c34a933b065227bc3684087810e26b4036804315c202341a0801d1045023600e8a90810f26b4036808700862b82043c2391591020633b867f0cba201a03ec07d00da1a2c34994cc80fb1a4c345806d270a26b40408ae10c864adc2eb906926760ca40468751010e1e2c04e807d01760ab45208a4b297e08c492f40bb946e2c7c59481f124bd027603690690d261a2c9c28c9b047a201c3e9408d80da41a44ad823d0a3d021e0408ae10c864adc2eb8fdd15910206349868b268601b203eca43055a2b3203ac01d042501b600e935080d3206c0a992090355018624b8fa480a7147c3cc404780a619142f2940d008e) (q (ReplayFast.packedGroup 6 0x1bc0f387b50f0e006c0f7921915f9006e03a800503ce1ef43c08031007a006c43d8cb0807b079c3de878107d232c200dc035000a08ec03782c105b217a4285801b023200c401e82a9006e0a140f387bf0e6e1eec3cb87b50eb61e1c0558acd184a0cec18d804b05760ae45fb85e90bea0b0416c818d00b22ffc13c8c8b27762bd2025c2c10ed2081c57e871d15f500f62f482c105b200dc13d82750e9a46d437a4037a2de058c13d401b8d121a3400d899d018a46e434c401b8062418c883849300e202d2002c213006a17bc03a800506da006c01b845f069e1094211910f01b500de1b692f88037006c013817505820b6435a885c800b084c160803500de079c3da8787000a48640f782d9210e17642b0916906b2292403a81750232147c0188c9319e6338c50f4005806a01d40ba8667042601bc0f387b50f663f240728037000a029404782c10df2147c04a804b011a310c16c89c502320bfc649803d08110256333803500ea05d4109806f03ce1ed43ad87b31f92039401b800505821efc39b845f0062271480e84530d221f44154910f067a0b648728acc800b01d40ba80350bde084c072866700de079c3d98fc9006e02545ff808d08be0012046c03503fa07bc03a81e70f6a1d6c3c3806f06b2012c2bd857f1886188c340848315f900de46282c10a96029c07392772012408401b80c7022a4ab48cf4037811a49dc05385ef17fe46d4297932d201205e41d982dd07fa180422f8aef006e02ec21a84331f5100de7078d951e8a00dc1129268817702ec01b8256817738346848df1051a037c05d408da012029c297817907660ff436f860108be37b478f8f19006e0232073c0a70a5e07dc1688771178630b485a915881cb00d40f387b50f0e01bc2f7854f03de486442040db8d221f42025c2a10262278a01ac04b01b60d9c01a86410a3e1e642ec8a3281b7036c018857114a6084c0f3917b006a190460240e18a5a31b4096846c81b705d403a4035806a28a4333836901b6079c3da82c100de19243c380e105b2046482a803081c307bc90c89d681b7274c49240358ae201d40ba803512ba04b430f40d585ba18a41b08aca81a7177c38740cb8dc2003401c85bd0b6a2c6c1c2838b0bca032c18940cd86ee15942a0942303fe500c648829117b64cfc5c640cb84de2f3a064c35b0071031e346868b17fe504c0cc40b5a4c60cc204ec12d23822b149df81e5119e0964245404d809a007204ac1f70f1d021e69085091b05020e1a1807480fb190c992406b8626071c76c402f842600ba026c70109f24e64026403d8d060602019c033007a349a030d30d179100c6568806b0106021c55f8031173e01845d792c9257a13348b988fc80c301849c880948063018404a806b0106021c55f89ff00621d2c03e92bd26c229a204ac0610062025404e857d0e96201a04ec06b010e2e7c3228083157e27fc04a8a69063a147c1b985dd1779025601c806b0106021c55f831d13fe01840188095173e0274238852f118623f45c3806308ae0d6c6c28eb71a6102560358083010e2afc18e803100c214b43a5812d03ba201c0a8898511f9021e021806080d701ac5438083a0d2018203ec12d09f209fc23993be80db4594673816480d726d403585e905ba01b42c6812b0b5e082418e83291e8101b6586806b00c20c7416e80310cb647a438a84cb00da020c05a807d174614bc5c58ca717624e4401c85bb15d9020e2b080610e2a132c8f4865b00d60c7416e8571006202d403e852f01064e4401c88c30b76021c47580cb16f5021e5a883291f19020e03087150cb647a405a84cb01060c746538b0081070c7432a8b99272901f6a66803f039a0352036c06d00c101ae030806b00fa2634536808300da29aa041c5af024101f60358061006201f412187310e36454c047851f025a15f40b38e4e80fb01ac03080310a3e04b42be874b13be337c403406da3d21c540b3851e80d7018418e82dd006201ac9c8803900da01f42dd88930e9613ac52d8aed14a214bc2f381a716e24e12036c98d0c86474a035c31d0caa190c03583150bc201f44fa911480d7224c53283db09ae4e52030cb1104262c3c03080c91621018658780610bba2c440188ad1106e2c2c18a81c500d501865168b0f162220940648b0a80170074005405b899a293a02bc35f007100c6018805700c2196c63480d300ae01b407280610106190c02d80cd0a3e031c0438095138d021e066805b00da0394018805700c2034c041851f018e036c9c8808681b7147c18e807d14b635549c88a64818f268c50d8a97055a4c1499c408381b62afa030c0e500b600c402b80d3019a018404189ff14d22d14a648abf173e0ab402f8645261617c477f80c681070184036805b01c2039c5a38953010628ea073c0e100c20394036805b01ce286c560891b0105039e070806100da016c07385270a3208e45d040e7863a038402d807d1459038632180e500da016c4e389a3012b263418e85e119a10186072806d00b600c402b80d3019a0384317864722d6031c073864300c2271c4d18969231d018606680d300da039401880e10c8e015c317916b00b6031c073809515822d1c53583b100c1025606680d300da039401880e10c8e015c317916b00b6031c07384f904ba16bc0748a97165a28ec9bc8209012a37b49358df081d3) (ReplayFast.packedGroup 6 0x5423792ff005648842518691121100ae00a819f002601ec1c5809f00ee00aa03dc4b9002a067c009809f009f0c4c03d4029802a067c0098029013e013c24c82d100f7071c76d8ed70042049c03d404f8bca4bfc04f92210626071c7688edb1846048403d4029825a013c00a819f002600a48bb802a80531794014819f114203b4257407b8626071c76a4075865224a47b8404f8026067c18982d3009e004c87884ce809f234c00990f1009e11bc24e8075122a12ca027c01308de1a4c24d849700f6013c46b80d90ad243c4257404f8d1a0b3c00a819f009d01ee00a849716c6126c3498589092e14b4168877d038e032a027c2d100f6013a00ac0990742067c00a84f3207a031c0cf84f3207a02ec00180e90abe190c0ba8015018a004c07281ef016e1a1c35386fd0f121e5407590f723c61504279903d002a05d40cf80f104b2021416c40f189e640f400a8175033e3284042c119010903ae0cf84f3207a194400a817506b2328408c808504120b9a042c0bb010a02a2072c19f09e640f405d800301d2157c0ba8015018a2d0c0cf84f3207a02ec00180e90abe190c0ba8015018a328408c8687143a1bf42d78983010b03940c0401f9b1a14246c940138026007c5d4801c80eb1a2c2ca401f817e004e332801308de007c09780eb0006004c00e829308de199400f812f01d6031c23780130cca007c00e812f01d605d406283a101d2190c14980bb0d4e1e24042927506b2478c03a40eb93a22f24688401f8cca004c23782c1003a4eac3f4868d003d038e29b8030819b000c1b0809709c2038a042c0e9010a033403a4085806203a403f80850a5603dc046408580ea14540598085011e16bc03f80db0c8615c404885df070e1f140468781000e03e405a40cd8b5e157c018852f0a5a0244066808c81c74e3c6d840cd84a6025a065ce63012d0296081812300dd024e6ce84151a49011e01085470cb603ac823402b812e071c1898e63093200aa010c3cd0042000c0918074804341842a3944d070a4ddc5fe80930bca150401280f304c609bc010831d008d024e2a3944d070a2ff49bb935f0716418404980cb045623ec37680cc8127151c2a081db20d610fc203832d294d00b62ef8521014a190c05480f101c6457c190831f081a05742ac80930e6214ec016833c826f071c16e88cb09ae04dc72d94871dd90506569813f89ae14e418e825e827726842d78abc80730f2401c4133879600e2098c3b9007104a61e28038824f0f0401c406380c600e2092c5b50071048e2dd803882430edc01c411f877e00e208dc4e5007104562698038813b2cd404e41118b5e0492084c5230211043621f88168217010c04f409997520262084c3170301041e31b85b2820b007449440ef823a025a038c645158629c45a68b8f062a0c747a7404181de01c461d9095008219c206bc0d72722077206bcc3b0d46035c22f808081af03bc351867f21a24184823862f094218c438a8043100e035c038410386ba00e2080c42b0071012e40f804a81ff115c01c40f381e636fc04f81c88117022c01c40f990fa025a002c0050071014e029809681ef0a2c04b400380062c5a05fc003017d01ee001807a809f000c02740478006011a04cc003013103c600183b4816f000c05b40ed8006211a074c0031635039e0018c0681cb000c66c40e380062ce206fc0031789036e001896681a7000c4f040c7800624da062c00314ad02f600193488177000c4bf40b580062c22059c00315b102b60018ab08157000c5c240a98006247a053c00312dd0296001880a812b000c58e409180062bca047c003146902360018afe8107000c421407f8006253203ac003137901be00189e6807b000c4fe403580062652012c0031399008600189a88037148427080bc801316b401c400589d6025a001c0050bca084c00288250006145400483eb1926209418189d714f2020c01e8a288013209403a852f01a1000e002882500ea000c0688003000a042c0fd801b104a01d40048303104a084c1f58c928013213401a400384260b04002810b03f6006c412806f0006038c0eb9193212a1dc40ce80c120c60094168830480070024951806f04260b04002810b03f6006c4128075023609a423186c50246000c8d4861100422f0a004d2a300de0014412810b003601d40568269016604d4091800902de072a037c00500ea117c03a837b1001012e2b58038800b012c0028b148097012c018811b0a6e37040cb404b809600144a44059996200c2025c2130062079c3de8781196200142658c43207a0ac201ecc5b006100d628f813306fe330a001c0a90005006e101810a800b084c03781e70f6a1e1c002801b047607bc90c917b006200f432089c5241d006e00d81ef0095006e01e821303ce006c01a87b50f0e01bc2ef807f0afd012e02591350035012e109803d0bbe006c002803500de079c00987b50f0e01d41608059047607bc2bc8cf10aba023481980910cc6012c4af408d806a006c01e85df00de079c3da878700ea0164002823b03de15fc1ac85790aba33c416087b30eca004c168892d09421a3401884cb0c7e198c2558b0480b314b44ae892d28d5012e1be863e807b046c60987b50f0e001400d803515e245a490c835903de022411d401b842601bc0f387b50f0e006c0f7803d01a648640028af0807b)))) (q (q (ReplayFast.packedGroup 6 0xca201ac007001500ce001800709f2002e005800c8057000c0068167002900a6017802b0006001c56784f9002a2ea40ba802900661a8c63487150c5e18ac24e8cd306b214fc9878035006e00e40a088c88073190c8f181110f1625643a84037959e14e409b4035838e001c56780fd10e900ce0018175152626645d48a99001a13e400a86a318d21c54317862b1536127c66985af05a202bc5fc8a12805700ac00181c70a460c5c27c8015175205d400386a318d21c54317862b093e334c08c80af0d2a175c17e88850066190c63784d7157900ce291831719a21e643bd887d23ad007e566801f005e369400185390a3e2b3418b899f1146135c43e87fd0ef20aa41568fc9143242442f486a3266500be8348002805b000c02189ec803f000c83481c7003e4e4400083290c5234bc016899f00c6228a00fc00320d22b3418b801f156500b6566802b862e007e0718e20803b19443298b04802f15543bf8132801f003c00b801d0056047c00f8d2280573e642848ea2803b04a40908086802f005c09481211b11005e6c9811f1f3d003e0498ea5026200aa006c00320d20ca4001801d005a087c006800f002e4e44019802d005e005c43a8b0509ae026a007c00323d20ca400b80011ade003c7b6811f1ee9003e00b8329000235bc2a3800e805f005c2c6803500020ca46b780372792526c0178f6c806f00d40018007041900d6001939100061ec400e858d043e005c194800d0b1a00cca3d83cf021a0f5c7b78f6d00923dc200ec329185a0072019cf75040e089c11591fd1e220acc7b0402f82623dc2016d1e9000500767678017800641a400180430006005c001801d00020b7c7b28f070d4600b4003867b0c52019402b80631ae20e342f38fd707f62dcc0e3811d1a1500b62c6801d00023d94783802d00ca018c9e483af1a5a2ddc809402d948e195c08a855f0246147c314805708d2120c3af878b0e8a1e5c2bd8039044a0b9a00ec003005a00740018e3f2716019416d82d5058a053473981531aee075c76d402d80064e2c523802d025a18a408c91fe805b000c511801d8042005e8f48ef4801f3dc40948f7480031df400182af003a0ca400586cf08e245dc03b807913de46ec3f980070cba006400b80c3018208640b882d90c7a2594a4680011bc237a400789068003019431483fb1d2204740004029802a51e49b9849e802b000c348808100061a4c34880150c2e19dc317919b204200a200ac003002a010c29681c70d2219dc32f865b0cfe001c34994ad0082002c22e846324a2400425289b328f200b4608805110ea3c1c089402d80061a4433b865f000e1294a3c865b0d2652b4021852d038e204443a839d1d96055c6838067050215d40199245028227da00ac003000e1a4433b86310c5e19fc34980150936002c16c816124a200a600186910cee196c00386930c1a113450040219eca16bc7834015893a416c25091c9002a0084001871501ae00943cd8693000e013416894790256071c971860700a221d4683839d0286055c03385750b1e2812012c0430005005624e80150043000c348867e802b005416884a0802b000c24e86910d26128400386770cb6005401b83e0802b45dc0804003802a001c0018021224e02643ce82eb001605ea010c0030042005404c80bf000e0c4c40e80288043005400180990069000e01280210005009601680038006190c06d802501761e643bd802e805b005488d802d009e02241e7809c80430084016c105009e00540038053017600b40558653022a4e7a016c053017600f400185df0206036c016403d80aa000c091804f00de014c00180550ae6048c3218015000e02ec06d804500790156029801d01b602ec059804f0006005400380550bbe02ac0538da50159015602780030c861d44048878b020645a404a4053802a013c003911b0a060272027c015000e00c429b8543009e05d400e806a809f00540ba8007223604b42c9800b05a9011607f808a806b15f4003800a804300544ae86f3004100be00a8007016a03e403f4029802a001c2818e068043005404c817512ba09fc4c582cb01c10056010802f002a000c53b808d0166020c01480bb01b601fc3cc87ad0f8a1dec3b686fb006a0d8c077825100623344084850d063e0c840b58ff0806b0084343808d0bd203bc0fa802c805300bc046851f006200a40298090805314dc066801594162e540148015003900a62f48028805f00bc322808c805f034c28f808d00421e643bd809709c2016200dc1f10035008601080bd0042175c06f802983f207fc5ca86031221008601080258006176404a40218042005400e8a0b012a177404740218bae042c25f845f100100561bd93fb01a1004e0919108800f067c0098007008a071c0174007800e14ac0cf80350052005403d82990cc2000c009846f06260ca44948cbf00c23c442ba8f6d004201d409483dd1add001e009819f002a00a403d8007009e000c0918055004900b60588094804b039c037802d0049013e0528002806b00540cf8029000601ec091804f00de040c04280350c8640f405480e722bd013e0cf8015002611bc905905b025a013a042c19f00520054009846f008a001c027905a80f7067c03d804500262b5203dc19f00260c4c2be8ad480eb067c009831300e900ae7538fb50a123eb2014c5e50052) (ReplayFast.packedGroup 6 0x2b344cf813f13d1006e40d8051102100560248007805e006c0038543006a016419480150046001c014c539148d008e01a83290046019401a8329000e01640118a4709ae3bb2011c059002b3b7c00a805500de3b9431780470939006e01980228017000c02980170036179c2f4800b120628140388ba7000e0504582400b80361a4c00b800300a6190c0058045160a00ac01980850c5e127c0968029006e04fc437402b8056014c77a402b80a62c1428f85e90bae195402984fb25dd002e2f4800a803717c40298003002e006a005c00b065200040038ef50a3e26e40158acd00fa297a015c0570246019c6c08f8d044a218c78b401b80562d3418e801b174e240c32a851f09c2038c9ca402b8036147c02a83291dea00ac022860d160a114402d828911dd00ae00d851f00aa002c00086d10d2a0204307860d09960aa42288869010e272c020807280370154015803319ba01da00bc055000617c403c84cb00660ca428f8089002e0c7400d831d0c86147c02a85d70bd201b460687c680db0c74321800f06e6025c09f8ee5145601ec091401780f200cc56680890a3e132c2f88055000601b434d93ed00ca2b5c047860d08a2024402b812300c6005a048c3d300f1023e5668079099601542f385e901aa2b2c74881f12116043c3c68acf0f0201ec07f855480db01e40198acd0a3e0ca400780550caa023c2eb85e70bd201b4567807b00820242036c6430a7201b453c911481230e3476e408f80f2132c02a860d08a2266c018408980f200cc19484cb001e3d9456985f10a3e0154044808f027217a400d408f8a3e3192044c0550bae006e307860d0552114404340039512265c2f880531516006c34d8a7d003601e4019862900ca147c007864300aa36c403e8a8d14221dec2ec85e90f32183c306893301ea000c13180831c2d006e03c80330a3e132c02a801b0c1e1834154845114fa021e39a855a80e7048c7c6401b8a3e175c2f385e9124a01cc44f8acd1526006c50940738c861f1a00fc01f1285014e01780530be62a32033cf4124e249ac0c9406180c63602029c0530be62b5a029c0530be6018443a8067008a04fc4fd40678be6014c0308055062a0c7416e832900021b4403385e10012002c00389f100ae0e1c5c089e50a4e179c7eb891c80cf17cc0298061004a281a030c65126c2090c10487330e521e5406782430e5e3f2411c8055024a01ec9978025176d014e2f9805313ae014c18e82dd0b1a018400380250bd2011409583290002025c3688067136e32bc4d8855f0012020c0188253135d019e10480631aa101862f98097027e2c1a029c053063a0b742f9858d0be2015403085e9295a183c30682a9066e1cbc7e48067041216bc01c8f4080cf114418e8067099600cc28f904a80cf01dc033932f13f501862f889930c860b742c682090b5e01842eb85e714aa13741c3893114c204b401981e480c30154a56860f0c1a3d0407a8c1080a700942f98a7300aa009418e82dd0be616342f885e9295a183c15483370e621ccc3ad870d0e52281c104805305d207bc0288329046e38cc0a9809680a701542f4860d0006183c15482dd0b1a52b418e8209166634ec31382bf0d2a0b6428a802b02320b741948af9012e354443c84848083001c02280571599008e00a8041093e18bc03b400da1a60032007c02f00f2003c89281b1038e0f4c8dc823f01063ada007c00d00f2014c61680930d625394017800d00f246e461681c700c20224951808f001e086400c8023004e15b4161940b027a12dc23c400f801a01e40478c2d01261ac48dc802500a6003c03d8eaf010e060c0d6915d00e6218434a839b012101a640d806902a608d40514091801a175c044851f00fe480c1e78095147e19f443a88db14f20242043c00d00f2014c007807b1d5e46e47fa808f038e30b404986b1010e43f47f64087a546026c1cd80868137018408385a910aa045c92985d30335021e006805328161a5404480610b3a179c09a8031013a021c6198811059a21d429b8f071cea35fc0a98e40801f003403c808f011246e40128053001646ec11f83a50d2a026c2f39203071a403c007409b801a01e400583a52372023c11f91bb0112071c0128c4503064574041838d07ee026a04ec4b108f1024e00680790112003403c81c72372014c017808f013a027c04980a504e24f5a052c00d00f2071c03091b9005e023c029809d013e024c2a58fed004a220c8a48cd30bd2185c0c780311102467c10781af012a14dc4978f911f1e3e2c1108d7e814321d429b892e812700340e382c305960b3459f809327e202847a84093874a024a04fd1490601027690394a71c75026e19480950133026404d81210262360204dcd7b023e3e4a04ccf871af204a47c64095884a019446d8a8081270e6c00540918f8e2702007c00f0061023e836911e811b18a402b8f6481172b3402b80c9165d010609681c68007010400140818102000a044c1670005021e38c8002810b31a40014083a71a000a03fd223000501ee2a6800280f31c540014077a08e000a03ac4f7000501be33b800280d7197c00140678cba000a030c65b0005016627c800280ab1a8c00140538cea000a028c2d10019010e0018043156e176455c404f803e25ca026c01f1225012600f8866808b4e44001403d80064e447574039805e)) (q (ReplayFast.packedGroup 6 0xfa006c0251205002e0228000800f0004012802f000e016c022802a800f0004012802f0016005c03c84cb008a001c00f8084800f00bc04080790026001c26580150101002e005887500e216bc00e400b8002002c00680451609003601780810082011c01b400b810200bc003c13f008100160008007005e01e4265804500160034002804d01090036000802f008a002454280058002025c00c80070016004c022800f000a0c7495987df0e6e0ce419d82a9046a08bc0118333001a3ad200cc001008a02040048ace8027000403c84cb00590046017800b00020094022938900f2132c00940078002001c0228b05001200d2005c0250085001e0008053000e21d4005801d008a11f40258ace80170004012800710ea014c2d7804500b611f447b4007800200940178011008a002c00385af0276002402440078002001c022802f003200e475794871dca00a47794019800200140058053008a008c00c8225003642c40288eb48037000400280450016014c8dc8ff5003600c429b8e4b02a63a0a00dc1c7000a017408c8051031e006c300862080330004022805d1e963cac00c8e6902a63afc71a829f038d00660178018804700bc00282a9046a08a400d811900d200667578ebe802300040298005008a002c008808100661044567401180a64acc18e80270fbe08d4a38400b80020114017802309c20082003c001008a00bc029927124d651dc01d8011004100160008025000a132c03c802f001600e4022807f0022006493580070cf90076017808100e2009c02c4011805e21d42708022801700bc1948005099601e401792710022001e0008025000e00bc00284cb00f2011400e88751176002c2d782e3114a133402c401d89ae1384019831d010900460008005099601e40179271000e34646a880450022135c2708b05014a08240424011800a132c03c802f24e234bc44080a10061001e0008039005e0014003803d1a5d002e01788cb063a22aa002c0250002001403a8011004a00bc005801d009b194c009401d804a00040028075005e002c00e800f0072475c697401d8002001403a801d0025002601280088097009401788f7114a011e2d78026808700bc005403f8ece516200ac001004a028c03a801500b6019c329853900da024c2b0802f0016016434e890f0f3e017c3eb845107c601cc3b780b900624234037402d80ea0086012802f10ea008c005847d1342007e32a80138e1600c2008c081159e0026017800b08f90016002807700d601e41948ef51af90016012807700d6366400280211af9001603b806b06510006008809700720004040800500261b44012801f0106021c0458d7900c627244e580091f19007e040811b000a004c012802d121a272c04f946f0ca2014c8984013804a00040178ef51e0e0084032808d00c6362c043805507f6026c08e8d12800b0094000802f001e00147838f6500ca048c0318d36800b00bc01f8025010200140098057011623242f380890059004e002802f007e009401c80010026020c0438d791f1a018c09188c8802700140518025005a23244668a1f002500160028025010200bc04f89990fee00c2008c03900020044007801f004a021c021809917fa10fc5fd804701223b72023c039000200bc0c9906b0cf9010e000802f1e0e019404680631a61007e008800f005e00942f3803f01460014044801f00863c1c032808d07f6018c3744043800a028c01c8001008e32bc0214047805a287c00280a300720004021cee51a5e04a4825401f807200bc047804f009a048c7724011807200040178011003e3bd436885e70112025c4dc802d8072000403181c71a5d007e00f8039000200bc2f3802d1e0e194402986d1137602243ef8caf0f8500b60928025007200040178027005a3d9403088a8805b04942f3802f00ae00b403280630236028c374805507f500b62af8125004e014c3288039000200bc368869f01121f5c3ec86190f0e1e5406e92a50af5007e01c8001005e023c36885e70112007a008c02f0022012c0128043005a011c048807d0abe002432c8053247e444c4dd4043824a00bc047865100a61a7c01387d7009201ec02187870206484a025c011000200bc012808700963c1c0108065011a018c6c5404b804a021c01c804b024a025402b8f8c812b049401380870072000401788a9155a018c0648d78809700940438039000200bc43a865100a6046c4dd87dd0132028c3c08c76802326e40178ef5007200040088071004a018c0258087013a35e2008c02f1dea00e40008025010e00446bc8063012d00460648094800f001c008404f800e013a046c0070119022e003808a8087001c021402d800e00b2026c0070099015602a80fa814b001c3b040a3800e147a04fc007129d027600389788137001c5a54095800e45b2049c007214102460038850811f001c314408980aa3f5a043c007071902160038ab28103001c566407d800e277203dc0071551007e003801e80e7001c4474071800e23ba037c00711b901b600388f080cf001c474405b800e23b202cc0071145012e0038ba68093001c55b4047800e267a020c007150500de00389b0806b001c57d402780a6082418e92b314b21f643128cb88033001c408821d0032009c1ca804a8067001c56684d1159d00ae0038acd156e04fc5cd4023800e) (q (ReplayFast.packedGroup 2 0x2c141eb80788017000400384cb09c2133403c8045160a2b3c0258874800700bc01280010016001c001847d008a2af2005c02500160034007813f1605003e0128007159e004423e80531699003601288c9004a002c051831d001a01e42658ceb11ed0036012800b0caa001c0068053256623dc3ec84cd0a72) (ReplayFast.packedGroup 1 0x146002c0028053000214e41a5400180020014022800b005e000c56780210b5e009c5424005800a000402280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34330 : (runProg 6 (evenMask 217) (s34330,get4 s34330 0) p34330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h29 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4131 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R (R Z5168 u84 84) u109 109) u117 117),Z909,Z909⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨(R u120 Z2908 120),(R Z6990 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4763 u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5420 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z7288 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4881 u76 76) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1381,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1381,Z1381⟩,⟨(R Z2292 u76 76),Z6720,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3498,Z7503,Z3498,Z3498⟩⟩,⟨⟨(R Z678 u16 16),(R Z5043 u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1753,(R Z5713 u117 117),Z1753,Z1753⟩,⟨Z2596,(R Z6854 u116 116),Z2596,Z2596⟩,⟨Z3762,(R (R Z7764 u28 28) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4371 u29 29) u93 93) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u67 67),Z5220,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1968,Z6148,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z7073 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,(R Z4802 u76 76),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5446 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z6472,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7364,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z462,Z4922,Z462,Z462⟩,⟨(R u63 Z1563 63),(R Z5588 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6771,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3546,(R Z7568 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z5093 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1799 99),(R Z5763 u109 109),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2655 99),Z6884,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3805,(R Z7810 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u29 29),Z5247,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2012 71),Z6240,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7142,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5483 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u99 Z2230 99),(R Z6556 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3359,(R Z7425 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z519,(R (R Z4968 u29 29) u93 93),Z519,Z519⟩,⟨(R u1 Z1666 1),(R (R Z5617 u96 96) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2415 63),(R Z6796 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3641,(R Z7603 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z754,(R (R Z5116 u84 84) u96 96),Z754,Z754⟩,⟨Z1835,(R Z5853 u117 117),Z1835,Z1835⟩,⟨(R Z2691 u56 56),Z6903,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨Z159,(R (R Z4738 u76 76) u96 96),Z159,Z159⟩,⟨Z1088,(R Z5273 u117 117),Z1088,Z1088⟩,⟨(R u120 Z2072 120),(R (R Z6309 u16 16) u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3058 121),Z7203,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4851 u76 76) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,(R (R Z5526 u29 29) u93 93),Z1355,Z1355⟩,⟨(R u48 Z2255 48),Z6664,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3427,(R Z7457 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z4998 u117 117),Z599,Z599⟩,⟨Z1729,(R Z5668 u117 117),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6828,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7688 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R Z5142 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u116 116),(R Z5992 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 Z2790 62),(R Z6937 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4140 u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u120 Z2920 120),(R (R Z6999 u28 28) u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4771 u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z6404,Z2162,Z2162⟩,⟨(R u126 Z3195 126),(R Z7295 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4906 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5557 u29 29) u93 93),Z1390,Z1390⟩,⟨Z2310,(R Z6729 u116 116),Z2310,Z2310⟩,⟨Z3505,Z7513,Z3505,Z3505⟩⟩,⟨⟨Z683,(R (R Z5060 u84 84) u96 96),Z683,Z683⟩,⟨Z1757,(R Z5727 u109 109),Z1757,Z1757⟩,⟨(R Z2611 u122 122),Z6860,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3778,Z7772,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4380 u29 29) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z976,(R (R Z5225 u29 29) u93 93),Z976,Z976⟩,⟨Z1974,(R Z6176 u16 16),Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7080 u16 16) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z294,(R Z4807 u76 76),Z294,Z294⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨Z2196,(R Z6488 u116 116),Z2196,Z2196⟩,⟨Z3322,(R Z7393 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z483 90),Z4927,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5594 u96 96) u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2368 62),(R Z6780 u16 16),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3575,Z7585,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z5100 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5775 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2661 u116 116),Z6888,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3825,Z7814,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4439 u96 96) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z5253,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6256 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7168 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4832 u76 76) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5509 u29 29) u93 93) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,Z6572,Z2238,Z2238⟩,⟨Z3376,(R Z7435 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4973 u29 29) u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6804 u116 116),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3661,(R Z7628 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5121 u84 84) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1842 u35 35),Z5910,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2735,Z6911,Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨Z164,(R Z4742 u76 76),Z164,Z164⟩,⟨Z1105,(R Z5286 u109 109),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z6320 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),(R Z7225 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4859 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R (R Z5532 u29 29) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 Z2259 48),(R Z6684 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3439,(R Z7465 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z621,Z5006,Z621,Z621⟩,⟨Z1736,Z5678,Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z6836,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,(R Z7728 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z854 65),(R Z5148 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z6012,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6950,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4200 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R (R Z5208 u29 29) u93 93),Z942,Z942⟩,⟨Z1952,Z6100,Z1952,Z1952⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7032 u116 116),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨Z259,(R Z4775 u76 76),Z259,Z259⟩,⟨(R u7 Z1149 7),(R Z5431 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,Z6428,Z2167,Z2167⟩,⟨(R u126 Z3202 126),(R Z7303 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4910 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2319 u61 61),(R Z6738 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3519,(R Z7522 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z693,(R Z5068 u84 84),Z693,Z693⟩,⟨Z1761,(R Z5739 u117 117),Z1761,Z1761⟩,⟨Z2626,Z6874,Z2626,Z2626⟩,⟨Z3784,Z7788,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4388 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,(R (R Z5230 u29 29) u93 93),Z983,Z983⟩,⟨(R u7 Z1981 7),Z6192,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R (R (R Z4814 u29 29) u76 76) u93 93),Z298,Z298⟩,⟨Z1199,Z5462,Z1199,Z1199⟩,⟨(R u99 Z2217 99),Z6512,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3333,(R Z7407 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u76 76),(R Z4933 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5604 u96 96) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6785 u16 16),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3615,(R Z7591 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5792 u109 109) u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2674,Z6892,Z2674,Z2674⟩,⟨Z3854,(R Z7838 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5260 u109 109),Z1076,Z1076⟩,⟨Z2030,Z6280,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7189 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4839 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1328 90),(R (R (R (R Z5513 u29 29) u93 93) u96 96) u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2246,Z6588,Z2246,Z2246⟩,⟨Z3384,(R (R Z7445 u16 16) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z545 u67 67),(R Z4980 u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5655 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u48 Z2459 48),Z6809,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3689,(R Z7641 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R Z5128 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1848 99),Z5960,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2743 u61 61),(R Z6922 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4747 u76 76) u117 117),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1121,Z5298,Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z6336 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3104,(R Z7253 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4864 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1369,Z1369⟩,⟨Z2266,Z6700,Z2266,Z2266⟩,⟨Z3446,(R Z7485 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u93 93),(R Z5013 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1741,(R Z5694 u117 117),Z1741,Z1741⟩,⟨Z2560,(R Z6840 u28 28),Z2560,Z2560⟩,⟨Z3737,(R Z7736 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z877,(R (R Z5153 u84 84) u117 117),Z877,Z877⟩,⟨Z1895,Z6028,Z1895,Z1895⟩,⟨Z2825,(R Z6969 u116 116),Z2825,Z2825⟩,(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4315 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5212,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1961,Z6120,Z1961,Z1961⟩,⟨(R u57 Z2933 57),(R Z7068 u16 16),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z269,(R (R Z4780 u76 76) u117 117),Z269,Z269⟩,⟨(R u71 Z1165 71),(R Z5437 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,(R Z6444 u116 116),Z2177,Z2177⟩,⟨(R u63 Z3230 63),Z7340,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z440,(R Z4915 u84 84),Z440,Z440⟩,⟨(R u62 Z1520 62),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z6755,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3525,(R Z7559 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5089 u84 84) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 Z1793 99),(R Z5753 u109 109),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2637 u35 35),(R Z6879 u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3795,Z7803,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4399 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R Z5236 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),Z6224,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7126 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),(R Z5469 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u99 Z2224 99),Z6524,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3352,(R (R Z7413 u16 16) u28 28),Z3352,Z3352⟩⟩,⟨⟨Z514,(R Z4958 u109 109),Z514,Z514⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5611 u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6792 u16 16),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3620,(R (R Z7595 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨Z2681,Z6897,Z2681,Z2681⟩,⟨Z3861,(R Z7849 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4733 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,Z5268,Z1080,Z1080⟩,⟨(R Z2053 u56 56),(R Z6296 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),(R Z7194 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4844 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5519 u29 29) u93 93) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2250,Z6608,Z2250,Z2250⟩,⟨Z3413,(R (R Z7450 u16 16) u28 28),Z3413,Z3413⟩⟩,⟨⟨Z561,(R (R Z4987 u96 96) u117 117),Z561,Z561⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6816 u116 116),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3707,(R Z7676 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5134 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1855,Z5976,Z1855,Z1855⟩,⟨(R u62 Z2777 62),Z6931,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4756 u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5305,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u109 109),Z6352,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7267,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R (R Z4872 u76 76) u117 117),Z387,Z387⟩,⟨Z1374,(R (R Z5545 u29 29) u93 93),Z1374,Z1374⟩,⟨Z2282,Z6713,Z2282,Z2282⟩,⟨Z3452,Z7497,Z3452,Z3452⟩⟩,⟨⟨Z652,(R Z5021 u109 109),Z652,Z652⟩,⟨Z1749,(R Z5703 u117 117),Z1749,Z1749⟩,⟨Z2582,Z6848,Z2582,Z2582⟩,⟨Z3758,(R Z7743 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z897,(R Z5160 u84 84),Z897,Z897⟩,⟨(R (R Z1921 u109 109) u117 117),Z6040,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 Z2857 120),Z6979,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4132 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z5170 u84 84) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R u120 Z2912 120),(R Z6992 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4766 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5421 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,Z6392,Z2157,Z2157⟩,⟨(R u62 Z3192 62),(R Z7290 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4889 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,(R (R Z5553 u29 29) u93 93),Z1384,Z1384⟩,⟨(R (R Z2293 u76 76) u112 112),Z6723,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3500,Z7508,Z3500,Z3500⟩⟩,⟨⟨Z679,Z5049,Z679,Z679⟩,⟨Z1754,Z5715,Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u122 122),Z6857,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3763,(R (R Z7766 u28 28) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4372 u29 29) u93 93) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R (R Z5222 u29 29) u93 93) u96 96),Z971,Z971⟩,⟨Z1971,Z6160,Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z7074 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R Z4803 u76 76),Z291,Z291⟩,⟨(R u71 Z1174 71),Z5449,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),Z6476,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7372,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4923 u29 29) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 Z1571 63),(R (R Z5590 u96 96) u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6774,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5094 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1802 99),(R (R Z5764 u109 109) u117 117),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2656 99),Z6885,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3806,Z7811,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4413 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),Z5248,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2013 71),Z6244,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7146,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4828 u76 76) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5494,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u99 Z2232 99),(R Z6560 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3372,(R Z7430 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z531,(R (R Z4969 u29 29) u93 93),Z531,Z531⟩,⟨(R u1 Z1677 1),(R Z5619 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6797,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3654,Z7607,Z3654,Z3654⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5117 u84 84) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1836,Z5855,Z1836,Z1836⟩,⟨(R Z2692 u56 56),Z6905,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨Z161,(R Z4739 u76 76),Z161,Z161⟩,⟨Z1089,Z5275,Z1089,Z1089⟩,⟨(R u120 Z2075 120),(R (R Z6312 u16 16) u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3059 121),Z7204,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4853 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R (R Z5527 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2256,(R Z6668 u116 116),Z2256,Z2256⟩,⟨Z3428,(R Z7458 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z603,Z5000,Z603,Z603⟩,⟨Z1732,Z5670,Z1732,Z1732⟩,⟨(R u57 Z2518 57),(R Z6829 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,(R Z7693 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R Z5143 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6938 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4181 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5183 u84 84) u117 117),Z938,Z938⟩,⟨Z1945,Z6084,Z1945,Z1945⟩,⟨(R u120 Z2924 120),Z7003,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5426 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2163,Z6408,Z2163,Z2163⟩,⟨(R u126 Z3197 126),(R (R Z7297 u16 16) u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R (R Z5560 u29 29) u93 93) u109 109),Z1391,Z1391⟩,⟨Z2313,(R Z6733 u16 16),Z2313,Z2313⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩,⟨⟨Z687,(R Z5061 u84 84),Z687,Z687⟩,⟨Z1758,(R (R Z5728 u109 109) u117 117),Z1758,Z1758⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6861 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3780,Z7773,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4383 u29 29) u93 93),Z35,Z35⟩,⟨Z977,(R (R Z5226 u29 29) u93 93),Z977,Z977⟩,⟨Z1975,Z6180,Z1975,Z1975⟩,⟨(R u121 Z2954 121),Z7083,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,(R Z4808 u76 76),Z295,Z295⟩,⟨Z1187,(R Z5456 u109 109),Z1187,Z1187⟩,⟨(R Z2210 u35 35),Z6492,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3323,(R Z7398 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z484,(R Z4929 u109 109),Z484,Z484⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5596 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2391 126),(R Z6782 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,(R Z7586 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5102 u29 29) u84 84) u93 93) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5777,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2668,Z6889,Z2668,Z2668⟩,⟨Z3830,(R Z7815 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4456 u96 96) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5254 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6260,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3020 57),(R Z7170 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4833 u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5510 u29 29) u93 93) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2242,Z6577,Z2242,Z2242⟩,⟨Z3378,(R Z7440 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z4975 u29 29) u93 93) u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5630 u96 96) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6805,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3663,(R Z7632 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5122 u84 84) u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1844,Z5918,Z1844,Z1844⟩,⟨Z2738,Z6912,Z2738,Z2738⟩,Z3876⟩⟩,⟨⟨⟨Z165,(R (R Z4743 u76 76) u109 109),Z165,Z165⟩,⟨Z1108,(R Z5287 u109 109),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z6328 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7227,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4860 u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5534 u29 29) u93 93) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2260 48),Z6688,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3441,(R (R Z7481 u16 16) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z623 u29 29),Z5007,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1738,(R (R Z5683 u109 109) u117 117),Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R Z6837 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,(R Z7732 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5149 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6016,Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6955,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4208,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5209 u96 96),Z943,Z943⟩,⟨Z1954,Z6104,Z1954,Z1954⟩,⟨(R u120 Z2928 120),(R Z7034 u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z262,(R (R Z4776 u76 76) u109 109),Z262,Z262⟩,⟨(R u71 Z1158 71),(R Z5432 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,Z6432,Z2169,Z2169⟩,⟨(R u126 Z3207 126),(R Z7322 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4911 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5572 u29 29) u93 93),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2320 u61 61),(R Z6746 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3521,(R (R Z7529 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z696,(R (R Z5069 u84 84) u117 117),Z696,Z696⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨Z2631,Z6875,Z2631,Z2631⟩,⟨Z3786,(R Z7789 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4389 u29 29) u93 93) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R (R Z5231 u29 29) u93 93) u117 117),Z986,Z986⟩,⟨(R u7 Z1986 7),Z6200,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z7098,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,Z5464,Z1203,Z1203⟩,⟨Z2219,Z6516,Z2219,Z2219⟩,⟨Z3337,(R Z7408 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z493,(R (R Z4952 u29 29) u93 93),Z493,Z493⟩,⟨Z1608,(R Z5606 u96 96),Z1608,Z1608⟩,⟨Z2401,(R Z6789 u16 16),Z2401,Z2401⟩,⟨Z3616,(R Z7592 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5106 u29 29) u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z5794 u109 109),Z1818,Z1818⟩,⟨Z2675,Z6893,Z2675,Z2675⟩,⟨Z3858,(R Z7844 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z87,(R Z4576 u117 117),Z87,Z87⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨Z2031,Z6284,Z2031,Z2031⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7191 u16 16),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4840 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5515 u29 29) u93 93) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u48 Z2247 48),Z6592,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3385,(R (R Z7447 u16 16) u28 28),Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z4981 u96 96),Z548,Z548⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5657,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u48 Z2465 48),Z6813,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3690,(R Z7643 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R Z5129 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1849 99),Z5964,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2744 u61 61),Z6923,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4749 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1123 u94 94),(R Z5299 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6340 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,(R (R Z7255 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z369 71),(R Z4866 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R (R Z5540 u29 29) u93 93),Z1370,Z1370⟩,⟨Z2270,(R Z6704 u116 116),Z2270,Z2270⟩,⟨Z3447,(R (R Z7486 u16 16) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5015,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1743,Z5696,Z1743,Z1743⟩,⟨Z2573,(R Z6843 u28 28),Z2573,Z2573⟩,⟨Z3738,(R Z7737 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R Z888 u26 26),(R Z5155 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z6029,Z1897,Z1897⟩,⟨(R u63 Z2836 63),(R Z6972 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4316 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5214 u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1963,Z6124,Z1963,Z1963⟩,⟨(R u57 Z2937 57),(R Z7069 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z270,(R Z4782 u76 76),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5438 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,Z6448,Z2180,Z2180⟩,⟨(R u63 Z3231 63),Z7342,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z441,(R Z4916 u84 84),Z441,Z441⟩,⟨Z1553,(R (R Z5579 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z6759,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3528,Z7561,Z3528,Z3528⟩⟩,⟨⟨(R Z703 u94 94),(R Z5090 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1794 99),Z5755,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2638 u35 35),Z6880,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3799,(R Z7806 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4400 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5239 u96 96) u109 109),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7128 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R Z5473 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2225,(R Z6528 u116 116),Z2225,Z2225⟩,⟨Z3353,(R Z7414 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z515,Z4960,Z515,Z515⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5612 u96 96),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6793,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3633,(R Z7596 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1832,(R Z5823 u109 109),Z1832,Z1832⟩,⟨Z2682,Z6898,Z2682,Z2682⟩,⟨Z3862,(R Z7851 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R Z4734 u76 76),Z141,Z141⟩,⟨Z1082,(R Z5269 u109 109),Z1082,Z1082⟩,⟨(R u120 Z2059 120),(R Z6300 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3046 121),(R Z7198 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4847 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5522 u29 29) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2252,Z6620,Z2252,Z2252⟩,⟨Z3422,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4991,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1723,Z5663,Z1723,Z1723⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6817,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3708,(R Z7680 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R Z5136 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,Z5980,Z1857,Z1857⟩,⟨(R u62 Z2780 62),(R Z6932 u16 16),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4758 u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R Z5308 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨(R Z3120 u122 122),Z7268,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4874 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5546 u29 29) u93 93),Z1375,Z1375⟩,⟨(R Z2289 u112 112),(R Z6716 u16 16),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3456,Z7498,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z5030 u109 109),Z657,Z657⟩,⟨Z1750,(R Z5709 u109 109),Z1750,Z1750⟩,⟨Z2584,Z6851,Z2584,Z2584⟩,⟨Z3759,(R (R Z7746 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5161 u84 84) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6041 u16 16),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 Z2858 120),(R Z6980 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z5178 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z6060,Z1937,Z1937⟩,⟨(R u120 Z2913 120),(R Z6995 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4769 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5422 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z6396 u116 116),Z2159,Z2159⟩,⟨(R u62 Z3193 62),(R Z7293 u16 16),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4894 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5554 u29 29) u93 93),Z1388,Z1388⟩,⟨(R (R Z2294 u76 76) u112 112),Z6725,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3501,(R Z7510 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z680,(R Z5058 u84 84),Z680,Z680⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R (R Z2608 u116 116) u122 122),Z6858,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3775,(R (R Z7768 u28 28) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4376 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R Z5223 u29 29) u93 93),Z973,Z973⟩,⟨Z1972,Z6168,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z7076 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R Z4804 u76 76),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5450 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u122 122),Z6480,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3318,(R Z7375 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z473,Z4925,Z473,Z473⟩,⟨(R Z1574 u29 29),(R Z5592 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2365 62),(R Z6777 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3550,Z7579,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1805 99),(R Z5766 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2658 99),(R Z6886 u16 16),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3823,Z7812,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4415 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,Z5249,Z1050,Z1050⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6248,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7147,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4829 u76 76) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5495 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u99 Z2233 99),(R (R Z6564 u28 28) u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3373,(R Z7431 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z535,(R (R Z4970 u29 29) u93 93),Z535,Z535⟩,⟨(R u1 Z1678 1),(R (R Z5626 u96 96) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6802,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3656,(R Z7625 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5118 u84 84) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1837,(R Z5858 u117 117),Z1837,Z1837⟩,⟨Z2723,Z6906,Z2723,Z2723⟩,Z3873⟩⟩,⟨⟨⟨Z162,(R Z4740 u76 76),Z162,Z162⟩,⟨Z1102,(R Z5277 u109 109),Z1102,Z1102⟩,⟨(R Z2078 u112 112),(R Z6313 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3060 121),Z7216,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4855 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1359,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1359,Z1359⟩,⟨Z2257,Z6672,Z2257,Z2257⟩,⟨Z3434,(R (R Z7459 u16 16) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z606,Z5002,Z606,Z606⟩,⟨Z1734,(R Z5672 u109 109),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6830,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,(R (R Z7695 u28 28) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5144 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6940 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4197 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨Z1950,Z6092,Z1950,Z1950⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7007 u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4773 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,(R Z6412 u28 28),Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z7298 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4908 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R (R Z5561 u29 29) u93 93) u109 109),Z1392,Z1392⟩,⟨(R Z2316 u61 61),Z6735,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3510,(R Z7520 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z689,(R (R Z5065 u84 84) u109 109),Z689,Z689⟩,⟨Z1759,(R Z5730 u109 109),Z1759,Z1759⟩,⟨Z2613,Z6869,Z2613,Z2613⟩,⟨Z3782,(R Z7774 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4384 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R (R Z5227 u29 29) u93 93) u109 109),Z980,Z980⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R Z4809 u76 76) u117 117),Z296,Z296⟩,⟨Z1193,Z5458,Z1193,Z1193⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,⟨Z3325,(R Z7400 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z485 90),Z4931,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5600 u96 96) u109 109),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2393 126),(R (R Z6783 u16 16) u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5784 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2669,Z6890,Z2669,Z2669⟩,⟨Z3833,(R Z7835 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4524 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5256,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6272,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3021 57),(R Z7173 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z5511 u29 29) u93 93) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u48 Z2243 48),Z6580,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3380,(R (R Z7442 u16 16) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4977 u29 29) u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1695 65),(R Z5638 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6807,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3670,Z7634,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5125 u84 84) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u99 Z1845 99),Z5942,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2740 u61 61),(R Z6917 u16 16),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨Z166,(R Z4745 u76 76),Z166,Z166⟩,⟨Z1114,(R (R Z5288 u109 109) u117 117),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z6332 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7246 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4862 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5536 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2261 48),Z6692,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3443,(R Z7483 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R Z625 u29 29),(R Z5008 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1739,(R Z5685 u109 109),Z1739,Z1739⟩,⟨(R u121 Z2548 121),Z6838,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R Z7733 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z859,(R Z5151 u84 84),Z859,Z859⟩,⟨Z1893,Z6020,Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R Z6957 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4223 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z5210,Z958,Z958⟩,⟨Z1957,Z6108,Z1957,Z1957⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z7038 u16 16),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨Z267,(R Z4778 u76 76),Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z5433 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z6436,Z2171,Z2171⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7332,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4912 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,(R Z6749 u16 16),Z2348,Z2348⟩,⟨Z3522,Z7535,Z3522,Z3522⟩⟩,⟨⟨(R Z699 u94 94),(R Z5071 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1763,(R Z5743 u117 117),Z1763,Z1763⟩,⟨(R Z2634 u35 35),(R Z6876 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3787,(R Z7792 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4391 u29 29) u93 93) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z5233 u29 29) u93 93),Z989,Z989⟩,⟨(R u7 Z1987 7),Z6212,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z7105 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R Z5465 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u99 Z2220 99),Z6517,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3341,(R (R Z7409 u16 16) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z499,(R Z4953 u96 96),Z499,Z499⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5608 u96 96),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u48 Z2402 48),(R Z6790 u16 16),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3618,(R Z7593 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z5802,Z1829,Z1829⟩,⟨Z2676,Z6895,Z2676,Z2676⟩,⟨Z3859,(R Z7846 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1078,(R Z5264 u117 117),Z1078,Z1078⟩,⟨(R u48 Z2032 48),(R Z6288 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7192 u16 16) u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z334,(R (R Z4841 u76 76) u109 109),Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5516 u29 29) u93 93) u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u48 Z2248 48),(R Z6596 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3386,(R (R Z7448 u16 16) u28 28),Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z4983 u96 96) u109 109),Z550,Z550⟩,⟨(R u65 Z1703 65),Z5658,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6814,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3691,(R Z7648 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1851 99),Z5968,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2745 u61 61),Z6926,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1124 u94 94),Z5301,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z6344 u16 16) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3116,Z7262,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4868 u76 76) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R (R Z5542 u29 29) u93 93),Z1372,Z1372⟩,⟨Z2271,Z6708,Z2271,Z2271⟩,⟨Z3449,Z7490,Z3449,Z3449⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5017 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1744,(R Z5698 u117 117),Z1744,Z1744⟩,⟨Z2576,(R Z6844 u28 28),Z2576,Z2576⟩,⟨Z3741,(R (R Z7739 u28 28) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z5157 u84 84) u109 109),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1919 u109 109),Z6032,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 Z2839 63),Z6973,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4320 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5216,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1965,Z6128,Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z7071 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R (R (R Z4799 u29 29) u76 76) u93 93),Z287,Z287⟩,⟨(R u71 Z1169 71),Z5443,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u122 122),Z6452,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7356 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4917 u84 84) u117 117),Z453,Z453⟩,⟨(R u63 Z1560 63),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2358 62),(R Z6762 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3531,(R Z7562 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z704 u94 94),(R Z5091 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u99 Z1796 99),Z5759,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2651 99),(R Z6881 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3800,Z7808,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4403 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u29 29),(R Z5241 u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2007 71),Z6232,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z7133 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5475,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u99 Z2226 99),Z6532,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3355,(R Z7419 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z517,(R (R (R Z4966 u29 29) u93 93) u96 96),Z517,Z517⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5613 u96 96) u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6794,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3635,Z7601,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R (R Z5824 u109 109) u117 117),Z1833,Z1833⟩,⟨Z2686,(R Z6899 u116 116),Z2686,Z2686⟩,Z3863⟩⟩,⟨⟨⟨Z152,(R Z4736 u76 76),Z152,Z152⟩,⟨Z1083,Z5271,Z1083,Z1083⟩,⟨(R u120 Z2062 120),(R Z6304 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3047 121),(R (R Z7200 u16 16) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4849 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5523 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u48 Z2253 48),Z6628,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3424,(R Z7453 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4992,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1724,Z5666,Z1724,Z1724⟩,⟨Z2507,Z6818,Z2507,Z2507⟩,⟨Z3710,(R Z7683 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z5138 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,Z5984,Z1859,Z1859⟩,⟨(R u62 Z2781 62),(R Z6933 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩⟩,⟨⟨⟨Z194,(R (R Z4759 u76 76) u84 84),Z194,Z194⟩,⟨Z1129,(R (R (R Z5418 u29 29) u93 93) u96 96),Z1129,Z1129⟩,⟨Z2141,Z6360,Z2141,Z2141⟩,⟨(R (R Z3121 u116 116) u122 122),Z7278,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u76 76) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1376,Z1376⟩,⟨(R (R Z2290 u76 76) u112 112),Z6717,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3458,(R Z7499 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z675 u16 16),(R Z5031 u109 109),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨Z2585,Z6852,Z2585,Z2585⟩,⟨Z3760,(R (R Z7757 u28 28) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u90 Z907 90),(R Z5163 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1924,(R Z6044 u16 16),Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),Z6983,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5179 u84 84) u117 117),Z917,Z917⟩,⟨Z1940,Z6068,Z1940,Z1940⟩,⟨(R u120 Z2914 120),(R Z6997 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z6400,Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7294 u16 16),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1389,Z1389⟩,⟨Z2304,Z6726,Z2304,Z2304⟩,⟨Z3503,(R Z7512 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z682,(R (R (R Z5059 u29 29) u84 84) u93 93),Z682,Z682⟩,⟨Z1756,(R Z5726 u109 109),Z1756,Z1756⟩,⟨(R (R Z2610 u116 116) u122 122),Z6859,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3776,Z7771,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4379 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R (R Z5224 u29 29) u93 93),Z974,Z974⟩,⟨Z1973,Z6172,Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R Z7078 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R (R Z4805 u76 76) u109 109),Z293,Z293⟩,⟨Z1177,Z5452,Z1177,Z1177⟩,⟨Z2189,Z6484,Z2189,Z2189⟩,⟨Z3319,(R Z7390 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z476 90),Z4926,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5593 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2367 62),(R Z6779 u16 16),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3572,Z7584,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5098 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1808 99),Z5774,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2659 99),Z6887,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3824,(R Z7813 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4416 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),Z5252,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z6252,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4830 u76 76) u96 96) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5497,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,(R Z6568 u28 28),Z2234,Z2234⟩,⟨Z3375,(R (R Z7434 u16 16) u28 28),Z3375,Z3375⟩⟩,⟨⟨Z538,(R (R (R Z4971 u29 29) u93 93) u109 109),Z538,Z538⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5627 u96 96) u109 109),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6803,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3658,Z7627,Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z5119 u84 84) u96 96) u109 109),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1838,Z5874,Z1838,Z1838⟩,⟨Z2729,Z6909,Z2729,Z2729⟩,Z3874⟩⟩,⟨⟨⟨Z163,(R Z4741 u76 76),Z163,Z163⟩,⟨Z1103,Z5279,Z1103,Z1103⟩,⟨Z2083,(R Z6316 u16 16),Z2083,Z2083⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4857 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R (R Z5530 u29 29) u93 93),Z1361,Z1361⟩,⟨Z2258,Z6680,Z2258,Z2258⟩,⟨Z3437,(R Z7464 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R Z620 u29 29),(R Z5004 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1735,(R Z5676 u117 117),Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z6835,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,(R Z7703 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z853 65),(R Z5146 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z6008,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6942 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4199 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,(R (R Z5188 u84 84) u117 117),Z941,Z941⟩,⟨Z1951,(R Z6096 u116 116),Z1951,Z1951⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7029 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z247,(R Z4774 u76 76),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5429 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z6416,Z2166,Z2166⟩,⟨(R u126 Z3201 126),(R Z7299 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4909 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z1393,Z1393⟩,⟨(R Z2318 u61 61),Z6737,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3515,Z7521,Z3515,Z3515⟩⟩,⟨⟨Z691,(R Z5067 u84 84),Z691,Z691⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨Z2620,(R Z6872 u116 116),Z2620,Z2620⟩,⟨Z3783,Z7784,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4387 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z5229 u29 29) u93 93),Z982,Z982⟩,⟨Z1977,Z6188,Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z7096,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R (R (R Z4813 u29 29) u76 76) u93 93) u96 96),Z297,Z297⟩,⟨Z1194,Z5459,Z1194,Z1194⟩,⟨(R Z2213 u35 35),Z6504,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3326,(R (R Z7401 u16 16) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z486 90),Z4932,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5602 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),(R Z6784 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3614,(R Z7589 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5790 u109 109),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2670,(R Z6891 u28 28),Z2670,Z2670⟩,⟨Z3835,Z7837,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4548,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5258,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6276,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7188 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4838 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1322 90),(R (R (R Z5512 u29 29) u93 93) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2245,Z6584,Z2245,Z2245⟩,⟨Z3382,(R (R Z7444 u16 16) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4979 u96 96),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5639 u96 96) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u48 Z2455 48),(R Z6808 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3675,Z7639,Z3675,Z3675⟩⟩,⟨⟨Z811,(R Z5127 u84 84),Z811,Z811⟩,⟨(R u99 Z1846 99),Z5956,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2741 u61 61),Z6920,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨Z180,(R Z4746 u76 76),Z180,Z180⟩,⟨Z1118,(R Z5290 u109 109),Z1118,Z1118⟩,⟨(R u121 Z2112 121),(R Z6333 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7248 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4863 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1366 u28 28),(R (R Z5537 u29 29) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2262,(R Z6696 u116 116),Z2262,Z2262⟩,⟨Z3445,(R (R Z7484 u16 16) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z626,Z5010,Z626,Z626⟩,⟨Z1740,Z5693,Z1740,Z1740⟩,⟨(R Z2556 u117 117),(R Z6839 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,(R Z7735 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z864,(R Z5152 u84 84),Z864,Z864⟩,⟨Z1894,(R Z6024 u116 116),Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4313 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5211,Z961,Z961⟩,⟨Z1960,(R Z6112 u16 16),Z1960,Z1960⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7043 u28 28),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨Z268,(R Z4779 u76 76),Z268,Z268⟩,⟨(R u71 Z1163 71),(R (R Z5435 u96 96) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,Z6440,Z2175,Z2175⟩,⟨(R u63 Z3229 63),Z7334,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z436,(R (R Z4913 u84 84) u109 109),Z436,Z436⟩,⟨(R u62 Z1516 62),(R (R Z5575 u29 29) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6754 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3524,(R Z7537 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1764,(R Z5748 u117 117),Z1764,Z1764⟩,⟨Z2635,Z6878,Z2635,Z2635⟩,⟨Z3789,(R Z7794 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4392 u29 29) u93 93) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z991 u28 28),(R Z5235 u96 96),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1992 7),Z6216,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z7107,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),Z5467,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u99 Z2223 99),Z6520,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3351,(R Z7412 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z503,Z4956,Z503,Z503⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5609 u96 96) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z6791 u16 16) u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3619,(R Z7594 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,(R Z5803 u117 117),Z1830,Z1830⟩,⟨Z2680,Z6896,Z2680,Z2680⟩,⟨Z3860,(R Z7848 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨(R u48 Z2041 48),Z6292,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3032 57),(R Z7193 u16 16),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4843 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R (R Z5517 u29 29) u93 93) u96 96) u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2249 48),Z6600,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3388,(R (R Z7449 u16 16) u28 28),Z3388,Z3388⟩⟩,⟨⟨Z555,(R Z4985 u96 96),Z555,Z555⟩,⟨(R u65 Z1704 65),(R Z5659 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z6815,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3696,(R (R Z7650 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z828 1),(R Z5133 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1853 99),(R Z5972 u16 16),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2772,Z6929,Z2772,Z2772⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z4755 u76 76) u84 84) u96 96),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z5303 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R Z6348 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7266,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z386,(R Z4870 u76 76),Z386,Z386⟩,⟨Z1373,(R (R (R Z5543 u29 29) u93 93) u109 109),Z1373,Z1373⟩,⟨Z2276,(R Z6712 u116 116),Z2276,Z2276⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5019,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1746,Z5700,Z1746,Z1746⟩,⟨Z2581,(R (R Z6846 u28 28) u116 116),Z2581,Z2581⟩,⟨Z3756,(R Z7740 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u90 Z895 90),(R Z5159 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1920 u117 117),Z6036,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),Z6978,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4068 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5218 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1966,Z6136,Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R (R Z7072 u16 16) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4800 u76 76) u96 96),Z288,Z288⟩,⟨(R u71 Z1171 71),Z5444,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u122 122),Z6460,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7360 u28 28) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4919 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u63 Z1562 63),(R Z5587 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6764 u16 16),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3545,(R Z7566 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z5092 u84 84),Z705,Z705⟩,⟨(R u99 Z1797 99),(R Z5762 u109 109),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2652,(R Z6883 u116 116),Z2652,Z2652⟩,⟨Z3803,Z7809,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5243 u96 96) u117 117),Z1046,Z1046⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6236 u16 16),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7135 u28 28) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5482 u109 109),Z1235,Z1235⟩,⟨Z2228,(R Z6536 u28 28),Z2228,Z2228⟩,⟨Z3357,(R (R Z7421 u16 16) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z518,(R (R Z4967 u29 29) u93 93),Z518,Z518⟩,⟨Z1659,(R Z5615 u96 96),Z1659,Z1659⟩,⟨(R u63 Z2413 63),Z6795,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3637,Z7602,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5115 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R (R Z5833 u109 109) u117 117),Z1834,Z1834⟩,⟨(R Z2689 u56 56),Z6900,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨Z158,(R (R (R Z4737 u29 29) u76 76) u93 93),Z158,Z158⟩,⟨Z1086,Z5272,Z1086,Z1086⟩,⟨(R u120 Z2068 120),(R Z6308 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3048 121),(R Z7201 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4850 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,(R (R (R Z5524 u29 29) u93 93) u109 109),Z1352,Z1352⟩,⟨(R u48 Z2254 48),Z6656,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3425,(R Z7456 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4997,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1726,Z5667,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6824,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z7685 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5140 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1862,Z5988,Z1862,Z1862⟩,⟨(R u62 Z2789 62),(R (R Z6936 u16 16) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5419 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6368,Z2145,Z2145⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7285 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,(R (R Z5549 u29 29) u93 93),Z1377,Z1377⟩,⟨(R (R Z2291 u76 76) u112 112),Z6719,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3489,Z7500,Z3489,Z3489⟩⟩,⟨⟨(R Z676 u16 16),(R Z5034 u109 109),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1752,Z5712,Z1752,Z1752⟩,⟨Z2586,Z6853,Z2586,Z2586⟩,⟨Z3761,(R (R Z7761 u28 28) u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5166 u84 84) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨(R u120 Z2907 120),Z6988,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4124 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34330 ok34330)
